"""Generate a multi-size benchmark and join exact Lean replay results.

The verifier handles bounded samples in batches and growing samples by
individual SCE13 replay. Use a fresh work directory for a new run. 'join'
also permits reusing saved shard logs for identical inputs.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from pathlib import Path
import statistics
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LAST = (1 << 64) - 1
DEFAULT_CASES = ("64x64=20000", "1x1=256", "3x3=256", "25x35=256",
                 "65x7=256", "80x48=256", "128x96=96")
FIELDS = ("size", "seed", "status", "checkpoint", "proof_period", "deposit_per_period",
          "index_bytes", "pop_max", "center_max", "frames_checked")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def capture(*cmd, query=None):
    return subprocess.run(list(map(str, cmd)), cwd=ROOT, text=True,
                          input=query, stdout=subprocess.PIPE, check=True).stdout


def build_csv(exe, data, cases, jobs):
    with data.open("x", encoding="ascii", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(FIELDS)
        for spec in cases:
            size, amount = spec.split("=")
            w, h = map(int, size.split("x"))
            size = f"{w}x{h}"
            require(int(amount) > 0, "sample count must be positive")
            output = capture(exe, "bench", 0, int(amount), 50000, jobs, 1024, "--size", size)
            header, *rows = csv.reader(output.splitlines())
            require(tuple(header) == FIELDS[1:] and len(rows) == int(amount),
                    f"unexpected bench output for {size}")
            for row in rows:
                writer.writerow([size, *row])


def samples(path):
    rows = {}
    with path.open(encoding="ascii", newline="") as source:
        reader = csv.DictReader(source)
        require(tuple(reader.fieldnames or ()) == FIELDS, "wrong benchmark header")
        for row in reader:
            require(None not in row and all(row.values()), "wrong benchmark row width")
            key = (row["size"], row["seed"])
            require(key not in rows, f"duplicate sample {key}")
            w, h = map(int, row["size"].split("x"))
            require(1 <= w <= 4096 and 1 <= h <= 4096 and row["size"] == f"{w}x{h}",
                    f"invalid size at {key}")
            for k in FIELDS[1:]:
                if k != "status":
                    require(str(int(row[k])) == row[k] and int(row[k]) >= 0,
                            f"invalid {k} at {key}")
            require(row["status"] == "certified" and int(row["proof_period"]) > 0 and
                    int(row["frames_checked"]) > 0 and int(row["seed"]) <= LAST and
                    row["center_max"] in ("0", "1"), f"unchecked row {key}")
            rows[key] = row
    require(rows, "empty benchmark")
    return rows


def shard_paths(prefix, i):
    return Path(f"{prefix}{i}.txt"), Path(f"{prefix}{i}.csv")


def verify_fleets(rows, data, survey, prefix, count, folder):
    # Check that each existing log has the expected nonempty list of inputs.
    # Regenerate the actual grids, not just the identifiers, before reusing it.
    fresh = folder / "fresh"
    capture(survey, data, fresh, count)
    for i in range(count):
        src, log = shard_paths(prefix, i)
        ref, _ = shard_paths(fresh, i)
        with src.open(encoding="ascii") as shard, ref.open(encoding="ascii") as expect, \
                log.open(encoding="ascii", newline="") as stream:
            verified = csv.reader(stream)
            n = 0
            for line in expect:
                require(shard.readline() == line, f"stale input {src}, row {n+1}")
                w, h, seed, _ = line.split(maxsplit=3)
                key = (f"{w}x{h}", seed)
                require(next(verified, None) == [*key, "true"], f"missing or failed check {key}")
                row = rows[key]
                require(row["deposit_per_period"] == "0" and "verification" not in row,
                        f"wrong proof family or duplicate {key}")
                row["verification"] = "SCV12"
                n += 1
            require(n and not shard.readline() and next(verified, None) is None,
                    f"empty shard or trailing records {src}")


def verify_emission(row, exe, folder):
    source = folder / "initial.txt"
    cert = folder / "proposal.sce"
    seed, size = row["seed"], row["size"]
    source.write_text(capture(exe, "initial", seed, "--size", size), encoding="ascii")
    txt = capture(exe, "proof", seed, row["checkpoint"], "--size", size)
    cert.write_text(txt, encoding="ascii")
    fields = iter(txt.splitlines())
    tag, start, period, _, _, kept, added = next(fields).split()
    require((tag, start, period) == ("SCE13", row["checkpoint"], row["proof_period"]),
            f"wrong emission certificate {size} {seed}")
    deposit = 0
    for i in range(int(kept)+int(added)):
        _, _, count = next(fields).split()
        for _ in range(int(count)):
            next(fields)
        if i >= int(kept):
            deposit += int(count)
    require(deposit == int(row["deposit_per_period"]), f"incorrect growth {size} {seed}")
    width, height = map(int, size.split("x"))
    lines = f"{LAST}\n{LAST} {width//2} {height//2}\n"
    got = capture("pwsh", "-NoProfile", "-File", "proof/query.ps1", "--size", size,
                  "replay", source, cert, query=lines)
    require(got.splitlines() == [row["pop_max"], row["center_max"]],
            f"Lean disagrees on {size} {seed}")
    row["verification"] = tag


def join(data, prefix, count, result, exe, survey):
    rows = samples(data)
    with tempfile.TemporaryDirectory(prefix="superca-report-") as tmp:
        folder = Path(tmp)
        verify_fleets(rows, data, survey, prefix, count, folder)
        for key, row in rows.items():
            if int(row["deposit_per_period"]):
                verify_emission(row, exe, folder)
            require("verification" in row, f"unverified sample {key}")
    with result.open("x", encoding="ascii", newline="") as out:
        writer = csv.DictWriter(out, [*FIELDS, "verification"], lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows.values())
    for size in dict.fromkeys(key[0] for key in rows):
        subset = [r for r in rows.values() if r["size"] == size]
        periods = [int(r["checkpoint"]) for r in subset]
        memory = [int(r["index_bytes"])/1048576 for r in subset]
        checks = sum(int(r["frames_checked"]) for r in subset)
        bounded = sum(r["verification"] == "SCV12" for r in subset)
        print(f"{size} checked={len(subset)} SCV12={bounded} SCE13={len(subset)-bounded} "
              f"frames={checks} median_T={statistics.median(periods):g} max_T={max(periods)} "
              f"median_MiB={statistics.median(memory):.4f} max_MiB={max(memory):.4f}")
    print(f"PASS {len(rows)} samples, {sum(int(r['frames_checked']) for r in rows.values())} frames")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("run", "join"))
    parser.add_argument("directory", type=Path)
    parser.add_argument("--exe", type=Path, required=True)
    parser.add_argument("--survey", type=Path, required=True)
    parser.add_argument("--shards", type=int, default=1, choices=range(1, 129), metavar="N")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--case", action="append", help="run only, e.g. 65x7=32 (repeatable)")
    args = parser.parse_args()
    folder = args.directory.resolve()
    exe = args.exe.resolve(strict=True)
    survey = args.survey.resolve(strict=True)
    data = folder / "superca-survey.csv"
    prefix = folder / "part"
    output = folder / "superca-verified.csv"
    require(not output.exists(), f"refusing to overwrite {output}")
    if args.mode == "run":
        folder.mkdir(exist_ok=False, parents=True)
        build_csv(exe, data, args.case or DEFAULT_CASES, args.jobs)
        print(capture(survey, data, prefix, args.shards), end="")

        def worker(i):
            return capture("pwsh", "-NoProfile", "-File", "tools/check-survey.ps1",
                           *shard_paths(prefix, i))

        with ThreadPoolExecutor(max_workers=args.shards) as pool:
            for msg in pool.map(worker, range(args.shards)):
                print(msg, end="")
    else:
        require(not args.case, "--case applies only to run")
    join(data, prefix, args.shards, output, exe, survey)


if __name__ == "__main__":
    main()
