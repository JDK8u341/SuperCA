"""Replay SCE13 on rotations, reflections and translated sources."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from huge import ROOT, read


def transformed(points, k):
    for x, y in points:
        if k & 4:
            x, y = y, x
        yield (-x if k & 1 else x, -y if k & 2 else y)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exe", type=Path)
    exe = str(parser.parse_args().exe.resolve(strict=True))

    def run(*params, reject=False, data=None):
        result = subprocess.run([exe, *map(str, params)], cwd=ROOT, input=data,
                                capture_output=True, text=True, check=False)
        if result.returncode != int(reject):
            raise RuntimeError(f"{params}: exit {result.returncode}, {result.stderr}")
        return result.stdout.splitlines()

    samples = [("examples/gun.txt", "gun", 0, 120, 20, 3074457345618258644),
               ("twin-guns64.txt", "twin-guns", 0, 60, 20, 6148914691236517288),
               ("examples/seed9553.txt", "puffer", 4096, 288, 32, 2049638230412172937)]
    tested = rejected = 0
    with tempfile.TemporaryDirectory(prefix="superca-emissions-") as directory:
        board = Path(directory, "grid.txt")
        cert = Path(directory, "model.sce")
        for src, name, start, period, batch, beyond in samples:
            original = read(src)
            document = run("proof", "pattern:" + src, start)
            header = document[0].split()
            if header[:3] != ["SCE13", str(start), str(period)]:
                raise RuntimeError(f"unexpected header {header}")
            expected = (ROOT / "certificates" / (name+".sce")).read_text(encoding="ascii")
            if document != expected.splitlines():
                raise RuntimeError(f"non-reproducible proof {name}")
            # Corrupt header, count, group velocity, and one emitted cell.
            invalid = [document[:-1], document + ["0 0"], document + ["x"],
                       document[:1] + ["1 0 18446744073709551616"] + document[2:],
                       document[:-1] + ["0 9999999"]]
            for i, replacement in ((1, "-1"), (2, "0"), (2, "513"), (3, "999999"),
                                   (5, "1" + "0"*80), (6, "0")):
                copy = list(header)
                copy[i] = replacement
                invalid.append([" ".join(copy)] + document[1:])
            for candidate in invalid:
                cert.write_text("\n".join(candidate)+"\n", encoding="ascii")
                run("verify", "pattern:" + src, start, cert, 0, reject=True)
                rejected += 1
            times = [0, 1, max(start-1, 0), start, start+period-1, start+period,
                     2**64-1, 2**64, 10**512+37]
            feed = "".join(f"{t}\n{t+period}\n" for t in times)
            reference = run("stream", "pattern:" + src, start, data=feed)
            if int(reference[-4]) != beyond:
                raise RuntimeError(f"wrong beyond-u64 population {name}")
            for t, a, b in zip(times, reference[::2], reference[1::2]):
                if t >= start and int(b)-int(a) != batch:
                    raise RuntimeError(f"wrong growth rate {name} at {t}")
            for k in range(8):
                pts = set(transformed(original, k))
                left = min(x for x, _ in pts) - k - 1
                top = min(y for _, y in pts) - 2
                right = max(x for x, _ in pts) + 5
                bottom = max(y for _, y in pts) + k + 1
                board.write_text("".join("".join("O" if (x, y) in pts else "."
                                                  for x in range(left, right+1))+"\n"
                                         for y in range(top, bottom+1)), encoding="ascii")
                source = "pattern:" + str(board)
                proposal = run("proof", source, start)
                if proposal[0].split()[:3] != header[:3]:
                    raise RuntimeError(f"missed symmetry {name} {k}")
                cert.write_text("\n".join(proposal)+"\n", encoding="ascii")
                result = run("verify", source, start, cert, *feed.splitlines())[1:]
                if result != [f"{t} population={n}" for t, n in zip(feed.splitlines(), reference)]:
                    raise RuntimeError(f"replay diverged on {name} transform {k}")
                tested += 1
    print(f"PASS {tested} transformed emitters, {rejected} rejected certificates")


if __name__ == "__main__":
    main()
