"""Round-trip bounded certificates and reject malformed or invalid claims."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from huge import ROOT


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exe", type=Path)
    args = parser.parse_args()
    exe = str(args.exe.resolve(strict=True))

    def run(*params, expected=0, feed=None):
        result = subprocess.run([exe, *map(str, params)], cwd=ROOT, input=feed,
                                capture_output=True, text=True, check=False)
        if result.returncode != expected:
            raise RuntimeError(f"{params}: exit {result.returncode}, {result.stderr}")
        return result.stdout.splitlines()

    with tempfile.TemporaryDirectory(prefix="superca-fleets-") as directory:
        folder = Path(directory)
        model = folder / "local.scv"
        cell = folder / "pattern.txt"
        source = f"pattern:{cell}"
        samples = [(str(i), 50000) for i in range(32)]
        samples += [(f"pattern:examples/{name}.txt", s)
                    for name, s in (("convoy", 0), ("late-block", 6144),
                                    ("same-count", 3072), ("contact-bad", 4096))]
        for tag, budget in samples:
            line, = run("proof", tag, budget)
            kind, s, p = line.split()
            if kind != "SCV12":
                raise RuntimeError(f"unexpected {kind}")
            model.write_text(line+"\n", encoding="ascii")
            t = int(s)
            times = [0, max(0, t-1), t, t+1, t+int(p), 2**64, 10**100+7]
            after = run("verify", tag, budget, model, *times)
            before = run("stream", tag, budget, feed="\n".join(map(str, times))+"\n")
            expected = [f"{t} population={n}" for t, n in zip(times, before)]
            if len(before) != len(times) or after[-len(times):] != expected:
                raise RuntimeError(f"replay mismatch {tag}")
        cell.write_text(".O.\n..O\nOOO\n", encoding="ascii")
        for p in (4, 8, 12, 292, 512):
            model.write_text(f"SCV12 0 {p}\n", encoding="ascii")
            if run("verify", source, 0, model, 10**100)[-1] != f"{10**100} population=5":
                raise RuntimeError(f"rigid motion at {p}")
        for invalid in ("-1 4", "0 -4", "0 0", "0 1", "0 3", "0 5", "0 11", "0 291",
                        "0 10000001", "0 18446744073709551616", "0 4 junk", "", "0"):
            model.write_text(f"SCV12 {invalid}\n", encoding="ascii")
            run("verify", source, 0, model, 0, expected=1)
        for name, period, pop in (("OOO", 2, 3), ("OO\nOO", 1, 4), (".", 1, 0)):
            cell.write_text(name+"\n", encoding="ascii")
            model.write_text(f"SCV12 0 {period}\n", encoding="ascii")
            if run("verify", source, 0, model, 5)[-1] != f"5 population={pop}":
                raise RuntimeError(f"loop {period}")
        for name, p in (("overtake-bad", 4), ("same-count", 12), ("rectangle", 4)):
            model.write_text(f"SCV12 56 {p}\n", encoding="ascii")
            run("verify", f"pattern:examples/{name}.txt", 64, model, 0, expected=1)
        print(f"PASS {len(samples)} round trips, 8 translations or loops, 16 rejected claims")


if __name__ == "__main__":
    main()
