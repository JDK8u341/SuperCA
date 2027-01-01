"""Check huge decimal input and output without parsing it as Python int."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from huge import ROOT


def check(cmd, queries, expected):
    result = subprocess.run(cmd, cwd=ROOT, input="\n".join(queries)+"\n",
                            capture_output=True, text=True, check=False)
    if result.returncode:
        raise RuntimeError(f"query failed {result.returncode}: {result.stderr[:512]}")
    actual = result.stdout.splitlines()
    if len(actual) != len(expected):
        raise RuntimeError(f"expected {len(expected)} rows, received {len(actual)}")
    for row, (got, want) in enumerate(zip(actual, expected)):
        if got != want:
            i = next((j for j, (a, b) in enumerate(zip(got, want)) if a != b),
                     min(len(got), len(want)))
            raise RuntimeError(f"row {row}, digit {i}, "
                               f"received {got[i:i+24]!r}, expected {want[i:i+24]!r}")


def run(exe, n, lean):
    if n < 5:
        raise ValueError("need an exponent of at least 5")
    # Beyond.Counts.allMultiples at m = 25*10^(n-2) and m+1.
    t = "1" + "0"*n
    later = t[:-1] + "4"
    p = "25" + "0"*(n-3) + "85" + "0"*(n-4) + "197"
    p4 = "25" + "0"*(n-4) + "105" + "0"*(n-4) + "235"
    if len(p) != 2*n or len(p4) != 2*n:
        raise RuntimeError("wrong expected size")

    def commands(path, limit):
        yield [exe, "stream", "pattern:"+str(path), str(limit)]
        if lean:
            yield ["pwsh", "-NoProfile", "-File", "proof/query.ps1", "auto", str(path), str(limit)]

    for cmd in commands("spacefiller2-64.txt", 64):
        check(cmd, ["000"+t, later, "18446744073709551616"],
              [p, p4, "85070591730234616022640976484473241797"])
    with tempfile.TemporaryDirectory(prefix="superca-digits-") as directory:
        grid = Path(directory, "ship.txt")
        grid.write_text(".O.\n..O\nOOO\n", encoding="ascii")
        x = "25" + "0"*(n-2)
        right = x[:-1]+"1"
        for cmd in commands(grid, 0):
            check(cmd, [t, f"{t} {right} {x}", f"{t} -{x} {x}",
                        f"{t} {x} {x} 3 3", f"{later} {right} {right} 3 3"],
                  ["5", "1", "0", ".O.", "..O", "OOO", ".O.", "..O", "OOO"])
    print(f"PASS 10^{n} and 10^{n}+4, {2*n} population digits, remote cells and windows")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exe", type=Path)
    parser.add_argument("--exponent", type=int, default=100000)
    parser.add_argument("--lean", action="store_true")
    options = parser.parse_args()
    run(str(options.exe.resolve(strict=True)), options.exponent, options.lean)
