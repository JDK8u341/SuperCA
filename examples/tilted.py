"""Print a slanted quadratic growth pattern with a delayed encounter."""
import argparse
import sys
from pathlib import Path


def live(name):
    for y, row in enumerate(Path(__file__).with_name(name).read_text(encoding="ascii").splitlines()):
        for x, bit in enumerate(row):
            if bit == "O":
                yield x, y


def points(k, bad):
    for x, y in live("p90-rake-factory.txt"):
        yield x, 200 + 6 * k + y
    for x, y in live("overtake-bad.txt" if bad else "overtake.txt"):
        if x >= 53:
            yield x + 37 + k, 105 + k - y
        if y >= 55:
            yield x + 37, 105 - y


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, nargs="?", default=500, help="delay in four-step cycles")
    parser.add_argument("--bad", action="store_true", help="lower the eastbound ship by one cell")
    opt = parser.parse_args()
    if not 0 <= opt.k <= 627:
        parser.error("choose k in 0..627 to fit the 4096-cell limit")
    seed = list(points(opt.k, opt.bad))
    width = 1 + max(x for x, _ in seed)
    height = 1 + max(y for _, y in seed)
    rows = [bytearray(b"." * width) for _ in range(height)]
    for x, y in seed:
        rows[y][x] = ord("O")
    sys.stdout.buffer.write(b"\n".join(rows) + b"\n")


if __name__ == "__main__":
    main()
