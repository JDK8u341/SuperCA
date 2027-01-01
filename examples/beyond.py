"""Emit a sparse Life seed whose independent-flight forecast first fails at T.

Run python examples/beyond.py [T] > initial.xy and pass the result to
proof/query.ps1 points initial.xy 64 T. The default is 2**64.
"""
import argparse
from collections import Counter
from pathlib import Path
import sys


def step(points):
    counts = Counter((x + dx, y + dy)
                     for x, y in points
                     for dx in (-1, 0, 1)
                     for dy in (-1, 0, 1) if dx or dy)
    return {p for p, n in counts.items() if n == 3 or n == 2 and p in points}


def seed(target):
    if target < 113:
        raise ValueError("expected T >= 113")
    k = (target - 110) // 4
    phase = 113 + 4 * k - target
    source = Path(__file__).with_name("overtake-bad.txt").read_text(encoding="ascii")
    points = {(x + (k if x >= 53 else 0), y + (k if y >= 55 else 0))
              for y, row in enumerate(source.splitlines())
              for x, ch in enumerate(row) if ch in "O1"}
    for _ in range(phase):
        points = step(points)
    return points


if __name__ == "__main__":
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", nargs="?", type=int, default=2**64)
    args = parser.parse_args()
    if args.target < 113:
        parser.error("expected T >= 113")
    for a, b in sorted(seed(args.target), key=lambda p: (p[1], p[0])):
        print(a, b)
