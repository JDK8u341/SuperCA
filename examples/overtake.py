"""Print a delayed encounter as an initial Life rectangle."""
import argparse
from pathlib import Path


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("k", type=int, help="delay the encounter by 4*k generations")
    args.add_argument("--bad", action="store_true", help="shift the LWSS up by one cell")
    opt = args.parse_args()
    if not 0 <= opt.k <= 4034:
        args.error("choose k in 0..4034 to fit SuperCA's 4096-cell initial size limit")

    source = "overtake-bad.txt" if opt.bad else "overtake.txt"
    rows = Path(__file__).with_name(source).read_text(encoding="ascii").splitlines()
    width, height = max(64, 56 + opt.k), max(64, 62 + opt.k)
    lines = {}
    for y, row in enumerate(rows):
        for x, cell in enumerate(row):
            if cell == "O":
                i = x + (opt.k if x >= 53 else 0)
                j = y + (opt.k if y >= 55 else 0)
                lines.setdefault(j, []).append(i)
    blank = "." * width
    for y in range(height):
        if y not in lines:
            print(blank)
            continue
        line = list(blank)
        for x in lines[y]:
            line[x] = "O"
        print("".join(line))


if __name__ == "__main__":
    main()
