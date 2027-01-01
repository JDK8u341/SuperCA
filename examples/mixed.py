"""Stack any two initial grids with a gap (fixture generator only)."""
import argparse
from pathlib import Path

HERE = Path(__file__).resolve().parent


def read(path):
    rows = path.read_text(encoding="ascii").splitlines()
    if not rows or not rows[0] or any(len(r) != len(rows[0]) or set(r)-set(".O01") for r in rows):
        raise ValueError(f"invalid grid {path}")
    return [row.replace("0", ".").replace("1", "O") for row in rows]


def stack(top, bottom, gap):
    if gap < 0:
        raise ValueError("negative gap")
    width = max(len(top[0]), len(bottom[0]))
    return [r.ljust(width, ".") for r in top + [""]*gap + bottom]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--top", type=Path, default=HERE / "rake-breeder.txt")
    parser.add_argument("--bottom", type=Path, default=HERE.parent / "saw195-64.txt")
    parser.add_argument("--gap", type=int, default=128)
    parser.add_argument("--turn-top", action="store_true", help="rotate the upper rectangle by 180 degrees")
    args = parser.parse_args()
    top = read(args.top)
    if args.turn_top:
        top = [line[::-1] for line in top[::-1]]
    print("\n".join(stack(top, read(args.bottom), args.gap)))
