"""Compare finite encounters with an independent point-by-point B3/S23 orbit."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from huge import ROOT, compare, read, step


def shift(points, dx, dy):
    return {(x+dx, y+dy) for x, y in points}


def orient(point, code):
    x, y = point
    if code & 4:
        x, y = y, x
    return (-x if code & 1 else x, -y if code & 2 else y)


def write_pattern(filename, live, code):
    rotated = {orient(p, code) for p in live}
    u = -min(x for x, _ in rotated)
    v = -min(y for _, y in rotated)
    width = max(x for x, _ in rotated) + u + 1
    height = max(y for _, y in rotated) + v + 1
    if not (width <= 4096 and height <= 4096):
        raise RuntimeError("test exceeded the dense input limit")
    rows = [bytearray(b"." * width) for _ in range(height)]
    for x, y in rotated:
        rows[y+v][x+u] = ord("O")
    filename.write_bytes(b"\n".join(rows) + b"\n")

    def image(point):
        x, y = orient(point, code)
        return x+u, y+v
    return image


def orbit(initial, last):
    frames = [initial]
    for _ in range(last):
        frames.append(step(frames[-1]))
    return frames


def core_count(frames, t):
    if t < len(frames):
        return len(frames[t])
    n, r = divmod(t-56, 4)
    a, b, c, d = map(len, frames[56+r:72:4])
    if c-2*b+a != d-2*c+b or c-2*b+a <= 0:
        raise RuntimeError("inconsistent core census")
    return a + n*(b-a) + (c-2*b+a)*n*(n-1)//2


def cases(body, pair, glider, k, disappears, image):
    # The only inferred remote count here is the core polynomial.
    # Both collision outcomes are directly simulated in a fixed box of time.
    for j in range(88, 125):
        t = j+4*k
        yield (t,), [core_count(body, t)+len(pair[j])]
        center = (79, 52) if disappears else (83, 56)
        x, y = image((center[0]+2*k, center[1]+k))
        # All 25 cells lie beyond the supporting line of the core.
        if sum(center)+3*k-4 <= 70+2*(t//4):
            continue
        cells = {image(q) for q in shift(pair[j], 2*k, k)}
        rows = ["".join("O" if (i, h) in cells else "." for i in range(x-2, x+3))
                for h in range(y-2, y+3)]
        yield (t, x-2, y-2, 5, 5), rows
    for t in (2**64-1, 2**64, 2**127, 10**100+3, 10**2048):
        n, r = divmod(t-4*k-120, 4)
        final = shift(pair[120+r], 2*k+2*n, k)
        yield (t,), [core_count(body, t)+len(final)]
        for p in sorted(final):
            x, y = image(p)
            yield (t, x, y), [1]
        # Where the original glider would have been after the collision.
        n, r = divmod(t, 4)
        x, y = min(glider[r])
        ghost = (x+k+n, y+n)
        if ghost in final or sum(ghost) <= 70+2*n:
            raise RuntimeError("invalid absent-cell probe")
        yield (t, *image(ghost)), [0]


def replay(exe, path, doc, expected):
    cert = subprocess.check_output([exe, "proof", f"pattern:{path}", "64"], cwd=ROOT)
    if not cert.startswith(b"SCX11 "):
        raise RuntimeError("encounter was not learned")
    doc.write_bytes(cert)
    t = 10**100
    out = subprocess.check_output([exe, "verify", f"pattern:{path}", "64", doc, str(t)],
                                  cwd=ROOT, text=True)
    if f"{t} population={expected}" not in out.splitlines():
        raise RuntimeError("replayed population mismatch")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exe", type=Path)
    args = parser.parse_args()
    exe = str(args.exe.resolve(strict=True))
    core = read("examples/rectangle.txt")
    body = orbit(core, 124)
    requests = fixtures = 0
    with tempfile.TemporaryDirectory(prefix="superca-encounters-") as folder:
        path, doc = Path(folder, "cells.txt"), Path(folder, "result.scx")
        for name, gone in (("annihilation", True), ("overtake-bad", False)):
            extra = read(f"examples/{name}.txt") - core
            glider = {p for p in extra if p[0] >= 53}
            east = extra-glider
            path_phases = orbit(glider, 3)
            pair = orbit(extra, 128)
            if (bool(pair[120]) == gone or
                    any(pair[124+j] != shift(pair[120+j], 2, 0) for j in range(4))):
                raise RuntimeError("bad reference packet")
            for k in (0, 1, 25, 400, 4034):
                chosen = range(8) if k < 400 else (0, 7)
                for code in chosen:
                    live = core | shift(glider, k, 0) | shift(east, 0, k)
                    image = write_pattern(path, live, code)
                    requests += compare(exe, path, cases(body, pair, path_phases, k, gone, image))
                    replay(exe, path, doc, core_count(body, 10**100)+len(pair[120]))
                    fixtures += 1
    print(f"PASS {fixtures} learned and replayed collisions, {requests} independent queries")


if __name__ == "__main__":
    main()
