"""Independent exact-integer checks for the public SuperCA command line."""
import argparse
from collections import Counter
from pathlib import Path
import random
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
RNG = random.Random(4096)


def read(name):
    rows = (ROOT / name).read_text(encoding="ascii").splitlines()
    return {(x, y) for y, row in enumerate(rows)
            for x, cell in enumerate(row) if cell == "O"}


def step(live):
    counts = Counter((x + i, y + j) for x, y in live
                     for i in (-1, 0, 1) for j in (-1, 0, 1) if i or j)
    return {p for p, n in counts.items() if n == 3 or (n == 2 and p in live)}


def census(points, n):
    history = []
    for _ in range(n):
        history.append(len(points))
        points = step(points)
    return history


def compare(exe, name, cases, limit=64):
    requests, answers = [], []
    for row, lines in cases:
        requests.append(" ".join(map(str, row)))
        answers.extend(map(str, lines))
    result = subprocess.run(
        [exe, "stream", "pattern:" + str(name), str(limit)], cwd=ROOT,
        input="\n".join(requests) + "\n", capture_output=True, text=True, check=False)
    if result.returncode:
        raise RuntimeError(f"{name} exited {result.returncode}\n{result.stderr}")
    out = result.stdout.splitlines()
    if len(out) != len(answers):
        raise RuntimeError(f"{name} output {len(out)} lines, expected {len(answers)}")
    for i, (x, y) in enumerate(zip(out, answers)):
        if x != y:
            raise RuntimeError(f"{name}, line {i+1}: received {x}, expected {y}")
    return len(requests)


def targets():
    samples = set(range(72))
    for n in [2**i for i in (31, 63, 64, 65, 127, 128, 129, 256, 521, 1024)]:
        samples.update(n + j for j in range(-4, 5))
    for i in (9, 18, 19, 20, 27, 36, 38, 39, 72, 100, 512, 2048):
        samples.update(10**i + j for j in range(-4, 5))
    samples.update(RNG.getrandbits(RNG.randrange(1, 1001)) for _ in range(80))
    return sorted(samples)


def glider_cases(base, times, dx, dy):
    phases = [base]
    for _ in range(3):
        phases.append(step(phases[-1]))
    if step(phases[-1]) != {(x + dx, y + dy) for x, y in base}:
        raise RuntimeError("invalid glider fixture")
    for t in times:
        k, r = divmod(t, 4)
        here = phases[r]
        left, top = dx*k-3, dy*k-3
        rows = ["".join("O" if (i, j) in here else "." for i in range(-3, 6))
                for j in range(-3, 6)]
        yield (t, left, top, 9, 9), rows
        x, y = min(here)
        yield ("000" + str(t), x+dx*k, y+dy*k), [1]
        yield (t, left, top), [0]
        # A tiny time can still require a signed arbitrary-precision coordinate.
        yield (r, -(10**100+t), 10**101+t), [0]


def quadratic_cases(name, times):
    # Derive all coefficients from a separate scalar B3/S23 stepper.
    # These are regression predictions. The Lean checks prove recurrence.
    hist = census(read(name), 72)
    for t in times:
        if t < 56:
            expected = hist[t]
        else:
            k, r = divmod(t-56, 4)
            a, b, c, d = hist[56+r::4]
            second = c-2*b+a
            if second <= 0 or d-2*c+b != second:
                raise RuntimeError(f"invalid quadratic fixture {name}")
            expected = a + (b-a)*k + second*k*(k-1)//2
        yield (t,), [expected]


def guns(times):
    hist = census(read("twin-guns64.txt"), 120)
    for i in range(60):
        if hist[i+60] - hist[i] != 20:
            raise RuntimeError("invalid emissions fixture")
    for t in times:
        k, r = divmod(t, 60)
        yield (t,), [hist[r]+20*k]


def geometric(name, start, factor, bias):
    # Check four consecutive frames across 64 growing intervals.
    counts = census(read(name), start+3)[start-1:]
    for _ in range(65):
        for i, n in enumerate(counts):
            yield (start-1+i,), [n]
        start = factor*start+bias


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exe", type=Path)
    args = parser.parse_args()
    exe = str(args.exe.resolve(strict=True))
    times = targets()
    n = 0
    with tempfile.TemporaryDirectory(prefix="superca-huge-") as folder:
        name = Path(folder, "glider.txt")
        for dx in (-1, 1):
            for dy in (-1, 1):
                base = {((x-1)*dx+1, (y-1)*dy+1)
                        for x, y in ((1, 0), (2, 1), (0, 2), (1, 2), (2, 2))}
                name.write_text("".join(
                    "".join("O" if (x, y) in base else "." for x in range(3)) + "\n"
                    for y in range(3)), encoding="ascii")
                n += compare(exe, name, glider_cases(base, times, dx, dy))
    for file in ("rectangle", "contact", "overtake", "inside-four", "pass-by"):
        name = f"examples/{file}.txt"
        n += compare(exe, name, quadratic_cases(name, times))
    n += compare(exe, "twin-guns64.txt", guns(times), 512)
    for name, start, factor, bias in (("saw195-64.txt", 4560, 121, 4560),
                                      ("saw201.txt", 1856, 47, 1104)):
        n += compare(exe, name, geometric(name, start, factor, bias), 50000)
    print(f"PASS {n} requests, {len(times)} distinct times up to 10^2048+4")


if __name__ == "__main__":
    main()
