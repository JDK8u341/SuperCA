"""Check large geometric return times using Python's exact integer powers."""
import argparse
import sys
from pathlib import Path

from big_queries import check
from huge import census, read


def run(exe, rounds, lean):
    if rounds < 1:
        raise ValueError("expected positive round number")
    # Only integers calculated below are converted to decimal.
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(max(4300, rounds * 3 + 100))
    for name, cert, s, a, b in (
        ("saw195-64.txt", "saw195.scg", 4560, 121, 4560),
        ("saw201.txt", "saw201.scg", 1856, 47, 1104),
    ):
        # Solve r(0)=s, r(n+1)=a*r(n)+b without using SuperCA.
        power = a ** rounds
        epoch = s * power + b * ((power - 1) // (a - 1))
        target = str(epoch)
        before, here, after = census(read(name), s+2)[s-1:]
        queries = [str(epoch-1), target, str(epoch+1)]
        answers = list(map(str, (before, here, after)))
        if name == "saw195-64.txt":
            # GeoBeyond.first at the first divergent value.
            for start, value in [(211276857912704796240, 70425619304234932320),
                                 (25564499807437280349600, 70425619304234932318)]:
                queries.append(str(start+845107431650819185118))
                answers.append(str(value))
        check([exe, "stream", "pattern:"+name, "5000"], queries, answers)
        if lean:
            check(["pwsh", "-NoProfile", "-File", "proof/query.ps1", "replay", name, cert],
                  queries, answers)
        print(f"PASS {name}, round {rounds}, {len(target)} decimal digits, "
              f"counts {before}/{here}/{after}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exe", type=Path)
    parser.add_argument("--rounds", type=int, default=1024)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    run(str(args.exe.resolve(strict=True)), args.rounds, args.lean)
