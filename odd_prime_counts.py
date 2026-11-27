"""Exact finite counts; prime-or-one.md proves the tail beyond this loop."""

import csv
import sys
from pathlib import Path

from check_terms import factorize, smallest_factors


def main():
    prefix = 10_000_000
    finite_bound = 10**16
    max_prime = 33_333
    smallest = smallest_factors(prefix + 2)
    valuations = [0] * (prefix + 3)
    counts = [0] * (max_prime + 1)
    last = [0] * (max_prime + 1)
    for n in range(2, prefix + 1):
        quotient = 1
        for p, e in factorize(n, smallest):
            quotient *= p ** max(0, e - valuations[p])
        if quotient > 1 and smallest[quotient] != quotient:
            raise ArithmeticError(f"Unexpected composite at {n}")
        if 3 <= quotient <= max_prime:
            counts[quotient] += 1
            last[quotient] = n
        for p, e in factorize(quotient + 2, smallest):
            valuations[p] += e

    rows = []
    for p in range(3, max_prime + 1, 2):
        if smallest[p] != p:
            continue
        # Saturate the lower bound to avoid constructing enormous integers.
        e = min(valuations[p], finite_bound.bit_length())
        if p ** (e + 1) <= finite_bound:
            raise ArithmeticError(f"Insufficient reserve for {p}")
        rows.append((p, counts[p], last[p] or ""))
    with Path(sys.argv[1]).open("w", newline="", encoding="utf-8") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("odd_prime", "total_occurrences", "last_recurrence_input"))
        writer.writerows(rows)
    print(f"Certified finite bridge for {len(rows)} odd primes.")


if __name__ == "__main__":
    main()
