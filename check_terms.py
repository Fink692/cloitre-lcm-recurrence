"""Compare the recurrence with its prime-input prediction up to an inclusive bound."""

import argparse
from array import array
from math import isqrt, lcm


def smallest_factors(limit):
    factors = array("I", range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if factors[p] == p:
            for multiple in range(p * p, limit + 1, p):
                if factors[multiple] == multiple:
                    factors[multiple] = p
    return factors


def factorize(n, smallest):
    while n > 1:
        p = smallest[n]
        exponent = 0
        while n % p == 0:
            exponent += 1
            n //= p
        yield p, exponent


def check(limit):
    smallest = smallest_factors(limit + 2)
    valuations = [0] * (limit + 3)
    direct = 1
    primes = missed = missed_twins = composite_terms = 0
    exceptions = []
    for n in range(2, limit + 1):
        quotient = 1
        for p, exponent in factorize(n, smallest):
            quotient *= p ** max(0, exponent - valuations[p])
        if n <= 1000:
            following = 2 * direct + lcm(direct, n)
            if following != direct * (2 + quotient):
                raise ArithmeticError(f"Direct recurrence disagrees at {n}")
            direct = following
        if quotient > 1 and smallest[quotient] != quotient:
            composite_terms += 1
        if smallest[n] == n:
            primes += 1
            if quotient != n:
                missed += 1
                if n >= 4 and smallest[n - 2] == n - 2:
                    missed_twins += 1
                else:
                    exceptions.append(n)
        for p, exponent in factorize(quotient + 2, smallest):
            valuations[p] += exponent
    print(f"Prime inputs through {limit}: {primes}")
    print(f"Missed prime inputs: {missed} ({missed_twins} upper twins)")
    print(f"Counterexamples to McEachen: {exceptions}")
    print(f"Composite quotient terms: {composite_terms}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int, default=1_000_000, nargs="?")
    args = parser.parse_args()
    if args.limit < 2:
        parser.error("limit must be at least 2")
    check(args.limit)
