#!/usr/bin/env python3
"""Check selected finite calculations from the revised manuscript.

The calculations use only the Python standard library.
"""
from decimal import Decimal, localcontext
from fractions import Fraction
from math import gcd, prod


def admissible_count(slope, shift, prime):
    modulus = prime**2
    eligible = [n for n in range(modulus) if (slope * n + shift) % prime]
    squarefree = sum(n != 0 for n in eligible)
    return Fraction(squarefree, len(eligible))


def check_affine_factors():
    examples = [(1, 2, 1, 0, (5, 7)), (2, 1, 4, 1, (5, 7)),
                (1, 2, 3, 2, (5, 7)), (6, 5, 5, 1, (7, 11)),
                (3, -2, 7, 2, (5, 11))]
    primes = (2, 3, 5, 7, 11, 13, 17, 19)
    for slope, shift, modulus, residue, band_primes in examples:
        cofactor = prod(band_primes)
        assert gcd(cofactor, slope * shift * modulus) == 1
        assert gcd(residue, modulus) == gcd(slope * residue + shift, modulus) == 1
        p0 = -shift * pow(slope, -1, cofactor) % cofactor
        ell0 = (slope * p0 + shift) // cofactor

        for prime in primes:
            if modulus % prime == 0:
                t = (residue - p0) * pow(cofactor, -1, prime) % prime
                assert (p0 + cofactor * t) % prime
                assert (ell0 + slope * t) % prime
                continue

            roots = sum(
                (p0 + cofactor * t) * (ell0 + slope * t) % prime == 0
                for t in range(prime)
            )
            expected_roots = 1 if slope * cofactor * shift % prime == 0 else 2
            assert roots == expected_roots
            if prime in band_primes:
                assert Fraction(prime - roots, prime - 2) == Fraction(prime - 1, prime - 2)

        for prime in primes:
            if slope % prime == 0:
                excluded = Fraction(1, prime**2)
            elif shift % prime == 0:
                excluded = Fraction(0)
            else:
                excluded = Fraction(1, prime * (prime - 1))
            assert admissible_count(slope, shift, prime) == 1 - excluded


def main():
    assert Fraction(8 - 7, 2 * 8 + 3) == Fraction(1, 19)
    assert 0 < Fraction(1, 500) < Fraction(1, 19)
    assert 8 > 1 + Fraction(8, 3) * 2
    assert Fraction(8 - 7, 8 + 4) == Fraction(1, 12)

    with localcontext() as context:
        context.prec = 60
        main_constant = Decimal(2).ln() ** 8
        assert Decimal("0.0532848427") < main_constant < Decimal("0.0532848428")
        print(f"Canonical window coefficient = {main_constant:.12f}")
        print(f"Canonical coefficient for modulus 4, class 1 = {main_constant / 2:.12f}")

    check_affine_factors()
    print("Affine local roots and squarefree densities: passed")

    diagonal = Fraction("-2.43")
    near_diagonal = diagonal + 1 + Fraction("0.40")
    assert near_diagonal == Fraction("-1.03")
    print("Conditional near-diagonal exponent: passed")


if __name__ == "__main__":
    main()
