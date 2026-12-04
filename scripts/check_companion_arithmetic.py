#!/usr/bin/env python3
"""Exact rational checks accompanying the Goldbach research notes."""

from fractions import Fraction


def log_bounds(value: Fraction, terms: int = 160) -> tuple[Fraction, Fraction]:
    """Enclose a logarithm using the atanh series and a geometric tail."""
    if value < 1:
        lower, upper = log_bounds(1 / value, terms)
        return -upper, -lower

    ratio = (value - 1) / (value + 1)
    partial = sum(
        2 * ratio**(2 * index + 1) / (2 * index + 1)
        for index in range(terms)
    )
    tail = 2 * ratio**(2 * terms + 1) / ((2 * terms + 1) * (1 - ratio**2))
    return partial, partial + tail


def richert_margin(
    level: Fraction, endpoint: Fraction, weight: Fraction
) -> tuple[Fraction, Fraction]:
    roughness = level / 4
    assert 0 < roughness < endpoint < level < Fraction(1, 2)
    assert 0 < weight <= 5 - 1 / endpoint

    lower_three, upper_three = log_bounds(Fraction(3))
    lower_first, upper_first = log_bounds(endpoint / roughness)
    lower_second, upper_second = log_bounds((level - endpoint) / (level - roughness))
    factor = level / endpoint - 1

    lower = lower_three - (upper_first + factor * upper_second) / weight
    upper = upper_three - (lower_first + factor * lower_second) / weight
    return lower, upper


def check_cross_scale_arithmetic() -> None:
    theta = Fraction(7, 64)
    goldbach_boundary = (6 - 4 * theta) / 11
    affine_boundary = (3 - 2 * theta) / (5 - theta)
    assert goldbach_boundary == Fraction(89, 176)
    assert affine_boundary == Fraction(178, 313)
    assert goldbach_boundary < Fraction(4, 7)
    assert affine_boundary < Fraction(4, 7)
    assert Fraction(4, 7) < min(Fraction(3, 5), Fraction(2, 3))
    print(f"Proposed diagonal constraints: {goldbach_boundary}, {affine_boundary}")


def main() -> None:
    choices = (
        (Fraction(3, 10), Fraction(1, 4), Fraction(1), Fraction("0.19545")),
        (Fraction(27, 100), Fraction(166, 625), Fraction(617, 500), Fraction("0.03991")),
    )
    for level, endpoint, weight, required_lower_bound in choices:
        lower, upper = richert_margin(level, endpoint, weight)
        assert lower > required_lower_bound
        assert upper - lower < Fraction(1, 10000)
        print(f"Richert margin at {level}: {float(lower):.8f} to {float(upper):.8f}")

    check_cross_scale_arithmetic()
    print("Finite rational checks passed.")


if __name__ == "__main__":
    main()
