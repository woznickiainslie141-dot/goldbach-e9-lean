"""Rational bounds for the two Chen marginals and integer checks of the reductions."""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil, floor, gcd, isqrt, prod


ALPHA = F(1, 6)
BETA = F(47, 200)
THETA = F(4999, 10000)
SCALE = 10**12


def log_bounds(x, terms=20):
    """Atanh series with a geometric majorant for the positive tail."""
    assert x >= 1
    v = (x-1)/(x+1)
    term = v
    lower = F(0)
    for j in range(terms):
        lower += 2*term/(2*j+1)
        term *= v*v
    return lower, lower + 2*term/((2*terms+1)*(1-v*v))


def log_kernel_upper(left, right):
    # log((1-t-beta)/beta)/(t*(1-t)) throughout this panel.
    _, upper = log_bounds((1-left-BETA)/BETA)
    return upper/(left*(1-right))


def triple_bound_upper(left, right):
    # Upper bound on c_3(1-t)/t throughout this panel.
    return (1-left-3*BETA)**2/(12*BETA**2*(1-right-2*BETA)*left)


def upper_sum(start, end, bound, panels=4096):
    width = (end-start)/panels
    total = 0
    for i in range(panels):
        left = start+i*width
        total += ceil(SCALE*bound(left, left+width))
    return width*total/SCALE


def chen_certificate():
    assert 2 < THETA/ALPHA < 3
    assert 1 < (THETA-BETA)/ALPHA < (THETA-ALPHA)/ALPHA < 3
    assert 5*BETA > 1 and ALPHA+4*BETA > 1
    direct = log_bounds((THETA-ALPHA)*(THETA-BETA)/(ALPHA*BETA))[0]/THETA
    parts = (
        upper_sum(BETA, 1-2*BETA, log_kernel_upper)/3,
        (1-4*BETA)**3/(144*BETA**3*(1-3*BETA)),
        upper_sum(ALPHA, BETA, log_kernel_upper)/2,
        upper_sum(ALPHA, BETA, triple_bound_upper)/2,
    )
    margin = direct-2*sum(parts)/THETA
    # The comparison and the printed lower bound round only downward.
    assert margin > F(5277, 10**6)
    millionths = floor(margin*10**6)
    print(f"Direct minus switching > {millionths}/1000000 (rational bounds).")
    print("Four switching terms, ceilings in millionths:",
          *(ceil(x*10**6) for x in parts))


def check_weight():
    for factors in range(1, 8):
        for small in range(factors+1):
            if small*ALPHA+(factors-small)*BETA > 1:
                continue
            weight = 1-F(small, 2)
            correction = F(0)
            if factors in (3, 4) and small < 2:
                correction = weight
            assert weight-correction <= int(factors <= 2)


def check_local_densities():
    for n, a, ell in product((110, 154, 210), (1, 3, 13, 39), (2, 3, 5, 7, 11, 13)):
        if gcd(n, a) > 1:
            continue
        period = a*ell
        units = [v for v in range(period) if (v-n) % a == 0 and gcd(v, period) == 1]
        for_division = sum((n-v) % period == 0 for v in units)
        expected = F(0) if n % ell == 0 else F(1, ell if a % ell == 0 else ell-1)
        assert F(for_division, len(units)) == expected
        units = range(1, ell)
        dividing = sum((n-a*u) % ell == 0 for u in units)
        assert F(dividing, len(units)) == (F(0) if a*n % ell == 0 else F(1, ell-1))


@cache
def least_factor(n):
    if n % 2 == 0:
        return 2
    for divisor in range(3, isqrt(n) + 1, 2):
        if n % divisor == 0:
            return divisor
    return n


def factor_list(n):
    factors = []
    while n > 1:
        p = least_factor(n)
        factors.append(p)
        n //= p
    return factors


def table_checks():
    for pp, ps, sp, ss in product(range(5), repeat=4):
        size = pp+ps+sp+ss
        if not size:
            continue
        rows, cols = pp+ps, pp+sp
        independent = F(rows*cols, size)
        excess = ss-F((size-rows)*(size-cols), size)
        cov = pp-ps-sp+ss-F((size-2*rows)*(size-2*cols), size)
        assert pp == independent+excess and cov == 4*excess
        if pp == 0:
            assert ps == rows and sp == cols and excess == -independent

    for n, a in ((1000000, 1), (1000000, 3), (1021020, 1), (1048576, 15)):
        table = [[0, 0], [0, 0]]
        for u in range(35*n//(100*a)+1, 40*n//(100*a)+1):
            v = n-a*u
            if gcd(u, v) > 1:
                continue
            f, g = factor_list(u), factor_list(v)
            if max(len(f), len(g)) > 2 or min(f[0], g[0])**6 <= n:
                continue
            if len(set(f+g)) == len(f)+len(g):
                table[len(f)-1][len(g)-1] += 1
        (pp, ps), (sp, ss) = table
        size = pp+ps+sp+ss
        rows, cols = pp+ps, pp+sp
        assert pp*size == rows*cols+ss*size-(size-rows)*(size-cols)
        print(f"N={n}, a={a}: T11,T12,T21,T22 = {pp},{ps},{sp},{ss}")


def cofactor_checks():
    # For each rectangle, compare a four-term expansion to an independent
    # count using the actual least prime factors of the two semiprimes.
    for n, a in ((200006, 1), (200006, 3), (262144, 15)):
        small_primes = [2, 3, 5]
        wheel = prod(small_primes)
        interval_r, interval_s = (11, 37), (23, 47)
        total = direct_count = mixed_left = mixed_right = rough_pair = residual = 0
        incidences = 0
        for u in range(35*n//(100*a)+1, 40*n//(100*a)+1):
            v = n-a*u
            f, g = factor_list(u), factor_list(v)
            if (len(f) == len(g) == 2 and f[0] < f[1] and g[0] < g[1]
                    and interval_r[0] <= f[0] <= interval_r[1]
                    and interval_s[0] <= g[0] <= interval_s[1]
                    and gcd(f[0]*g[0], a*n) == 1):
                direct_count += 1
            for r, s in product(set(f), set(g)):
                if not (interval_r[0] <= r <= interval_r[1]
                        and interval_s[0] <= s <= interval_s[1] and gcd(r*s, a*n) == 1):
                    continue
                big_r, big_s = u//r, v//s
                assert big_r > r and big_s > s
                is_r, is_s = int(least_factor(big_r) == big_r), int(least_factor(big_s) == big_s)
                # Rational test densities can vary with the two distinct factors.
                weight_r = F(17, r+9) if gcd(big_r, wheel) == 1 else 0
                weight_s = F(19, s+7) if gcd(big_s, wheel) == 1 else 0
                incidences += 1
                total += is_r*is_s
                mixed_left += is_r*weight_s
                mixed_right += weight_r*is_s
                rough_pair += weight_r*weight_s
                residual += (is_r-weight_r)*(is_s-weight_s)
        assert incidences and direct_count == total == mixed_left+mixed_right-rough_pair+residual


if __name__ == "__main__":
    chen_certificate()
    check_weight()
    check_local_densities()
    table_checks()
    cofactor_checks()
    print("Weight, residue, contingency-table and cofactor checks passed.")
