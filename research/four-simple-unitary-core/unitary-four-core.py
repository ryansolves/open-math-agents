"""Exact rational certificates for the fixed simple support {3,5,7,13}."""
from fractions import Fraction
from math import isqrt, prod
import json


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def shift_ratio(p, e):
    return 1 + Fraction(1, p**e)


cutoff = 4096
primes = [p for p in range(11, cutoff + 1) if p != 13 and prime(p)]
square_gap = prod(shift_ratio(p, 3 if p in (11, 17) else 2) for p in primes)
upper = square_gap * Fraction(cutoff + 1, cutoff)
simple_ratio = prod(shift_ratio(p, 1) for p in (3, 5, 7, 13))
target = 2 / simple_ratio / shift_ratio(2, 10)
eight_target = 2 / simple_ratio / shift_ratio(2, 8)
eight_upper = shift_ratio(257, 2) * shift_ratio(11, 2)
assert simple_ratio == Fraction(128, 65)
assert prime(257) and eight_upper < eight_target == Fraction(260, 257)
assert upper < target == Fraction(208, 205)
assert prime(61) and 11**2 + 1 == 2 * 61
assert prime(29) and 17**2 + 1 == 2 * 5 * 29
assert 2**6 * 3 * 5 * 7 * 13 == 87360
assert prod(1 + q for q in (64, 3, 5, 7, 13)) == 2 * 87360
print(json.dumps({
    "prime_cutoff": cutoff, "finite_prime_count": len(primes),
    "a8_upper": str(eight_upper), "a8_required": str(eight_target),
    "no_11_or_17_square_upper_rounded_up_in_millionths": -(-upper.numerator * 10**6 // upper.denominator),
    "a_ge_10_required_lower": str(target),
    "forced_divisors_of_core": [(11*61)**2, (17*29)**2],
}, indent=2))
