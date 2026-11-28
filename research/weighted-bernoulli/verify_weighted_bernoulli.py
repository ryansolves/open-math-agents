"""Verify an exact weighted Bernoulli certificate using Python 3.10 or later."""
import gzip
import json
import sys
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import comb, lcm
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def polynomial_weights(n, low, high):
    # Convert powers of t to Bernstein coefficients on [0,1] after the
    # substitution p = low + (high-low)t. Return a common integer scale.
    def convert(power):
        shifted = [sum(power[k] * comb(k, j) * low**(k-j) * (high-low)**j
                       for k in range(j, n+1)) for j in range(n+1)]
        return [sum(shifted[j] * Fraction(comb(i, j), comb(n, j))
                    for j in range(i+1)) for i in range(n+1)]

    rows = []
    for k in range(n+1):
        power = [0] * (n+1)
        for j in range(n-k+1):
            power[k+j] = (-1)**j * comb(n-k, j)
        rows.append(convert(power))
    rows.append(convert([Fraction(1, 1024), 1] + [0] * (n-1)))
    scale = lcm(*(x.denominator for row in rows for x in row))
    return [[int(x * scale) for x in row] for row in rows]


def winning_supersets(n):
    # A heavier set is reachable by inserting a coordinate or moving an
    # occupied coordinate one step to the right into a vacant position.
    size = 1 << n
    heavier = [0] * size
    for mask in reversed(range(size)):
        reachable = 1 << mask
        for i in range(n):
            bit = 1 << i
            if not mask & bit:
                reachable |= heavier[mask | bit]
            elif i+1 < n and not mask & (bit << 1):
                reachable |= heavier[mask + bit]
        heavier[mask] = reachable
    return heavier


def base_constraints(n, low, high):
    # Store (linear coefficients, constant, strict), with left side >= 0 or > 0.
    zero = [0] * n
    rows = [([1] + zero[1:] + [0], 0, False)]
    for i in range(n-1):
        coeff = zero.copy()
        coeff[i:i+2] = [-1, 1]
        rows.append((coeff + [0], 0, False))
    rows.extend([([1]*n + [0], -1, False), ([-1]*n + [0], 1, False),
                 (zero[:-1] + [-1, 1], 0, True),
                 (zero + [low.denominator], -low.numerator, False),
                 (zero + [-high.denominator], high.numerator, False)])
    return rows


def check_dual(node, rows, n):
    total = [0] * (n+1)
    constant = 0
    strict = False
    for index, multiplier in node["dual"]:
        require(type(index) is int and 0 <= index < len(rows), "bad row index")
        require(type(multiplier) is int and multiplier > 0, "bad multiplier")
        coeff, offset, is_strict = rows[index]
        total = [a + multiplier*b for a, b in zip(total, coeff)]
        constant += multiplier * offset
        strict = strict or is_strict
    require(not any(total) and (constant < 0 or (constant == 0 and strict)),
            "linear combination gives no contradiction")


def verify(n, path):
    require(n >= 4, "dimension must be at least four")
    with gzip.open(path, "rt", encoding="utf-8") as stream:
        pieces = json.load(stream)
    masks = range(1 << n)
    up = winning_supersets(n)
    sizes = [sum(1 << m for m in masks if m.bit_count() == k) for k in range(n+1)]
    stats = Counter()
    end = Fraction(1, n)
    for left, right, tree in pieces:
        low, high = Fraction(left), Fraction(right)
        require(low == end and low < high <= Fraction(1, 3), "interval coverage")
        end = high
        basis = polynomial_weights(n, low, high)

        @lru_cache(maxsize=None)
        def enough(counts):
            return all(sum(counts[k] * basis[k][i] for k in range(n+1)) >= target
                       for i, target in enumerate(basis[-1]))

        def walk(node, winners, rows):
            if type(node) is int and node == 1:
                counts = tuple((winners & layer).bit_count() for layer in sizes)
                require(enough(counts), "negative Bernstein coefficient")
                stats["probability bounds"] += 1
            elif isinstance(node, dict):
                check_dual(node, rows, n)
                stats["infeasible branches"] += 1
            else:
                mask, yes, no = node
                require(type(mask) is int and mask in masks, "invalid branching set")
                coeff = [(mask >> i) & 1 for i in range(n)] + [-1]
                walk(yes, winners | up[mask], rows + [(coeff, 0, False)])
                walk(no, winners, rows + [([-a for a in coeff], 0, True)])

        walk(tree, sum(sizes[n-2:]), base_constraints(n, low, high))
        stats["intervals"] += 1
    require(end == Fraction(1, 3), "incomplete interval")
    return dict(stats)


if __name__ == "__main__":
    dimension = int(sys.argv[1])
    print(verify(dimension, Path(sys.argv[2])))
