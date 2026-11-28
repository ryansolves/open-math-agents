"""Verify prism independence polynomials using exact integer and Sturm arithmetic."""
from functools import cache
from fractions import Fraction
from math import comb


def add(first, second):
    return tuple((first[i] if i < len(first) else 0) +
                 (second[i] if i < len(second) else 0)
                 for i in range(max(len(first), len(second))))


def graph_polynomial(n):
    neighbors = []
    for v in range(2 * n):
        row, col = divmod(v, n)
        js = (row * n + (col + 1) % n, row * n + (col - 1) % n, (1 - row) * n + col)
        neighbors.append(sum(1 << j for j in js))

    @cache
    def count(vertices):
        if not vertices:
            return (1,)
        bit = vertices & -vertices
        remaining = vertices ^ bit
        return add(count(remaining), (0,) + count(remaining & ~neighbors[bit.bit_length() - 1]))

    return count((1 << (2 * n)) - 1)


def transfer(n):
    result = ()
    for start in range(3):
        states = {start: (1,)}
        for _ in range(n):
            new = {}
            for prev, weights in states.items():
                for nxt in range(3):
                    if nxt and prev == nxt:
                        continue
                    term = (0,) + weights if nxt else weights
                    new[nxt] = add(new.get(nxt, ()), term)
            states = new
        result = add(result, states[start])
    return result


def runs(n, h):
    if h == 0:
        return 2 if n % 2 == 0 else 0
    if h == n:
        return 1
    return sum(n * comb(h - 1, r - 1) * comb(n - h - 1, r - 1) * 2**r // r
               for r in range(1, min(h, n - h) + 1))


def all_real(p):
    """Sturm variations at both infinities, compared with the square-free degree."""
    chain = [list(map(Fraction, p)), [Fraction(i * p[i]) for i in range(1, len(p))]]
    while True:
        rem = chain[-2].copy()
        divisor = chain[-1]
        while len(rem) >= len(divisor):
            shift = len(rem) - len(divisor)
            quotient = rem[-1] / divisor[-1]
            for i, value in enumerate(divisor):
                rem[i + shift] -= quotient * value
            while rem and rem[-1] == 0:
                rem.pop()
        if not rem:
            break
        chain.append([-v / abs(rem[-1]) for v in rem])

    def changes(direction):
        signs = [poly[-1] * direction**(len(poly) - 1) > 0 for poly in chain]
        return sum(a != b for a, b in zip(signs, signs[1:]))

    return changes(-1) - changes(1) == len(p) - len(chain[-1])


if __name__ == "__main__":
    for n in range(3, 61):
        p = transfer(n)
        assert all(p[j] == runs(n, n - j) for j in range(len(p)))
        if n <= 12:
            assert graph_polynomial(n) == p
            assert all_real(p) == (n == 3)
        d = len(p) - 1
        if n >= 4:
            assert p[n - 1] == 2 * n and p[n - 2] == 2 * n * (n - 2)
        if n >= 5:
            assert 3 * p[n - 3] == 2 * n * (2 * n**2 - 12 * n + 19)
        if n >= 4 and n != 5:
            assert (d - 1) * p[-2]**2 < 2 * d * p[-1] * p[-3]
    print("Transfer and run counts agree through length 60.")
    print("Graph deletion and exact real-root counts independently checked lengths 3 through 12.")
