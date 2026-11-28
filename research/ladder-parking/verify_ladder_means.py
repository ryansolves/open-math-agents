"""Independent exact checks for the finite ladder parking comparison."""
from fractions import Fraction
from functools import cache
from itertools import combinations


@cache
def marked(columns, target):
    """Probability the top seat of target is accepted. Bits 1 and 2 denote seats."""
    if not columns[target] & 1:
        return Fraction(0)
    total = Fraction(0)
    for pivot, mask in enumerate(columns):
        for row in (1, 2):
            if not mask & row:
                continue
            if pivot == target:
                total += int(row == 1)
            elif pivot < target:
                right = list(columns[pivot + 1:])
                right[0] &= ~row
                total += marked(tuple(right), target - pivot - 1)
            else:
                left = list(columns[:pivot])
                left[-1] &= ~row
                total += marked(tuple(left), target)
    return total / sum(mask.bit_count() for mask in columns)


def column_probability(left, right):
    return 2 * marked((3,) * (left + 1 + right), left)


@cache
def fibonacci(n):
    return n if n < 2 else fibonacci(n - 1) + fibonacci(n - 2)


def static_vacancy(left, right):
    return Fraction(fibonacci(left) * fibonacci(right), fibonacci(left + right + 1))


def exhaustive_static(n):
    """Enumerate independent maximal subsets of the original graph."""
    size = 2 * n
    neighbors = [set() for _ in range(size)]
    for v in range(size):
        neighbors[v].add(v ^ 1)
        neighbors[v].update(u for u in (v - 2, v + 2) if 0 <= u < size)
    counts = [0] * n
    total = 0
    for k in range(n + 1):
        for choice in combinations(range(size), k):
            occupied = set(choice)
            if any(occupied & neighbors[v] for v in choice):
                continue
            if any(v not in occupied and not occupied & neighbors[v] for v in range(size)):
                continue
            total += 1
            for i in range(n):
                counts[i] += not ({2 * i, 2 * i + 1} & occupied)
    return [Fraction(x, total) for x in counts]


if __name__ == "__main__":
    equality = []
    for n in range(1, 26):
        static = [static_vacancy(i, n - 1 - i) for i in range(n)]
        if n <= 7:
            assert static == exhaustive_static(n)
        sequential = [1 - column_probability(i, n - 1 - i) for i in range(n)]
        assert sequential[0] == sequential[-1] == 0
        for i in range(1, n - 1):
            assert 10 * sequential[i] <= 9 * static[i]
            if 10 * sequential[i] == 9 * static[i]:
                equality.append((n, i + 1, sequential[i], static[i]))
        if n >= 2:
            assert sum(static) - sum(sequential) >= Fraction(n - 2, 36)
    assert equality == [(5, 3, Fraction(9, 50), Fraction(1, 5))]
    print("All 325 column marginals through width 25 passed.")
    print("Graph enumeration verified all static marginals through width 7.")
    print("Sharp interior example: width 5, column 3, sequential 9/50, uniform 1/5.")
