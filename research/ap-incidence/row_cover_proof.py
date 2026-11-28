"""Build an exhaustive certificate for the 20-of-28 row classification."""
from collections import Counter
from functools import cache

edges = [sum(1 << (a + j*d) for j in range(5))
         for d in range(1, 7) for a in range(28-4*d)]
pack_orders = [edges, list(reversed(edges))]
hits = set()
statistics = Counter()


@cache
def visit(holes):
    left = 8 - holes.bit_count()
    remaining = [e for e in edges if not holes & e]
    if not remaining:
        assert left == 0
        hits.add((1 << 28) - 1 - holes)
        statistics["full"] += 1
        return
    for order in pack_orders:
        used = 0
        count = 0
        for e in order:
            if not e & (used | holes):
                used |= e
                count += 1
                if count > left:
                    statistics["packs"] += 1
                    return
    freq = [sum(1 for e in remaining if e>>j&1) for j in range(28)]
    e = min(remaining, key=lambda e:sum(freq[j] for j in range(28) if e>>j&1))
    statistics["branch"] += 1
    for i in range(28):
        if e >> i & 1:
            visit(holes | (1 << i))


if __name__ == "__main__":
    visit(0)
    print(statistics, sorted(hits))
