"""Exact one-vertex extensions of each certified maximum family."""
from itertools import combinations
from math import comb
from pathlib import Path
import json
import sys

from union_catalog_verify import check_family, masks

root = Path(__file__).resolve().parent


def extension(edges, n):
    pairs = masks(n, 2)
    all_pairs = (1 << len(pairs)) - 1
    groups = {}
    for i, pair in enumerate(pairs):
        for triple in edges:
            if not pair & triple:
                groups.setdefault(pair | triple, []).append(i)
    conflicts = [0] * len(pairs)
    for group in groups.values():
        for i, j in combinations(group, 2):
            conflicts[i] |= 1 << j
            conflicts[j] |= 1 << i
    best = []
    nodes = 0

    def visit(available, chosen):
        nonlocal best, nodes
        nodes += 1
        if len(chosen) > len(best):
            best = chosen[:]
        # A clique of incompatible pairs contributes at most one new edge.
        remainder = available
        order = []
        colors = []
        color = 0
        while remainder:
            color += 1
            group = remainder
            while group:
                bit = group & -group
                i = bit.bit_length() - 1
                remainder ^= bit
                group &= remainder & conflicts[i]
                order.append(i)
                colors.append(color)
        for i, limit in reversed(list(zip(order, colors))):
            if len(chosen) + limit <= len(best):
                return
            available ^= 1 << i
            visit(available & ~conflicts[i], chosen + [i])

    visit(all_pairs, [])
    added = [pairs[i] | (1 << n) for i in best]
    check_family(edges + added)
    return dict(extra=len(added), total=len(edges)+len(added), witness=added, nodes=nodes)


if __name__ == '__main__':
    source = root / (sys.argv[1] if len(sys.argv)>1 else 'union-classification.json')
    rows = json.loads(source.read_text())
    out = []
    for r in rows:
        n = r['vertices']
        ex = [extension(w['edges'], n) for w in r['examples']]
        bound = max(max(t['total'] for t in ex), (n+1)*(r['maximum']-1)//(n-2))
        lower = comb(n,2) + n//3
        if n==11:
            assert bound==62 and max(t['total'] for t in ex)==58
            assert {(s['size'],s['cap']) for s in r['auxiliary_bounds']}=={(36,29),(35,21)}
            # At 62 every degree is at least 15, so every degree is at most 21.
            # Delete two successive minimum-degree vertices. At least 35
            # triples remain on ten vertices, contrary to the capped search.
            minimum=62-47
            assert 3*62-11*minimum==21
            after_one=62-3*62//12
            assert after_one==47 and after_one-3*after_one//11==35
            bound=61
        assert lower <= bound
        out.append(dict(vertices=n+1, saturated_deletion_extensions=ex, upper=bound, lower=lower))
    (root/'union-extensions.json').write_text(json.dumps(out, indent=2)+'\n')
    print([(r['vertices'], [s['extra'] for s in r['saturated_deletion_extensions']], r['upper']) for r in out])
