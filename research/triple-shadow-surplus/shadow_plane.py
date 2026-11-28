"""Replay the projective-plane example with integers and sets only."""
from collections import defaultdict
from itertools import combinations, product
import json


def plane(q=11):
    points = [p for p in product(range(q), repeat=3)
              if next((x for x in p if x), 0) == 1]
    lines = [[i for i, p in enumerate(points) if sum(a*b for a, b in zip(p, form)) % q == 0]
             for form in points]
    assert len(points) == len(lines) == 133 and all(len(line) == 12 for line in lines)
    all_pairs = [pair for line in lines for pair in combinations(line, 2)]
    assert len(all_pairs) == len(set(all_pairs)) == len(points)*(len(points)-1)//2
    triples = set()
    for line in lines:
        triples.add(tuple(line[:3]))
        for (i, j), start in zip(combinations(range(3), 2), (3, 6, 9)):
            triples.update(combinations([line[i], line[j], *line[start:start+3]], 3))
    tips = defaultdict(set)
    for a, b, c in triples:
        for pair, tip in [((a,b),c), ((a,c),b), ((b,c),a)]:
            tips[pair].add(tip)
    common = defaultdict(list)
    for pair, vertices in tips.items():
        for x, y in combinations(sorted(vertices), 2):
            for earlier in common[x,y]:
                assert set(earlier).intersection(pair), (x,y,earlier,pair)
            common[x,y].append(pair)
    assert len(triples) == 4123 and len(tips) == 3990
    return dict(points=len(points), lines=len(lines), triples=len(triples),
                shadow_pairs=len(tips), surplus=len(triples)-len(tips),
                repeated_disjoint_union=False)


if __name__ == '__main__':
    print(json.dumps(plane(), indent=2))
