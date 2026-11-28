"""Replay the window search on the simple-prime support after removal of one root.

The window and tail bound are from the proof in upstream PR 42246. This replay
uses a variable correction factor from the even-exponent root removal.
"""
from functools import lru_cache
from collections import Counter
import argparse
import json


@lru_cache(maxsize=200000)
def possible_prime(p):
    if p < 2:
        return False
    if any(p > d and p % d == 0 for d in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47)):
        return False
    return all(p == b or pow(b, p - 1, p) == 1 for b in (2, 3))


def candidates(opens, remaining, lower):
    products = [3**e for e in range(remaining+1) if 3**e <= lower]
    for p in opens:
        products += [p*d for d in products if p*d <= lower]
    possible = {(d << (lower//d).bit_length()) - 1 for d in products}
    return sorted(p for p in possible if lower <= p < 2*lower-1 and possible_prime(p))


def run(bits, track_root=False, seed=0, min_m=64, odd=False):
    stats = Counter()
    def visit(xs, excluded, opens, remaining, lower, shifts, factors, root=0):
        while True:
            floor = max(1<<bits,lower) if track_root else 1<<bits
            corr_n = ((1<<min_m)+1)*(1 if root or odd else floor+1)
            corr_d = (1<<min_m)*(1 if root or odd else floor)
            stats['windows'] += 1
            if 244*shifts >= 486*factors:
                stats['over'] += 1
                return
            if not track_root and 244*shifts*corr_n >= 486*factors*corr_d:
                return {'support':xs, 'window':lower, 'reason':'inside correction interval'}
            paths = len(opens)+remaining
            if lower >= 5 and (corr_n*244*shifts*(lower+1)**(paths+1)
                   < corr_d*486*factors*(lower-1)**paths*(lower-3)):
                stats['under'] += 1
                return
            if lower > 1<<120:
                return {'support':xs, 'window':lower, 'reason':'search cutoff'}
            for p in candidates(opens, remaining+int(track_root and not root), lower):
                if p in xs or p in excluded:
                    continue
                spent = 0
                value = p+1
                while value%3 == 0:
                    value //= 3
                    spent += 1
                successors = tuple(q for q in opens if (p+1)%q)
                if p!=61 and all((q+1)%p for q in xs):
                    successors += (p,)
                if track_root and not root and p%3==2 and p%(1<<bits)==1:
                    stats['possible_roots'] += 1
                    result = visit(xs+(p,),excluded,tuple(q for q in successors if q!=p),
                                   remaining+1-spent,p,shifts*(p+1),factors*p,p)
                    if result:
                        return result
                if spent <= remaining:
                    result = visit(xs+(p,),excluded,successors,remaining-spent,p,
                                   shifts*(p+1),factors*p,root)
                    if result:
                        return result
                excluded = excluded | {p}
            lower = 2*lower-1

    if seed:
        assert seed in (5,17)
        budget = 4 if seed==5 else 3
        result = visit((61,31,seed),frozenset({3}),(),budget,3,62*32*(seed+1),61*31*seed,seed)
    else:
        result = visit((61,31),frozenset({3}),(),4,3,62*32,61*31)
    return dict(bits=bits, tracks_designated_root=track_root, seed=seed, min_m=min_m, odd=odd, counts=dict(stats), unresolved=result)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('bits',type=int)
    parser.add_argument('--track-root',action='store_true')
    parser.add_argument('--seed',type=int,default=0)
    parser.add_argument('--odd',action='store_true')
    parser.add_argument('--min-m',type=int,default=64)
    args=parser.parse_args()
    print(json.dumps(run(args.bits,args.track_root,args.seed,args.min_m,args.odd),indent=2))
