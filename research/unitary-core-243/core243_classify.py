"""Check every exponent, using exact finite closure below 64 and four frontier cases above."""
from functools import lru_cache
from math import prod
import json
from core243_frontier import run


@lru_cache(None)
def prime_factors(x):
    result = set()
    p = 2
    while p*p <= x:
        if x%p == 0:
            result.add(p)
            while x%p == 0:
                x //= p
        p = 3 if p==2 else p+2
    if x>1:
        result.add(x)
    return frozenset(result)


def small(m):
    simple = set()
    todo = {61} | set(prime_factors(2**m+1)-{2,3})
    while todo:
        p = todo.pop()
        simple.add(p)
        todo.update(prime_factors(p+1)-{2,3}-simple)
    sigma = (2**m+1)*244*prod(p+1 for p in simple)
    target = 2**(m+1)*243*prod(simple)
    return dict(m=m, simple=sorted(simple), difference=str(sigma-target))


if __name__=='__main__':
    small_cases = [small(m) for m in range(1,64)]
    assert all(int(x['difference'])!=0 for x in small_cases)
    cases = [run(4,odd=True),run(2,True,5),run(3,True,17),run(4,True)]
    assert all(c['unresolved'] is None for c in cases)
    print(json.dumps(dict(fixed_odd_core=243,small_exponents=small_cases,large_exponents=cases),indent=2))
