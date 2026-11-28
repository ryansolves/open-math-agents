"""Finite rational upper certificate for the unitary-perfect single-3 core."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt, prod

@lru_cache(None)
def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

@lru_cache(None)
def chain(r,depth):
    if not depth:
        return F(r+1,r-1)
    # A successor q has q+1 = k*r. k is even. It cannot contain a 5.
    # For k>=14 the full remaining path telescopes to the last term below.
    alternatives=[F(14*r,14*r-2)]
    for k in (2,4,6,8,12):
        q=k*r-1
        if prime(q):
            alternatives.append(chain(q,depth-1))
    return F(r+1,r)*max(alternatives)

def certificate(cutoff,depth):
    roots=[]
    v=1
    tail=F(0)
    while 2*v<=cutoff+1:
        x=2*v
        while x<=cutoff+1:
            q=x-1
            if q>5 and prime(q):
                roots.append(q)
            x*=2
        # Sum 2/(2^i*x-2) over i>=0, bounded by 4/(x-2).
        tail+=F(4,x-2)
        v*=3
    # Remaining 3-powers: sum 4/(2*3^i*v-2) <= 3/(v-1).
    tail+=F(3,v-1)
    assert tail<1
    # product(1+t_i) <= 1/(1-sum(t_i)) for nonnegative t_i with sum < 1.
    bound=prod(chain(q,depth) for q in roots)/(1-tail)
    return len(roots),tail,bound

if __name__=="__main__":
    n,t,b=certificate(65536,3)
    assert b < F(187,100)
    print("Size cutoff:",n,"small prime roots; certified upper bound <",F(186842,100000))
    assert b<F(186842,100000)
    divisors=[p for p in range(2,48) if prime(p)]
    # Re-run using the larger set allowed by the Lean trial-division filter.
    def trial(n):
        return all(n==p or n%p for p in divisors)
    prime=trial
    chain.cache_clear()
    roots=[2**u*3**v-1 for u in range(1,17) for v in range(11)]
    eligible=[r for r in roots if r>=7 and trial(r)]
    tail=F(6,2**16)+F(2,3**10)
    box=prod(chain(q,3) for q in eligible)/(1-tail)
    assert box<F(186902,100000)<F(187,100)
    print("Exponent rectangle:",len(eligible),"possible roots; certified upper bound <",F(186902,100000))
    assert F(33,32)*F(28,27)*F(187,100)<2
    for a in range(1,5):
        assert (1+F(1,2**a))*F(28,27)*F(8,7)**a<2
    print("All exponent cases verified.")
