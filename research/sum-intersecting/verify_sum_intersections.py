"""Verify the finite certificates in the sum-intersecting families proof (Python 3.10+)."""
import json
from fractions import Fraction as Q
from itertools import combinations
from math import comb, gcd, lcm
from pathlib import Path

root = Path(__file__).resolve().parent
kernel = [Q(23,10), Q(-8,5), Q(1,5), Q(1,5), Q(3,10), Q(1,5)]

def require(condition, message):
    if not condition:
        raise ValueError(message)

def choose(n, i):
    return comb(n, i) if 0 <= i <= n else 0

def small_check(certificate):
    require(list(map(Q, certificate["kernel"])) == kernel, "unexpected kernel")
    require(Q(certificate["triple_bound"]) == Q(2,5), "unexpected triple bound")
    cases = [str(k) for k in range(1,9)] + ["4e"]
    require(set(cases) == set(certificate["duals"]), "missing finite case")
    for case in cases:
        k = int(case.rstrip("e"))
        # A row (f,b) asserts E[f(X)] >= b. Visit them in certificate order.
        xs = range(k+1)
        rows = []
        def row(f, b):
            rows.append(([Q(f(x)) for x in xs], Q(b)))
        row(lambda x:1,1)
        row(lambda x:-1,-1)
        row(lambda x:x,Q(k,3))
        row(lambda x:-x,-Q(k,3))
        pair_upper = Q(k-1,6) + Q(comb(k,2)-k+1,7)
        row(lambda x:-comb(x,2), -pair_upper)
        for d in sorted({n for n in (3,4,5,6,k) if n <= k}):
            def hit(x, i):
                return Q(choose(x,i)*choose(k-x,d-i), comb(k,d))
            row(lambda x:hit(x,0), Q(2, 3**d-2**d+2))
            upper = Q(2,3) if d == 1 else Q(1,2) if d == 2 else Q(2,5)
            row(lambda x:-hit(x,0), -upper)
            for i in range(min(4,(d+1)//2)):
                row(lambda x:sum(hit(x,j)-hit(x,d-j) for j in range(i+1)), 0)
            row(lambda x:hit(x,0)-2*hit(x,d), 0)
            if d == 2 or d >= 6:
                row(lambda x:-hit(x,1), -Q(2,3))
        if case == "4e":
            row(lambda x:-int(x<=1), -Q(7,9))
            row(lambda x:int(x==0), Q(4,75))
        elif k == 4:
            row(lambda x:-int(x==1), -Q(2,3))
        combined = [Q(0)]*(k+1)
        guaranteed = Q(0)
        for index, weight in certificate["duals"][case].items():
            a, b = rows[int(index)]
            weight = Q(weight)
            require(weight >= 0, "negative multiplier")
            combined = [v+weight*t for v,t in zip(combined,a)]
            guaranteed += weight*b
        require(guaranteed >= -1, f"insufficient bound at {case}")
        for x in xs:
            value = (-1)**k * (kernel[x] if x < len(kernel) else 0)
            require(combined[x] <= value, f"pointwise comparison failed at {case},{x}")

def triple_check():
    # Positive Shakan error >1/40 requires a reduced product below 40
    # congruent to 1 modulo 3. Two such pairs share one frequency.
    ratios = {Q(a,b) for a in range(1,40) for b in range(1,40)
              if 1<a*b<40 and a*b%3==1 and gcd(a,b)==1}
    triples = set()
    for u,v in combinations(ratios,2):
        common = lcm(u.denominator,v.denominator)
        nums = [common,int(common*u),int(common*v)]
        g = gcd(*nums)
        triples.add(tuple(sorted(x//g for x in nums)))
    largest = Q(0)
    for triple in triples:
        # Cover the middle-third intervals by half-open integer segments.
        den = 3*lcm(*triple)
        segments = sorted((den*(3*i+1)//(3*x), den*(3*i+2)//(3*x))
                          for x in triple for i in range(x))
        end = covered = 0
        for left,right in segments:
            covered += max(0,right-max(left,end))
            end = max(end,right)
        largest = max(largest, Q(den-covered,den))
    require(largest <= Q(2,5), "exceptional triple violates the bound")
    require(Q(1,3)+Q(2,9)*(Q(1,4)+2*Q(1,40)) == Q(2,5), "regular triple bound")
    return len(triples), largest

def ceiling_check():
    supports = [[1],[1,2,5,10],[1,3,5,10],[1,2,6,7,8]]
    weights = [Q(205,414),Q(1,72),Q(3,184),Q(1,552)]
    total = [Q(0)]*6
    bound = Q(0)
    for support,w in zip(supports, weights):
        den = 3*lcm(*support)
        h = [0]*(len(support)+1)
        for t in range(den):
            count = sum(den <= 3*((x*t)%den) < 2*den for x in support)
            h[count] += 1
        g = gcd(*h)
        for j,a in enumerate(h):
            total[j] += w*(-1)**len(support)*(a//g)
        bound += w*(den//g)
    require(total == [-1,0,0,0,0,0] and bound==Q(199,69), "invalid ceiling")

if __name__=="__main__":
    finite = json.loads((root/"loop-sum-dual-23-10.json").read_text())
    small_check(finite)
    n, highest = triple_check()
    ceiling_check()
    moment = Q(11,189)+Q(1,36)
    require(4*moment < Q(7,20) and moment/(Q(1,2)-Q(1,9))**2 < Q(5,8), "large-k bounds")
    print(f"9 signed-kernel cases; {n} exceptional triples (maximum {highest}); "
          "large-size constants and four-set ceiling verified")
