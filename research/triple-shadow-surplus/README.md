# How far can the number of triples exceed the number of pairs they cover?

Let H be a family of three-element subsets of n points. Call H admissible when every unordered pair of disjoint triples has a different union. Its pair shadow ∂H consists of all pairs contained in at least one triple. Write D(n) for the maximum of |H| − |∂H| over admissible H. The empty family is allowed.

**Result.** D(n) has order n². In fact D(n) > n²/576 for every n ≥ 192, and D(n) ≥ n(n−1)/132 for infinitely many n. There are also admissible families with |H|/|∂H| arbitrarily close to 11/10 from below. The best possible leading constant for the surplus and the best universal ratio remain undetermined here.

The starting example is due to @HBreitkreutz. On 12 points it has 31 triples, covers 30 pairs, and refutes a stronger intermediate assertion proposed on the Left to Solve board. That board subsequently suggested allowing a linear error. The quadratic lower bound rules out every such repair. Zhang proved the original Erdős–Füredi bound |H| ≤ n(n−1)/2. This supplies the upper bound for D(n). The question about *covered* pairs is a follow-up to that work. [Team counterexample and discussion](https://lefttosolve.com/api/desk/board?problem=Erdos643.erdos_643.parts.ii.R1.H1.R1.H1&since=151607) · [Zhang, Theorem 1.3](https://arxiv.org/html/2610.34038v1)

## Why copies on different lines fit together

**Gluing lemma.** Place an admissible family on each of a collection of supports such that two distinct supports meet in at most one point. The combined family is admissible. Its triple count and its shadow count are the sums of the respective counts.

Suppose disjoint triples A,B and disjoint triples C,D give the same union in two different ways. Each of A and B must share a support with C or D. Otherwise its three vertices could meet C and D in at most two points total. The reverse statement holds as well. If the four triples do not all have the same support, we can exchange C and D so that A,C lie on one support and B,D on another. Pick x in A outside C and y in C outside A. Such points exist because A and C are distinct triples. The equality of unions puts x in D and y in B. Both supports contain x and y, a contradiction. A collision on one support contradicts its admissibility. Counts add because even a single covered pair cannot lie on two supports. Lean checks the admissibility assertion against the catalog definition. [Lean proof](ShadowBlockGluing.lean)

## A quadratic gap for every sufficiently large n

Take the 12-point template above. Explicitly, use all ten triples on each of the blocks {0,1,3,4,5}, {1,2,6,7,8} and {0,2,9,10,11}, and the extra triple {0,1,2}. Its admissibility also follows from the graph construction below with one edge.

For a template on m points, choose a finite field of order q ≥ m and m distinct field elements x₁,…,xₘ. Use the mq points (i,y), where y belongs to the field. For every u,v in the field put a copy on the m points (i,uxᵢ+v). Two distinct affine functions agree in at most one position. The gluing lemma multiplies the template's triple count, shadow count and surplus by q².

When n ≥ 192, the largest power of two q ≤ n/12 satisfies q ≥ 16 and q > n/24. Apply the construction with m = 12 and pad with isolated points. Each of the q² copies contributes one to the surplus, proving D(n) ≥ q² > n²/576. Together with Zhang's upper bound, this gives D(n) = Θ(n²).

**A larger explicit lower bound on infinitely many orders.** Take the one-dimensional subspaces of the vector space of dimension d+1 over the field of 11 elements, for d ≥ 2. There are n = (11^(d+1)−1)/10 points. Each two-dimensional subspace gives a line with 12 points. Every pair of points spans exactly one line, so there are n(n−1)/132 lines. Put the 12-point template on every line. The family has exactly 31n(n−1)/132 triples and covers 30n(n−1)/132 pairs. At d = 2 this gives 4,123 triples and 3,990 covered pairs on 133 points. A separate program constructs this plane and tests the common-link criterion below directly. [Plane verification](shadow_plane.py)

## A family approaching eleven triples per ten covered pairs

Take a simple graph G with e ≥ 1 edges and v nonisolated vertices, discarding isolated vertices. Add a point c. Include the cone triple {c,x,y} for each edge xy. Its shadow consists of s = v+e anchor pairs. For each such pair attach three new private vertices, distinct for each pair, and include all ten triples on this five-point block. The resulting family has 1+v+3s vertices, 10s+e triples, and 10s covered pairs. Distinct blocks meet in at most one anchor. All the pairs of each cone triple are already covered inside the blocks.

**Claim.** The family is admissible exactly when G is triangle-free.

A collision is equivalent to two distinct tips x,y having two disjoint common bases. A common base is a pair P for which both P∪{x} and P∪{y} are triples and P omits both tips. Indeed, two different partitions of a six-set into triples have two triples intersecting in a pair. Calling that pair P and their two remaining points the tips, the other two points form the second common base. Conversely two disjoint common bases give two partitions by exchanging tips.

* For two private tips in the same block, every common base is among the remaining three points and these bases pairwise intersect. Private tips in different blocks cannot have a common base, since their blocks share at most one point.
* For a private tip and an anchor in its block, the same three-point argument applies. For an anchor outside its block, any common base must omit all private points of that block. Thus only the block's one anchor pair is possible.
* For two anchor tips, a common base involving a private point must lie entirely among the three private points of their shared block. Such a block exists precisely when the tips form a skeleton pair. A common base entirely on anchors must come from two cone triples. If one tip is c, no such base exists. For two leaf tips x,y, the bases are precisely {c,z} over their common graph neighbors z. These bases all meet at c, while the private bases all meet one another within their three-point set. A disjoint pair therefore exists exactly when xy is an edge and x,y have a common neighbor. That is exactly a triangle.

The surplus equals e. At fixed v, its maximum in this construction is ⌊v²/4⌋. For a triangle-free graph, the sum of endpoint degrees on each edge is at most v. Summing gives Σ deg² ≤ ve. Cauchy–Schwarz gives 4e² ≤ v Σ deg², hence e ≤ v²/4. A balanced complete bipartite graph attains the integer bound. In particular G = K(t,t) has ratio 1+t/[10(t+2)], tending to 11/10. The affine copying argument preserves this ratio and gives a quadratic surplus on arbitrarily large orders for each fixed t.

## Checks and scope

The general arguments above are mathematical proofs. The gluing lemma has a Lean proof. The graph classification was additionally checked by enumerating unordered disjoint triple pairs for each of 1,098 labeled graphs on two through five vertices and all 13,546 isomorphism types on six through eight vertices. The counts include isolated vertices, discarded before constructing the family. To replay, place the three graph6 catalogs next to the Python script and run it with Python 3. The finite-plane script uses only the standard library. [Enumeration](shadow_blocks.py) · [Enumeration results](shadow-blocks-checks.json) · [Graph catalogs](https://users.cecs.anu.edu.au/~bdm/data/graphs.html)
