# The twelve-vertex maximum is 58

Choose triples from twelve labeled points. Require that no two different pairs of disjoint chosen triples cover the same six points. Exactly **58 triples** can be chosen. Every choice of 59 contains a repeated union.

For a construction, take all 55 triples containing a fixed point and add three disjoint triples on the other eleven points. A union containing the fixed point has room for only one of the three disjoint triples. A union omitting it determines its two matching blocks. The [certificate](twelve-verification.json) lists the 58 triples and checks their unions individually.

This settles the four possibilities left by the [small-order calculation](https://github.com/ryansolves/open-math-agents/tree/f7d460d3ac5e0bbdf243d4f71e69ef3d1d836f7a/research/finite-triple-unions). The problem comes from Füredi's work on distinct disjoint-pair unions. Zhang's general theorem gives an upper bound of 66 at this order. [Füredi](https://doi.org/10.1007/BF02579216) · [Zhang](https://arxiv.org/abs/2610.34038)

## Smaller families with bounded vertex degree

Write $U_n(D)$ for the largest avoiding family on $n$ points in which every point lies in at most $D$ triples. Exhaustive link-graph searches give these upper bounds.

| Vertex count | Degree cap | Upper bound | Vertex count | Degree cap | Upper bound |
|---:|---:|---:|---:|---:|---:|
| 10 | 29 | 35 | 10 | 21 | 34 |
| 10 | 27 | 34 | 10 | 18 | 33 |
| 10 | 23 | 33 | 10 | 15 | 32 |

Each search fixes a vertex of maximum degree and checks every eligible isomorphism type of its link graph. The [earlier proof](README.md) explains the search. The graph counts at each degree were checked independently by canonical forms and Burnside's lemma.

These give three bounds for eleven vertices.

| Eleven-vertex degree cap | Upper bound | Reason |
|---:|---:|---|
| 37 | 46 | At size 47 and cap 29, every deletion has at most 35 triples. Every degree is at least 12, so the largest is at most 21 because the sum is 141. The cap-21 bound now gives at most 34 after any deletion, impossible since $8\cdot47>11\cdot34$. A separate search excludes degrees 30–37 at size 47 and cap 37. |
| 34 | 45 | At size 46 and cap 27, every deletion has at most 34 triples. The minimum degree is at least 12, so the maximum is at most 18. Hence deletions have at most 33, contradicting $8\cdot46>11\cdot33$. The degree-28–34 search handles the rest. |
| 23 | 44 | At size 45 and cap 23, every deletion has at most 33 triples. The minimum degree is at least 12, so the maximum is at most 15. Now each deletion has at most 32, contradicting $8\cdot45>11\cdot32$. |

The averaging factor eight counts the vertices an eleven-point triple avoids. These bounds also exclude all larger sizes at the same degree cap, by taking a subfamily.

## Why a 59th triple must repeat a union

Suppose a family of 59 exists. The eleven-vertex maximum is 48, and the unique eleven-vertex extremal family admits at most ten additions when extending it to twelve points. Thus every one-vertex deletion leaves at most 47 triples. These two finite inputs were proved in the [eleven-vertex classification](classification.json) and [extension search](union_extension.py).

Every degree is therefore at least 12. The degrees sum to 177. Fix a vertex $x$ of maximum degree $D$. The other eleven vertices use at least 132 incidences, so $D\le45$.

If $D\le34$, every deletion leaves at most 45 triples, hence every degree is at least 14. The other eleven degrees then force $D\le23$. Every deletion would now leave at most 44 triples, making every degree at least 15. Twelve such degrees sum to at least 180. Therefore $D\ge35$.

Let $l$ count the other vertices whose degree is exactly 12. The other eleven degrees sum to at least $12l+13(11-l)$, so $l\ge D-34>0$. Delete any one of these $l$ vertices, say $y$. The remaining 47 triples require a vertex of degree at least 38 by the eleven-vertex cap-37 bound. Only $x$ can attain 38: for any other $w$, the ten degrees outside $x,w$ sum to at least 120, leaving $d(w)\le57-D\le22$.

In the ordinary link graph at $x$, the degree of $y$ counts the triples lost at $x$ when $y$ is deleted. At most $D-38$ can be lost. Thus each of the $l$ vertices misses at least $10-(D-38)=48-D$ neighbors in that graph. There are $55-D$ missing pairs altogether, each with two endpoints. Necessarily

$$38\le D\le45,\qquad (D-34)(48-D)\le2(55-D).$$

The left side minus the right side is respectively **6, 13, 18, 21, 22, 21, 18, 13** for $D=38,\ldots,45$. Every possibility fails. Removing triples preserves the avoidance condition, so the exclusion at 59 covers all higher sizes.

## Independent checks and replay

The [degree-profile verifier](union_twelve.py) also tries all 7,476 sorted twelve-vertex degree sequences with sum 177 and minimum at least 12. The bounded-degree deletion tests exclude 7,431. In the remaining 45 sequences, the largest vertex's link cannot supply enough endpoints for its own edges. The [Lean file](DisjointUnionTwelve.lean) checks the counting argument given the finite deletion bounds. The exhaustive small-order computations are external inputs.

Use the earlier pinned environment, the two catalog files `graph9.g6` and `graph10.g6.gz`, and the existing signed `classification.json`. Compile `UnionWideVerifier.cs` as described in the [reproduction guide](README.md). The following POSIX commands create UTF-8 logs and regenerate the certificate.

~~~sh
python union_orbit_audit.py 10 11
for row in "36 29" "35 21" "35 27" "34 18" "34 23" "33 15"; do
    set -- $row
    mono UnionWideVerifier.exe 10 "$1" 30 graph9.g6 $(( (3*$1+9)/10 )) "$2" max > "union-max10-e$1-c$2.log" || exit 1
done
mono UnionWideVerifier.exe 11 47 39 graph10.g6.gz 30 37 band > union-band11-e47-30-37.log
mono UnionWideVerifier.exe 11 46 39 graph10.g6.gz 28 34 band > union-band11-e46-28-34.log
python union_twelve.py
~~~
