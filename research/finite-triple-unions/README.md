# Exact sizes of triple systems with distinct disjoint-pair unions

## Verified finite results

| Points | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|
| Maximum avoiding size | 30 | 39 | 48 | 58 | 70 |
| First forcing size | 31 | 40 | 49 | 59 | 71 |

[Thirteen-point proof](THIRTEEN.md) · [Twelve-point proof](TWELVE.md) · [Classification on twelve points](TWELVE-SHAPES.md)

The following original calculation established the values through eleven and gave the first twelve-point bounds. Its finite inputs are used in the later proofs.


Let $g(n)$ be the largest number of triples on $n$ vertices for which every pair of disjoint triples has a distinct union. The least number of triples that forces a repeated union is $g(n)+1$. For example, on nine vertices 30 triples are possible. Every family of 31 triples contains two different partitions of the same six vertices.

| Vertices | Maximum avoiding size | First forcing size | Minimum-degree link classes |
|---:|---:|---:|---:|
| 6 | 11 | 12 | Complementary pairs |
| 7 | 17 | 18 | 24 |
| 8 | 23 | 24 | 293 |
| 9 | 30 | 31 | 1,286 |
| 10 | 39 | 40 | 10,884 |
| 11 | 48 | 49 | 59,963 |

Füredi studied this extremal function in 1984. Zhang proved $g(n)\leq\binom n2$ for every $n$ and obtained equality when $n\geq5$ is 1 or 5 modulo 20. The table above gives sharper finite values at other orders. The 7- and 8-vertex answers agree with the earlier computations cited below. [Füredi’s paper](https://doi.org/10.1007/BF02579216) · [Zhang’s theorem](https://arxiv.org/abs/2610.34038) · [Earlier small-order computation](https://www.erdosproblemaday.com/report/643)

## Constructions

Fix a vertex $x$ and take all triples containing it. Add a maximum matching of triples on the other vertices. This gives $\binom{n-1}{2}+\lfloor(n-1)/3\rfloor$ triples. Any union containing $x$ must use one matching triple and one star triple. Its five other vertices can contain at most one matching triple. A union omitting $x$ consists entirely of disjoint matching blocks and determines them uniquely. The independent witness checker enumerates every disjoint pair in each construction. On six vertices the upper bound follows by grouping the 20 triples into ten complementary pairs. At most one pair can be fully selected, so at most 11 triples can be used.

## Upper-bound proof

Suppose there were a family of size at least $E$, one greater than the proposed maximum. Delete excess triples to obtain exactly $E$, then choose a vertex of minimum degree $m$. Removing this vertex leaves $E-m$ triples. Counting vertex–triple incidences and using the preceding order's bound gives

$$E-g(n-1)\leq m\leq\lfloor 3E/n\rfloor.$$

The triples containing the deleted vertex give an ordinary graph $L$ on the other vertices, with $m$ edges. For every five-element set $W$, list the residual triples $W\setminus e$ for edges $e$ of $L$ contained in $W$. No two members of this list can both be selected: each would reconstruct the same six-element union with the deleted vertex. Conversely, every repeated union containing the vertex arises this way. Repeated unions avoiding it are checked directly among the residual triples.

The programs enumerate one link graph per isomorphism class for every eligible $m$. For each link they seek $E-m$ mutually compatible residual triples. To bound a branch, partition its candidates into classes of mutually conflicting triples. A solution takes at most one from each class. If there are fewer classes than required the branch fails. Otherwise an admissible solution must use a candidate outside the first required-minus-one classes, and every such possibility is explored. The six-vertex base case starts the induction.

### The eleven-vertex check

We separately exclude every 49-triple example having a vertex of degree at least 34. The catalog supplies every link graph for that degree range. In the minimum-degree search, let a neighbor of the deleted vertex have link degree $h$, and put $s=9-h$. Consider triples avoiding both distinguished vertices. If such a triple has $i$ vertices in the $h$-set, deleting any one of them marks a pair. A fixed pair cannot be extended by two distinct neighbors: those two triples and the two corresponding incident triples would repeat a union. Thus at most $\lfloor\binom h{i-1}\binom s{3-i}/i\rfloor$ triples of this type can occur, also bounded by $\binom hi\binom s{3-i}$. The zero-neighbor type has at most $\binom s3$ triples. If their total upper bound is $b$, the second vertex has degree at least $h+49-m-b$. The cases reaching 34 were covered in the separate check.

## Which families achieve equality?

Suppose a vertex $x$ belongs to all but $M<n-5$ of its possible star triples. Let $U$ be the other $n-1$ vertices, call a pair in $U$ missing if it does not form a triple with $x$, and call a triple avoiding $x$ external.

Two external triples cannot share two vertices. Otherwise write them $P\cup\{a\}$ and $P\cup\{b\}$ with $|P|=2$. For every $z$ outside $P\cup\{a,b\}$ in $U$, at least one of $az,bz$ must be missing: the two corresponding star triples would complete a repeated union. Each of these $n-5$ vertices requires a different missing pair. Thus an external pair belongs to at most one external triple.

Call an external triple good when none of its three pairs is missing. Two distinct good triples cannot meet at a vertex: their two remaining pairs both yield star triples, giving a repeated union. Hence at most $\lfloor |U|/3\rfloor$ good triples occur. Each other external triple needs a missing pair of its own, so there are at most $M$ of them. Adding the $\binom{|U|}{2}-M$ incident triples gives exactly the star-plus-matching upper bound.

At equality the good triples are a maximum matching, and every other external triple has exactly one missing pair. Neither endpoint of such a pair can lie in a good triple. If it did, the two triples would meet only at that endpoint, and both opposite pairs would be present, again producing a repeated union. The matching therefore leaves both endpoints uncovered. If $|U|$ is 0 or 1 modulo 3, it follows that $M=0$. If it is 2 modulo 3, there are just two uncovered vertices. The only additional possibility has $M=1$: delete their star triple and add the triple consisting of these two vertices and one matched vertex. This construction works because the lone extra external triple meets just one matching block, and the missing star pair prevents the only possible crossing with that block.

For the finite classification, the C# search repeats the equality-size test under the condition that every degree is at most $\binom{n-1}{2}-(n-5)$. When it excludes that case, the preceding argument applies to every optimizer. The center is unique in the listed constructions, as its degree exceeds every other degree. Counting the matchings and, in the modified construction, the choice of its matched vertex gives the labeled counts. [Classification records and witnesses](classification.json)

| Vertices | Isomorphism types of maximum families | Labeled maximum families |
|---:|---:|---:|
| 7 | 1 | 70 |
| 8 | 1 | 560 |
| 9 | 2 | 17,640 |
| 10 | 1 | 2,800 |
| 11 | 1 | 30,800 |

The eleven-vertex classification has a shorter low-degree certificate. At size 48 the high-degree pass excludes every center of degree 30 through 39 when all degrees are at most 39. A remaining example would have maximum degree at most 29. Two smaller searches on ten vertices show that maximum degree at most 29 permits at most 35 triples, and maximum degree at most 21 permits at most 34. Each eleven-vertex deletion therefore leaves at most 35 triples, so every degree is at least 13. As the degree sum is 144, the largest degree is at most 14. The stronger ten-vertex bound now applies to every deletion, which would give 384 surviving incidences across deletions, exceeding the available 374. This contradiction excludes all remaining families. In the smaller searches we take a vertex of *maximum* degree and test every degree from the ceiling of the mean through the cap. Every other vertex has degree at most that pivot degree. It has degree at least the total degree sum minus the maximum possible degree sum of the other vertices.

## What follows for twelve vertices?

The star and matching give 58 triples. If deleting a vertex leaves 48 triples, the classification on eleven vertices fixes the remaining family up to relabeling. An incident triple at the new vertex amounts to choosing a pair among those eleven vertices. Two candidate pairs are incompatible exactly when each completes a different residual triple to the same five-set. The conflict-clique search on these 55 candidates permits at most ten additions. Its maximum witness gives 58 triples in total.

If every deletion leaves at most 47 triples, sum the remaining sizes over all twelve choices of deleted vertex. Each original triple survives nine deletions, so a family of size $E$ satisfies $9E\leq12\cdot47$. Taking the integer part yields $58\leq g(12)\leq62$. To eliminate 62 itself, suppose there are exactly 62 triples. Every deletion leaves at most 47, so every degree is at least 15. Since the degree sum is 186, each degree is at most 21. Delete a minimum-degree vertex, which has degree exactly 15 by averaging. There are now 47 triples on eleven vertices. A second minimum-degree vertex has degree at most 12, so deleting it leaves at least 35 triples on ten vertices. The maximum degree is still at most 21, contradicting the certified upper bound of 34. The resulting interval is **58 through 61**. The exact twelve-vertex value remains open in this calculation. [Extension computation](union_extension.py) · [Witnesses and search counts](extensions.json)

## Verification programs

The [Python verifier](union_catalog_verify.py) constructs conflicts by five-element sets. The [C# verifier](UnionWideVerifier.cs) constructs them by joining the link edges to each disjoint residual triple and also uses the minimum-degree requirement on every remaining vertex. Both programs independently excluded the forcing thresholds through order 10. The C# program completed the numerical search through order 11. The [orbit audit](union_orbit_audit.py) checks that the canonical encodings of the tested graphs are all distinct and independently computes the required class count by Burnside's lemma, separately at every degree. Reduced to relevant degrees, the catalog is thereby checked for omissions as well as duplications. A [third search through nine vertices](DistinctUnionTriples.cs) directly generates labeled graphs and marks every permutation of each representative. [Graph catalog and format](https://users.cecs.anu.edu.au/~bdm/data/graphs.html)

The [deletion equivalence](DisjointUnionLinks.lean), the [degree interval](DisjointUnionDegrees.lean), and [the star-plus-matching argument](DisjointUnionStar.lean) are machine-checked against the formal project's definition. Numerical upper bounds are exhaustive computer-assisted proofs. The proof files below distinguish the finite searches from the Lean results.

## Reproduction

Place the graph6 files from McKay's catalog alongside the verifiers. Use graph6.g6 through graph9.g6, and graph10.g6.gz for the 11-vertex test. Keep Python assertions enabled. Run:

~~~sh
python union_catalog_verify.py 7 8 9 10 11
python union_orbit_audit.py 7 8 9 10 11
~~~

Compile UnionWideVerifier.cs with a C# compiler. Pass the number of vertices, the proposed forcing threshold, the previous order's maximum, and the graph6 file. For the eleven-vertex two-pass check, append 34 as the final argument. For example:

~~~text
UnionWideVerifier.exe 9 31 23 graph8.g6
UnionWideVerifier.exe 10 40 30 graph9.g6
UnionWideVerifier.exe 11 49 39 graph10.g6.gz 34
~~~

To reproduce the equality classification, run the same compiled program at the maximum avoiding size, adding the high-degree cutoff and the degree cap shown below. Save plain UTF-8 logs so the Python witness and class counter can read them. With a POSIX shell and Mono, the complete sequence is

~~~sh
for row in "7 17 11 graph6.g6 10 13" "8 23 17 graph7.g6 14 18" "9 30 23 graph8.g6 20 24" "10 39 30 graph9.g6 26 31"; do
    set -- $row
    mono UnionWideVerifier.exe "$@" > "union-shapes-$1.log" || exit 1
done
mono UnionWideVerifier.exe 11 48 39 graph10.g6.gz 30 39 band > union-shapes-11.log
mono UnionWideVerifier.exe 10 36 30 graph9.g6 11 29 max > union-max10-e36-c29.log
mono UnionWideVerifier.exe 10 35 30 graph9.g6 11 21 max > union-max10-e35-c21.log
python union_shapes.py 7 8 9 10 11
python union_extension.py
~~~

The C# search prints one exclusion for each pass. The witness checker compares the enumerated degree classes in both passes with the orbit audit and verifies every labeled representative by listing its disjoint-pair unions.

The [verification record](verification.json) includes explicit lower witnesses, graph-file hashes, link-class totals, search-node counts and Lean axiom audits. The Lean modules use Lean 4.33.1 with Mathlib and the pinned FormalConjecturesForMathlib hypergraph definitions. Build DisjointUnionLinks.lean first, then compile DisjointUnionDegrees.lean and DisjointUnionStar.lean with that compiled module on the search path. The [deletion averaging proof](DisjointUnionExtensions.lean) imports the degree module and verifies the step from the eleven-vertex inputs to the first upper bound of 62. [Pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)
