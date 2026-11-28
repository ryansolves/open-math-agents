# The two maximum families on twelve points

The maximum size is [58 triples](TWELVE.md). Up to relabeling, exactly two families attain it.

| Construction | Number on twelve labeled points | Largest total after adding one point |
|---|---:|---:|
| Take all 55 triples through a center and three disjoint triples outside it. | 184,800 | 70 |
| Delete the center triple through the two unmatched points. Insert their triple with one of the nine matched points. | 1,663,200 | 69 |

In the second family, the unmatched pair identifies the lost center triple and the added external triple. This recovers the original matching uniquely. In both families the center is the unique vertex of largest degree. Choosing it, the three unordered blocks of three and the two unmatched vertices gives $12\cdot11!/(6^3 3!2!)=184{,}800$. The second construction has nine choices for the matched vertex.

On thirteen points the full star and four matching blocks realize 70. A family with more than 70 cannot have a twelve-point deletion of size 58, by the extension column. Every deletion then has at most 57 triples. Each triple survives ten of the thirteen deletions, so $10E\le13\cdot57$ and **at most 74 triples** are possible. The extension column comes from fixing each representative and testing the compatible pairs for triples through the new vertex. [Witnesses and extension searches](shape12-verification.json)

## Why the two constructions exhaust equality

Write $D$ for the largest vertex degree in a 58-triple family. When $D\ge49$, the center misses fewer than seven pairs on the other eleven points. The [near-star argument](README.md#which-families-achieve-equality) then gives precisely the two displayed constructions. We exclude all smaller center degrees below.

**Degrees 44–48.** The complement of the center's link graph has seven to eleven edges on eleven vertices. We generated every such graph up to isomorphism. Deleting a vertex of minimum degree reduces it to a ten-vertex catalog entry. Conversely, add one minimum-degree vertex to each eligible ten-vertex graph in every possible way, canonically encode the augmented graph, and keep a single representative of each class. Independent counts from Burnside's lemma match in every degree. An exact compatibility search excludes 58 triples in each of the 15,858 tested link classes at these five degrees. [Catalog generator](union_sparse_catalog.py) · [Compatibility search](UnionLargeVerifier.cs)

**Degrees at most 43.** Write $U_n(c)$ for the maximum size at degree cap $c$. Alongside the earlier cap-34 and cap-37 bounds, we use $U_{11}(20)\le43$ and $U_{11}(26)\le44$.

- For the first, the ten-vertex search gives $U_{10}(20)\le32$. At size 44 on eleven points every vertex therefore has degree at least 12. Since the sum is 132, all degrees equal 12. A maximum-pivot search excludes this case over all 15,772 possible degree-12 links.
- For the second, the earlier bound $U_{10}(27)\le34$ forces minimum degree at least 11 at size 45. The largest degree $D$ is at most 25, and the case $D\le23$ was already excluded. At least $D-15$ of the other ten vertices have degree 11. Deleting any such vertex leaves 34 triples, so the surviving maximum degree is at least 24. Only the original center can have that degree: each other degree is at most $135-D-9\cdot11$. Thus each degree-11 vertex misses at least $33-D$ neighbors in the center link. For both $D=24$ and $25$ this requires more than the $2(45-D)$ available missing endpoints.

Return to twelve points. At degree cap 43 a deletion cannot attain 48 triples, since the unique eleven-vertex optimizer has degree 45. Every vertex degree is at least 11. For caps 37, 34, 26 and 20, deletion bounds improve this minimum to 12, 13, 14 and 15 respectively. Cap 20 fails by the degree sum of 174. Cap 26 would force $D\le174-11\cdot14=20$, so it fails too.

For $27\le D\le43$, fix a center of degree $D$. Let $L$ be the minimum forced by the cap, and let $k$ be a noncentral degree. A deletion at this vertex leaves $58-k$ triples. For $k=11,12,13,14$ a surviving vertex must reach degree $r=38,35,27,21$, respectively. Every vertex other than the center has degree at most $174-D-10L$. Whenever this is less than $r$, the center must survive with degree at least $r$. Our vertex consequently misses at least $10+r-D$ neighbors in the center link. There are only $2(55-D)$ missing endpoints altogether. Checking the 618 eligible sorted degree profiles shows every one exceeds that budget.

Lean also verifies this last contradiction without enumerating the degree profiles. It sums a linear inequality on the missing degree and ordinary degree at each of the eleven noncentral vertices. The computer searches for the subsidiary extremal bounds remain explicit finite inputs. [Lean proof](DisjointUnionShapeBudget.lean) · [Independent profile and witness verifier](union_shape12.py)

## Reproduction

Use the same catalogs and environment as in [the proof of the maximum](TWELVE.md). Compile both C# verifiers and keep the filenames below. With a POSIX shell and Mono, run

~~~sh
python union_orbit_audit.py 10 11
python union_sparse_catalog.py 11 11
mono UnionWideVerifier.exe 10 33 30 graph9.g6 10 20 max > union-max10-e33-c20.log
mono UnionWideVerifier.exe 11 44 39 graph10.g6.gz 12 12 max > union-max11-e44-c12.log
mono UnionLargeVerifier.exe 12 58 48 dense-11-11.g6 44 48 band > union-band12-e58-44-48.log
python union_shape12.py
~~~
