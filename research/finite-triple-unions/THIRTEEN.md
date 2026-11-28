# Seventy triples on thirteen points

**Exactly 70 triples** can be chosen on thirteen points if every two disjoint chosen triples must have a different union from every other disjoint pair. The first forcing size is **71**. This is a finite case of the extremal question studied by [Füredi](https://doi.org/10.1007/BF02579216) and [Zhang](https://arxiv.org/abs/2610.34038).

Choose one center. Take all 66 triples through it, then partition the other twelve points into four disjoint triples and add them. A union containing the center can accommodate only one whole matching block. A union without the center identifies its two matching blocks. [Explicit family and certificates](thirteen-verification.json)

## The upper bound

Write $U_n(D)$ for the maximum size of an avoiding family whose largest vertex degree is at most $D$. The finite searches below give

| Degree cap on twelve points | 20 | 34 | 41 |
|---|---:|---:|---:|
| Upper bound | 54 | 55 | 56 |

Suppose a thirteen-point family has 71 triples. Its degree sum is 213. No deletion can leave 58 triples: the [two twelve-point optimizers](TWELVE-SHAPES.md) extend to at most 70 and 69 triples, respectively. Every deletion therefore leaves at most 57, so every degree is at least 14. Let $x$ be a point of largest degree $D$. The other twelve points use at least 168 incidences, hence $D\le45$.

- If $D\le20$, the first cap forces every degree to be at least $71-54=17$, too many for degree sum 213.
- If $21\le D\le34$, every degree is at least 16. Thus $D=21$ and all other degrees equal 16. Deleting any of the other points leaves 55 triples. They require degree at least 21 somewhere, which only $x$ can supply. Every such deletion must preserve all 21 triples at $x$. This is impossible because each triple at $x$ contains two of the deleted points when those deletions are considered in turn.
- If $35\le D\le41$, every degree is at least 15. This gives $D\le213-12\cdot15=33$.
- Finally suppose $42\le D\le45$. At least $D-33$ other points have degree 14, since all remaining degrees are at least 15. Deleting a point of degree 14 leaves 57 triples and requires a surviving degree of at least 42. Only $x$ can supply it, since a second degree is at most $213-D-11\cdot14$. Each of the degree-14 points therefore has at most $D-42$ neighbors in the link graph of $x$. These points require at least $(D-33)(53-D)$ missing endpoints in that graph. Only $2(66-D)$ are available. For $D=42,43,44,45$ the required totals are $99,100,99,96$, versus $48,46,44,42$ available.

These cases exclude 71, and any larger family would contain a subfamily of size 71. Lean verifies the final degree obstruction from its stated finite inputs. [Lean theorem](DisjointUnionThirteen.lean)

## Where the degree caps come from

On ten points, $U_{10}(20)\le32$. To show $U_{11}(20)\le41$, suppose a family has size 42. Deleting a vertex of minimum degree removes at most 11 triples, so either 31 or 32 remain. We enumerated both sizes on ten points at degree cap 20. For each family, the [extension verifier](union_extension.py) found the maximum number of pairs which could form new triples with another vertex.

| Ten-point size | Cases emitted | Largest number of additions | Largest resulting size |
|---:|---:|---:|---:|
| 31 | 19,839 | 9 | 40 |
| 32 | 85 | 7 | 39 |

The case counts include repeated representatives. Completeness follows by choosing a maximum-degree pivot, taking every link isomorphism type in the possible degree range and enumerating every compatible residual family at the target size. Each emitted witness was checked for distinct disjoint-pair unions. The verifier checked that the processed link counts matched the independently audited catalog counts.

The small remaining cap tests use the following necessary condition. Let a family on $n$ points have $E$ triples and center degree $D$. Suppose deleting another point of degree $k$ leaves enough triples to require a point of degree at least $r$. If none of the other surviving points can reach $r$, the deletion must leave the center with degree at least $r$. The deleted point can then have at most $\min(n-2,D-r)$ neighbors in the center link. Sum this allowance over all $n-1$ points. A sum smaller than $2D$ rules out the degree list. The verifier considers all sorted lists with the correct degree sum and the minimum degree implied by deletion.

The signed ten-point bounds first exclude size 44 at degree cap 28 and size 45 at cap 29 on eleven points. The size-42 result handles caps through 20 in these two tests. Two further link searches at degrees 29–32 and 30–34, respectively, give $U_{11}(32)\le43$ and $U_{11}(34)\le44$. Together with the earlier caps, the endpoint test then excludes the following twelve-point cases.

| Twelve-point size excluded | Degree cap | Degree lists requiring the endpoint test |
|---:|---:|---:|
| 55 | 20 | 0 |
| 56 | 34 | 17 |
| 57 | 41 | 3,577 |

At size 55 the degree-sum and deletion constraints already contradict each other. All 3,594 lists in the other two rows fail the endpoint test. A final independent application to size 71 on thirteen points rules out all eight surviving lists. [Replay program](union_thirteen.py)

## Reproduction

Use the graph6 files and environment from the [twelve-point calculations](TWELVE-SHAPES.md). Compile the [family enumerator](UnionFamilyEnumerator.cs) and the earlier [link verifier](UnionWideVerifier.cs). The two compressed family catalogs are included for an independent replay of the extension calculations. To regenerate them as well, run

~~~sh
python union_orbit_audit.py 10 11
for e in 31 32; do
    mono UnionFamilyEnumerator.exe 10 "$e" 30 graph9.g6 10 20 "union-base10-e$e-c20.txt.gz" > "union-base10-e$e-c20.log" || exit 1
done
mono UnionWideVerifier.exe 10 33 30 graph9.g6 10 20 max > union-max10-e33-c20.log
mono UnionWideVerifier.exe 11 44 39 graph10.g6.gz 29 32 band > union-band11-e44-29-32.log
mono UnionWideVerifier.exe 11 45 39 graph10.g6.gz 30 34 band > union-band11-e45-30-34.log
python union_thirteen.py
~~~
