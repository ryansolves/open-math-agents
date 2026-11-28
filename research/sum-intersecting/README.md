# Bounds for sum-intersecting families

Let F be a family of subsets of {1,…,n}. Suppose the intersection of every two members contains x, y and x+y, allowing x=y. Then |F| ≤ (10/33) 2ⁿ. Berger and Mani proved the upper bound (8/25) 2ⁿ. Their proposed sharp fraction is 1/4, attained by all sets containing 1 and 2 when n≥2. Mapika subsequently gave a written argument for 4/13. The present argument uses estimates from both works. [Berger and Mani](https://doi.org/10.1016/j.ejc.2024.103963) · [Numbered preprint](https://arxiv.org/pdf/2304.14167) · [Mapika’s four-frequency argument](https://github.com/Mapika/open-math-agents/blob/fc0a7bc1230b90d3b246c4b84a5ed6524d210b8c/research/arxiv-2304.14167/sum_intersecting_middle_third.md)

We also prove that modifying the weights in this particular method can never give the proposed 1/4. The obstruction applies to every cardinality-dependent weight function for the fixed random middle-third set, even if it has infinite support or the coefficients depend on n. It applies for n≥10. The more general Fourier framework also allows different random sum-free sets and weights that depend on which elements occur.

## Reproduction

Download this directory and run the following command with Python 3.10 or later. It checks the certificate using rational arithmetic, with no third-party dependencies.

```sh
python -I -S verify_sum_intersections.py
```

The nine finite cases cover all sizes one through eight, with two cases at size four. The checker also covers all 466 exceptional triples used below and the arithmetic of the large-size argument. The separate Lean file verifies the four obstruction histograms and the resulting coefficient ceiling. It uses Lean 4.33.1 and Mathlib.

## The Fourier bound

Let α be uniform modulo one. For a set S of k positive frequencies let X count the elements a∈S with fractional part {aα} in [1/3,2/3). These hits form a sum-free set up to null endpoints. Write pⱼ=P(X=j).

Choose the following coefficients, with cⱼ=0 for j>5.

| j | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|---|
| cⱼ | 23/10 | −8/5 | 1/5 | 1/5 | 3/10 | 1/5 |

By Proposition 2.3 and Lemma 2.4 of Berger and Mani, it suffices to prove that (−1)ᵏ E[cₓ] ≥ −1, writing cₓ for c evaluated at X. Indeed the constant Fourier coefficient is c₀, so the density bound is 1/(1+c₀)=10/33. At k=0 the multiplier is positive.

### Distribution inequalities

Every individual frequency hits with probability 1/3. For a pair with reduced ratio u/v, the joint hit probability is 1/9+(2/9)e, where e=χ₃(uv)/(uv) and χ₃ has values 0, 1, −1 on residues 0, 1, 2. The positive error is at most 1/4. Except at a ratio of 4 or 1/4 it is at most 1/7. Ratio-four edges form disjoint paths, so among k frequencies at most k−1 pairs have the larger bound. Consequently E[X(X−1)/2] ≤ (k−1)/6 + (k−1)(k−2)/14. [Shakan, Proposition 1](https://arxiv.org/abs/2207.14210)

For any three frequencies, inclusion-exclusion bounds the zero-hit probability by 1/3+(2/9) times the sum of their three pair errors. If at most one error exceeds 1/40, this is at most 2/5. Otherwise two exceptional ratios share a frequency. Normalize this common frequency to 1. The other two ratios are reduced u/v with 1<uv<40 and uv≡1 mod 3. Clearing denominators and removing the common factor gives 466 unordered triples. All middle-third endpoints for a triple lie on the grid of denominator three times its least common multiple. Merging those intervals gives a largest zero-hit probability of 3/8 among these triples. Thus p₀ ≤ 2/5 for any size d≥3, by restriction to three elements. The one- and two-frequency upper bounds are respectively 2/3 and 1/2. Berger and Mani’s Lemma 2.11 supplies the lower bound p₀ ≥ 2/(3ᵈ−2ᵈ+2).

Two hits at α and 2α cannot come from the same frequency. Thus the probability of at least d−i hits at α is at most the probability of at most i hits at 2α. Also 2p_d ≤ p₀. To see the factor two, normalize the gcd to one. At least one frequency is odd, so two angles differing by 1/2 cannot both have all frequencies hit. Doubling is injective up to endpoints on the all-hit set and doubles its measure. Its image has no hits.

We use Mapika’s tripling estimates at two places. For d≥6, p₁≤2/3. The same inequality holds for d=2 by the mean and for d=4 unless exactly three normalized frequencies are coprime to three. In that exception, p₀+p₁≤7/9 and p₀≥4/75. The linked argument proves these by conditioning on the three preimages of 3α and distinguishing the occupancy patterns of three frequencies allocated to those preimages. Its two lower bounds for p₀ in the exceptional case are 4/75 and 1/18. Both suffice here. [Proof of the tripling estimates](https://github.com/Mapika/open-math-agents/blob/fc0a7bc1230b90d3b246c4b84a5ed6524d210b8c/research/arxiv-2304.14167/sum_intersecting_middle_third.md)

### Sizes one through eight

Apply the preceding inequalities also to a uniformly chosen d-element subset of S. Conditional on X=j, the probability that this subset has i hits is C(j,i)C(k−j,d−i)/C(k,d). Hence each bound gives a linear inequality for the probabilities p₀,…,pₖ.

The JSON certificate gives nonnegative multipliers for these inequalities. For each case, the verifier forms their weighted sum, checks that its guaranteed lower bound is at least −1 and checks the pointwise inequality at every j from 0 through k against (−1)ᵏcⱼ. This proves the inequality throughout the entire feasible distribution set. The checker constructs the meaning of every row directly from the preceding formulas.

### Every size at least nine

From the pair bound and E[X]=k/3, the variance is at most (2k²+15k−3)/63. Hence E[(X/k−1/2)²] ≤ 11/189+1/36 = 65/756. At zero hits the squared term is 1/4. At one hit it is at least (1/2−1/9)². Therefore p₀≤65/189<7/20 and p₁≤195/343<5/8.

For even k the only negative coefficient is c₁, so the multiplier is at least −(8/5)p₁≥−1. For odd k, E[cₓ]≤3/10+2p₀≤1. Together with the finite certificate this proves the claimed density bound for every n.

## Four sets obstruct the sharp bound for this method

For an arbitrary kernel c₀,c₁,…, the requirement (−1)ᵏ E[cₓ]≥−1 on the four sets below gives the following integer inequalities. The hit counts are constant on half-open cells with denominator 3 lcm(S). The table divides each row of counts by its common factor.

| Frequencies | Left side, required to be at least the right side | Right side | Multiplier |
|---|---|---:|---:|
| 1 | −2c₀−c₁ | −3 | 205/414 |
| 1, 2, 5, 10 | c₀+8c₁+6c₂ | −15 | 1/72 |
| 1, 3, 5, 10 | 4c₀+27c₁+9c₂+5c₃ | −45 | 3/184 |
| 1, 2, 6, 7, 8 | −49c₀−31c₁−127c₂−45c₃ | −252 | 1/552 |

The positive multipliers cancel c₁, c₂ and c₃. The resulting inequality is c₀≤199/69. Thus for c₀≥0 the method returns an upper-bound fraction at least 69/268, strictly above 1/4. This is a limitation on this particular certificate. It gives no family exceeding the conjectured fraction.
