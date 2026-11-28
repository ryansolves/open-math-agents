# A forced factor of five in unitary perfect numbers

**Theorem.** Suppose a positive integer is unitary perfect, is divisible by 9, and has no odd prime square divisor other than 9. Then it is divisible by 5. There is no bound on its size, the exponent of 3, or the number of its prime factors.

A unitary divisor is coprime to its complementary divisor. Each full prime power in the factorization can be included or omitted independently. Thus the sum of all unitary divisors is the product of one plus each full prime power. Unitary perfection means that sum is twice the original number. For example, 90 has components 2, 5 and 9. The resulting product is 180.

Subbarao and Warren studied whether there are finitely many unitary perfect numbers. Graham classified the case with squarefree odd part. Here the odd part has one repeated prime, namely 3. [Subbarao and Warren](https://doi.org/10.4153/CMB-1966-018-4) · [Graham’s squarefree case](https://www.fq.math.ca/Scanned/27-4/graham.pdf)

## How the primes form chains

An odd unitary perfect number with at least two prime factors is impossible by reduction modulo 4, and a single odd prime power cannot satisfy the product equation either. Write the number as 2^a times 3^e times a product of distinct simple primes, where a ≥ 1 and e ≥ 2. Assume 5 is missing. Then the set P of simple odd primes contains only primes at least 7.

For q in P, every prime c ≥ 5 dividing q+1 must divide the number, by the unitary-perfect equation. Such a c belongs to P and occurs exactly once on the right side of the equation. It cannot divide both q+1 and q′+1 for distinct q and q′ in P. In particular, none of the numbers q+1 is divisible by 5.

For each q choose one such c dividing q+1 as its parent whenever possible. Since q+1 is even, c ≤ (q+1)/2 < q. Each vertex has at most one parent and at most one child. The finite set decomposes into disjoint increasing paths. At a root r, the number r+1 has only the prime factors 2 and 3, so r = 2^u 3^v − 1 for u ≥ 1 and v ≥ 0.

## Bounding the product along a path

Every path beginning at r contributes at most (r+1)/(r−1) to the product of (p+1)/p. This follows by induction on path length. A child s has s ≥ 2r−1, so (s+1)/(s−1) ≤ r/(r−1). Multiplying by (r+1)/r proves the bound.

For a sharper estimate write s = kr−1. The multiplier k is even and cannot be a multiple of 5. For k < 14 it is enough to try 2, 4, 6, 8 and 12. Retain a prospective child whenever it passes trial division by the primes up to 47 (allow equality with the divisor). This retains every actual prime. For k ≥ 14 the first bound gives a remaining product at most 14r/(14r−2). Take the largest of these alternatives and multiply by (r+1)/r. Repeat for three levels, with (r+1)/(r−1) at depth zero. All the bounds exceed 1, so they also cover a path that ends early.

For 1 ≤ u ≤ 16 and 0 ≤ v ≤ 10, multiply the three-level bounds for every prospective root r ≥ 7 passing trial division. There are 66 such roots. The root factorization makes every pair (u,v) unique. Including a prospective root that is absent from P increases the bound.

For every remaining possible root put x = 2^u 3^v. Its path contribution is at most 1+2/(x−2), and 2/(x−2) ≤ 4/x. Sum these terms over u > 16 or v > 10, using the union bound and the two geometric series. Their sum is at most S = 6/2^16 + 2/3^10. For a finite family of nonnegative terms with sum ≤ S < 1, the product of one plus each term is at most 1/(1−S). Indeed, expanding the geometric series in their sum includes every term in the finite product.

The finite root product divided by 1−S is less than 1.86902, hence less than 187/100. Lean verifies the path decomposition, the bounds on every path, the geometric tails, and the exact rational comparison. An independent rational computation with a cutoff on root size gives an upper bound below 1.86842.

## Returning to the unitary-perfect equation

If e = 2 then 3²+1 = 10 divides the unitary-divisor sum 2n, so 5 divides n. For e ≥ 3 the factor contributed by 3 is at most 28/27. If a ≥ 5 the total abundancy is strictly less than

~~~text
(33/32)(28/27)(187/100) = 14399/7200 < 2.
~~~

For 1 ≤ a ≤ 4, count powers of two in the product equation. Each simple odd prime and the component 3^e supply at least one factor of 2. The right side contains exactly a+1 factors of 2. Thus |P| ≤ a, and the full abundancy is at most (1+2^−a)(28/27)(8/7)^a. Direct rational arithmetic makes this less than 2 for each of the four values of a. All cases contradict perfection when 5 is absent.

## Consequence for the project step

The assigned step has e = 764 and a odd. Here 41 divides 3^764+1, and 7 divides 41+1. Both primes must occur. The number 13 cannot occur, since 7 would then divide both 13+1 and 41+1. Moreover 5 divides neither 2^a+1 nor 3^764+1. Consequently exactly one simple prime q has 5 dividing q+1, and 25 cannot divide q+1. These restrictions narrow the possible prime sets. The catalog step still requires a single upper bound for a across all remaining numbers.

## Checking the proof

[CoreFiveTheorem.lean](CoreFiveTheorem.lean) proves the divisibility theorem directly from the catalog definition of a unitary perfect number. [CoreFiveConclusion.lean](CoreFiveConclusion.lean) proves the finite prime-set inequality. [The axiom audit](Full-Lean-audit.txt) lists the kernel results and the SHA-256 hash of every source.

Use the upstream project's Lean 4.33.1 environment with Mathlib and its compiled reduction modules on the Lean search path. Add the directory containing these eight files to that path. The final module imports the earlier unitary-divisor balance theorem. The upstream dependency chain is recorded in [the catalog reduction](https://github.com/lefttosolve2/open-math-agents/pull/39419).

~~~sh
python verify_five_forced.py
for module in FiveChainCertificate CoreFiveLegalPaths CoreFiveTails CoreFiveForest CoreFiveBoxes CoreFiveConclusion CoreFiveSmallExp CoreFiveTheorem
do
  lean -o "$module.olean" "$module.lean" || exit 1
done
~~~
