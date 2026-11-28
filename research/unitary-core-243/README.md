# No unitary perfect number has repeated odd part 243

A positive integer is unitary perfect when its unitary divisors sum to twice the integer. Suppose the only odd prime occurring more than once is 3, and its exponent is five. The exact finite searches below exclude every such number. This settles one fixed repeated odd part in the finiteness question of Subbarao and Warren. The uniform finiteness question remains open. [Original paper](https://doi.org/10.4153/CMB-1966-018-4)

The computation builds on the prime-window method that @aroth01 developed for the odd-exponent branch. The even-exponent argument reserves part of the factorization at three for a prime divisor of the shift at two. This document records the computer-assisted proof. The linked Lean module checks the forced-prime and deletion lemmas. Official acceptance requires the full Lean proof to pass and merge. [Odd-exponent proof and prior work](https://github.com/lefttosolve2/open-math-agents/pull/42246)

## The equation

Write the number as 2ᵐ · 243 · ∏p, with P its set of simple odd primes, excluding 3. The number must be even: for an odd number of the prescribed form, the unitary shifts include 244, divisible by four, whereas twice the number has just one factor of two. A full prime-power component q contributes 1+q to the unitary divisor sum, giving

    (2ᵐ+1) · 244 · ∏(p+1) = 2ᵐ⁺¹ · 243 · ∏p.

The fixed shift 244 forces 61 into P. Its shift 62 forces 31. Every odd prime other than 3 dividing a shift lies in P, has just one source, and occurs only once in the product of all shifts. At most five factors of three are available across all shifts.

## Exponents from 1 to 63

For each exponent, factor 2ᵐ+1 and 244 and follow every simple prime p to the odd prime divisors of p+1 other than 3. This gives the entire possible support. Otherwise the largest omitted simple prime would have to divide the shift of a larger omitted simple prime. For odd p a prime divisor of p+1 other than two is strictly smaller than p. Substitution gives a nonzero difference between the two sides in all 63 cases. The output lists every support and every exact difference. [Certificate](core243-classification.json)

## Larger exponents

For m≥64 there are four cases.

| Condition on m | Factor reserved from a shift | Search windows |
|---|---|---:|
| Odd | 3 divides 2ᵐ+1, leaving at most four factors of three in the simple shifts. | 205,499 |
| 2 modulo 4 | 5 divides 2ᵐ+1. It occurs in P, cannot divide another shift and contributes one factor of three through 6. | 751 |
| 4 modulo 8 | 17 divides 2ᵐ+1. It occurs in P, cannot divide another shift and contributes two factors of three through 18. | 13,552 |
| Divisible by 8 | Some simple prime r dividing 2ᵐ+1 is 2 modulo 3 and 1 modulo 16. Its shift consumes at least one factor of three. | 262,009 |

In the last row 2ᵐ+1 is 2 modulo 3, so one of its prime divisors r is 2 modulo 3. Since m=8b, the residue 2ᵇ has order exactly 16 modulo r. This proves the second congruence without factoring 2ᵐ+1. Removing r preserves closure under odd prime divisors of shifts other than 3 because r has already received its unique occurrence from 2ᵐ+1. [Lean lemmas](CoreRootTransport.lean)

## Why the search is exhaustive

Maintain a set X of included primes, a set of excluded primes and a boundary N. Every member of P below N is already in X. An open prime of X is one that can still occur in an unexamined shift. Remove 61 and every prime already used in a shift. For the two fixed root cases, also close the designated root.

For every as-yet undecided simple prime p in the window N≤p<2N−1, write p+1=2ⁱ3ʲd. Each prime of d is below N, belongs to X and is open. Unique occurrence makes d a product of distinct open primes. Enumerating these products and the available exponents j gives every candidate. For each d and j there is at most one admissible i in the window. A small divisor or a failed Fermat congruence rigorously discards composites. Any composite that passes is retained. Split on inclusion and exclusion of each remaining candidate, then advance the window.

For pruning, write S=∏(p+1) and D=∏p over X. If 244S≥486D the abundancy already exceeds what the equation allows. For N≥5, let t be the number of open primes plus the remaining number of factors of three. The product of the remaining simple-prime abundancies is at most

    ((N+1)/(N−1))ᵗ · (N+1)/(N−3).

Here is the path argument behind the bound. Give each remaining prime at most one outgoing edge to an odd prime divisor of its shift other than 3, choosing one whenever possible. Each vertex has at most one incoming edge. Following edges decreases the prime and ends at a vertex that points into X or has no outgoing edge. For an edge from p to q, p≥2q−1. The weight B(q)=(q+1)/(q−1) satisfies (1+1/q)B(p)≤B(q), so each whole path contributes at most B at its smallest vertex. At most one path can end at a supplier of any given open prime. Among the other endpoints, those whose shifts contain 3 use up the remaining factors of three. The rest have the form 2ⁱ−1. If i₀ is the first possible exponent, the product of their B-weights is bounded by the product of 1/(1−2¹⁻ⁱ) over i≥i₀. For a finite selection, the product of 1−2¹⁻ⁱ is at least one minus the sum of 2¹⁻ⁱ. Since 2^i₀ ≥ N+1, this gives (N+1)/(N−3).

Before finding the unknown root r, apply this bound to P with r removed and retain four factors of three for that set. Since r≥max(16,N), its own factor is at most 1+1/max(16,N). Test r as an additional possible window candidate using the full five-unit budget. If chosen, charge its actual shift and prevent it from supplying a second shift. Also explore the ordinary-prime branch when its budget allows. For the known roots the initial state already includes their factors. All comparisons use integers and 1+2⁻⁶⁴ bounds the contribution at two. Every branch terminates in a strict contradiction. The search cutoff is a failure return and the four completed runs have zero such returns.

An additional check keeps the **entire** support and uses all five factors of three in the path bound. As soon as five have been spent, the prefix must include the required prime in its specified congruence classes. At modulus 16 this independent version of the pruning rule closes 1,412,515 windows. It is the basis for the formal search certificate. [Full-support replay](core243_reserve.py)

Run `python core243_classify.py` to reproduce the classification. Run `python core243_reserve.py 4` for the alternative last-row calculation. Both use only Python's standard library. [Classification replay](core243_classify.py) · [Window search](core243_frontier.py)
