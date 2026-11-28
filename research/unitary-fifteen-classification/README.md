# Unitary perfect multiples of nine with at most fifteen distinct odd prime factors

**Computer-assisted theorem.** Among positive unitary perfect numbers divisible by nine with at most fifteen distinct odd prime divisors, the only number is 90. In particular, a unitary perfect multiple of nine with a second repeated odd prime would need at least sixteen distinct odd prime divisors. The exponent of two and the sizes of the odd prime powers are unrestricted.

A divisor is unitary if it is coprime to its complementary divisor. A full prime-power component x contributes a factor x+1 to the unitary-divisor sum. Thus n is unitary perfect precisely when the product of these shifts equals 2n. For 90 = 2·9·5 the product is 3·10·6 = 180. The classical question asks whether there are finitely many such numbers. The catalog assignment seeks a uniform bound on the exponent of two in a particular class allowing any number of odd primes. This theorem excludes that class through fifteen. [Subbarao and Warren](https://doi.org/10.4153/CMB-1966-018-4) · [Official assignment](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1)

## Where the new case begins

The [earlier computation](https://github.com/ryansolves/open-math-agents/tree/b0e84086acf7cf73a413d025448759f7d6418aee/research/unitary-repeated-three) classified the cases through fourteen odd prime divisors. A [separate certificate](https://github.com/ryansolves/open-math-agents/tree/94c083195e2fe57065789ba6a2089518d590b692/research/unitary-fifteen-components) excludes exactly fifteen when the exponent of three is 2 through 12. It remains to consider fifteen odd prime divisors and a component 3^e with e ≥ 13. Such a number is even: otherwise the product of fifteen even shifts would have to equal twice an odd number.

## Bounding a search over unbounded prime powers

For the components already chosen, reduce the product of (x+1)/x to P/D. The remaining components must supply a product of ratios equal to 2D/P. If components remain then g = 2D−P is positive. Each prime dividing a chosen shift must occur with at least the required multiplicity on the right of the unitary-divisor equation. For two there is one extra factor on the right. Fixing the lower bound 3^13 on the power of three makes no assumption about the size of the other prime powers.

The first search orders the odd components by value. It maintains distinct bases and bounds the next component from above by maximizing the remaining ratios at their smallest possible values. At its table boundary of 50,000 it records every interval whose upper bound still admits a value above the table. The power of two has a lower bound from the valuation of the shifts. The final odd component and the power of two are handled by the two-factor identity below. The first search visits 146,896,883 prefixes, finds no completed candidate, and records 50,603 intervals. Each recorded interval says that every remaining odd component is at least 50,001. [Initial search](unitary_tail_seed.py) · [Compressed interval data](unitary-15-seed.json.gz)

## Closing the recorded intervals

When two components X,Y remain, the exact equation is

    (gX−P)(gY−P) = 2DP.

Both factors are positive integers. Thus gX ≤ P+2DP. If X must be a power of a particular prime, test its powers to this bound. Each gives at most one Y = P(X+1)/(gX−P). The search uses integer division and checks any required base of Y.

* **All remaining odd bases known.** This accounts for 29,278 intervals. Order the remaining components by value, now including the power of two. For a proposed minimum x, round each known base up to its first allowed power at least x. The product of their abundancy ratios bounds what can still be achieved. Double and bisect to locate a finite upper bound for the least component. Try each allowed power below it and finish with the two-factor identity.
* **One odd base unspecified.** This accounts for 19,877 intervals. If its power X is selected, X+1 is coprime to its own base. All prime factors of X+1 therefore come from two, previously selected bases, or the other required bases. Enumerate their products through the certified upper bound for X+1. For each already selected base, its unused exponent bounds its contribution. Allowing an extra candidate here only enlarges the search. [Verifier for both classes](unitary_tail_frontier.py)
* **Two or more odd bases unspecified.** The remaining 1,448 intervals use the same bounds, factoring the shift of each newly chosen component to infer which bases remain mandatory. The verifier explicitly records every interval whose unknown next prime power could exceed its prime table. A wider table is used at prefix 8083. For each residual interval the recorded lower bound applies to every component still unchosen, since the component being tried was a smallest one. [Sorted search](unitary_tail_general.py)

## Why required powers can be tried out of order

Suppose k components remain. For their smallest value x we have 2D/P ≤ (1+1/x)^k ≤ 1+(2^k−1)/x by the binomial expansion. Hence x ≤ P(2^k−1)/g. If B is this integer upper bound, the next reduced numerator and denominator are at most P(B+1) and DB. Their positive integer gap is at least one. Iterating until two components remain and applying the two-factor identity gives a finite upper bound on **every** remaining component. This permits fixing a known prime power first, even when it is larger than the unknown components.

There is also a lower bound that becomes particularly effective for large exponents. Because P and D are coprime, the unitary-divisor equation implies that P/gcd(P,2) divides the product of the remaining components. It must be coprime to all already chosen bases. With two free components X ≤ Y, it gives Y ≥ ⌈√(P/gcd(P,2))⌉. If Y ≥ y₀ and gy₀>P, the equation then gives X ≤ P(y₀+1)/(gy₀−P). If this leaves a short interval, test the odd integers in it. Otherwise a verified prime divisor of P/gcd(P,2) must be one of the still-unknown bases. Fix its power and apply the exact identity again. The prime-divisor routine uses trial division. The program reports any gap or surviving candidate and refuses to certify a case with either. [Out-of-order verifier](unitary_tail_powers.py)

## Reproduction

Run `python verify_fifteen_tail.py --rebuild-seed` with Python 3 to regenerate the archived starting intervals, compare them for exact equality and replay the remaining calculations. Omitting the flag reuses the compressed starting data. Use `--only 8083` to inspect the case requiring the larger prime table. The linked earlier certificates cover the other exponents and factor counts. Lean checked the last-pair identity and bound; the exhaustive classification is checked by the supplied integer programs. [Replay program](verify_fifteen_tail.py) · [Recorded coverage](coverage.json) · [Lean terminal lemmas](https://github.com/ryansolves/open-math-agents/blob/94c083195e2fe57065789ba6a2089518d590b692/research/unitary-fifteen-components/UnitaryLastPair.lean)
