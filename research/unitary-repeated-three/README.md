# Classifying unitary perfect numbers divisible by nine through fourteen odd prime factors

**Theorem.** The only unitary perfect number divisible by 9 with at most fourteen distinct odd prime divisors is **90**. The exponents and the primes may be arbitrarily large. Consequently, in the assigned Erdős 1052 branch (9 divides the number and another odd prime square divides it), every possible solution has at least fifteen distinct odd prime divisors.

A divisor of a positive integer is *unitary* when it is coprime to the complementary divisor. Write the number as a product of full prime powers, called components. A unitary divisor includes or omits each component independently. The sum of the unitary divisors is therefore the product of one plus each component. Unitary perfection means this sum is twice the number. For 90 the components are 2, 5 and 9, and the sum is 3 times 6 times 10, or 180.

An odd number with at least two distinct prime divisors cannot be unitary perfect: the sum is divisible by 4 and twice the number is not. A lone odd prime power cannot satisfy the equation either. We may thus write the components as one power of two and at least one odd prime power. The component with base 3 must be at least 9.

Wall (1988) proved that each additional unitary perfect number has at least nine odd components. The result here is specific to numbers divisible by 9. Both computations start with the elementary product equation and use no bounds from Wall to eliminate any case. They address a restricted part of the question whether there are finitely many unitary perfect numbers. [Wall’s paper](https://www.fq.math.ca/Scanned/26-4/wall.pdf) · [Subbarao and Warren](https://doi.org/10.4153/CMB-1966-018-4)

## Exhaustion by increasing component size

Fix the number of odd components. For a prefix of components already selected, let P/D be their product of (q+1)/q, reduced if desired. Every further component increases this product strictly. Discard a prefix with P/D at least 2 when some component is still to come.

Each odd prime power dividing the product of the selected (q+1) must divide the final number. For each prime already chosen, reject a prefix if its exact exponent is insufficient. Reserve one remaining position for each missing required prime. Include 3 among the required primes and impose exponent at least two. For the prime 2 the right side of the unitary-perfect equation has one extra factor of 2. Each remaining odd component contributes at least one further factor of 2 on the left. These facts give a lower bound for the power of two.

Suppose the next component is at least x. Each missing required prime must then supply a power at least x, of sufficient exponent. Every free component is distinct, and its factor (q+1)/q decreases as q grows. Replace the remaining components by lower bounds to get a rational upper bound on the completed product. When this upper bound falls below 2, all larger choices of x are excluded. Every comparison uses integer multiplication. If the power of two is kept outside the sorted list, it must also satisfy (2D-P) times that power greater than P while any odd components remain. This makes the threshold search finite.

The first checker keeps the power of two outside the sorted odd list. For free positions, it can use the least available powers of distinct unused primes as bounds. Above the table boundary it uses successive integers as lower bounds. Any unresolved tail is explicitly returned in the frontier field. The proof requires that field to be empty for every claimed count.

## Finishing the last components exactly

For remaining components U and Q, put K = 2D-P. Expanding the product equation gives

~~~text
(K U - P)(K Q - P) = 2 D P.
~~~

Both factors are positive, since (K U - P)Q = P(U+1) and the symmetric identity holds. In particular K U is at most P+2DP. When U is a power of two, this leaves finitely many exponents; Q is then determined exactly. The Lean file proves the factorization and bound over the integers.

When two odd components remain and an odd prime p is required, the smaller component x can be a power of a required prime. If it belongs to an unforced base, there is room for only one required base, p. In this case x+1 can have only powers of 2, powers of p, and divisors of the already fixed odd components left after accounting for the previously consumed exponents. Its own base cannot divide x+1. The first checker enumerates all such products within the derived ceiling and finishes the last component algebraically. It allows extra candidates when primality is unnecessary to exclude them.

## Fourteen components and independent verification

For fourteen odd components, the first checker visits 2,339,700 prefixes and tests 1,897,344 final equations. The larger table closes every previously unresolved range. No candidate survives. The separate all-component cross-check below covers counts one through thirteen.

The second checker sorts **all** the components, including the power of two. Its free-position upper bound uses successive odd integers, and its final two-component search scans the smaller component or enumerates divisors of 2DP. It reconstructs and validates both prime powers in every surviving pair. This implementation uses its own factorization, enumeration and termination tests. It completes all thirteen counts. At thirteen both checkers return an empty solution list; the all-component checker visits 444,692 prefixes.

~~~sh
python unitary_components.py 14 --limit 6400128
python unitary_crosscheck.py 1 2 3 4 5 6 7 8 9 10 11 12 13
python -c "from unitary_components import search; rs=[search(t,50000) for t in range(1,14)]; assert all(not r['frontier'] for r in rs); print([c for r in rs for c in r['candidates']])"
~~~

The output gives exponent 1 for the power of two and odd components 5 and 9. The complete finite exclusions are independently reproducible computer-assisted proofs. The scope of the Lean verification is the terminal algebra and bound. A uniform bound across arbitrarily many odd prime factors, as required by the assigned catalog target, remains open.
