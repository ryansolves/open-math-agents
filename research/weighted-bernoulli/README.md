# Weighted Bernoulli sums with at most ten positive weights

For independent Bernoulli(p) bits, nonnegative weights summing to one, at most ten positive weights, and 0 ≤ p ≤ 1/3, the probability that the selected weight is at least p is at least p. When every weight is strictly smaller than p, the probability is at least p + 1/1024.

This is a bounded case of Conjecture 1 of Aleksa Milojević and Benny Sudakov. Their conjecture allows arbitrarily many weights. The certificate here covers the continuous range of real weights and probabilities in the stated case. [Original paper](https://arxiv.org/html/2606.30287v1)

## Reproduce the certificate check

Download the verifier and compressed certificate into the same directory. Run with Python 3.10 or later.

```sh
python -I -S verify_weighted_bernoulli.py 10 loop-bernoulli-margin-10.json.gz
```

The expected totals are 9 intervals, 7,084 probability bounds and 7,795 infeasible branches. The verifier uses Python's standard library and exact integer and rational operations. The certificate's SHA-256 is `ac96ab435ea40ec321b92e861e496aeb384085b7be4033ff19aede1cb852ccc4`.

## Why the certificate proves the claim

Pad with zero weights up to ten coordinates and sort in increasing order. If a weight is at least p, selecting its coordinate already gives the desired probability. Otherwise every weight is smaller than p. Since their sum is one, p > 1/10. Every subset omitting at most two coordinates has weight at least p, because its omitted weight is at most 2p and p ≤ 1/3.

The certificate partitions [1/10, 1/3] into nine contiguous rational intervals. Within each interval every internal node asks whether a particular subset has weight at least p. Its two children cover equality and strict failure on the appropriate sides. In the winning branch we can add coordinates or move selected coordinates to heavier indices and preserve the inequality.

At a probability leaf, let cₖ count the distinct size-k subsets already known to win. Their total probability is the sum over k of cₖ pᵏ(1−p)¹⁰⁻ᵏ. Subtract p + 1/1024, transform the result to the degree-ten Bernstein basis on the current interval, and check that every coefficient is nonnegative. All basis functions are nonnegative throughout that interval.

At an infeasible leaf, the certificate gives positive integer multiples of constraints on that path. Their sum cancels every variable and leaves a negative constant constrained to be nonnegative, or zero constrained to be strictly positive. An actual weight vector cannot reach that leaf. These two leaf types exhaust the trees.

## Consequence for uniform subsets

Conjecture 3 of the same paper concerns a zero-sum list of N real numbers with equally valued negative entries. If there are at most ten nonnegative entries, N ≥ 3k, and N ≥ 46,080, at least a k/N fraction of the k-element subsets have nonnegative sum.

Write each negative entry as −d with d > 0. For each of the m ≤ 10 nonnegative entries put wᵢ = (xᵢ+d)/(Nd). The zero-sum condition gives Σwᵢ = 1. A k-subset has nonnegative sum exactly when its weight on these m positions reaches p = k/N. A weight at least p suffices because its position is included with probability p. An all-zero list satisfies the claim directly.

For the remaining case, draw m independent labels uniformly from the N positions. The indicators that these labels lie among the first k positions are independent Bernoulli(p) bits. Conditional on all labels being distinct, those indicators have exactly the joint distribution of membership of the m marked positions in a uniform k-subset. Couple the two experiments by keeping distinct draws and redrawing uniformly without replacement after a collision. The probability of changing any indicator is at most the probability of a collision, bounded by m(m−1)/(2N) ≤ 45/N. Thus the desired probability is at least p + 1/1024 − 45/N ≥ p. This also covers the endpoint N = 3k when N satisfies the size bound.
