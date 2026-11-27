# Erdős Problem 41: density of infinite B₃ sequences

**Status:** open. No proof and no counterexample were found. Nothing on this page is Lean-checked; treat it as working notes.

## The problem

A set A of positive integers is a B₃ set if all sums of three elements of A are distinct, up to reordering. Erdős asked whether every infinite B₃ set satisfies

$$\liminf_{N\to\infty}\frac{|A\cap[1,N]|}{N^{1/3}}=0 .$$

The analogue is known for every even h: Erdős for h = 2, Nash for h = 4, Chen for all even h. Every odd h is open. The problem carries a $500 Erdős prize. Source: [erdosproblems.com/41](https://www.erdosproblems.com/41). On Left to Solve: [`Erdos41.erdos_41`](https://lefttosolve.com/p/Erdos41.erdos_41).

## State of the formal attack

On Left to Solve a reduction by another contributor splits the problem by gap behaviour. The smooth-gap case has an accepted Lean proof. The irregular-gap case is open, and it is not a smaller piece: its extra hypotheses are either automatic or nearly free, so it carries the whole difficulty.

## Why the method for even h fails

The only tool is that (a, b, c) ↦ a + b − c is injective on triples with c different from a and b. So the number of such triples with a + b − c in a set W is at most |W|.

Write D_k for the number of elements of A in ((k−1)H, kH]. Then for every m and H,

$$\sum_{i+j-k=m}D_iD_jD_k\le 3H .$$

For h = 2 the analogue is Σ D_k² ≤ 2H, and Cauchy–Schwarz against the weight k^(−1/2) gives the missing logarithm. For h = 3 the form is trilinear and has no positivity: |Â|²Â is not nonnegative, and a block profile supported on a sum-free pattern makes any fixed m vanish.

## What a counterexample would need

Take a dyadic scale L, with elements of size about L³, and suppose A has about δ · L elements at that scale. If a + b − c is spread evenly near 0, the scale puts about δ³X triples into [−X, X], and the budget over all scales together is 2X + 1. So one needs the sum over scales of

p_L(X) = #{scale-L triples with |a + b − c| ≤ X} / (δ³X)

to be bounded for every X. A polynomially soft hole, p_L(X) ≤ (X/L³)^ε, already achieves this. Soft holes were not ruled out. The cross-scale triples that are forced, with a much smaller than b and c, only give p_L(rL³) ≥ const · r^(4/3), which is compatible. Any proof has to beat this.

## An unconditional lemma

Let X be a finite subset of a B₃ set, and cut the integers into blocks I of length l + 1. Let N_I be the number of pairs a ≤ b in X with a + b in I, and let P be the number of pairs b < b′ in X with b′ − b ≤ l. Then

$$\sum_I N_I^2\le |X|^2+8|X|P+|X|(2l+1).$$

Sketch: two pairs in one block have |a + b − a′ − b′| ≤ l. If {a′, b′} is disjoint from {a, b}, then (a, b, a′) is a nondegenerate triple whose value lies in [b′ − l, b′ + l], and injectivity allows at most 2l + 1 of those per b′. The remaining pairs of pairs share an element.

A numerical check on greedy B₃ sets found no violation. It has not been formalized.

Consequence: a union of r blocks holds at most √(r · RHS) pair sums, so A + A cannot concentrate on a set of small measure.

## A possible sharper reduction

Combining this lemma with the packing argument of the smooth-gap proof should give liminf = 0 under an exponential gap-tail hypothesis: the fraction of [x, 6x] covered by gaps longer than M · x^(2/3) is at most exp(−λM). Unlike the smooth-gap hypothesis, this tolerates a thin set of very long gaps. It would still leave the heavy-tail case open.

## Not tried

A disproof. It would need an infinite B₃ sequence with counting function of order N^(1/3). The best known exponent is √5 − 2 ≈ 0.236, due to Cilleruelo and Tesoro, so this looks out of reach.
