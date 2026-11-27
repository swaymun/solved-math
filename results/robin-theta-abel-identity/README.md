# Abel identity for the sum of 1/p² over primes

**Status:** fully Lean-verified. A lemma of a larger formalization, not a new result.

## Statement

Let θ(t) be Chebyshev's function, the sum of log p over the primes p ≤ t. For all real 1 < s ≤ b,

$$\frac{\theta(s)}{s^2\log s}+\sum_{s<p\le b}\frac1{p^2}
=\frac{\theta(b)}{b^2\log b}+\int_s^b\frac{2\log t+1}{t^3(\log t)^2}\,\theta(t)\,dt ,$$

where the sum runs over primes. In the Lean statement the sum is over the primes p with ⌊s⌋ < p ≤ ⌊b⌋, which is the same set.

```lean
theorem SolvedMath.Robin.theta_abel_identity : ∀ s b : ℝ, 1 < s → s ≤ b →
    Chebyshev.theta s / (s^2 * log s) +
      (∑ p ∈ (Ioc ⌊s⌋₊ ⌊b⌋₊).filter Nat.Prime, (p:ℝ)⁻¹^2) =
    Chebyshev.theta b / (b^2 * log b) +
      (∫ t in Set.Ioc s b, ((2*log t+1) / (t^3 * (log t)^2)) * Chebyshev.theta t)
```

## Where it is used

Robin's theorem says the Riemann hypothesis holds exactly when σ(n) < e^γ · n · log log n for every n > 5040. One direction needs sharp estimates for sums over primes such as Σ 1/p². This identity turns that sum into an integral against θ, which the Riemann hypothesis then controls.

On [Left to Solve](https://lefttosolve.com) it is step [`RiemannHypothesis.robin_criterion.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3`](https://lefttosolve.com/p/RiemannHypothesis.robin_criterion.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3), part of [Robin's criterion for the Riemann hypothesis](https://lefttosolve.com/p/RiemannHypothesis.robin_criterion).

## Proof

Abel summation with the weights c(n) = log n for n prime and 0 otherwise, and the kernel f(t) = 1/(t² log t).

1. The partial sums of c are θ, and f(p) · c(p) = 1/p² for a prime p.
2. For t > 1 the derivative of f is −(2 log t + 1)/(t³ (log t)²).
3. Mathlib's `sum_mul_eq_sub_sub_integral_mul` gives Σ f(p) c(p) = f(b) θ(b) − f(s) θ(s) − ∫ f′ θ. Rearranging is the statement.

## Files

- [`lean/SolvedMath/Robin/ThetaAbelIdentity.lean`](../../lean/SolvedMath/Robin/ThetaAbelIdentity.lean): the proof, importing only Mathlib.
- [`submission.lean`](submission.lean): the same proof in the form Left to Solve requires.

## Credit

Proof by Saimun Shahee with Claude (`claude-fable-5-2`). The statement is hypothesis `H3` of a reduction written by Jonas Whidden in open-math-agents.
