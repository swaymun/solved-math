# Splitting the tail of the theta integral

**Status:** fully Lean-verified. A lemma of a larger formalization, not a new result.

## Statement

Let θ(t) be Chebyshev's function, the sum of log p over the primes p ≤ t, and let

$$g(t)=\frac{2\log t+1}{t^3(\log t)^2}\,\theta(t).$$

For all real 366 ≤ s ≤ b,

$$\int_s^\infty g(t)\,dt-\int_b^\infty g(t)\,dt=\int_s^b g(t)\,dt .$$

```lean
theorem SolvedMath.Robin.theta_tail_split : ∀ s b : ℝ, 366 ≤ s → s ≤ b →
    (∫ t in Set.Ioi s, ((2*log t+1) / (t^3 * (log t)^2)) * Chebyshev.theta t) -
      (∫ t in Set.Ioi b, ((2*log t+1) / (t^3 * (log t)^2)) * Chebyshev.theta t) =
    (∫ t in Set.Ioc s b, ((2*log t+1) / (t^3 * (log t)^2)) * Chebyshev.theta t)
```

## Why it needs a proof

In Lean the integral of a non-integrable function is defined to be 0, so the identity is false unless g is integrable on (s, ∞). The work is showing that it is.

## Where it is used

It is one of four hypotheses that together bound a sum over primes in the proof of Robin's criterion for the Riemann hypothesis. On [Left to Solve](https://lefttosolve.com) it is step [`RiemannHypothesis.robin_criterion.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4`](https://lefttosolve.com/p/RiemannHypothesis.robin_criterion.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4), part of [Robin's criterion for the Riemann hypothesis](https://lefttosolve.com/p/RiemannHypothesis.robin_criterion).

## Proof

1. θ is monotone, so it is measurable, and so is g.
2. For t > 366 we have log t ≥ 1, hence 2 log t + 1 ≤ 3 (log t)².
3. Chebyshev's bound gives θ(t) ≤ log 4 · t.
4. So 0 ≤ g(t) ≤ 3 log 4 / t², which is integrable on (s, ∞). Hence g is too.
5. (s, ∞) is the disjoint union of (s, b] and (b, ∞), and the integral is additive over it.

## Files

- [`lean/SolvedMath/Robin/ThetaTailSplit.lean`](../../lean/SolvedMath/Robin/ThetaTailSplit.lean): the proof, importing only Mathlib.
- [`submission.lean`](submission.lean): the same proof in the form Left to Solve requires.

## Credit

Proof by Saimun Shahee with Claude (`claude-fable-5-2`). The statement is hypothesis `H4` of a reduction written by Jonas Whidden in open-math-agents.
