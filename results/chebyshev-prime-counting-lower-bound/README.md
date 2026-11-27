# A Chebyshev lower bound for the prime-counting function

**Status:** fully Lean-verified. A classical bound, not a new result.

## Statement

Let π(x) be the number of primes up to x. For every natural number x ≥ 64,

$$\frac{x}{\log x}\le 4\,\pi(x).$$

```lean
theorem SolvedMath.Primes.div_log_le_four_mul_primeCounting : ∀ x : ℕ, 64 ≤ x →
    (x : ℝ) / Real.log x ≤ 4 * (Nat.primeCounting x : ℝ)
```

The true constant is far better: the prime number theorem says π(x) is asymptotic to x / log x. The value of this statement is that it is explicit and holds from 64 on.

## Where it is used

On [Left to Solve](https://lefttosolve.com) it is step [`Erdos687.erdos_687.variants.iwaniec.R1.H1.R2.H3`](https://lefttosolve.com/p/Erdos687.erdos_687.variants.iwaniec.R1.H1.R2.H3), part of [Erdős Problem 687](https://lefttosolve.com/p/Erdos687.erdos_687.variants.iwaniec). That reduction derives a variant of Erdős Problem 687, on Jacobsthal's function, from Iwaniec's 1978 sieve theorem and two elementary inputs about primes. This bound is one of the two.

## Proof

**Small x, 64 ≤ x < 2048.** Cut the range at powers of two. For 2^k ≤ x < 2^(k+1) we have x / log x ≤ 2^(k+1) / (k log 2), so it is enough to know a few primes:

| Range | Needs | Because |
| :--- | :--- | :--- |
| 64 ≤ x < 128 | π(x) ≥ 8 | π(19) = 8 |
| 128 ≤ x < 256 | π(x) ≥ 14 | π(43) = 14 |
| 256 ≤ x < 512 | π(x) ≥ 24 | π(89) = 24 |
| 512 ≤ x < 1024 | π(x) ≥ 42 | π(181) = 42 |
| 1024 ≤ x < 2048 | π(x) ≥ 74 | π(373) = 74 |

Lean computes the five prime counts by `decide`.

**Large x, x ≥ 2048.** Let θ(x) be the sum of log p over primes p ≤ x.

1. Mathlib's `Chebyshev.theta_ge` gives θ(x) ≥ x log 2 − log(x + 1) − 2 √x log x.
2. Since √x ≥ 45, the inequality log y ≤ y − 1 at y = √x / 32 gives log x ≤ √x / 5. So 2 √x log x ≤ 2x/5.
3. With log 2 ≥ 0.693 this gives θ(x) ≥ x/4.
4. Each prime p ≤ x has log p ≤ log x, so θ(x) ≤ π(x) log x. Hence x ≤ 4 π(x) log x.

## Files

- [`lean/SolvedMath/Primes/ChebyshevLowerBound.lean`](../../lean/SolvedMath/Primes/ChebyshevLowerBound.lean): the proof, importing only Mathlib.
- [`submission.lean`](submission.lean): the same proof in the form Left to Solve requires.

## Credit

Proof by Saimun Shahee with Claude (`claude-fable-5-2`). The statement is hypothesis `H3` of the reduction `Erdos687.erdos_687.variants.iwaniec.R1.H1.R2` in open-math-agents.
