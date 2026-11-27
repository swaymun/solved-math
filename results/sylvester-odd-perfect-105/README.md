# Sylvester's theorem: no odd perfect number is divisible by 105

**Status:** fully Lean-verified. A theorem from 1888, formalized here; not a new result.

## Statement

A positive integer is perfect if it equals the sum of its proper divisors. Whether an odd perfect number exists is open. Sylvester proved that one cannot be divisible by 105 = 3 · 5 · 7.

```lean
theorem SolvedMath.PerfectNumbers.not_dvd_105_of_odd_perfect :
    ∀ n : ℕ, Nat.Perfect n → Odd n → ¬ 105 ∣ n
```

Source: J. J. Sylvester, *Sur l'impossibilité de l'existence d'un nombre parfait impair qui ne contient pas au moins 5 diviseurs premiers distincts*, C. R. Acad. Sci. Paris 106 (1888).

## Where it is used

On [Left to Solve](https://lefttosolve.com) it is step [`PerfectNumbers.odd_perfect_number_conjecture.R2.H1`](https://lefttosolve.com/p/PerfectNumbers.odd_perfect_number_conjecture.R2.H1), part of [Odd perfect number conjecture](https://lefttosolve.com/p/PerfectNumbers.odd_perfect_number_conjecture). That reduction splits the odd perfect number conjecture into this theorem and the case of numbers not divisible by 105. The second half is the open problem and stays open.

## Proof

Write σ(n) for the sum of all divisors of n. Then n is perfect exactly when σ(n) = 2n. Let n be odd and perfect, and suppose 105 divides n.

**Step 1: 9 and 49 divide n.** Let p be 3 or 7, so p ≡ 3 (mod 4). If p divided n exactly once, then n = p · m with p not dividing m, and σ(n) = σ(p) · σ(m) = (p + 1) · σ(m). Since 4 divides p + 1, 4 would divide σ(n) = 2n, so n would be even. Hence p² divides n.

**Step 2: the abundancy only grows along divisibility.** If m divides n, then σ(n)/n ≥ σ(m)/m, because σ(n)/n is the sum of 1/d over the divisors d of n, and every divisor of m is a divisor of n. In Lean this is stated without fractions: n · σ(m) ≤ m · σ(n).

**Step 3: the contradiction.** By step 1, 2205 = 9 · 49 · 5 divides n. Its divisor sum is σ(9) · σ(49) · σ(5) = 13 · 57 · 6 = 4446. By step 2,

2205 · 2n = 2205 · σ(n) ≥ n · 4446,

that is 4410 n ≥ 4446 n, which is false for n > 0.

## Files

- [`lean/SolvedMath/PerfectNumbers/Sylvester105.lean`](../../lean/SolvedMath/PerfectNumbers/Sylvester105.lean): the proof, importing only Mathlib.
- [`submission.lean`](submission.lean): the same proof in the form Left to Solve requires.

## Credit

Proof by Saimun Shahee with Claude (`claude-fable-5-2`). The statement is hypothesis `H1` of the reduction `PerfectNumbers.odd_perfect_number_conjecture.R2` in open-math-agents, whose file gives the proof idea in a comment.
