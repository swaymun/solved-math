# Bateman–Horn conjecture: what is known, proved from two classical theorems

**Status:** partial result. The conjecture is open and stays open. This is a Lean-checked reduction, submitted to Left to Solve as [pull request 12462](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/12462) and merged into main (commit 590b62c).

Problem page: [`BatemanHornConjecture.bateman_horn_conjecture`](https://lefttosolve.com/p/BatemanHornConjecture.bateman_horn_conjecture).

## The conjecture

Take finitely many distinct irreducible integer polynomials f₁, …, f_k with positive leading coefficients, such that no prime divides the product f₁(n)⋯f_k(n) for every n. Bateman and Horn conjectured that the number of n ≤ x at which all of them are prime is asymptotic to

$$\frac{C}{D}\cdot\frac{x}{(\log x)^k},$$

where D is the product of the degrees and C is the limit, as N grows, of the products over primes p < N of (1 − 1/p)^(−k) (1 − ω_p/p). Here ω_p is the number of residues modulo p at which some f_i vanishes. The conjecture contains the twin prime asymptotic (the set {X, X + 2}) and the asymptotic for primes of the form n² + 1.

## What the reduction proves

`main : H1 → H2 → H3 → Bateman–Horn`, with

- **H1 (known, de la Vallée Poussin 1896):** the prime number theorem in arithmetic progressions.
- **H2 (known, Landau 1903):** for one irreducible f of degree at least 2, the sum over primes of (ω_f(p) − 1)/p converges.
- **H3 (open):** the asymptotic count for every admissible set other than a single linear polynomial, given the constant.

From these the file proves, in about 700 lines of Lean:

1. The whole conjecture for a single linear polynomial aX + b, from H1. The partial products equal a/φ(a) once N > a.
2. Convergence of the constant to a positive limit for every admissible set, from H2.
3. With no hypothesis at all: the constant converges for every admissible set of linear polynomials, twin primes and prime k-tuples included.

So everything known about the conjecture is reduced to two classical theorems that Mathlib does not have yet, and the open part is isolated in H3.

## Audit of the formal statement

Before proving anything, the Lean statement was tested for slips. `audit.py` mirrors the Lean definitions literally and compares the count with the main term at x = 10⁶ for eleven polynomial sets, among them {X}, {6X + 5}, {X, X + 2}, {X, X + 2, X + 6}, {X² + 1}, {X³ − 2} and {X⁴ + 1}. All agree within about 3%. No counterexample and no degenerate instance was found: the statement is faithful to the conjecture.

## Does the Riemann hypothesis help?

Not for the open part. The 2026 Lean proofs of the Riemann hypothesis and of its generalization to Dirichlet L-functions sharpen error terms, but the single linear case is already unconditional, and H3 lies beyond what they give. The obstruction is the parity barrier of sieve theory: they supply level of distribution 1/2, and no level below 1 yields the twin prime asymptotic. A longer analysis of the proof's method is in [docs/bateman-horn-rh-method](../../docs/bateman-horn-rh-method/).

## Files

- [`reduction.lean`](reduction.lean): the reduction as submitted. It imports the formal-conjectures statement, so it builds in the Left to Solve checker, not in this repository's `lean/` project. The checker's verdict when run locally: `ACCEPTED: kernel accepted; axioms within propext, Classical.choice, Quot.sound`.
- [`audit.py`](audit.py), [`audit_h2.py`](audit_h2.py): the numerical checks of the statement and of H2.

## Credit

Saimun Shahee with Claude (`claude-fable-5-2`).
