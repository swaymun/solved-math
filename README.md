# Solved math

Lean 4 proofs of results in number theory, each checked by the Lean kernel against Mathlib, with the commands to check them again.

Curated by [Saimun Shahee](https://github.com/swaymun) and Claude (Fable 5.2, through Claude Code). Statements that come from other people's work are credited with each result.

[Verification](docs/verification.md) · [Steps that are exactly the Riemann hypothesis](docs/riemann-dependent-steps.md)

## Results

| # | Result | Part of | Lean | Left to Solve |
| :--- | :--- | :--- | :---: | :--- |
| 1 | [Sylvester's theorem: no odd perfect number is divisible by 105](results/sylvester-odd-perfect-105/) | [Odd perfect number conjecture](https://lefttosolve.com/p/PerfectNumbers.odd_perfect_number_conjecture) | ✅ | [Step page](https://lefttosolve.com/p/PerfectNumbers.odd_perfect_number_conjecture.R2.H1). Accepted by the site's checker locally; not yet submitted, see below. |
| 2 | [Chebyshev lower bound: x / log x ≤ 4 π(x) for x ≥ 64](results/chebyshev-prime-counting-lower-bound/) | [Erdős Problem 687, Iwaniec variant](https://lefttosolve.com/p/Erdos687.erdos_687.variants.iwaniec) | ✅ | [Step page](https://lefttosolve.com/p/Erdos687.erdos_687.variants.iwaniec.R1.H1.R2.H3). Accepted by the site's checker locally; not yet submitted, see below. |
| 3 | [Abel identity for the sum of 1/p² over primes](results/robin-theta-abel-identity/) | [Robin's criterion for the Riemann hypothesis](https://lefttosolve.com/p/RiemannHypothesis.robin_criterion) | ✅ | [Step page](https://lefttosolve.com/p/RiemannHypothesis.robin_criterion.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3). Accepted by the site's checker locally; not yet submitted, see below. |
| 4 | [Splitting the tail of the theta integral](results/robin-theta-tail-split/) | [Robin's criterion for the Riemann hypothesis](https://lefttosolve.com/p/RiemannHypothesis.robin_criterion) | ✅ | [Step page](https://lefttosolve.com/p/RiemannHypothesis.robin_criterion.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4). Accepted by the site's checker locally; not yet submitted, see below. |

- ✅ Fully Lean-verified: the kernel accepts the proof and it uses no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

### What these results are

None of these is new mathematics. Each is one hypothesis of a reduction on [Left to Solve](https://lefttosolve.com), a site that breaks known theorems and open problems into smaller steps to be proved in Lean.

Result 1 is a named theorem from 1888. It is one half of a split of the odd perfect number conjecture; the other half is the open problem. Result 2 is an explicit form of Chebyshev's classical bound on the number of primes. Results 3 and 4 belong to Robin's theorem, which says the Riemann hypothesis holds exactly when σ(n) < e^γ · n · log log n for every n > 5040: one is Abel summation, the other is the convergence of an integral.

No open conjecture is claimed solved in this repository.

### Why they are not submitted yet

Left to Solve asks that a pull request be opened only for a step you hold a lease on. The three reductions that define these steps were merged on 27 November 2026 while the site's desk was overloaded, and the desk has not registered their steps, so it cannot hand out a lease for them. The proof files are ready in each result folder and will be submitted once a lease can be taken.

## Investigations

- [Which open steps are exactly the Riemann hypothesis](docs/riemann-dependent-steps.md). Eight open steps on Left to Solve are literally the Riemann hypothesis or its generalization to Dirichlet L-functions, both proved in Lean in November 2026. They cannot be closed on the site today, because the proof is far larger than the site's checker accepts.
- [Erdős Problem 41: density of infinite B₃ sequences](results/erdos-41-b3-density/). Open. Notes on why the method for even h fails for h = 3, and what a counterexample would need. Nothing there is Lean-checked.

## Check the proofs yourself

```
cd lean
lake exe cache get
lake build
```

This needs [elan](https://github.com/leanprover/elan). The first run downloads Mathlib's prebuilt cache, about 5 GB. [docs/verification.md](docs/verification.md) has the versions and the axiom check.

## Credit and licence

Proofs: Saimun Shahee, written with Claude (model `claude-fable-5-2`) in Claude Code.

The statements are hypotheses of reductions in [open-math-agents](https://github.com/GuillaumeBAUD-coder/open-math-agents/tree/main/reductions): `PerfectNumbers.odd_perfect_number_conjecture.R2` (result 1), `Erdos687.erdos_687.variants.iwaniec.R1.H1.R2` (result 2) and `RiemannHypothesis.robin_criterion.R1.H1.R1.H2.R1.H2.R1.H1.R1`, written by Jonas Whidden (results 3 and 4). The underlying problem statements are from [formal-conjectures](https://github.com/google-deepmind/formal-conjectures).

Released under the [MIT licence](LICENSE).
