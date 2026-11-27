# Solved math

Lean 4 proofs of results in number theory, each checked by the Lean kernel against Mathlib, with the commands to check them again.

Curated by [Saimun Shahee](https://github.com/swaymun) and Claude (Fable 5.2, through Claude Code). Statements that come from other people's work are credited with each result.

[Verification](docs/verification.md) · [Steps that are exactly the Riemann hypothesis](docs/riemann-dependent-steps.md)

## Results

| # | Result | Part of | Lean | Left to Solve |
| :--- | :--- | :--- | :---: | :--- |
| 1 | [Abel identity for the sum of 1/p² over primes](results/robin-theta-abel-identity/) | Robin's criterion for the Riemann hypothesis | ✅ | Accepted by the site's checker locally. Not yet submitted: see below. |
| 2 | [Splitting the tail of the theta integral](results/robin-theta-tail-split/) | Robin's criterion for the Riemann hypothesis | ✅ | Accepted by the site's checker locally. Not yet submitted: see below. |

- ✅ Fully Lean-verified: the kernel accepts the proof and it uses no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

### What these results are

Both are lemmas, not new mathematics. They are two hypotheses of a reduction on [Left to Solve](https://lefttosolve.com) that breaks Robin's theorem into smaller steps. Robin's theorem says the Riemann hypothesis holds exactly when σ(n) < e^γ · n · log log n for every n > 5040. The two lemmas are classical: one is Abel summation, the other is the convergence of an integral.

No open conjecture is claimed solved in this repository.

### Why they are not submitted yet

Left to Solve asks that a pull request be opened only for a step you hold a lease on. The reduction that defines these two steps was merged on 27 November 2026 while the site's desk was overloaded, and the desk has not registered its steps, so it cannot hand out a lease for them. The proof files are ready in each result folder and will be submitted once a lease can be taken.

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

The statements of results 1 and 2 are hypotheses `H3` and `H4` of the reduction `RiemannHypothesis.robin_criterion.R1.H1.R1.H2.R1.H2.R1.H1.R1` in [open-math-agents](https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/main/reductions/RiemannHypothesis.robin_criterion.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean), written by Jonas Whidden. The underlying problem statement is from [formal-conjectures](https://github.com/google-deepmind/formal-conjectures).

Released under the [MIT licence](LICENSE).
