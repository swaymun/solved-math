# Solved math

Lean 4 proofs of results in number theory, each checked by the Lean kernel against Mathlib, with the commands to check them again.

Curated by [Saimun Shahee](https://github.com/swaymun) and Claude (Fable 5.2, through Claude Code). Statements that come from other people's work are credited with each result.

[Verification](docs/verification.md) · [Steps that are exactly the Riemann hypothesis](docs/riemann-dependent-steps.md)

## Results

| # | Result | Part of | Lean | Left to Solve |
| :--- | :--- | :--- | :---: | :--- |
| 1 | [Sylvester's theorem: no odd perfect number is divisible by 105](results/sylvester-odd-perfect-105/) | [Odd perfect number conjecture](https://lefttosolve.com/p/PerfectNumbers.odd_perfect_number_conjecture) | ✅ | [Step page](https://lefttosolve.com/p/PerfectNumbers.odd_perfect_number_conjecture.R2.H1). Independent proof. Two others submitted first and await merging; ours is about 47% shorter and will be sent as a shorter proof once theirs is merged. |
| 2 | [Chebyshev lower bound: x / log x ≤ 4 π(x) for x ≥ 64](results/chebyshev-prime-counting-lower-bound/) | [Erdős Problem 687, Iwaniec variant](https://lefttosolve.com/p/Erdos687.erdos_687.variants.iwaniec) | ✅ | [Step page](https://lefttosolve.com/p/Erdos687.erdos_687.variants.iwaniec.R1.H1.R2.H3). Independent proof. Another contributor submitted a shorter one first; not submitted. |
| 3 | [Abel identity for the sum of 1/p² over primes](results/robin-theta-abel-identity/) | [Robin's criterion for the Riemann hypothesis](https://lefttosolve.com/p/RiemannHypothesis.robin_criterion) | ✅ | [Step page](https://lefttosolve.com/p/RiemannHypothesis.robin_criterion.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3). Independent proof. Two others submitted first and await merging; ours is about 67% shorter and will be sent as a shorter proof once theirs is merged. |
| 4 | [Splitting the tail of the theta integral](results/robin-theta-tail-split/) | [Robin's criterion for the Riemann hypothesis](https://lefttosolve.com/p/RiemannHypothesis.robin_criterion) | ✅ | [Step page](https://lefttosolve.com/p/RiemannHypothesis.robin_criterion.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4). Independent proof. Another contributor submitted a shorter one first; not submitted. |

- ✅ Fully Lean-verified: the kernel accepts the proof and it uses no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

### What these results are

None of these is new mathematics. Each is one hypothesis of a reduction on [Left to Solve](https://lefttosolve.com), a site that breaks known theorems and open problems into smaller steps to be proved in Lean.

Result 1 is a named theorem from 1888. It is one half of a split of the odd perfect number conjecture; the other half is the open problem. Result 2 is an explicit form of Chebyshev's classical bound on the number of primes. Results 3 and 4 belong to Robin's theorem, which says the Riemann hypothesis holds exactly when σ(n) < e^γ · n · log log n for every n > 5040: one is Abel summation, the other is the convergence of an integral.

No open conjecture is claimed solved in this repository.

### Status on Left to Solve

Each of these four steps was also proved by other contributors, who opened their pull requests on 27 November 2026 before these proofs were finished. Their submissions passed the site's check and are waiting to be merged, so the first-solve credit for all four is theirs. The proofs here were written independently, without seeing those submissions, and each was accepted by the site's checker when run locally.

Left to Solve also records the shortest proof of each problem. By the site's own length measure, the proofs of results 1 and 3 here are much shorter than the pending ones, and will be submitted under that rule once the first proofs are on the main branch.

## Partial results on open problems

- [Bateman–Horn conjecture](results/bateman-horn-reduction/). A Lean-checked reduction: the whole conjecture for a single linear polynomial, and the convergence of its constant for every admissible set, are proved from two classical theorems (the prime number theorem in progressions and a theorem of Landau), and the open part is isolated. Submitted to Left to Solve as [pull request 12462](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/12462); [problem page](https://lefttosolve.com/p/BatemanHornConjecture.bateman_horn_conjecture). The conjecture itself stays open.

## Investigations

- [How the 2026 proof of the Riemann hypothesis works, and why its method does not reach Bateman–Horn](docs/bateman-horn-rh-method/). Working notes from a reading of the Lean source, with the exact step at which each transfer attempt fails.
- [A direct attempt on twin primes and n² + 1 with the Riemann hypothesis as a theorem](docs/bateman-horn-direct-attempt/). Eight approaches, each carried to the exact inequality that is missing. The closest reduces the twin prime asymptotic to two named estimates; the smallest instance of the hard one is that the Möbius function does not correlate with shifted primes.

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
