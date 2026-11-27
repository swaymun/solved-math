# Open steps that are exactly the Riemann hypothesis

On 20 November 2026 Levent Alpöge released a Lean proof of the Riemann hypothesis and of its generalization to Dirichlet L-functions. That raises a natural question for [Left to Solve](https://lefttosolve.com): which of its open problems become easy now?

This note records what was found on 27 November 2026, at open-math-agents commit `88b77588`.

## The steps

Left to Solve lets a contributor split a problem into hypotheses, called steps. Eight open steps are word for word one of the two theorems that are now proved.

Four are Mathlib's `RiemannHypothesis`:

| Step | Problem it belongs to |
| :--- | :--- |
| [`DensityHypothesis.density_hypothesis_zeta_zeros.R1.H1`](https://lefttosolve.com/p/DensityHypothesis.density_hypothesis_zeta_zeros.R1.H1) | Density hypothesis for the zeros of zeta |
| [`Erdos233.erdos_233.variants.upper_bound_unconditional.R1.H1`](https://lefttosolve.com/p/Erdos233.erdos_233.variants.upper_bound_unconditional.R1.H1) | Erdős 233, sum of squares of prime gaps, upper bound |
| [`Erdos462.erdos_462.R1.H1`](https://lefttosolve.com/p/Erdos462.erdos_462.R1.H1) | Erdős 462 |
| [`OeisA38098.conjecture1.R1.H1`](https://lefttosolve.com/p/OeisA38098.conjecture1.R1.H1) | A conjecture on OEIS A38098 |

Four are the generalized hypothesis for Dirichlet L-functions:

| Step | Problem it belongs to |
| :--- | :--- |
| [`Idoneal.idoneal_numbers_completeness.R1.H1`](https://lefttosolve.com/p/Idoneal.idoneal_numbers_completeness.R1.H1) | Completeness of Euler's list of 65 idoneal numbers |
| [`Erdos985.erdos_985.R1.H1`](https://lefttosolve.com/p/Erdos985.erdos_985.R1.H1) | Erdős 985 |
| [`Erdos985.erdos_985.R2.H2`](https://lefttosolve.com/p/Erdos985.erdos_985.R2.H2) | Erdős 985, second reduction |
| [`Erdos770.erdos_770.parts.iii.R2.H1`](https://lefttosolve.com/p/Erdos770.erdos_770.parts.iii.R2.H1) | Erdős 770, part iii |

The idoneal case is the closest to done. Its other three steps already have accepted proofs, so this one step is all that stands between the site and a formal proof that Euler's list is complete.

## Why they cannot be closed today

A step is closed by one Lean file that the site's checker compiles. The Riemann hypothesis proof does not fit.

| | Shortest public proof (`grh-compact` in lsernau/grh-lean) | Left to Solve checker |
| :--- | :--- | :--- |
| Size | about 113,000 lines in 800 files, 7.5 MB | one file of at most 512 KB |
| Time | one to two hours on 12 cores | 30 minutes |
| Memory | 24 GB | about 7 GB |
| Lean | 4.35.0 | 4.33.1 |
| Commands | uses `attribute` and similar | `attribute` is forbidden |

The statement `RiemannHypothesis.riemannHypothesis` in formal-conjectures cannot be used either. Its body is `sorry`, and the checker rejects any proof that depends on it.

## What would change this

If the checker could import the proof as a library, each of the eight steps would be a one-line proof. That is a decision for the site's maintainer.

## What is still worth doing

Several steps next to these are classical and do not need the Riemann hypothesis. For example `DensityHypothesis.density_hypothesis_zeta_zeros.R1.H2`, the bound N(T) ≤ C · T · log T for the number of zeros of zeta up to height T, is open and provable from Jensen's formula.
