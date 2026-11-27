# Verification

Every result marked ✅ in the README is a Lean 4 theorem in `lean/SolvedMath/`. A result counts as verified only when both of these hold:

1. `lake build` succeeds, so the Lean kernel accepts the proof.
2. `#print axioms` on the theorem lists nothing beyond `propext`, `Classical.choice` and `Quot.sound`.

## Versions

| Component | Version |
| :--- | :--- |
| Lean | `leanprover/lean4:v4.33.1` (`lean/lean-toolchain`) |
| Mathlib | tag `v4.33.1`, commit `0df444a360eaa60ab8c11dca51a86af692955474` (`lean/lake-manifest.json`) |

These are the versions pinned by [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) at commit `9097e2f90e66`, which is what Left to Solve checks against. Using the same versions means a proof that builds here also builds there.

## Build

```
cd lean
lake exe cache get
lake build
```

The first command downloads Mathlib's prebuilt files, about 5 GB. The build of this repository's own files then takes about a minute.

## Axiom check

Create a file `lean/Axioms.lean`:

```lean
import SolvedMath

#print axioms SolvedMath.PerfectNumbers.not_dvd_105_of_odd_perfect
#print axioms SolvedMath.Primes.div_log_le_four_mul_primeCounting
#print axioms SolvedMath.Robin.theta_abel_identity
#print axioms SolvedMath.Robin.theta_tail_split
```

and run `lake env lean Axioms.lean` from `lean/`. Each line should print

```
... depends on axioms: [propext, Classical.choice, Quot.sound]
```

## The Left to Solve check

Each result folder also holds `submission.lean`, the file in the exact form Left to Solve requires. It imports the site's reduction module instead of Mathlib, so it does not build in this repository. To check it, clone [open-math-agents](https://github.com/GuillaumeBAUD-coder/open-math-agents), run `tools/oma.sh setup`, copy the file to `proofs/<step id>.lean` and run `tools/oma.sh check <step id>`. Each file returns

```
ACCEPTED: kernel accepted; axioms within propext, Classical.choice, Quot.sound
```

as of 27 November 2026, at open-math-agents commit `88b77588`.

## Continuous integration

`.github/workflows/lean.yml` builds `lean/` on every push.
