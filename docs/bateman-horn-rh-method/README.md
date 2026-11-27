# Bateman–Horn via the November 2026 GRH proof: method-transfer attempt

> Working notes, written by Claude (`claude-fable-5-2`) from a reading of the Lean source of the proof. The proof was read, not rebuilt, and no mathematician has checked these notes. They may contain errors.

Date: 2026-11-27. Source read: `grh-src/repo/grh` (shorter edition, commit `72fead1`), the author's
note `https://alpo.ge/remark.pdf`, and R. Zhang's preliminary note (IHES, 22 Nov 2026, pp. 1–12).
Nothing was built; the Lean proof was read, not re-checked. A grep of `grh/src` finds no `sorry`,
no `axiom`/`opaque`/`unsafe` declarations and no `native_decide`.

**Verdict: no case of Bateman–Horn was proved.** Each transfer attempt fails at a step that is
identified below.

Scripts in this folder (all `python3 -I`): `n1_remainder.py`, `n2_twin.py`, `n3_unit_root.py`.

---

## 1. The mechanism of the proof

### 1.1 What is bounded

Fix `q₀` (a multiple of 18480) and a prime `d ≡ q₀/2 − 1 (mod q₀)`; `K = ℚ(√−d)`, `χ_K = (·/d)`.

    λ(n)  = Λ(n)(1 − χ_K(n))  if n ≡ 1 (mod q₀),  else 0            (≥ 0)
    R_q(x) = Σ_{n ≤ x} λ(n)(1/n − 1/x) − log x / φ(q) − c_q

(`New.lambdaKResidueClass`, `New.primeRemainder`, `New/Reduction/Zeros/PrimeError.lean`).
The whole automorphic part of the proof produces one inequality, **one-sided**:

    R_{q₀}(x) ≤ x^(−1/2+ε)   for all large x
    (`New.eventually_primeRemainder_le_rpow`, `New/Reduction/OneSidedBound.lean`).

It says: inert-in-K prime powers `≡ 1 mod q₀` are not more numerous than expected, in a first-order
Riesz mean, to square-root accuracy. `n1_remainder.py` confirms my reading of the definition
(q₀ = 18480, d = 9239: `√x · (R(x) − R(4·10¹⁰))` stays between −0.01 and 0.25 for 10⁵ ≤ x ≤ 3·10¹⁰).

### 1.2 From the one-sided bound to zeros (classical)

* `New.isPolar_primeRemainder`: `∫₀^∞ R_q(e^v) e^{(1−s)v} dv` is meromorphic with simple poles of
  residue `(n(s) − n′(s)) / (φ(q) s(1−s))`, `n` = total order of zeros of `L(s,ψ)`, ψ mod q, and
  `n′` the same for the twists `ψχ_K`.
* `New.exists_entireL_quadTwist_ne_zero` (`Lib/Analytic/QuadraticTwist.lean`): a zero-density count
  for real twists (Pólya–Vinogradov) gives a prime `d` in the class with `n′ = 0` in any given box.
* `New.IsPolar.landau` (`Lib/Analytic/Landau.lean`): a function bounded above by `e^{(β−1)v}` whose
  transform has residues of non-negative real part on the real axis has no pole in `re s > β`.
* `New.LFunction_ne_zero_of_primeRemainder_le` (`Zeros/Criterion.lean`), then `New.grh`.

The Landau step uses the sign of the residues at real points and the one-sidedness of the bound.
(The original 17M-line version reportedly bounds only on
intervals `[Y, Y^{3/2}]` and uses a Turán-type step; the shorter edition has only Landau's lemma.
"Turán" does not occur in `grh/`.)

### 1.3 Where the one-sided bound comes from (the engine)

Gelfond–Schnirelman/Stepanov/Bost scheme: one lattice quantity is bounded from both sides
(`New.star_inequality`, `New/Reduction/MainInequality.lean`):

    mainAmount ≤ (covolume + 2·index)/dim ≤ mainAmount − (n/dim)·m·rem + errors.

* **Objects.** `E = K(ζ_{q₁})`, `q₁ = q₀T`, `T ≈ x¹¹` (`Data/FieldsAndPlaces.lean`); `E` is abelian
  over ℚ and its infinite places are the group `(ℤ/q₁)ˣ`. Algebraic modular forms on totally
  definite unitary groups over `E⁺`; a chain of `m ∈ [√x, 2√x]` theta lifts
  `U(X₀) → … → U(X_m)` (`D.compositeLift`, `D.lowerChain`); a Poincaré map from source forms on
  `X₀` to target forms on `Y₀`; the seesaw identity `D.seesaw_identity` equates the two routes.
* **Divisibility = where primes enter.** For a CM lattice and a prime `p` *not split in K*, the
  Frobenius congruence `θ(π_p z)/θ(z)^{q_p} ≡ 1 mod π_p`
  (`New.CMLattice.exists_rescale_theta_eq_pow_mul_one_add_smul`,
  `Derivatives/FormalGroup/FrobeniusCongruence.lean`) makes Taylor coefficients (jets) of theta
  functions divisible: order-`y` jet at the place `τ` gains
  `s_p(y,τ) = Σ_{e odd} (y/p^e − κ(−p^e τ))₊` (`D.localPrimeSum`, `UpperBound/Size/ShortColumns.lean`;
  count in `Derivatives/Divisibility/Count.lean`). "None if p splits". The author's note states it
  as: `D^p ≡ 0` on a CM curve for `p` inert, so `D^a θ(0)/Ω^a` is divisible by `p^{a/p + a/p³ + …}`.
  Each lift repeats the gain: the chain is divisible by
  `gain(p) = m(Σ_{τ∈Φ_a} s_p(a,τ) + k·F(p))` up to small losses (`D.gain`,
  `D.exists_err_gaugeLe_compositeLift`). This is the integer substitute for multiplicity.
* **Residue classes.** The partner of the place `τ` under `p^e` is `−p^e·τ ∈ (ℤ/q₁)ˣ`. Weights are
  `κ = b` on a Behrend-sparse set `Φ_b` of places `≡ −1 mod q₀` and `a/x₁` elsewhere; source forms
  have order `a = xb` at all places `≡ 1 mod q₀` (`Φ_a`). `D.card_filter_mem_bPlaces`: the number of
  `τ ∈ Φ_a` with `−nτ ∈ Φ_b` is `#Φ_b` if `n ≡ 1 mod q₀` and `0` otherwise. Hence
  `D.totalRemainder_eq`: `rem = a(#Φ_b (R_{q₀}(x) − R_{q₀}(x₁)) + #Φ_a R₁(x₁))`. The cut-off is
  `x = a/b`; `x₁ = exp(x^{ε/6})` is handled by the prime number theorem.
* **Upper bound (Theorems A, B).** `D.span_short_integralRamified_eq_top`,
  `D.indexLe_normalizedPoincare`, `D.enough_forms` (`Reduction/ShortAndEnough.lean`): dividing by the
  guaranteed divisibility `c_B = ∏ ℓ^{−g_ℓ}` gives integral forms whose lifts have log-norm
  `≤ mainAmount − m·rem + f a log⁴b`, and few translates span `(1 − 4/b²)` of the target (a
  Petersson-type second moment / relative trace formula).
* **Lower bound (Theorem C).** `D.integral_forms_long` (`Determinant/Twist/LongForms.lean`) from
  `TwistedLattice.covolume_add_index_nonneg` ("a twist for each prime") and the product formula
  `HeightLe.nonneg_of_one` (`Reduction/Lattices/Heights.lean`). The determinant `Z(ξ) = det(Θ_ξ*Θ_ξ)`
  enters only through the ratio `Z(1)/Z(ξ_ι)`, which Rallis/Siegel–Weil-type identities express by
  ratios of Hecke `L`-values at integers; their heights are bounded algebraically
  (`OneLift/LiftVolumeHeight.lean`, Selmer-group bounds in `New/Congruences`), not through zeros.
* **Engine of positivity/rigidity.** Injectivity of the lifts (a Gram determinant is non-zero) and
  the product formula `Σ_v log‖Z‖_v = 0`. `mainAmount` occurs on both sides and cancels; the unknown
  prime sum at the cut-off `x` survives with coefficient `m`.
* **Accuracy.** `Data.primeRemainder_le`: `R_{q₀}(x) ≤ φ(q₀) log⁶b / m + (PNT terms)`. The second
  error is, in my reading of the docstrings, the level: the loss allowed at the level prime `N` is
  `2mfb` (`D.allowedLoss`) and `log N ≍ m log b`, so the cost is `≍ m² f b log b` against a budget
  `f·a·log³b = f·x·b·log³b`. Errors `x/m` and `m` balance at `m ≍ √x` (Zhang's note says the same).
  Square-root accuracy is the ceiling of the engine, not a choice.

### 1.4 Where the arithmetic of ℚ / Dirichlet characters is used

1. `E/ℚ` is abelian (cyclotomic over `K`), so "Frobenius at p acting on the CM type" is
   multiplication by `−p^e` on `(ℤ/q₁)ˣ`, and summing over a coset of places produces the indicator
   of a residue class (`D.card_filter_mem_bPlaces`).
2. Orthogonality of Dirichlet characters turns `Σ λ(n) n^{−s}` into
   `(1/φ(q)) Σ_ψ (L′/L(s,ψχ_K) − L′/L(s,ψ)) + …` (`New.LSeries_lambdaKResidueClass_eq_add_logDerivMean`).
3. The detector is supersingularity: only primes with `χ_K(p) ≠ 1` count.
4. Uniformity in `q₀`: the data exist only when `log log b ≥ 10¹²·P.constantBound` and
   `constantBound ≥ q₀ + 2d + 6` (`Data/AdmissibleData.lean`), i.e. `q₀ ≪ ε log x`. All uniformity in
   the modulus comes afterwards, from GRH itself by the classical explicit formula.

**Consequence.** The engine's inequality is implied by GRH for the `L(s,ψ)`, `L(s,ψχ_K)`
(under GRH `|R_q(x)| ≤ C_q x^{−1/2}`, since `Σ 1/|ρ(1−ρ)| < ∞`). So the engine yields GRH for
Dirichlet characters and no information beyond it: nothing about the vertical distribution of zeros,
nothing beyond square-root accuracy.

---

## 2. Transfer attempts

### Attempt A. Run the engine with a Bateman–Horn set as the test function

*Set-up.* Keep everything but replace the place pattern: let `A` be the set of places carrying the
long order `a` and `B` the set of weight `b`. Repeating `sum_aPlaces_primeSum` with general `A, B`
gives (optimistically assuming Theorems A–C survive; the repository proves them only for `A` = the
full coset `1 mod q₀` and `B` Behrend-sparse in the coset `−1`):

    Σ_n Λ_K(n) · r(n) · [(1/n − 1/x₁)₊ − (1/n − 1/x)₊]  ≥  (#A·#B/f)·log(x₁/x) − f·log⁵b/m,
    r(n) = #{τ ∈ A : −nτ ∈ B},      f = φ(q₁).                                         (A1)

So the most general output is a **linear** statistic of the prime measure `Σ Λ_K(n) δ_n` against a
function `r = 1_{A⁻¹} * 1_B` on the Galois group `(ℤ/q₁)ˣ`.

*Step A2 (signal against noise).* The error `f log⁵b/m` is proportional to the number `f` of all
places, the signal to `#A·#B/f`. (A1) is non-vacuous only if
`δ_A δ_B ≥ x^{−1/2+ε}` (densities in the group).

*Step A3 (twin primes).* `q₁ ≈ x¹¹ > x`, so a residue mod `q₁` identifies an integer `n ≤ x`, and one
could take `B = −S·A` with `S = {n ≤ x : n+2 prime}`. Then:
  - with `A` a single place, `r = 1_S` on `[1,x]`, but `δ_Aδ_B ≈ x/q₁² ≈ x^{−21}`: vacuous by A2;
  - with `A` a subgroup of index `≥ x` (needed to separate integers `≤ x`), `δ_Aδ_B ≤ x^{−1}`: vacuous;
  - (A1) also contains all primes `n ∈ (x, x₁]` in the tagged classes mod `q₁`, with main term
    known only for `n > q₁²` even under GRH; the count on `[1,x]` cannot be isolated.
  **First failing step:** A2. The inequality is linear in the primes and its error is `f/m`; a
  correlation `Σ Λ(n)Λ(n+2)` is quadratic, and encoding one factor in the place pattern costs a
  density factor `x^{−1}` or worse against an allowance of `x^{−1/2}`.

*Step A4 (no Landau step).* Even a one-sided bound for `Σ_{n≤x} Λ(n)Λ(n+2)` would not give the
asymptotic: `IsPolar.landau` needs a meromorphic transform with residues of known sign. No
continuation of `Σ Λ(n)Λ(n+2) n^{−s}` to `re s < 1` is known.

*Obstruction A (precise).* The product formula gives `Σ_p v_p(Z) log p = −Σ_σ log|σZ|`, and in this
proof the bounds on `v_p` depend on `p` only through the decomposition group of `p` in `Gal(E/ℚ)`,
`E` CM, and through `p/x`. "`p+2` is prime" is not such a condition.

### Attempt B. n² + 1 inside the engine

*Reformulation (exact).* For `E₀ : y² = x³ − x` and a prime `p = a² + b²`, `a` odd, `a_p(E₀) = ±2a`.
Hence

    p = n² + 1  ⟺  a_p(E₀) = ±2  ⟺  C(2k,k)² ≡ 4 (mod p),  p = 4k+1.

(`n3_unit_root.py` part 1: 3018 primes below 60000, 40 of the form n²+1, 0 mismatches.) This is the
Lang–Trotter fixed-trace problem for a CM curve.

*The detector in the same language.* For the invariant derivation `D` on the formal group,
`D^p ≡ A_p·D (mod p)` with `A_p ≡ ±a_p` the Hasse invariant (p-curvature). `n3_unit_root.py` part 2
verifies this as power series mod p for p = 3,…,41 on the lemniscate model
(`A_5 = −2, A_17 = 2, A_37 = −2; A_13 = 6; A_p = 0` for `p ≡ 3 mod 4`). The proof uses the case
`A_p = 0`: then `D^a ≡ 0 mod p^{⌊a/p⌋+…}` for **every** inert `p` at once, with one operator `D^a`.

*Attempted transfer.* At `p = n²+1`: `D^p ≡ ±2D`, so
`D^a ≡ (±2)^{⌊a/p⌋} D^{a−(p−1)⌊a/p⌋} (mod p)` — a unit multiple of a lower jet; no divisibility of
`D^aθ(0)` is forced. Divisibility holds for `(D^p ∓ 2D)^j`, an operator that depends on `p`. A
single operator in `(p, D^p − 2D)^{j_p}` for all `p ≤ a` exists by CRT, but the only construction I
have has coefficients of logarithmic height up to `Σ_{p≤a} j_p log p ≈ a log a`, while the total
gain the density-zero set `{a_p = ±2}` can supply is `Σ (a/p) log p = O(a)`. The product-formula
inequality is then vacuous. A lift of height `o(a)` would be needed; I do not know one and did not
prove that none exists.
**First failing step:** the divisibility input (`Derivatives/FormalGroup/FrobeniusCongruence.lean`,
`Exponent.lean`) is proved, and is only true, for non-split `p`. At split primes the information
about the trace sits in a p-adic *unit* (the unit root), not in a valuation.

*Second, independent failure (accuracy).* Suppose a p-uniform detector of `a_p = ±2` existed. The
engine controls `Σ Λ(n)w(n)(1/n − 1/x)` to relative accuracy `x^{−1/2+6ε}` (§1.3). The n²+1 primes
beyond `x` have total weight `Σ_{p=n²+1>x} log p / p ≍ x^{−1/2}`. The whole signal is at or below
the error. An asymptotic for `#{n ≤ N : n²+1 prime} ~ C·N/log N` needs accuracy `o(x^{−1/2}/log x)`,
`x = N²`, beyond the ceiling `max(x/m, m) ≥ √x`.

*Obstruction B (precise).* (i) find an algebraic integer, defined uniformly in `p`, whose 𝔭-adic
valuation is `≳ a/p` exactly when `a_p(E₀) ≡ ±2 mod p`; (ii) beat square-root accuracy. Both are
needed; neither is supplied.

### Attempt C. Hecke characters of ℚ(i)

*What is proved.* Only Dirichlet `L`-functions (`Statements.lean`). The author's note expects the
"Extended Riemann Hypothesis" later; nothing on Grössencharacters.

*Finite-order characters.* **Lemma.** Let `E` be a CM field, Galois over ℚ, containing an imaginary
quadratic field `K`. (a) If `E/K` is abelian then `E/ℚ` is abelian. (b) No irreducible 2-dimensional
representation `Ind_K^ℚ ψ` (ψ ≠ ψ^c) factors through `Gal(E/ℚ)`.
*Proof.* Complex conjugation `c` is central in `Gal(E/ℚ)` because `E` is CM. (a) `Gal(E/ℚ) = H ∪ cH`
with `H = Gal(E/K)` abelian and `c` central, hence abelian. (b) An irreducible representation sends
the central `c` to `±1`, but `Ind_K^ℚ ψ(c)` has trace 0. ∎
So the detector "Frobenius acting on the CM type of `E`" reaches, among Hecke characters of ℚ(i),
exactly those of the form `χ∘N` — Dirichlet characters again. This step uses that all objects
(definite unitary groups, CM theta functions, Chowla–Selberg periods) live over CM fields.

*Infinite-order characters `λ^k(α) = (α/|α|)^{4k}`.* They weight a split prime by its angle. The
engine's gain at a split prime is zero, and by Attempt B the angle (equivalently the trace) is
invisible to valuations. **First failing step:** same as B(i).

*If GRH for all `L(s, λ^k χ)` were available* (uniformly in `k`): for norms `≍ Y`, the strip
`0 < b ≤ B` is a sector of width `B/√Y`; a smoothed sector with frequencies `|k| ≤ √Y·Y^ε/B` gives

    #{p = a²+b² ≤ Y, 0 < b ≤ B} = (main ≍ B√Y/log Y) + O(√Y log³Y).

This yields primes `a² + b²` with `b ≤ (log p)^C` (Ankeny 1952 and Kubilius: `b ≪ log p` under that
hypothesis; unconditional record `b ≤ p^{0.119}`, Harman–Lewis), and Bateman–Horn for `a² + b²`
**on average over `b ≤ (log Y)^C`**. Gap to n²+1: `B = 1` has main term `√Y/log Y` against an error
that is `Ω(√Y)` for each single `L`-function. One needs cancellation across the ≈ `√Y` frequencies
`k` and the zeros jointly (a family/pair-correlation statement), which no Riemann hypothesis gives.

### Attempt D. Twin primes from GRH for Dirichlet L-functions (taken as a theorem)

*Derivation.* `Λ_R(n) = Σ_{d|n, d≤R} μ(d) log(R/d)`, `R = N^{1/2−ε}`. With
`ψ(x; d, a) = x/φ(d) + O(√x log²x)` for every `d` (GRH):

    Σ_{n≤N} Λ(n)Λ_R(n+2) = 𝔖N + o(N),  Σ Λ_R(n)Λ(n+2) = 𝔖N + o(N),  Σ Λ_R(n)Λ_R(n+2) = 𝔖N + o(N),
    ⟹  Σ_{n≤N} Λ(n)Λ(n+2) = 𝔖N + Rem + o(N),   Rem = Σ (Λ−Λ_R)(n)(Λ−Λ_R)(n+2),  𝔖 = 2C₂.

(Bombieri–Vinogradov already gives these three; GRH adds nothing at this step.)
`n2_twin.py`, N = 2²¹: the three accessible correlations are 1.004·𝔖N at `R = √N`; `Rem = 0.007·𝔖N`;
the only general bound (Cauchy–Schwarz) is `4.3·𝔖N` (it is `≍ N log(N/R)`).
**First failing step:** `Rem`. Equivalently, in `Σ ΛΛ = −Σ_d μ(d) log d · ψ(N; d, 2)` the range
`d > √N` becomes, with `e = (p+2)/d < √N`,

    Σ_{e<√N} Σ_{p ≤ N, p ≡ −2 (e)} μ((p+2)/e) log((p+2)/e),

a Möbius function of the cofactor along a progression. GRH controls progressions with smooth
cofactor weights only.

*Circle method.* Same numbers (`n2_twin.py` part C): major arcs `q ≤ 100` give `1.0000·𝔖N`; the
minor arcs contribute `0.011·𝔖N` in truth but carry `L²` mass `5.9·𝔖N`. With two factors of `S(α)`
the `L²` mass is all there is; GRH's pointwise bound `S(α) ≪ N^{3/4+ε}` (observed exponent 0.70–0.88)
cannot be used.

*Obstruction D (precise).* Twin primes ⟺ `Rem = o(N)` ⟺ `∫_𝔪 |S(α)|² e(−2α) dα = o(N)`. Both are
statements about correlations among zeros (off-diagonal terms `Σ_{ρ,ρ′} N^{ρ+ρ̄′}…`), not about their
real parts.

### Attempt E. Parity, level of distribution, minor arcs

* **Parity.** Not broken. The proof is not a sieve and yields no bilinear (type II) sum for
  `{p+2}` or `{n²+1}`; its only arithmetic output is linear (Obstruction A). The function-field
  parity-breaker (Pellet's `μ(f) = (−1)^{deg f} χ(disc f)` plus `d(g^p)/dT = 0`) has no counterpart:
  `D^p ≡ 0` here is a statement about functions on a CM abelian variety at supersingular `p`, and
  gives no formula for `μ(n)`.
* **Level of distribution.** The engine directly gives moduli `q₀ ≪ log x` (§1.4); GRH then gives
  level 1/2 for every modulus individually (Bombieri–Vinogradov without averaging). Nothing beyond
  1/2: for `q > √x` the bound `R_q(x) ≤ x^{−1/2+ε}` is weaker than Brun–Titchmarsh relative to the
  main term `log x/φ(q)`, and `m ≍ √x` is the ceiling.
* **Minor arcs.** Only `S(α) ≪ N^{3/4+ε}` (from GRH), useless for a binary problem (Attempt D).

### Attempt F. Cross-check in the model the proof imitates

Over `F_q[T]` the Riemann hypothesis (Weil; Stepanov's proof is the template here) and all its
generalisations (Deligne) have long been theorems. Bateman–Horn for fixed `q` did not follow: twin
primes and the quadratic case came only in 2022 (Sawin–Shusterman, for `q` large in terms of `p`,
e.g. `q > 2^{1032} e² p⁴` in the quadratic paper), using a characteristic-`p` Möbius identity and
level of distribution beyond 1/2 from sheaf-theoretic bounds in families. A perfect transfer of
"Stepanov ⟹ RH" therefore lands exactly where function fields stood before 2022.

---

## 3. What becomes available (weaker than Bateman–Horn)

Nothing new comes from the *method* beyond GRH for Dirichlet characters. If the Lean proof stands,
classical conditional theorems become unconditional. Relevant here:

1. **Prime pairs for almost all shifts.** For every `δ, ε > 0`, all even `h ≤ X` outside a set of
   size `O(X^{1/2+2δ+ε})` satisfy `Σ_{n≤X} Λ(n)Λ(n+h) = 𝔖(h)X(1 + O(X^{−δ}))`
   (Hardy–Littlewood 1924 argument: `Σ_h |r(h) − m(h)|² ≪ sup_𝔪|S|²·∫|S|² ≪ X^{5/2+ε}`; the
   Goldbach form `E(X) ≪ X^{1/2} log³X` is Goldston 1992; unconditional record `X^{0.72}`, Pintz).
   It says nothing for a fixed `h`, so it is not a case of the formal statement.
   Confidence in the implication: high (classical; I re-derived only the `L²` step).
2. **Level 1/2 pointwise**: `ψ(x; q, a) = x/φ(q) + O(√x log²x)` for all `q`. Sieve bounds for twin
   primes and n²+1 are unchanged (upper bound constant 4 for twins needs only Bombieri–Vinogradov).
   Confidence: certain as an implication.
3. Not available: Ankeny-type results (`b ≪ log p`), which need Grössencharacter `L`-functions.

My confidence that GRH itself is established: not assessed here beyond the grep above and the
repository's own statement that independent kernel checkers accepted it and that no mathematician
has read the proof through.

## 4. Next step

No step from this method leads to a case of Bateman–Horn. The one well-posed question it raises is
Obstruction B(i): turn `D^p ≡ a_p D (mod p)` into divisibility of a p-uniform period for a fixed
non-zero trace. I showed it fails for jets of one theta function; a positive answer would still
leave B(ii). The productive use of the result is on-average Bateman–Horn (item 3.1, and
`n² + k` for almost all `k` in short ranges, where the inputs are primes in progressions and short
intervals); I have not derived a precise new statement of the second kind.

## Sources

* Repository `grh/` (files and theorem names as cited).
* L. Alpöge, note, https://alpo.ge/remark.pdf
* R. Zhang, *A preliminary note on Alpöge's proposed proof of GRH*, https://www.ihes.fr/~rzhang/files/GRH%20note.pdf
* Baier–Zhao, *On primes in quadratic progressions*, https://arxiv.org/pdf/math/0701577 (for Ankeny, Kubilius, Harman–Lewis)
* Sawin–Shusterman, https://annals.math.princeton.edu/2022/196-2/p01
* Pintz, https://arxiv.org/abs/1804.09084v2 ; Bhowmik–Halupczok survey, https://arxiv.org/pdf/1809.06920v1
