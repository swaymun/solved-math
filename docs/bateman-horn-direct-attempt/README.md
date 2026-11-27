# Direct attempt on Bateman–Horn (twin primes, n²+1) with GRH as a theorem

> Working notes, written by Claude (`claude-fable-5-2`). No open case of the conjecture is proved here. The intermediate propositions are conditional reductions of a known kind; they have not been checked by a mathematician or formalized, and may contain errors.

**Outcome: no open case is proved.** Every route below ends in a precisely stated inequality that
does not follow from GRH. What does hold is recorded as Propositions A, A′, B, S, C, N with proofs.

Standing hypothesis: RH and GRH for every Dirichlet L-function, uniform in the modulus, in the
form `ψ(y,χ) = δ_χ y + O(y^{1/2} log²(qy))`, hence `ψ(y;q,a) = y/φ(q) + E(y;q,a)`,
`E ≪ y^{1/2} log² y` for `(a,q)=1`, `q ≤ y`.

Notation. `ψ₂(x;h) = Σ_{n≤x} Λ(n)Λ(n+h)`, `ψ₂(x) = ψ₂(x;2)`, `𝔖 = 𝔖(2) = 2C₂ = 1.3203236…`,
`c_q(n)` the Ramanujan sum, `S(α) = Σ_{n≤x} Λ(n)e(nα)`. Target (Lean file): `ψ₂(x) ~ 𝔖x`
(equivalent by partial summation to the count `~ 2C₂ x/log²x`) and `Σ_{n≤y} Λ(n²+1) ~ C y`,
`C = Π_p (1-ρ(p)/p)/(1-1/p) = 1.3728134…`.

Scripts (all `python3 -I`, a few seconds each): `twin_checks.py`, `flat_checks.py`,
`selberg_checks.py`, `n2p1_checks.py`. Numbers quoted are for `N = 2·10⁶` (`Y = 3·10⁵` for n²+1).

---

## 1. Circle method: what GRH gives on the major arcs

**Pointwise.** For `α = a/q + β`, `(a,q)=1`, GRH and partial summation give

    S(a/q+β) = (μ(q)/φ(q)) T(β) + O( (qx)^{1/2} (1+|β|x) log² x ),   T(β)=Σ_{n≤x} e(nβ).

With `𝔐(P) = {|α−a/q| ≤ P/(qx), q ≤ P}`:

    ∫_{𝔐(P)} |S|² e(2α) dα = 𝔖x + O( (x/P) log P + P^{3/2} x^{1/2} log² x + P³ log⁵ x ),

so the pointwise major arcs reach `P = x^{1/3−ε}` (unconditionally only `P = (log x)^A`).
Measure of `𝔐(P)` is `≍ P²/x`.

**In mean square (the right way to use GRH).** Put

    Λ_Q(n) = Σ_{q≤Q} μ(q) c_q(n)/φ(q) = Σ_{d|n, d≤Q} g_Q(d),   g_Q(d) = dμ(d) Σ_{q≤Q, d|q} μ(q)²/φ(q),
    Λ♭ = Λ − Λ_Q,    B_Q(x) = Σ_{n≤x} Λ♭(n) Λ♭(n+2).

**Proposition A (GRH).** For `1 ≤ Q ≤ x^{1/2}`,

    ψ₂(x) = 𝔖x + B_Q(x) + O( x/Q + Q x^{1/2} log³ x ),
    Σ_{n≤x} Λ♭(n)² = x log x − x − x L(Q) + O(Q x^{1/2} log³ x),   L(Q)=Σ_{q≤Q} μ(q)²/φ(q) = log Q + O(1).

*Proof.* (i) `Σ_{n≤x} c_q(n)Λ(n+2) = Σ_{b mod q} c_q(b−2)(ψ(x+2;q,b) − log2·1_{b≡2})`. For `(b,q)=1`
insert `ψ = (x+2)/φ(q) + E`; `Σ_{(b,q)=1} c_q(b−2) = Σ_a* e(−2a/q) c_q(a) = μ(q)c_q(2)`, and for
squarefree `q`, `Σ_{b mod q}|c_q(b)| = Σ_b φ((b,q)) = 2^{ω(q)}φ(q)`. Classes with `(b,q)>1` carry only
prime powers `p^k`, `p|q`; since `|c_q(m)| ≤ (q,m)` and `Σ_{q≤Q}(q,m)/φ(q) ≪ τ(m) log Q`, they contribute
`O(Q x^ε)`. Hence

    Σ_{n≤x} Λ_Q(n)Λ(n+2) = x Σ_{q≤Q} μ(q)² c_q(2)/φ(q)² + O(Σ_{q≤Q} 2^{ω(q)} x^{1/2} log² x) = 𝔖x + O(x/Q + Q x^{1/2} log³ x),

using `|c_q(2)| = 1` for squarefree `q` and `Σ_{q>Q} φ(q)^{-2} ≪ 1/Q`. The same holds for `Σ Λ(n)Λ_Q(n+2)`.
(ii) Unconditionally, `Σ_{n≤x} Λ_Q(n)Λ_Q(n+2) = Σ_{q,q'} μ(q)μ(q')/(φ(q)φ(q')) Σ*_{a,a'} e(2a'/q') Σ_n e(n(a/q+a'/q'))`.
Terms with `a/q + a'/q' ∈ ℤ` (`q=q'`, `a'=−a`) give `⌊x⌋ Σ_{q≤Q} μ²(q)c_q(2)/φ(q)² = 𝔖x + O(x/Q)`. Otherwise
`θ = a/q+a'/q'` is a non-zero multiple of `1/[q,q']`, each value taken at most `(q,q')` times, so
`Σ 1/‖θ‖ ≪ qq' log(qq')` and the off-diagonal is `O(Q² log Q)`. (iii) Expand
`B_Q = ψ₂ − ΣΛ_QΛ(·+2) − ΣΛΛ_Q(·+2) + ΣΛ_QΛ_Q(·+2)`. The `L²` statement is the same computation with shift 0
(`c_q(0)=φ(q)`), plus `ΣΛ² = x log x − x + O(x^{1/2} log³ x)` under RH. ∎

Consequences.
* `B_Q(x)` is independent of `Q` up to `O(x/min Q + max Q · x^{1/2} log³x)`; with `Q = x^{1/4}`:
  **`ψ₂(x) = 𝔖x + B_{x^{1/4}}(x) + O(x^{3/4} log³ x)`**. Unconditionally (Bombieri–Vinogradov) the same
  identity holds only with error `O(x/log^A x)`: the power saving and the individual-modulus form are
  GRH's entire contribution here.
* The twin prime asymptotic ⟺ `B_Q(x) = o(x)` ⟺ the lag-2 autocorrelation of `Λ♭` is `o(1/log x)`:

      (★)   | ∫_0^1 |S♭(α)|² e(2α) dα |  =  o(x),    while   ∫_0^1 |S♭(α)|² dα = x log(x/Q) + O(x) ≥ (½+o(1)) x log x.

Numerics (`twin_checks.py`): `ψ₂−𝔖N = 24506`; `B_Q = −29825, 34475, 26132, 17387, 14075` for
`Q = 10, 30, 100, 300, 1000` (all gaps far inside the error term); `‖Λ♭‖²` matches
`N log N − N − N L(Q)` to 4 digits; lag-2 correlation `≈ 0.0015` against `1/log N = 0.069`.

**Why (★) does not follow.** `T²` (shift by 2) is unitary on `ℓ²`, so the only general bound is
Cauchy–Schwarz, `|B_Q| ≤ ‖Λ♭‖² ≈ x log(x/Q)`, which is `≥ ½ x log x` for every admissible `Q`. A sup bound
on the minor arcs is worthless: even the best conceivable `|S♭(α)|² ≪ x log x` for all `α` gives nothing,
because (★) asks that an essentially *flat* density of total mass `≈ x log x` have second Fourier
coefficient `o(x)`, a relative precision `o(1/log x)`. (`flat_checks.py`: for `Q=300` the quantiles of
`|S♭|²/mean` at 50/90/99% are 0.65/2.26/5.24, against 0.69/2.30/4.61 for an exponential law; the sup is
56× the mean and the set where it exceeds 20× the mean carries 0.6% of the mass.) In the ternary
problem a third factor `S(α)` supplies the saving; here there is none. Raising `Q` cannot help: `Q ≤ x^{1/2}`
is forced by the term `Q x^{1/2}`, and even `Q = x^{1−ε}` would leave mass `ε x log x ≫ x`.

## 2. Type I / Type II form, and the dispersion method

**Proposition A′ (RH + GRH).** Let `ψ*(x;d) = Σ_{n≤x, d|n} Λ(n+2)`. Then exactly
`ψ₂(x) = −Σ_{d≤x} μ(d) log d · ψ*(x;d)`, and for `1 ≤ D ≤ x^{1/2}`

    ψ₂(x) = 2C₂x + R_D(x) + O( x D^{-1/2+ε} + D x^{1/2} log³ x ),    R_D(x) = −Σ_{D<d≤x} μ(d) log d · ψ*(x;d).

*Proof.* `Λ(n) = −Σ_{d|n} μ(d) log d`. For odd `d ≤ D`, `ψ*(x;d) = ψ(x+2;d,2) − log 2 = x/φ(d) + O(x^{1/2}log²x)`;
even `d` see only powers of 2 (`d | 2^k−2`), total `O(x^ε)`. `F(s) = Σ_{d odd} μ(d)d^{-s}/φ(d) = G(s)/ζ(s+1)`
with `G` absolutely convergent for `Re s > −1`, `F(0)=0`, `F′(0) = G(0) = 2Π_{p>2} p(p−2)/(p−1)² = 2C₂`; under
RH a contour shift gives `−Σ_{d≤D, odd} μ(d) log d/φ(d) = 2C₂ + O(D^{-1/2+ε})`. ∎

So **twin primes ⟺ `R_D(x) = o(x)`** for `D = x^{1/2−ε}` (error then `O(x^{1−ε/2})`). Equivalently, with the
complementary divisor `m = n/d`,

    (M)    Σ_{m < x/D}  Σ_{D<d≤x/m} μ(d) log d · Λ(dm+2)  =  o(x).

* Trivial bound (Brun–Titchmarsh): `x log² x`. GRH termwise bound: `x^{3/2} log³x` — worse than trivial for
  `d > x^{1/2}`. So GRH settles `d ≤ x^{1/2−ε}` with a power saving and says nothing beyond.
* Numerics (`twin_checks.py`, (A′)): partial sums `T(D) = −Σ_{d≤D}` satisfy `(T(D)−2C₂N)/N = −0.064, +0.010,
  −0.007, −0.013, −0.016, −0.035, +0.012` at `D = N^{0.5,0.6,0.7,0.8,0.9,0.95,1}`. The last jump (`≈ 4.7%` of `N`
  from `d ∈ (0.48N, N]`) is the `m=1` term, which contains the twin primes themselves (`d=p`, `μ=−1`) and must be
  cancelled by composite `d` with `d+2` prime, signed by `μ(d)`. That is the parity problem in closed form.

**Corollary (conditional reduction).** Assume GRH and
`(H1)`: `Σ_{x^{1/2−ε}<d≤x^{1−ε}, d odd} μ(d) log d · E(x+2;d,2) = o(x)` for every fixed `ε>0` (implied by an
Elliott–Halberstam statement for the single class 2 with a `log^{-2-δ}` saving). Then the twin prime
asymptotic is equivalent to

    (H2′)   Σ_{m ≤ x^{ε}} Σ_{x^{1−ε} < d ≤ x/m} μ(d) log d · Λ(dm+2) = o(x)   for every fixed ε>0

(the main terms `x Σ_{d>D} μ(d) log d/φ(d)` are `O(xD^{-1/2+ε})`). For `m=1` this is
`Σ_{p≤x} μ(p−2) log(p−2) log p = o(x)`: Möbius does not correlate with shifted primes. `(H1)` is not parity;
`(H2′)` is exactly parity, and survives full EH.

**Dispersion.** For a bilinear piece `Σ_{m~M} Σ_{k~K} α_m β_k Λ(mk+2)`, Cauchy–Schwarz in `m` yields
`Σ_{k₁,k₂} β β̄ Σ_m Λ(mk₁+2)Λ(mk₂+2)`: a Bateman–Horn count for the pair of linear forms
`(k₁m+2, k₂m+2)`. Cauchy–Schwarz in `k` is symmetric. The method closes only when one of the two unknown
factors is replaced by something explicit (as `e(αmk)` in Vinogradov's three-primes theorem); in a binary
problem the unknown `Λ` occupies both slots. Decomposing the prime `p = mk+2` (Heath-Brown identity) instead
gives `uv − km = 2` with weights on `u,v,m` and only `k` smooth; the Kloosterman-sum machinery
(Bombieri–Friedlander–Iwaniec, Maynard) needs two smooth variables (modulus factor and cofactor). With the
cofactor weighted by `μ`, after Cauchy–Schwarz one counts `(uv−2)k′ = (u′v′−2)k`, whose solution count equals
the trivial bound `xK` up to constants: no off-diagonal exists to gain from.
**Missing inequality:** (M); no known estimate bounds any sub-range `x^{1/2+δ} < d` of it.

## 3. Explicit formula over families of zeros

Insert `ψ*(x;d) = φ(d)^{-1} Σ_{χ mod d} χ̄(2) ψ(x+2,χ) + O(log x)` (odd squarefree `d`) into Proposition A′:

    ψ₂(x) = 2C₂x − Z_D(x) + O(x D^{-1/2+ε} + D x^{1/2} log³ x),
    Z_D(x) = Σ_{D<d≤x, d odd} (μ(d) log d/φ(d)) Σ_{χ≠χ₀ mod d} χ̄(2) ψ(x+2,χ),
    ψ(x,χ) = −Σ_{|γ_χ|≤T} x^{1/2+iγ_χ}/(½+iγ_χ) + O(x log²(dx)/T).

**Twin primes ⟺ `Z_D(x) = o(x)`**, i.e.

    (Z)   Σ_{D<d≤x} (μ(d) log d/φ(d)) Σ_{χ≠χ₀ (d)} χ̄(2) Σ_{γ_χ} x^{iγ_χ}/(½+iγ_χ)  =  o(x^{1/2}).

GRH says every `γ_χ` is real, so each inner zero-sum is `O(log²(dx))`: bound `x log³ x` for the left side of
(Z), a factor `x^{1/2} log³ x` short. Orthogonality (`Σ_χ χ̄(2)ψ(x,χ) = φ(d)ψ(x;d,2)`) improves this to
`x^{1/2} log² x`, still short by `log² x`.

**Why GRH cannot give (Z).** The GRH bounds `|ψ(x,χ)| ≤ C x^{1/2} log²(dx)` are invariant under multiplying
each `ψ(x,χ)` by an arbitrary unimodular number. The choice `ψ(x,χ) = x^{1/2} χ(2)` satisfies all of them and
corresponds to `E(x;d,a) = x^{1/2} 1_{a≡2}`, a spike in exactly the class we need. A statement confined to
one L-function at a time cannot exclude it; what is needed is square-root cancellation among the `φ(d)`
characters mod `d`, twisted by `χ̄(2)`, for `d > x^{1/2}` — a joint statement about zeros of different
L-functions (Montgomery's conjecture `E(x;d,a) ≪ (x/d)^{1/2+ε}`). GRH does give it for almost all `a`
(Turán–Hooley variance, Proposition C), not for `a = 2`.

**Pairs of zeros of one L-function.** Under RH, Montgomery's pair-correlation function is known only for
`|α| ≤ 1`, which is the diagonal (no prime pairs). The range `α ≥ 1` is equivalent (Goldston–Montgomery) to the
variance of primes in short intervals, i.e. to Hardy–Littlewood *averaged over shifts* (§4). Isolating the
single shift 2 requires, uniformly in `α ∈ ℝ/ℤ`,

    (V)   (1/H) ∫_0^x | Σ_{y<n≤y+H} Λ♭(n) e(nα) |² dy = Σ_{n≤x} Λ♭(n)² + o(x)     (some fixed H ≥ 3),

since the left side is `Σ_{|h|<H}(1−|h|/H) e(hα) ν̂(h)` with `ν̂(h) = Σ_n Λ♭(n)Λ♭(n+h)`; extracting the
coefficient of `e(2α)` gives `(1−2/H) B_Q = o(x)`. For `α = a/q` this corresponds (heuristically; not
worked out as a theorem here) to pair-correlation statements for all pairs `L(s,χ₁), L(s,χ₂)` mod `q`,
including lower-order terms, to relative precision `o(1/log x)`. GRH gives only the upper bound
`≪ q x log² x` for the left side (Selberg's method, `q ≤ Q`), a factor `≈ q log x` above the expected size.

## 4. Averages over the shift, and positivity

**Proposition S (RH; Selberg, Saffari–Vaughan, Montgomery–Soundararajan).** Let
`V(x,H) = ∫_0^x (ψ(y+H)−ψ(y)−H)² dy`, `H ∈ ℕ`, `H ≤ x^{1/2}`. Then

    2 Σ_{0<h<H} (H−h) (ψ₂(x;h) − 𝔖(h)x) = V(x,H) − Hx( log(x/H) − γ − log 2π ) + O( x H^{1/2+ε} + H² x^{1/2} log³ x + H³ log² x ),

and `V(x,H) ≪ Hx log² x`. Hence `Σ_{0<h<H} (1−h/H)(ψ₂(x;h) − 𝔖(h)x) ≪ x log² x`: Hardy–Littlewood holds on
(Fejér) average over `h < H` as soon as `H/log² x → ∞`.

*Proof.* Expanding the square, `∫_0^x (ψ(y+H)−ψ(y))² dy = Σ_{|h|<H} (H−|h|) ψ₂(x;h) + O(H³ log² x)`,
`∫_0^x (ψ(y+H)−ψ(y)) dy = Hx + O(H x^{1/2} log² x + H²)`, `ΣΛ² = x log x − x + O(x^{1/2}log³x)`, and
`2Σ_{0<h<H}(H−h)𝔖(h) = H² − H log H + (1−γ−log 2π)H + O(H^{1/2+ε})`. ∎
(`selberg_checks.py` verifies the identity to relative `10⁻³–10⁻⁵` once the three lower-order terms are
inserted exactly, and the singular-series formula to `±10` for `H ≤ 2·10⁴`.)

**Attempt to localise to `h = 2`.**
* Positivity `ψ₂(x;h) ≥ 0` with the upper-bound sieve `ψ₂(x;h) ≤ (4+o(1))𝔖(h)x` (level ½) gives: a positive
  proportion of even `h < H = log^{2+ε}x` have `ψ₂(x;h) ≫ 𝔖(h)x`. It names no `h`.
* Suppose we had the *sharp* upper bound `ψ₂(x;h) ≤ (1+o(1))𝔖(h)x` for all `h ≠ 2`. The identity still gives
  only `ψ₂(x;2) ≥ 𝔖x − O(x log² x)`, vacuous, because the error is `O(x log²x)` for the whole window. One
  needs `V(x,H) = Hx(log(x/H) − γ − log 2π) + o(x)`, an absolute precision `o(x)`; for `H = 3` that *is* the
  twin prime asymptotic. RH gives `O(Hx log²x)`; pair correlation would give `o(Hx log x)`.
* The Toeplitz matrix `[ψ₂(x;i−j)]_{i,j<H}` is positive semidefinite for any real sequence, including
  "primes with every twin removed": positivity carries no information specific to `h=2`.

**Missing inequality:** `V(x,3) = 3x(log(x/3) − γ − log 2π) + o(x)`-type precision (equivalently (V) of §3).

## 5. Averages over the modulus; large sieve; variance → pointwise

* GRH: `Σ_{q≤Q} max_a |E(x;q,a)| ≪ Q x^{1/2} log² x`: level ½ pointwise. The large sieve adds nothing: its
  loss `x^{1/2}Q²` is the same count (`Q²` characters × `x^{1/2}`), and GRH is already optimal for each
  character. Level `> ½` needs cancellation between characters, as in §3.
* **Proposition C (GRH; Turán–Hooley type).** For every prime `q ≤ x`,

      Σ_{a mod q} ψ(x;q,a) ψ(x;q,a+2) = x² (q−2)/(q−1)² + O( x log⁴ x + x^{3/2} log² x / q ).

  *Proof.* `Σ_{a≢0} E(x;q,a)² ≤ φ(q)^{-1} Σ_χ |ψ(x,χ) − δ_χ x|² ≪ x log⁴ x`; expand the product, use
  `Σ_{a≢0} E_a = O(x^{1/2}log²x)` and Cauchy–Schwarz on `Σ E_a E_{a+2}`. ∎
  The left side is `Σ_k #{(p,p′) : p′−p = 2+kq}` (weighted): Hardy–Littlewood on average over the `≈ 2x/q`
  shifts `h ≡ 2 (mod q)`, valid when there are `≥ log^{4+ε}x` of them. For `q > x` the sum *is* `ψ₂(x)`, and the
  main term `x²/q` is below the error. (`flat_checks.py` (C): lag-2 covariance `|C₂(q)| ≤ 0.015 N log N` against
  variance `0.17–0.75 N log N`.)
* Variance → pointwise fails for the reason in §3: flat multiplicative spectrum `|ψ(x,χ)| ≪ x^{1/2}log²` bounds
  the `ℓ²` norm of `a ↦ E(x;q,a)` but not its value at `a = 2`; `(ℤ/q)^×` acts transitively on classes but is
  not a symmetry of the primes.
* Even Montgomery's conjecture for `a=2` and all `d ≤ x^{1−ε}` leaves `(H2′)` of §2.

**Missing inequality:** `(H1)` and `(H2′)`.

## 6. Geometric reformulation: discrepancy of the spectral measure

Let `ν = |S♭(α)|² dα` on `ℝ/ℤ`, so `ν̂(h) = Σ_n Λ♭(n)Λ♭(n+h)` and `ν̂(2) = B_Q`. Integrating by parts,
`ν̂(2) = −4πi ∫_0^1 F(θ) e(2θ) dθ`, `F(θ) = ν([0,θ]) − θ ν(𝕋)`. Hence

    sup_θ | ν([0,θ]) − θ·ν(𝕋) | = o(x)    ⟹    twin primes (and every bounded shift).

Conversely `F(θ) = Σ_{h≠0} ν̂(h)(e(hθ)−1)/(2πih)`. This is macroscopic equidistribution of a measure of mass
`≈ x log(x/Q)` to relative precision `o(1/log x)`. Available: Hilbert's inequality / large sieve
(`|Σ_{m≠n} a_m ā_n/(m−n)| ≤ π‖a‖²`), which bounds `F` by `O(x log x)` — relative precision `O(1)`.
Numerically (`selberg_checks.py` (D)) `sup|F|/N = 0.013, 0.003, 0.002` for `Q = 30, 300, 1000` against
`ν(𝕋)/N = 8.8, 6.5, 5.3`.
**Missing inequality:** `sup_θ |F(θ)| = o(x)`; equivalent in strength to (★) for all small shifts at once.

## 7. Sieve upper bound + lower bound from another source; structure of the shift

* Level ½ (GRH or Bombieri–Vinogradov alike): `ψ₂(x) ≤ (4+o(1))𝔖x`; Bombieri–Friedlander–Iwaniec-type
  levels (4/7, later 7/12 and 10/17 for modified linear-sieve weights) lower the constant to roughly 3.3–3.4
  (exact value not re-verified here);
  full Elliott–Halberstam gives 2. Lower bound: 0 (Chen: `p+2 = P₂`). GRH changes none of these constants.
* Under EH, Bombieri's asymptotic sieve evaluates `Σ Λ_k(n) 1_ℙ(n+2)` for `k ≥ 2`; for `k=2` it yields
  `(twins) + (p+2 = p₁p₂, weighted) = 2 × (expected twins)`. Separating the two terms needs an upper bound
  with constant `< 2` for `#{p : p+2 = p₁p₂}`, which is the same problem with the roles of the variables
  switched.
* The one known unconditional-type source of a matching lower bound is a Siegel zero (Heath-Brown 1983:
  Siegel zeros ⟹ Hardy–Littlewood for twins in suitable ranges). GRH excludes Siegel zeros, so GRH places us
  in the half of that dichotomy where this mechanism is unavailable.
* Shift structure. (a) In the character basis mod a prime `q`, shift-by-2 has matrix `J(χ₁,χ₂)/φ(q)` (Jacobi
  sums, all of modulus `q^{1/2}/φ(q)`): a flat unitary matrix, so GRH's coordinate bounds give only the
  Cauchy–Schwarz estimate (Proposition C). (b) Clement's criterion `4((n−1)!+1)+n ≡ 0 (mod n(n+2))` has no
  analytic handle. (c) `p(p+2) = m²−1`, `m = p+1`: twins are prime points on the line `b−a=2` in the split
  algebra `ℚ×ℚ`, the exact analogue of n²+1 (line `Im z = 1` in `ℤ[i]`); the bilinear methods that break
  parity (Friedlander–Iwaniec, Heath-Brown) need a 2-dimensional family, and a line has `y` points among `y²`.
  (d) Genus theory (`h(−p)` odd ⟺ prime discriminant) and `r(n)=Σ_{d|n}χ(d)` reduce to detecting `2^{ω(n)}=2`,
  i.e. `τ(n)=2` among squarefree `n`, which is the sieve problem again. (e) Over `𝔽_q[T]` the twin prime
  asymptotic is a theorem for suitable `q` (Sawin–Shusterman) because `μ(f) = (−1)^{deg f} χ(Disc f)` and in
  characteristic `p` the derivative kills `p`-th powers, which turns `μ` on short intervals into a
  character-like function; `ℤ` has no derivative and no expression of `μ(n)` as a character value. (f) Tao's entropy-decrement proof of log-averaged two-point Chowla needs both
  factors multiplicative (`f(pn)=f(p)f(n)`); `Λ(pn)=0`. Using the multiplicative indicator of `z`-rough
  numbers fails because the method saves `o(1)` while the density is `≍ 1/log z`.

**Missing inequality:** any of (★), (M), (H2′).

## 8. n² + 1

`n²+1 = N(n+i)`; rational divisors `d | n²+1` ↔ Gaussian divisors `α | n+i` with `N(α)=d`
(`n+i` is primitive). So `Λ(n²+1) = −Σ_{d | n²+1} μ(d) log d` and `ρ(d) = #{ν mod d : ν²≡−1}`,
`ρ(p) = 1+χ₋₄(p)`.

**Proposition N (RH for ζ and GRH for `L(s,χ₋₄)` only).** For `1 ≤ D ≤ y`,

    Σ_{n≤y} Λ(n²+1) = C y + R_D(y) + O( y D^{-1/2+ε} + D log D ),   R_D(y) = −Σ_{n≤y} Σ_{d | n²+1, d>D} μ(d) log d.

*Proof.* `#{n≤y : d | n²+1} = ρ(d)y/d + O(ρ(d))` — elementary, no L-function. `Σ μ(d)ρ(d) d^{-1-s} =
H(s)/(ζ(1+s)L(1+s,χ₋₄))`, `H` absolutely convergent for `Re s > −½`, derivative at 0 equal to
`H(0)/L(1,χ₋₄) = C`; contour shift under GRH. ∎ With `D = y^{2/3}` the error is `O(y^{2/3+ε})`.

* **What GRH contributes:** only the rate of convergence of the singular series (`D^{-1/2+ε}` instead of
  `exp(−c√log D)`). The arithmetic information about the sequence `n²+1` (its level of distribution `y^{1−ε}`,
  i.e. `N^{1/2}` in terms of the size `N=y²` of its elements) is elementary. Dirichlet L-functions do not see
  the sequence at all.
* The remaining `R_D(y)` runs over `d ∈ (y^{2/3}, y²]`. For `d > y^{1+δ}` the cofactor `m = (n²+1)/d < y^{1−δ}`
  and the sum is `Σ_{m} Σ_{n≤y, m | n²+1} μ((n²+1)/m) log((n²+1)/m)`; the `m=1` term is
  `Σ_{n≤y} μ(n²+1) log(n²+1)`, and `Σ_{n≤y} μ(n²+1) = o(y)` is itself open for every irreducible polynomial of
  degree ≥ 2. Middle range `d ≈ m ≈ y`: pairs of Gaussian integers `(α,β)` with `Im(ᾱβ)=1`, weighted by
  `μ(α)`; for fixed `α` the `β` lie on a line with `O(|β|/|α|)` points, so Cauchy–Schwarz produces sums of the
  weight along lines containing `O(1)` points: nothing to cancel.
* Harmonic analysis in `ℤ[i]`: with `w` a bump at 1, `Σ_n Λ(n²+1) = Σ_π Λ(π) w(Im π)` and
  `w(r sin θ) = Σ_k ŵ_r(k) e^{4ikθ}`, `ŵ_r(k) ≈ r^{-1} ŵ(4k/r)`, so `|k| ≲ r ≤ y`: about `y` Hecke characters
  `λ^k`. This needs GRH for Hecke Grössencharacter L-functions of `ℚ(i)`, **which are not Dirichlet
  L-functions and are not covered by the hypothesis.** Granting it, each `k` contributes `O(log² y)`, total
  `O(y log² y)` against a main term `≍ y`: short by `log² y` (consistent with Ankeny–Kubilius: under that
  GRH, `p = a²+b²` with `a = O(log p)`, not `a = 1`).

**Missing inequality:** `R_{y^{2/3}}(y) = o(y)`; in Hecke form, cancellation of size `log^{2+ε} y` in
`Σ_{|k|≤y} Σ_π Λ(π) λ^k(π) g_k(|π|)` across different `k`.
Numerics (`n2p1_checks.py`, `Y=3·10⁵`): `ΣΛ(n²+1)/(CY) = 1.0010`; `(T(D)−CY)/Y = −0.002, −0.0002, +0.036,
−0.020, +0.030, +0.001` at `D = Y^{1, 1.1, 1.25, 1.5, 1.75, 2}`; `Σλ(n²+1) = −44`, `Σμ(n²+1) = −293`.

## 9. General Bateman–Horn

Nothing survived for a special case, so there is nothing to extend. The reductions do extend verbatim:
for an admissible family `f_1,…,f_k`, writing `Λ = Λ_Q + Λ♭` in every factor, the term with all `Λ_Q` gives
the Bateman–Horn main term whenever the type-I level of the family allows it, and every other term contains
a factor `Λ♭`; the single-factor case `k=1`, `deg f ≥ 2` already contains `Σ_n μ(f(n)) = o(x)`.

## 10. Summary table

| # | Idea | GRH contributes | Outcome |
|---|------|-----------------|---------|
| 1 | Circle method | major arcs to `q ≤ x^{1/3−ε}` pointwise, `x^{1/2−ε}` in mean square, power-saving error | (★): lag-2 coefficient of a flat density of mass `≥ ½x log x` must be `o(x)` |
| 2 | Type I/II, dispersion | `d ≤ x^{1/2−ε}` with error `x^{1−ε/2}` | (M); Cauchy–Schwarz reproduces a 2-linear-form Bateman–Horn count |
| 3 | Zeros in families / pairs of zeros | each zero-sum bounded | (Z) needs `x^{1/2}log³x` saving across characters; phases free under GRH |
| 4 | Average over shifts + positivity | HL on average over `h<log^{2+ε}x` | need window variance to absolute precision `o(x)`; RH gives `O(x log²x)` |
| 5 | Average over moduli, variance | almost all classes `a`, all `q ≤ x` | class `a=2` not reachable: (H1); then (H2′) = parity |
| 6 | Discrepancy of spectral measure | arc-mass upper bounds | `sup_θ|F(θ)| = o(x)` vs Hilbert-inequality `O(x log x)` |
| 7 | Sieve + other lower bound; shift structure | none on constants (4, 0); excludes Siegel-zero route | parity; no algebraic bilinear structure on a line |
| 8 | n²+1 via `ℤ[i]` | singular-series tail only | `R_D(y)=o(y)`; contains `Σμ(n²+1)=o(y)`; Hecke-GRH (not available) still short by `log²y` |
