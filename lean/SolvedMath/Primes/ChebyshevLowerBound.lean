import Mathlib

/-!
# A Chebyshev lower bound for the prime-counting function

For every natural number `x ≥ 64`, `x / log x ≤ 4 * π x`, where `π` counts the primes up to `x`.

* For `64 ≤ x < 2048` the range is cut at powers of two. On `[2 ^ k, 2 ^ (k + 1))` we have
  `x / log x ≤ 2 ^ (k + 1) / (k log 2)`, and a small explicit count of primes is enough.
* For `x ≥ 2048` Mathlib's `Chebyshev.theta_ge` gives
  `θ x ≥ x log 2 - log (x + 1) - 2 √x log x`. With `log x ≤ √x / 5` this is at least `x / 4`,
  and `θ x ≤ π x * log x`.

This is hypothesis `H3` of the reduction `Erdos687.erdos_687.variants.iwaniec.R1.H1.R2` on
Left to Solve.
-/

open Real

namespace SolvedMath.Primes

theorem div_log_le_four_mul_primeCounting : ∀ x : ℕ, 64 ≤ x →
    (x : ℝ) / Real.log x ≤ 4 * (Nat.primeCounting x : ℝ) := by
  intro x hx
  have hl2 : (693:ℝ) / 1000 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this
    linarith
  have hl2' : Real.log 2 ≤ 7 / 10 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have dy : ∀ k m a' : ℕ, 1 ≤ k → 2 ^ k ≤ x → x < 2 ^ (k+1) → a' ≤ 2 ^ k →
      m ≤ Nat.primeCounting a' →
      (2:ℝ) ^ (k+1) ≤ 4 * (m:ℝ) * ((k:ℝ) * Real.log 2) →
      (x:ℝ) / Real.log x ≤ 4 * (Nat.primeCounting x : ℝ) := by
    intro k m a' hk h1 h2 ha hm hnum
    have hx1 : (2:ℝ) ^ k ≤ x := by exact_mod_cast h1
    have h2k : (0:ℝ) < 2 ^ k := by positivity
    have hlog : (k:ℝ) * Real.log 2 ≤ Real.log x := by
      rw [← Real.log_pow]
      exact Real.log_le_log h2k hx1
    have hkpos : 0 < (k:ℝ) * Real.log 2 := by
      have : (0:ℝ) < k := by exact_mod_cast hk
      positivity
    have hpi : (m:ℝ) ≤ Nat.primeCounting x := by
      exact_mod_cast hm.trans (Nat.monotone_primeCounting (ha.trans h1))
    rw [div_le_iff₀ (lt_of_lt_of_le hkpos hlog)]
    have hxb : (x:ℝ) ≤ 2 ^ (k+1) := by exact_mod_cast h2.le
    calc (x:ℝ) ≤ 2 ^ (k+1) := hxb
      _ ≤ 4 * (m:ℝ) * ((k:ℝ) * Real.log 2) := hnum
      _ ≤ 4 * (Nat.primeCounting x : ℝ) * Real.log x :=
          mul_le_mul (by linarith) hlog hkpos.le (by positivity)
  have p19 : 8 ≤ Nat.primeCounting 19 := by decide
  have p43 : 14 ≤ Nat.primeCounting 43 := by decide
  have p89 : 24 ≤ Nat.primeCounting 89 := by decide
  have p181 : 42 ≤ Nat.primeCounting 181 := by
    set_option maxRecDepth 100000 in decide
  have p373 : 74 ≤ Nat.primeCounting 373 := by
    set_option maxRecDepth 100000 in decide
  by_cases c1 : x < 128
  · exact dy 6 8 19 (by norm_num) (by simpa using hx) (by simpa using c1) (by norm_num) p19
      (by norm_num; linarith)
  by_cases c2 : x < 256
  · exact dy 7 14 43 (by norm_num) (by simpa using not_lt.mp c1) (by simpa using c2)
      (by norm_num) p43 (by norm_num; linarith)
  by_cases c3 : x < 512
  · exact dy 8 24 89 (by norm_num) (by simpa using not_lt.mp c2) (by simpa using c3)
      (by norm_num) p89 (by norm_num; linarith)
  by_cases c4 : x < 1024
  · exact dy 9 42 181 (by norm_num) (by simpa using not_lt.mp c3) (by simpa using c4)
      (by norm_num) p181 (by norm_num; linarith)
  by_cases c5 : x < 2048
  · exact dy 10 74 373 (by norm_num) (by simpa using not_lt.mp c4) (by simpa using c5)
      (by norm_num) p373 (by norm_num; linarith)
  -- large x: Chebyshev's lower bound for theta
  have hx' : (2048:ℝ) ≤ x := by exact_mod_cast not_lt.mp c5
  have hθ := Chebyshev.theta_ge x
  have hθπ := Chebyshev.theta_le_pi_mul_log x
  have hs0 : (0:ℝ) ≤ Real.sqrt x := Real.sqrt_nonneg _
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (Nat.cast_nonneg x)
  have hs45 : (45:ℝ) ≤ Real.sqrt x := by
    by_contra h
    have h' : Real.sqrt x < 45 := lt_of_not_ge h
    have h2 : Real.sqrt x * Real.sqrt x < 45 * 45 := mul_self_lt_mul_self hs0 h'
    rw [hss] at h2
    linarith
  have hspos : (0:ℝ) < Real.sqrt x := by linarith
  have hlogx : Real.log x ≤ Real.sqrt x / 5 := by
    have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt (Nat.cast_nonneg x)]; ring
    have h2 : Real.log (Real.sqrt x / 32) ≤ Real.sqrt x / 32 - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hspos (by norm_num))
    rw [Real.log_div hspos.ne' (by norm_num)] at h2
    have h32 : Real.log (32:ℝ) = 5 * Real.log 2 := by
      rw [show (32:ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
    linarith
  have hlogx1 : Real.log ((x:ℝ) + 1) ≤ Real.log 2 + Real.log x := by
    have hx0 : (0:ℝ) < x := by linarith
    rw [← Real.log_mul (by norm_num) hx0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hlogpos : 0 < Real.log (x:ℝ) := Real.log_pos (by linarith)
  have hprod : Real.sqrt x * Real.log x ≤ (x:ℝ) / 5 := by
    have := mul_le_mul_of_nonneg_left hlogx hs0
    calc Real.sqrt x * Real.log x ≤ Real.sqrt x * (Real.sqrt x / 5) := this
      _ = (Real.sqrt x * Real.sqrt x) / 5 := by ring
      _ = (x:ℝ) / 5 := by rw [hss]
  have hsx : 45 * Real.sqrt x ≤ (x:ℝ) := by
    calc 45 * Real.sqrt x ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_right hs45 hs0
      _ = x := hss
  have key : (x:ℝ) ≤ 4 * Chebyshev.theta x := by
    have hxl : (x:ℝ) * (693 / 1000) ≤ (x:ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg x)
    linarith
  rw [div_le_iff₀ hlogpos]
  linarith

end SolvedMath.Primes
