import Mathlib

/-!
# Splitting the tail of the theta integral in Robin's criterion

For `366 ≤ s ≤ b`, the improper integral of
`(2 log t + 1) / (t ^ 3 (log t) ^ 2) * θ t` over `(s, ∞)` minus the same integral over `(b, ∞)`
is the integral over `(s, b]`. Here `θ` is Chebyshev's function, the sum of `log p` over primes
`p ≤ t`.

The content is that the integrand is integrable on `(s, ∞)`. This follows from Chebyshev's bound
`θ t ≤ log 4 * t` and from `2 log t + 1 ≤ 3 (log t) ^ 2` for `t ≥ e`, which bound the integrand
by `3 log 4 / t ^ 2`.

This is hypothesis `H4` of the reduction
`RiemannHypothesis.robin_criterion.R1.H1.R1.H2.R1.H2.R1.H1.R1` on Left to Solve.
-/

open Real Finset MeasureTheory

namespace SolvedMath.Robin

theorem theta_tail_split : ∀ s b : ℝ, 366 ≤ s → s ≤ b →
    (∫ t in Set.Ioi s, ((2*log t+1)/(t^3*(log t)^2))*Chebyshev.theta t) -
      (∫ t in Set.Ioi b, ((2*log t+1)/(t^3*(log t)^2))*Chebyshev.theta t) =
    (∫ t in Set.Ioc s b, ((2*log t+1)/(t^3*(log t)^2))*Chebyshev.theta t) := by
  intro s b hs hsb
  have hmeas : Measurable fun t : ℝ => ((2*log t+1)/(t^3*(log t)^2))*Chebyshev.theta t := by
    have h1 : Measurable Chebyshev.theta := Chebyshev.theta_mono.measurable
    have h2 : Measurable (fun t : ℝ => (2*log t+1)/(t^3*(log t)^2)) := by fun_prop
    exact h2.mul h1
  have hint : IntegrableOn (fun t : ℝ => ((2*log t+1)/(t^3*(log t)^2))*Chebyshev.theta t)
      (Set.Ioi s) := by
    have hdom : IntegrableOn (fun t : ℝ => (3 * log 4) * t ^ (-2 : ℝ)) (Set.Ioi s) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)).const_mul _
    refine Integrable.mono' hdom hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have ht' : (366:ℝ) < t := lt_of_le_of_lt hs ht
    have ht0 : 0 < t := by linarith
    have hl : 1 ≤ log t := by
      rw [Real.le_log_iff_exp_le ht0]
      have := Real.exp_one_lt_d9
      linarith
    have hθ0 := Chebyshev.theta_nonneg t
    have hθ := Chebyshev.theta_le_log4_mul_x ht0.le
    have hc : (2*log t+1)/(t^3*(log t)^2) ≤ 3 / t^3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos ht0 3, mul_nonneg (pow_pos ht0 3).le (sub_nonneg.2 hl),
        mul_nonneg (mul_nonneg (pow_pos ht0 3).le (sub_nonneg.2 hl)) (by linarith : (0:ℝ) ≤ 3 * log t + 1)]
    have hc0 : 0 ≤ (2*log t+1)/(t^3*(log t)^2) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc0 hθ0)]
    have e : t ^ (-2 : ℝ) = (t^2)⁻¹ := by
      rw [Real.rpow_neg ht0.le, Real.rpow_two]
    rw [e]
    calc (2*log t+1)/(t^3*(log t)^2) * Chebyshev.theta t
        ≤ 3 / t^3 * (log 4 * t) := mul_le_mul hc hθ hθ0 (by positivity)
      _ = 3 * log 4 * (t^2)⁻¹ := by field_simp
  have hsplit : Set.Ioc s b ∪ Set.Ioi b = Set.Ioi s := Set.Ioc_union_Ioi_eq_Ioi hsb
  have hdisj : Disjoint (Set.Ioc s b) (Set.Ioi b) :=
    Set.disjoint_left.2 fun x hx hx' => not_lt.2 hx.2 hx'
  have h := setIntegral_union hdisj measurableSet_Ioi
    (hint.mono_set (hsplit ▸ Set.subset_union_left))
    (hint.mono_set (hsplit ▸ Set.subset_union_right))
  rw [hsplit] at h
  rw [h]
  ring

end SolvedMath.Robin
