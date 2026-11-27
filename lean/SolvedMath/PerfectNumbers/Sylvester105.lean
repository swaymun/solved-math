import Mathlib

/-!
# Sylvester's theorem: no odd perfect number is divisible by 105

J. J. Sylvester, *Sur l'impossibilité de l'existence d'un nombre parfait impair qui ne contient
pas au moins 5 diviseurs premiers distincts*, C. R. Acad. Sci. Paris 106 (1888).

Let `n` be odd and perfect, so `σ(n) = 2n`, and suppose `105 = 3 * 5 * 7` divides `n`.

* If a prime `p ≡ 3 (mod 4)` divided `n` exactly once, then `n = p * m` with `p ∤ m`, and
  `σ(n) = (p + 1) σ(m)` would be divisible by `4`, while `2n` is not. So `9 ∣ n` and `49 ∣ n`.
* Hence `2205 = 9 * 49 * 5` divides `n`. The abundancy `σ(n) / n` does not decrease along
  divisibility, so `σ(n) / n ≥ σ(2205) / 2205 = 4446 / 2205 > 2`, a contradiction.

This is hypothesis `H1` of the reduction `PerfectNumbers.odd_perfect_number_conjecture.R2` on
Left to Solve.
-/

open Finset

namespace SolvedMath.PerfectNumbers

/-- The abundancy `σ(n) / n` does not decrease along divisibility, written without division. -/
lemma abundancy_mono (m n : ℕ) (hmn : m ∣ n) (hn : 0 < n) :
    n * ∑ d ∈ m.divisors, d ≤ m * ∑ d ∈ n.divisors, d := by
  calc n * ∑ d ∈ m.divisors, d = n * ∑ d ∈ m.divisors, m / d := by
        rw [Nat.sum_div_divisors m (fun x => x)]
    _ = ∑ d ∈ m.divisors, n * (m / d) := Finset.mul_sum _ _ _
    _ = ∑ d ∈ m.divisors, m * (n / d) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
        have hdn : d ∣ n := hdm.trans hmn
        rw [← Nat.mul_div_assoc _ hdm, ← Nat.mul_div_assoc _ hdn, Nat.mul_comm]
    _ ≤ ∑ d ∈ n.divisors, m * (n / d) :=
        Finset.sum_le_sum_of_subset (Nat.divisors_subset_of_dvd hn.ne' hmn)
    _ = m * ∑ d ∈ n.divisors, n / d := (Finset.mul_sum _ _ _).symm
    _ = m * ∑ d ∈ n.divisors, d := by rw [Nat.sum_div_divisors n (fun x => x)]

/-- In an odd perfect number, a prime `p ≡ 3 (mod 4)` that divides it divides it twice. -/
lemma sq_dvd_of_odd_perfect (n p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 3) (hn : Nat.Perfect n)
    (hodd : Odd n) (hpn : p ∣ n) : p ^ 2 ∣ n := by
  by_contra h
  have h2n : ∑ d ∈ n.divisors, d = 2 * n := (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).1 hn
  obtain ⟨m, rfl⟩ := hpn
  have hpm : ¬ p ∣ m := fun hd => h (by obtain ⟨k, rfl⟩ := hd; exact ⟨k, by ring⟩)
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).2 hpm
  have hS := Nat.Coprime.sum_divisors_mul hcop
  have hSp : ∑ d ∈ p.divisors, d = p + 1 := by
    rw [Nat.Prime.divisors hp, Finset.sum_pair hp.one_lt.ne]
    ring
  have h4 : 4 ∣ p + 1 := by omega
  have h4' : 4 ∣ 2 * (p * m) := by
    rw [← h2n, hS, hSp]
    exact Dvd.dvd.mul_right h4 _
  have h2 : 2 ∣ p * m := by omega
  exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 h2)

/-- Sylvester (1888): no odd perfect number is divisible by `105`. -/
theorem not_dvd_105_of_odd_perfect : ∀ n : ℕ, Nat.Perfect n → Odd n → ¬ 105 ∣ n := by
  intro n hn hodd h105
  have h3 : 3 ∣ n := Dvd.dvd.trans (by norm_num) h105
  have h5 : 5 ∣ n := Dvd.dvd.trans (by norm_num) h105
  have h7 : 7 ∣ n := Dvd.dvd.trans (by norm_num) h105
  have h9 : 3 ^ 2 ∣ n := sq_dvd_of_odd_perfect n 3 (by norm_num) (by norm_num) hn hodd h3
  have h49 : 7 ^ 2 ∣ n := sq_dvd_of_odd_perfect n 7 (by norm_num) (by norm_num) hn hodd h7
  have h441 : 3 ^ 2 * 7 ^ 2 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h9 h49
  have h2205 : 3 ^ 2 * 7 ^ 2 * 5 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h441 h5
  have key := abundancy_mono (3 ^ 2 * 7 ^ 2 * 5) n h2205 hn.2
  have h2n : ∑ d ∈ n.divisors, d = 2 * n := (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).1 hn
  have hS : ∑ d ∈ (3 ^ 2 * 7 ^ 2 * 5 : ℕ).divisors, d = 4446 := by
    rw [Nat.Coprime.sum_divisors_mul (by norm_num : Nat.Coprime (3 ^ 2 * 7 ^ 2) 5),
      Nat.Coprime.sum_divisors_mul (by norm_num : Nat.Coprime (3 ^ 2) (7 ^ 2))]
    decide
  rw [h2n, hS] at key
  have hpos := hn.2
  omega

end SolvedMath.PerfectNumbers
