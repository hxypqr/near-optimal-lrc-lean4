import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.NormNum

/-!
# Compressing integer coordinates of a rational box

Instead of cutting off smooth parts by an Euler product, we choose one modulus
`M` with small totient ratio. Dividing a coordinate by its gcd with a multiple of `M²` gives
either a small quotient or one coprime to `M`. The modulus is fixed independently
of the side lengths. This implements the sieve in Section 5 of Hu–Jing.
-/

open Finset

namespace LRC.Box

private theorem harmonic_totient (N : ℕ) :
    (harmonic N : ℝ) * ((N.factorial ^ 2).totient : ℝ) ≤ (↑(N.factorial ^ 2) : ℝ) := by
  let M := N.factorial ^ 2
  have hM : 0 < M := pow_pos (Nat.factorial_pos N) _
  have hd : ∀ i ∈ Icc 1 N, i ∣ N.factorial := fun i hi =>
    Nat.dvd_factorial (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  have he : ∀ i ∈ Icc 1 N, i * (M / i).totient = M.totient := by
    intro i hi
    have hi' : 0 < i := (mem_Icc.mp hi).1
    have hiM : i ∣ M := dvd_pow (hd i hi) (by decide : 2 ≠ 0)
    have hid : i ∣ M / i := by
      rw [Nat.dvd_div_iff_mul_dvd hiM]
      simpa [M, sq] using Nat.mul_dvd_mul (hd i hi) (hd i hi)
    have h := Nat.totient_gcd_mul_totient_mul i (M / i)
    rw [Nat.gcd_eq_left hid, Nat.mul_div_cancel' hiM, mul_assoc, mul_comm _ i] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hi') h.symm
  have hs : Icc 1 N ⊆ M.divisors := by
    intro i hi
    exact Nat.mem_divisors.mpr ⟨dvd_pow (hd i hi) (by decide : 2 ≠ 0), hM.ne'⟩
  rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.sum_mul]
  calc
    _ = ∑ i ∈ Icc 1 N, ((M / i).totient : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      have h0 : (i : ℝ) ≠ 0 := by
        exact_mod_cast (show 0 < i from (mem_Icc.mp hi).1).ne'
      apply mul_left_cancel₀ h0
      rw [Rat.cast_inv, Rat.cast_natCast, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
      exact_mod_cast (he i hi).symm
    _ ≤ (M : ℝ) := by
      have h := Finset.sum_le_sum_of_subset (f := fun i => (M / i).totient) hs
      rw [Nat.sum_div_divisors M Nat.totient, Nat.sum_totient] at h
      exact_mod_cast h

theorem exists_modulus (P : ℕ) :
    ∃ M : ℕ, 0 < M ∧ P * M.totient ≤ M ∧ ∀ g : ℕ, 0 < g → g ≤ P → g ∣ M := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (P : ℝ))
  let N := n + P
  have hlog : (P : ℝ) ≤ (harmonic N : ℝ) := by
    refine le_trans ?_ (log_add_one_le_harmonic N)
    rw [← Real.log_exp (P : ℝ)]
    apply Real.log_le_log (Real.exp_pos _)
    exact hn.le.trans (Nat.cast_le.mpr (by dsimp [N]; omega))
  refine ⟨N.factorial ^ 2, pow_pos (Nat.factorial_pos _) _, ?_, ?_⟩
  · have h := (mul_le_mul_of_nonneg_right hlog
      (Nat.cast_nonneg (α := ℝ) (N.factorial ^ 2).totient)).trans (harmonic_totient N)
    exact_mod_cast h
  · intro g hg hgp
    exact dvd_pow (Nat.dvd_factorial hg (hgp.trans (Nat.le_add_left _ _))) (by decide : 2 ≠ 0)

/-- The factor removed from the integer coordinate. -/
def factor (M x : ℕ) : ℕ := Nat.gcd (M ^ 2 * M.factorial) x

/-- The quotient used as the compressed coordinate. -/
def quotient (M x : ℕ) : ℕ := x / factor M x

theorem factor_pos (M : ℕ) {x : ℕ} (hx : 0 < x) : 0 < factor M x :=
  Nat.gcd_pos_of_pos_right _ hx

theorem factor_le {M : ℕ} (hM : 0 < M) (x : ℕ) : factor M x ≤ M ^ 2 * M.factorial :=
  Nat.le_of_dvd (Nat.mul_pos (pow_pos hM _) (Nat.factorial_pos M)) (Nat.gcd_dvd_left _ _)

theorem factor_quotient (M x : ℕ) : factor M x * quotient M x = x :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)

theorem quotient_pos (M : ℕ) {x : ℕ} (hx : 0 < x) : 0 < quotient M x := by
  by_contra! h
  have he := factor_quotient M x
  rw [Nat.eq_zero_of_le_zero h, mul_zero] at he
  omega

/-- All compressed coordinates from an integer side of the box. -/
def values (M A : ℕ) : Finset ℕ := (Icc 1 A).image (quotient M)

theorem card_values_le (M A : ℕ) : (values M A).card ≤ A := by
  simpa [values, Nat.card_Icc] using
    (Finset.card_image_le (s := Icc 1 A) (f := quotient M))

theorem card_values_short {M A : ℕ} (hA : A ≤ M) : (values M A).card ≤ 1 := by
  suffices hs : values M A ⊆ {1} by simpa using card_le_card hs
  intro t ht
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
  obtain ⟨hx, hxA⟩ := mem_Icc.mp hx
  have hd : x ∣ M ^ 2 * M.factorial :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial hx (hxA.trans hA)) _
  rw [mem_singleton, quotient, factor, Nat.gcd_eq_right hd, Nat.div_self hx]

theorem card_values {P M A : ℕ} (hP : 0 < P) (hM : 0 < M) (hφ : P * M.totient ≤ M)
    (hd : ∀ g : ℕ, 0 < g → g ≤ P → g ∣ M) (hA : M ≤ A) :
    P * (values M A).card ≤ 3 * A := by
  let C := (Ico 1 (1 + A)).filter (fun t => M.Coprime t)
  have hsub : values M A ⊆ Icc 1 (A / P) ∪ C := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    obtain ⟨hx, hxA⟩ := mem_Icc.mp hx
    have hq := quotient_pos M hx
    apply mem_union.mpr
    by_cases hg : P ≤ factor M x
    · left
      have ht : quotient M x * P ≤ A := by
        rw [mul_comm]
        exact (Nat.mul_le_mul_right _ hg).trans ((factor_quotient M x).le.trans hxA)
      exact mem_Icc.mpr ⟨hq, (Nat.le_div_iff_mul_le hP).mpr ht⟩
    · right
      have hdg := hd (factor M x) (factor_pos M hx) (le_of_not_ge hg)
      have hdiv : M ∣ (M ^ 2 * M.factorial) / factor M x := by
        rw [Nat.dvd_div_iff_mul_dvd (show factor M x ∣ M ^ 2 * M.factorial from
          Nat.gcd_dvd_left _ _), sq]
        exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_right hdg _) _
      have hcop : M.Coprime (quotient M x) := Nat.Coprime.of_dvd_left hdiv
        (Nat.coprime_div_gcd_div_gcd (factor_pos M hx))
      have hle : quotient M x ≤ A := (Nat.div_le_self _ _).trans hxA
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hq, by omega⟩, hcop⟩
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  have hc' : C.card ≤ M.totient * (A / M + 1) := Nat.Ico_filter_coprime_le _ _ hM.ne'
  calc
    _ ≤ P * (A / P + C.card) := Nat.mul_le_mul_left _ hc
    _ = P * (A / P) + P * C.card := Nat.mul_add _ _ _
    _ ≤ A + P * (M.totient * (A / M + 1)) :=
      Nat.add_le_add (Nat.mul_div_le _ _) (Nat.mul_le_mul_left _ hc')
    _ ≤ A + M * (A / M + 1) := by
      rw [← mul_assoc]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hφ) _
    _ ≤ 3 * A := by
      rw [Nat.mul_add, mul_one]
      have := Nat.mul_div_le A M
      omega

end LRC.Box
