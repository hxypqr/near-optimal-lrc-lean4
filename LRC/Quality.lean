import LRC.Schur

/-!
# Quantitative bounds for the bipartite extraction

With q = 5/2 and γ = 1/20 the twentieth power of the score uses integral
exponents throughout. The rectangular Schur bound costs an absolute factor
of 16. It also controls how much of the initial vertex set survives.
-/
open Finset
noncomputable section
namespace LRC

/-- The quality in Proposition 7.1. The absolute denominator K accounts
for the finitely many small primes and for the last trimming step. -/
def quality (K A B D : ℝ) (X Y : Finset ℕ) (E : Finset (ℕ × ℕ)) : ℝ :=
  let s := (X.card:ℝ) * Y.card
  ((E.card:ℝ) / s) ^ (5/2 : ℝ) * s * D^2 / (A * B) / K

namespace Graph

theorem score_estimates {F n s z e : ℝ} (hf : 0 < F) (he : 0 < e)
    (hes : e ≤ s) (hsn : s ≤ n) (hz : 0 < z)
    (hschur : e^2 ≤ 16 * s * z)
    (h : F^20 * n * (s^29 * z^20) ≤ e^50) :
    (F/16)^24 * n ≤ e ∧ F * (s*z) ≤ e^2 := by
  have hs := he.trans_le hes
  have hn := hs.trans_le hsn
  have hsize : F^20 * n ≤ 16^20 * e := by
    apply le_of_mul_le_mul_right _ (show 0 < s^29 * z^20 by positivity)
    calc
      _ ≤ e^50 := h
      _ = (e^2)^20 * e^9 * e := by ring
      _ ≤ (16*s*z)^20 * s^9 * e := by gcongr
      _ = _ := by ring
  constructor
  · have hsize' : (F/16)^20 * n ≤ e := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
      exact hsize.trans_eq (mul_comm _ _)
    have h1 : F/16 ≤ 1 := by
      apply le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) (by norm_num)
      rw [one_pow]
      apply le_of_mul_le_mul_right _ hn
      rw [one_mul]
      exact hsize'.trans (hes.trans hsn)
    exact le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by positivity) h1 (show 20 ≤ 24 by decide)) hn.le) hsize'
  · apply le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) (by positivity)
    apply le_of_mul_le_mul_right _ (show 0 < s^10 by positivity)
    calc
      _ = F^20 * s * (s^29 * z^20) := by ring
      _ ≤ F^20 * n * (s^29 * z^20) := by gcongr
      _ ≤ e^50 := h
      _ = (e^2)^20 * e^10 := by ring
      _ ≤ _ := by gcongr

/-- The initial rectangle has side lengths at most twice the corresponding
speed scale divided by the common-divisor threshold. -/
theorem quality_power {s e A B D u v k : ℝ} (hs : 0 < s) (he : 0 < e)
    (ha : 0 < A) (hb : 0 < B) (hd : 0 < D) (hk : 1 ≤ k)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hua : u * D ≤ 2*A) (hvb : v * D ≤ 2*B) :
    (((e/s) ^ (5/2 : ℝ) * s * D^2 / (A*B) / (4*k))^20 * s) *
      (s^29 * (u*v)^20 * k) ≤ e^50 := by
  have hk' : 0 < k := by linarith
  have h₁ : D^2 * (u*v) ≤ 4*(A*B) := by
    rw [show D^2 * (u*v) = (u*D)*(v*D) by ring]
    exact (mul_le_mul hua hvb (by positivity) (by positivity)).trans_eq (by ring)
  have h₂ : (D^2 * (u*v))^20 ≤ (4*(A*B))^20 * k^19 :=
    (pow_le_pow_left₀ (by positivity) h₁ 20).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hk))
  have aux : ((e/s) ^ (5/2 : ℝ))^20 = (e/s)^50 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [div_pow, div_pow, mul_pow, mul_pow, aux]
  field_simp
  convert h₂ using 1 <;> ring

end Graph
end LRC
end
