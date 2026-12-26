import LRC.Spill
import LRC.Concentration
import LRC.Dense

/-!
# The dense case

Each speed with a smaller partner of bounded height contributes a fixed
amount to the normalized loss. Only the larger speed is charged, so the
same smaller partner can be used several times without overcounting.
-/

open MeasureTheory Finset
open scoped Classical

namespace LRC

private theorem partner_mass {W : Finset ℕ} {u v S : ℕ} {δ : ℝ}
    (hd : Valid δ) (hs : 0 < S) (hu : 0 < u) (hw : u ∈ W) (huv : u < v)
    (hclose : v ≤ S * Nat.gcd u v) :
    2 / (S : ℝ) ≤ mass v δ (unionFlag (earlier W v) δ) := by
  have hv := hu.trans huv
  have h₁ : 2 / (S : ℝ) ≤ 2 * (Nat.gcd u v : ℝ) / v := by
    have hc : (v : ℝ) ≤ S * (Nat.gcd u v : ℝ) := by exact_mod_cast hclose
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  refine h₁.trans ((pair_mass hu huv.le hd).1.trans ?_)
  apply div_le_div_of_nonneg_right _ hd.1.le
  apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    ((flag_obs v δ).mul (flag_obs u δ)).int
    ((flag_obs v δ).mul (union_obs (earlier W v) δ)).int
  intro t _
  apply mul_le_mul_of_nonneg_left _ ((flag_obs v δ).bound t).1
  by_cases h : hit u δ t
  · have hc : covered (earlier W v) δ t := ⟨u,mem_filter.mpr ⟨hw,huv⟩,h⟩
    simp [flag, unionFlag, h, hc]
  · simpa [flag, h] using ((union_obs (earlier W v) δ).bound t).1

private theorem union_mass_nonneg (v : ℕ) (A : Finset ℕ) {δ : ℝ} (hd : Valid δ) :
    0 ≤ mass v δ (unionFlag A δ) := by
  apply div_nonneg _ hd.1.le
  exact intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1) fun t _ =>
    mul_nonneg ((flag_obs v δ).bound t).1 ((union_obs A δ).bound t).1

/-- Uniform linear lower bound on the normalized loss for dense
bounded-height graphs, valid at every admissible radius. -/
theorem many_loss : ∃ b : ℝ, 0 < b ∧ ∀ W : Finset ℕ, (∀ v ∈ W, 0 < v) →
    2 ≤ W.card → W.card ^ 2 ≤ 32 * (Graph.edges W).card →
    ∀ δ : ℝ, Valid δ → b * W.card ≤ loss W δ := by
  obtain ⟨D,S,hD,hS,h⟩ := dense Graph.greenWalker
  refine ⟨2 / (S : ℝ) / D, by positivity, ?_⟩
  intro W hW hn he δ hd
  let R := W.filter fun v => ∃ u ∈ W, u < v ∧ v ≤ S * Nat.gcd u v
  have hR : (W.card : ℝ) ≤ D * (R.card : ℝ) := by exact_mod_cast h W hW hn he
  calc
    _ ≤ 2 / (S : ℝ) / D * (D * (R.card : ℝ)) := mul_le_mul_of_nonneg_left hR (by positivity)
    _ = ∑ _v ∈ R, 2 / (S : ℝ) := by
      rw [sum_const, nsmul_eq_mul]
      field_simp
    _ ≤ ∑ v ∈ R, mass v δ (unionFlag (earlier W v) δ) := by
      refine sum_le_sum fun v hv => ?_
      obtain ⟨u,hu,huv,hclose⟩ := (mem_filter.mp hv).2
      exact partner_mass hd hS (hW u hu) hu huv hclose
    _ ≤ loss W δ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun v _ _ => union_mass_nonneg v _ hd)

end LRC
