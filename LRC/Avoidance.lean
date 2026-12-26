import LRC.Spill

/-!
# Uncovered times and normalized loss

We use the fundamental domain (0,1]. Endpoints of all forbidden arcs
belong to the forbidden set, so the separation inequality is strict.
-/

open MeasureTheory
open scoped Classical
noncomputable section
namespace LRC

def goodTimes (W : Finset ℕ) (δ : ℝ) : Set ℝ :=
  {t | t ∈ Set.Ioc (0:ℝ) 1 ∧ ∀ v ∈ W, ∀ z : ℤ, δ < |(v : ℝ) * t - z|}

theorem good_iff (W : Finset ℕ) (δ t : ℝ) :
    t ∈ goodTimes W δ ↔ t ∈ Set.Ioc (0:ℝ) 1 ∧ ¬ covered W δ t := by
  simp [goodTimes, covered, hit]

theorem good_measure (W : Finset ℕ) (hw : ∀ v ∈ W, 0 < v) {δ : ℝ} (hd : Valid δ) :
    volume.real (goodTimes W δ) = 1 - 2 * W.card * δ + loss W δ * δ := by
  let A := {t | ¬ covered W δ t}
  have hm : MeasurableSet A := by
    rw [show A = {t | unionFlag W δ t = 0} by ext; simp [unionFlag,A]]
    exact measurableSet_eq_fun (union_obs W δ).2.1 measurable_const
  have h : (fun t => 1 - unionFlag W δ t) = A.indicator (fun _ => (1 : ℝ)) := by
    ext t
    by_cases hc : covered W δ t <;> simp [Set.indicator, A, unionFlag, hc]
  have hs : Set.Ioc (0:ℝ) 1 ∩ A = goodTimes W δ := by
    ext t
    exact (good_iff W δ t).symm
  calc
    _ = ∫ t in (0:ℝ)..1, 1 - unionFlag W δ t := by
      rw [h, intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hm, hs,
        setIntegral_const, smul_eq_mul, mul_one]
    _ = _ := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (union_obs _ _).int,
        intervalIntegral.integral_const, smul_eq_mul, loss_eq W hw hd]
      have := hd.1
      field_simp
      ring

theorem time_of_measure {W : Finset ℕ} {δ : ℝ}
    (h : 0 < volume.real (goodTimes W δ)) :
    ∃ t ∈ Set.Ioc (0:ℝ) 1, ∀ v ∈ W, ∀ z : ℤ, δ < |(v : ℝ) * t - z| := by
  have hn : (goodTimes W δ).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty] at h
    simp at h
  obtain ⟨t, ht⟩ := hn
  exact ⟨t,ht⟩

end LRC
