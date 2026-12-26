import LRC.PairBasic

/-! # Measurable periodic Bohr indicators -/

open MeasureTheory
open scoped Classical

namespace LRC

/-- The real-valued indicator of the periodic Bohr set. -/
noncomputable def flag (v : ℕ) (δ t : ℝ) : ℝ := if hit v δ t then 1 else 0

theorem flag_periodic (v : ℕ) (δ : ℝ) : Function.Periodic (flag v δ) 1 := by
  intro t
  have h : hit v δ (t + 1) ↔ hit v δ t := by
    constructor
    · rintro ⟨z,hz⟩
      refine ⟨z - v, ?_⟩
      push_cast
      convert hz using 2
      ring
    · rintro ⟨z,hz⟩
      refine ⟨z + v, ?_⟩
      push_cast
      convert hz using 2
      ring
  simp only [flag, h]

theorem flag_measurable (v : ℕ) (δ : ℝ) : Measurable (flag v δ) := by
  have hm : MeasurableSet {t | hit v δ t} := by
    rw [show {t | hit v δ t} = ⋃ z : ℤ, {t : ℝ | |v * t - z| ≤ δ} by
      ext t; simp [hit]]
    exact MeasurableSet.iUnion fun z => isClosed_le (by fun_prop) continuous_const |>.measurableSet
  exact Measurable.ite hm measurable_const measurable_const

end LRC
