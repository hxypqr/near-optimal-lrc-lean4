import LRC.PairBasic

/-! # Maximum loneliness on the unit circle -/

namespace LRC
noncomputable section

/-- The minimum distance to the origin among all speeds at time `t`. -/
def separation (W : Finset ℕ) (h : W.Nonempty) (t : UnitAddCircle) : ℝ :=
  W.inf' h (fun v => ‖v • t‖)

/-- Maximum loneliness, taken over the torus. -/
def ML (W : Finset ℕ) (h : W.Nonempty) : ℝ :=
  sSup (Set.range (separation W h))

theorem continuous_separation (W : Finset ℕ) (h : W.Nonempty) :
    Continuous (separation W h) := by
  have h' : Continuous (W.inf' h (fun v (t : UnitAddCircle) => ‖v • t‖)) :=
    Continuous.finset_inf' h fun i _ => (continuous_id.nsmul i).norm
  simpa [show separation W h = W.inf' h (fun v (t : UnitAddCircle) => ‖v • t‖) by
    ext t; simp [separation, Finset.inf'_apply]] using h'

theorem ML_attained (W : Finset ℕ) (h : W.Nonempty) :
    ∃ t : UnitAddCircle, separation W h t = ML W h :=
  (isCompact_range (continuous_separation W h)).sSup_mem (Set.range_nonempty _)

theorem lt_ML_of_avoid {W : Finset ℕ} (h : W.Nonempty) {t δ : ℝ}
    (ht : ∀ v ∈ W, ¬ hit v δ t) : δ < ML W h := by
  have hsep : δ < separation W h (t : UnitAddCircle) := by
    apply (Finset.lt_inf'_iff h).mpr
    intro v hv
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, UnitAddCircle.norm_eq]
    exact lt_of_not_ge (fun hx => ht v hv ⟨_,hx⟩)
  exact hsep.trans_le (le_csSup (isCompact_range (continuous_separation W h)).bddAbove
    (Set.mem_range_self _))

end
end LRC
