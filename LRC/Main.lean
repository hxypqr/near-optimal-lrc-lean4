import LRC.Avoidance
import LRC.Circle
import LRC.Many
import LRC.Sparse

/-!
# Near optimal gap in the Lonely Runner Conjecture

Xiyu Hu and Yifan Jing, arXiv:2610.23790, Theorem 1.1.

The arithmetic and geometric estimates give a lower bound for the
normalized loss throughout a short interval of radii. Using it directly
at the enlarged radius leaves positive measure for the set of good times.
-/

open MeasureTheory
namespace LRC

/-- At every radius in the comparison window the normalized loss
is bounded below by a fixed positive multiple of the number of speeds. -/
theorem uniform_loss :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 / 24 ∧ ∀ W : Finset ℕ, (∀ v ∈ W, 0 < v) →
      2 ≤ W.card → ∀ δ : ℝ, Valid δ → 1 / (2 * (W.card : ℝ)) ≤ δ →
        δ ≤ 3 / (4 * (W.card : ℝ)) → b * W.card ≤ loss W δ := by
  obtain ⟨b,hb,h⟩ := many_loss
  refine ⟨min b (1/24), lt_min hb (by norm_num), min_le_right _ _, ?_⟩
  intro W hp hn δ hd hl hr
  rcases le_or_gt (W.card ^ 2) (32 * (Graph.edges W).card) with hmany | hfew
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (h W hp hn hmany δ hd)
  · refine le_trans ?_ (sparse_loss W hp hn hfew hd hl hr)
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq (by ring)

/-- Positive measure, with the same absolute constant in the radius and
the lower bound on the measure of the uncovered set. -/
theorem positive_measure :
    ∃ c : ℝ, 0 < c ∧ ∀ W : Finset ℕ, (∀ v ∈ W, 0 < v) → 2 ≤ W.card →
      c ≤ volume.real (goodTimes W ((1+c) / (2 * (W.card : ℝ)))) := by
  obtain ⟨b,hb,hb',h⟩ := uniform_loss
  refine ⟨b/4, by positivity, ?_⟩
  intro W hp hn
  have hn' : (2 : ℝ) ≤ W.card := by exact_mod_cast hn
  have hn₀ : 0 < (W.card : ℝ) := by linarith
  let δ := (1 + b/4) / (2 * (W.card : ℝ))
  have hl : 1 / (2 * (W.card : ℝ)) ≤ δ :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hr : δ ≤ 3 / (4 * (W.card : ℝ)) := by
    unfold δ
    field_simp
    linarith
  have hd : Valid δ := by
    refine ⟨lt_of_lt_of_le (by positivity) hl, lt_of_le_of_lt hr ?_⟩
    field_simp
    linarith
  rw [good_measure W hp hd]
  have hδ : 2 * (W.card : ℝ) * δ = 1 + b/4 := by unfold δ; field_simp
  have hh := mul_le_mul_of_nonneg_right (h W hp hn δ hd hl hr) hd.1.le
  nlinarith only [hh, hδ, congrArg (b * ·) hδ, sq_nonneg b]

/-- Real-time formulation, with all quantifiers over integers explicit. -/
theorem lonely_time :
    ∃ c : ℝ, 0 < c ∧ ∀ W : Finset ℕ, (∀ v ∈ W, 0 < v) → 2 ≤ W.card →
      ∃ t ∈ Set.Ioc (0:ℝ) 1, ∀ v ∈ W, ∀ z : ℤ,
        (1+c) / (2 * (W.card : ℝ)) < |(v : ℝ) * t - z| := by
  obtain ⟨c,hc,h⟩ := positive_measure
  exact ⟨c,hc,fun W hp hn => time_of_measure (hc.trans_le (h W hp hn))⟩

/-- Hu–Jing, Theorem 1.1. There is a single absolute improvement over
the union bound for every set of at least two distinct positive speeds. -/
theorem theorem_1_1 :
    ∃ c : ℝ, 0 < c ∧ ∀ W : Finset ℕ, (∀ v ∈ W, 0 < v) → ∀ hn : 2 ≤ W.card,
      (1+c) / (2 * (W.card : ℝ)) < ML W (Finset.card_pos.mp (by omega)) := by
  obtain ⟨c,hc,h⟩ := lonely_time
  refine ⟨c,hc,fun W hp hn => ?_⟩
  obtain ⟨t,_,ht⟩ := h W hp hn
  apply lt_ML_of_avoid (t := t)
  intro v hv
  rintro ⟨z,hz⟩
  exact (ht v hv z).not_ge hz

end LRC
