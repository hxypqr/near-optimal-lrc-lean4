import LRC.TypeI
import LRC.Dense
import LRC.Circle

/-! # Type I lower bounds for subfamilies and many bounded ratios -/

open MeasureTheory Finset
namespace LRC

/-- Theorem 7.2. Pairs are unordered, represented by the unique ordering u < v. -/
theorem theorem_7_2 (C η : ℝ) (hC : 1 ≤ C) (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ W : Finset ℕ, (∀ v ∈ W, 0 < v) → 2 ≤ W.card →
      η * (W.card : ℝ) ^ 2 ≤ ((Graph.heightPairs C W).card : ℝ) → κ ≤ R W (base W) := by
  obtain ⟨D,S,hd,hs,h⟩ := dense_real C η hC hη
  exact ⟨1 / ((D:ℝ) * S), by positivity, fun W hp hn he =>
    R_of_partners hp hn hd hs (h W hp hn he)⟩

theorem R_transfer {U W : Finset ℕ} (hs : U ⊆ W) (hm : 2 ≤ U.card) :
    (U.card:ℝ) / W.card * R U (base U) ≤ R W (base W) := by
  have hp : 0 < U.card := by omega
  have hb : (U.card:ℝ) / W.card * base U = base W := by
    unfold base
    field_simp
  rw [← R_scale, hb]
  exact R_mono hs (base_valid (hm.trans (card_le_card hs))).1.le

theorem improve_of_R {W : Finset ℕ} (hp : ∀ v ∈ W, 0 < v)
    (hn : 2 ≤ W.card) {α : ℝ} (ha : 0 < α) (hr : α ≤ R W (base W)) :
    (1 + α/2) / (2 * (W.card:ℝ)) < ML W (card_pos.mp (by omega)) := by
  have hu : α ≤ 1 := by
    have h := hr.trans (critical_loss hp hn).1
    have hs : goodTimes W (base W) ⊆ Set.Ioc (0:ℝ) 1 := fun _ ht => ht.1
    exact h.trans (by
      unfold uncovered
      simpa [Real.volume_real_Ioc] using measureReal_mono (μ := volume) hs (by simp [Real.volume_Ioc]))
  have hn' : (2:ℝ) ≤ W.card := by exact_mod_cast hn
  have pn : (0:ℝ) < W.card := by linarith
  let δ := (1 + α/2) / (2 * (W.card:ℝ))
  have hd : Valid δ := by
    unfold δ
    refine ⟨by positivity, ?_⟩
    field_simp
    linarith
  have hr' : α ≤ w W δ := by
    have h : δ = (1 + α/2) * base W := by unfold δ base; ring
    refine le_trans ?_ (R_le_w W hp hd)
    rw [h, R_scale]
    exact hr.trans (le_mul_of_one_le_left (ha.le.trans hr) (by linarith))
  have hgood : 0 < volume.real (goodTimes W δ) := by
    rw [good_measure W hp hd, show 2 * (W.card:ℝ) * δ = 1 + α/2 by unfold δ; field_simp]
    unfold w at hr'
    linarith
  obtain ⟨t,_,ht⟩ := time_of_measure hgood
  apply lt_ML_of_avoid (t := t)
  rintro v hv ⟨z,hz⟩
  exact (ht v hv z).not_ge hz

/-- Corollary 5.3. An arbitrarily placed subfamily in a small rational box.
All the remaining speeds can be chosen freely. -/
theorem corollary_5_3 (C : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (W U : Finset ℕ) (A B X Y : ℕ) (a b : ℕ → ℕ),
      (∀ v ∈ W, 0 < v) → ∀ hs : U ⊆ W, ∀ hm : 2 ≤ U.card,
      (A:ℝ) * B ≤ C * U.card → 0 < X → 0 < Y →
      (∀ u ∈ U, 1 ≤ a u ∧ a u ≤ A ∧ 1 ≤ b u ∧ b u ≤ B ∧ u * b u * Y = X * a u) →
      let α := (U.card:ℝ) / W.card * κ
      α ≤ R W (base W) ∧ R W (base W) ≤ uncovered W ∧
        (1 + α/2) / (2 * (W.card:ℝ)) <
          ML W (card_pos.mp (lt_of_lt_of_le (by omega : 0 < U.card) (card_le_card hs))) := by
  obtain ⟨K,hK⟩ := exists_nat_gt C
  obtain ⟨κ,hκ,h⟩ := rational_box_loss K
  refine ⟨κ,hκ,?_⟩
  intro W U A B X Y a b hp hs hm harea hX hY hrep α
  have hn := hm.trans (card_le_card hs)
  have ha : A * B ≤ K * U.card := by
    exact_mod_cast harea.trans (mul_le_mul_of_nonneg_right hK.le (by positivity))
  have hu := (h U A B X Y a b (fun u h => hp u (hs h)) hm ha hX hY hrep).1
  have hr : α ≤ R W (base W) :=
    (mul_le_mul_of_nonneg_left hu (by positivity)).trans (R_transfer hs hm)
  have pm : 0 < U.card := by omega
  have pn : 0 < W.card := by omega
  exact ⟨hr,(critical_loss hp hn).1,improve_of_R hp hn (by unfold α; positivity) hr⟩

end LRC
