import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card

/-!
# Coloring a finite family of intervals

This gives the real-line coloring lemma of Hu–Jing, Section 4. It works on
any linear order, including interval endpoints. The intervals have labels
so several with identical endpoints may be counted separately.

Remove the interval with largest left endpoint. On its right, the remaining
active sets decrease by inclusion. In the largest one of size below `k`,
choose an unused color. It works at every point that needs a new color.
-/

open Finset
open scoped Classical
namespace LRC

variable {ι α : Type*} [LinearOrder α]

/-- Labels of the closed intervals containing a given point. -/
def activeIntervals (I : Finset ι) (l r : ι → α) (x : α) : Finset ι :=
  I.filter fun i => l i ≤ x ∧ x ≤ r i

private theorem active_antitone {I : Finset ι} {l r : ι → α} {a x y : α}
    (hl : ∀ i ∈ I, l i ≤ a) (hax : a ≤ x) (hxy : x ≤ y) :
    activeIntervals I l r y ⊆ activeIntervals I l r x := by
  intro i hi
  obtain ⟨hi, _, hir⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi, (hl i hi).trans hax, hxy.trans hir⟩

private theorem available_color {k : ℕ} (hk : 0 < k)
    (I : Finset ι) (l r : ι → α) (a : α) (hl : ∀ i ∈ I, l i ≤ a)
    (c : ι → Fin k) : ∃ d : Fin k, ∀ x, a ≤ x → (activeIntervals I l r x).card < k →
      d ∉ (activeIntervals I l r x).image c := by
  let sparse := I.powerset.filter fun S =>
    S.card < k ∧ ∃ x, a ≤ x ∧ S = activeIntervals I l r x
  have mem (x : α) (hx : a ≤ x) (h : (activeIntervals I l r x).card < k) :
      activeIntervals I l r x ∈ sparse :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), h, x, hx, rfl⟩
  by_cases hs : sparse.Nonempty
  · obtain ⟨S, hS, hmax⟩ := exists_max_image sparse Finset.card hs
    obtain ⟨_, hsize, y, hy, rfl⟩ := mem_filter.mp hS
    have hc : ((activeIntervals I l r y).image c).card < (univ : Finset (Fin k)).card := by
      rw [card_univ, Fintype.card_fin]
      exact card_image_le.trans_lt hsize
    obtain ⟨d, _, hd⟩ := exists_mem_notMem_of_card_lt_card hc
    refine ⟨d, fun x hx h => ?_⟩
    have hsub : activeIntervals I l r x ⊆ activeIntervals I l r y := by
      rcases le_total y x with hxy | hxy
      · exact active_antitone hl hy hxy
      · exact (eq_of_subset_of_card_le (active_antitone hl hx hxy)
          (hmax _ (mem x hx h))).symm.subset
    exact fun hmem => hd (image_mono c hsub hmem)
  · exact ⟨⟨0, hk⟩, fun x hx h => False.elim (hs ⟨_, mem x hx h⟩)⟩

/-- Hu–Jing, Lemma 4.1. There is a coloring of the intervals with the
maximum possible number of colors visible at every point of the line. -/
theorem interval_coloring (I : Finset ι) (l r : ι → α) {k : ℕ} (hk : 0 < k) :
    ∃ c : ι → Fin k, ∀ x, ((activeIntervals I l r x).image c).card =
      min (activeIntervals I l r x).card k := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases hn : I.Nonempty
    · obtain ⟨i, hi, hmax⟩ := exists_max_image I l hn
      let J := I.erase i
      obtain ⟨c, hc⟩ := ih J (erase_ssubset hi)
      obtain ⟨d, hd⟩ := available_color hk J l r (l i)
        (fun j hj => hmax j (mem_erase.mp hj).2) c
      let c' : ι → Fin k := fun j => if j = i then d else c j
      refine ⟨c', fun x => ?_⟩
      have hc' : (activeIntervals J l r x).image c' = (activeIntervals J l r x).image c := by
        refine image_congr fun j hj => ?_
        exact if_neg (mem_erase.mp (mem_filter.mp hj).1).1
      have hJ : insert i J = I := insert_erase hi
      have hactive : activeIntervals I l r x =
          if l i ≤ x ∧ x ≤ r i then insert i (activeIntervals J l r x) else
            activeIntervals J l r x := by
        rw [← hJ]
        simp only [activeIntervals, filter_insert]
      rw [hactive]
      by_cases h : l i ≤ x ∧ x ≤ r i
      · rw [if_pos h, image_insert, hc', show c' i = d from if_pos rfl]
        have hnot : i ∉ activeIntervals J l r x := fun him =>
          (mem_erase.mp (mem_filter.mp him).1).1 rfl
        rw [card_insert_of_notMem hnot]
        by_cases hlt : (activeIntervals J l r x).card < k
        · rw [card_insert_of_notMem (hd x h.1 hlt), hc x]
          omega
        · have hfull : ((activeIntervals J l r x).image c).card = k := by
            rw [hc x, min_eq_right (le_of_not_gt hlt)]
          have hall : (activeIntervals J l r x).image c = univ := by
            apply eq_of_subset_of_card_le (subset_univ _)
            rw [card_univ, Fintype.card_fin, hfull]
          rw [hall, insert_eq_of_mem (mem_univ d), card_univ, Fintype.card_fin]
          omega
      · rw [if_neg h, hc', hc x]
    · exact ⟨fun _ => ⟨0, hk⟩, fun x => by simp [activeIntervals, not_nonempty_iff_eq_empty.mp hn]⟩

end LRC
