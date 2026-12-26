import LRC.Graph
import LRC.Extract
import LRC.Box
import LRC.PairBasic
import LRC.Concentration

/-!
# From many moderate ratios to many small ratios

In the dense box, the speeds without a smaller partner form at most half
the family, by the compression argument. For a singleton extracted box
the total number of speeds is already bounded, so one edge suffices.
-/

open Finset
open scoped Classical

namespace LRC

/-- A positive proportion of the speeds have a smaller partner at
uniformly bounded reduced height. -/
theorem dense_general (gw : Graph.GreenWalker) (C M : ℕ) (hC : 0 < C) (hM : 0 < M) :
    ∃ D S : ℕ, 0 < D ∧ 0 < S ∧ ∀ W : Finset ℕ, (∀ u ∈ W, 0 < u) → 2 ≤ W.card →
      W.card ^ 2 ≤ M * (Graph.edgesAt C W).card →
      W.card ≤ D * (W.filter fun v => ∃ u ∈ W, u < v ∧ v ≤ S * Nat.gcd u v).card := by
  obtain ⟨K,hK,hgrid⟩ := Graph.extract_general gw schur C M hC hM
  obtain ⟨d,hd,hbox⟩ := extract_box K hK
  obtain ⟨s,hs,hpair⟩ := box_close_pair d
  let S := s + C * d
  refine ⟨d * 2, S, by positivity, by unfold S; positivity, ?_⟩
  intro W hW hn he
  obtain ⟨g,hg,hUV⟩ := hgrid W hW hn he
  obtain ⟨T,hTW,hT,hrep⟩ := hbox W hW hn g hg hUV
  let R := W.filter fun v => ∃ u ∈ W, u < v ∧ v ≤ S * Nat.gcd u v
  change W.card ≤ d * 2 * R.card
  rw [mul_assoc]
  by_cases ht : 2 ≤ T.card
  · have hsmall : 2 * (T \ R).card ≤ T.card := by
      by_contra! hlarge
      obtain ⟨A,B,r,a,b,hr,harea,hrp⟩ := hrep
      have hrp' : ∀ u ∈ T, 1 ≤ a u ∧ a u ≤ A ∧ 1 ≤ b u ∧ b u ≤ B ∧
          u * b u * 1 = r * a u := by
        intro u hu
        obtain ⟨ha,hA,hb,hB,h⟩ := hrp u hu
        exact ⟨ha,hA,hb,hB,by rw [mul_one, h]⟩
      obtain ⟨u,hu,v,hv,huv,hgcd⟩ :=
        hpair T (T \ R) A B r 1 a b (fun u hu => hW _ (hTW hu)) ht harea hr
          (by decide) hrp' sdiff_subset hlarge
      exact (mem_sdiff.mp hv).2 (mem_filter.mpr
        ⟨hTW (mem_sdiff.mp hv).1, u, hTW (mem_sdiff.mp hu).1, huv,
          hgcd.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))⟩)
    have hs' : T.card ≤ (T \ R).card + R.card := by
      have hsub : T ⊆ (T \ R) ∪ R := by
        intro t ht'
        by_cases h : t ∈ R
        · exact mem_union.mpr (.inr h)
        · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨ht',h⟩))
      exact (card_le_card hsub).trans (card_union_le _ _)
    exact hT.trans (Nat.mul_le_mul_left _ (by omega))
  · have hn' := hT.trans (Nat.mul_le_mul_left _ (show T.card ≤ 1 by omega))
    rw [mul_one] at hn'
    have he' : 0 < (Graph.edgesAt C W).card := by
      have : 0 < W.card ^ 2 := pow_pos (by omega) _
      by_contra! hempty
      rw [Nat.eq_zero_of_le_zero hempty, mul_zero] at he
      omega
    obtain ⟨⟨u,v⟩,h⟩ := card_pos.mp he'
    obtain ⟨hmem,huv,hgcd⟩ := mem_filter.mp h
    obtain ⟨hu,hv⟩ := mem_product.mp hmem
    have hbound : C * W.card ≤ S :=
      (Nat.mul_le_mul_left _ hn').trans (Nat.le_add_left _ _)
    have hv' : v ∈ R := mem_filter.mpr
      ⟨hv,u,hu,huv,hgcd.trans (Nat.mul_le_mul_right _ hbound)⟩
    exact hn'.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide)
      (card_pos.mpr ⟨v,hv'⟩)))

/-- The comparison argument uses the fixed parameters C = 64 and M = 32. -/
theorem dense (gw : Graph.GreenWalker) :
    ∃ D S : ℕ, 0 < D ∧ 0 < S ∧ ∀ W : Finset ℕ, (∀ u ∈ W, 0 < u) → 2 ≤ W.card →
      W.card ^ 2 ≤ 32 * (Graph.edges W).card →
      W.card ≤ D * (W.filter fun v => ∃ u ∈ W, u < v ∧ v ≤ S * Nat.gcd u v).card :=
  dense_general gw 64 32 (by decide) (by decide)

/-- Unordered pairs in the hypothesis of Hu–Jing, Theorem 7.2.
The order u < v chooses exactly one representative of each pair. -/
noncomputable def Graph.heightPairs (C : ℝ) (W : Finset ℕ) :=
  (W ×ˢ W).filter fun e =>
    e.1 < e.2 ∧ (height e.1 e.2 : ℝ) ≤ C * W.card

private lemma heightPairs_subset {C : ℝ} {c : ℕ} (hc : C ≤ c) (W : Finset ℕ) :
    Graph.heightPairs C W ⊆ Graph.edgesAt c W := by
  intro e he
  obtain ⟨hem, hlt, h⟩ := mem_filter.mp he
  have h' : height e.1 e.2 ≤ c * W.card := by
    exact_mod_cast h.trans (mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ W.card))
  exact mem_filter.mpr ⟨hem, hlt, (height_mul_gcd e.1 e.2).symm.trans_le
    (Nat.mul_le_mul_right _ h')⟩

/-- Real-parameter form of the graph conclusion behind Theorem 7.2.
The constants are independent of the number and size of the speeds. -/
theorem dense_real (C η : ℝ) (hC : 1 ≤ C) (hη : 0 < η) :
    ∃ D S : ℕ, 0 < D ∧ 0 < S ∧ ∀ W : Finset ℕ, (∀ u ∈ W, 0 < u) → 2 ≤ W.card →
      η * (W.card : ℝ) ^ 2 ≤ ((Graph.heightPairs C W).card : ℝ) →
      W.card ≤ D * (W.filter fun v => ∃ u ∈ W, u < v ∧ v ≤ S * Nat.gcd u v).card := by
  obtain ⟨c, hc⟩ := exists_nat_gt C
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / η)
  have hc' : 0 < c := by exact_mod_cast (show (0 : ℝ) < c by linarith)
  have hM' : 0 < M := by exact_mod_cast (lt_trans (by positivity : 0 < 1 / η) hM)
  obtain ⟨D, S, hD, hS, h⟩ := dense_general Graph.greenWalker c M hc' hM'
  refine ⟨D, S, hD, hS, ?_⟩
  intro W hW hn he
  apply h W hW hn
  have hm : 1 ≤ M * η := ((div_lt_iff₀ hη).mp hM).le
  have hsub : ((Graph.heightPairs C W).card : ℝ) ≤ (Graph.edgesAt c W).card :=
    Nat.cast_le.mpr (card_le_card (heightPairs_subset hc.le W))
  have hreal : (W.card : ℝ) ^ 2 ≤ M * ((Graph.edgesAt c W).card : ℝ) := calc
    _ ≤ (M * η) * (W.card : ℝ) ^ 2 := le_mul_of_one_le_left (by positivity) hm
    _ = M * (η * (W.card : ℝ) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (he.trans hsub) (by positivity)
  exact_mod_cast hreal

end LRC
