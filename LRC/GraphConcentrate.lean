import LRC.GraphEncoding

/-! # Concentrating all active valuations

The estimate from one prime is summed using the p-series at 116/105.
For the finitely many exceptional primes, we use the coefficient 1/10.
Since 1/10 < 1/9, none of these primes can remain active at a terminal
frame. The initial cost depends only on the concentration constant.
-/

namespace LRC.Graph
open Finset

variable {W P : Finset ℕ}

def price (S : Finset ℕ) (p : ℕ) := if p ∈ S then 10 else 1

lemma price_pos (S : Finset ℕ) (p : ℕ) : 0 < price S p := by
  unfold price
  split <;> decide

def Cap (S : Finset ℕ) (F : Frame W P) (p i j : ℕ) : Prop :=
  price S p ^ 50 * (cell F.E p i j).card ^ 50 *
    (F.X.card * F.Y.card) ^ 29 * (p ^ gap i j) ^ 20 ≤
  ((slice F.X p i).card * (slice F.Y p j).card) ^ 29 * F.E.card ^ 50

def bad (E : Finset (ℕ × ℕ)) (p k : ℕ) :=
  E.filter fun e => 2 ≤ gap (val e.1 p) k + gap (val e.2 p) k

def levels (X : Finset ℕ) (p : ℕ) := X.image fun x => val x p

lemma slice_sum (X : Finset ℕ) (p : ℕ) :
    (∑ i ∈ levels X p, (slice X p i).card) = X.card := by
  unfold slice
  rw [sum_card_fiberwise_eq_card_filter X (levels X p) (fun x => val x p)]
  have hmem : ∀ x ∈ X, val x p ∈ levels X p := fun x hx => mem_image_of_mem _ hx
  rw [filter_true_of_mem hmem]

lemma Frame.mem_levels (F : Frame W P) (p : ℕ) (e : ℕ × ℕ) (he : e ∈ F.E) :
    (val e.1 p, val e.2 p) ∈ levels F.X p ×ˢ levels F.Y p := by
  obtain ⟨hx, hy⟩ := mem_product.mp (F.Esub he)
  exact mem_product.mpr ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hy⟩

lemma cell_sum (F : Frame W P) (p : ℕ) :
    (∑ z ∈ levels F.X p ×ˢ levels F.Y p, (cell F.E p z.1 z.2).card) = F.E.card := by
  unfold cell
  rw [sum_card_fiberwise_eq_card_filter F.E _ (fun e => (val e.1 p, val e.2 p))]
  rw [filter_true_of_mem (F.mem_levels p)]

lemma bad_sum (F : Frame W P) (p k : ℕ) :
    (∑ z ∈ levels F.X p ×ˢ levels F.Y p with 2 ≤ gap z.1 k + gap z.2 k,
      (cell F.E p z.1 z.2).card) = (bad F.E p k).card := by
  unfold cell bad
  rw [sum_card_fiberwise_eq_card_filter F.E _ (fun e => (val e.1 p, val e.2 p))]
  congr 1
  apply filter_congr
  intro e he
  exact (mem_filter.trans (and_iff_right (F.mem_levels p e he)))

def Terminal (S : Finset ℕ) : Prop :=
  ∀ {W P : Finset ℕ} (F : Frame W P), (∀ p ∈ P, 2 ≤ p) →
    (∀ p ∈ P, ∀ i j, Cap S F p i j) →
    ∃ (k : ℕ → ℕ) (E : Finset (ℕ × ℕ)), E ⊆ F.E ∧ F.E.card ≤ 2 * E.card ∧
      ∀ e ∈ E, ∀ p ∈ P, gap (val e.1 p) (k p) + gap (val e.2 p) (k p) < 2

lemma terminal_exists (H : GreenWalker) : ∃ S : Finset ℕ, Terminal S := by
  obtain ⟨C, _, hC⟩ := H
  let f : ℕ → ℝ := fun p => C * (1 / (p : ℝ) ^ (116 / 105 : ℝ))
  have hs : Summable f := (Real.summable_one_div_nat_rpow.mpr
    (by norm_num : 1 < (116 / 105 : ℝ))).mul_left C
  obtain ⟨S, hS⟩ := summable_iff_vanishing_norm.mp hs (1/2) (by norm_num)
  refine ⟨S, ?_⟩
  intro W P F hp hcap
  have he : 0 < F.E.card := card_pos.mpr F.ne
  obtain ⟨e, hmem⟩ := F.ne
  obtain ⟨hx, hy⟩ := mem_product.mp (F.Esub hmem)
  have ha : 0 < F.X.card := card_pos.mpr ⟨_, hx⟩
  have hb : 0 < F.Y.card := card_pos.mpr ⟨_, hy⟩
  have hlocal : ∀ p ∈ P, p ∉ S ∧ ∃ k : ℕ, ((bad F.E p k).card : ℝ) ≤ f p * F.E.card := by
    intro p hp'
    obtain ⟨hc, k, hk⟩ := hC p (price S p) (hp p hp') (price_pos S p)
      (levels F.X p) (levels F.Y p) (fun i => (slice F.X p i).card)
      (fun j => (slice F.Y p j).card) (fun z => (cell F.E p z.1 z.2).card)
      F.X.card F.Y.card F.E.card ha hb he (slice_sum _ _) (slice_sum _ _)
      (cell_sum F p) (fun i _ j _ => hcap p hp' i j)
    refine ⟨fun h => ?_, k, ?_⟩
    · simp [price, h] at hc
    · rw [bad_sum] at hk
      exact hk
  have hd : Disjoint P S := disjoint_left.mpr fun p hp' => (hlocal p hp').1
  choose! k hk using fun p hp' => (hlocal p hp').2
  let D := P.biUnion fun p => bad F.E p (k p)
  have hdcard : 2 * D.card ≤ F.E.card := by
    have hsum : (∑ p ∈ P, f p) ≤ 1/2 :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using (hS P hd).le)
    have hbound : (D.card : ℝ) ≤ 1/2 * F.E.card := calc
      _ ≤ ((∑ p ∈ P, (bad F.E p (k p)).card : ℕ) : ℝ) :=
        Nat.cast_le.mpr card_biUnion_le
      _ ≤ ∑ p ∈ P, f p * F.E.card := by
        rw [Nat.cast_sum]
        exact sum_le_sum hk
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hsum (by positivity)
    exact_mod_cast (show 2 * (D.card : ℝ) ≤ (F.E.card : ℝ) by linarith)
  refine ⟨k, F.E \ D, sdiff_subset, ?_, ?_⟩
  · have h := le_card_sdiff D F.E
    omega
  · intro e he' p hp'
    obtain ⟨hem, hnot⟩ := mem_sdiff.mp he'
    by_contra! h
    exact hnot (mem_biUnion.mpr ⟨p, hp', mem_filter.mpr ⟨hem, h⟩⟩)

end LRC.Graph
