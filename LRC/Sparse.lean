import LRC.Spill
import LRC.Graph

/-! # Spillover in the sparse case

Write each ordered pair with the slower runner first. Every pair contributes
at most 3/n to the normalized increase. When the reduced height is greater
than 64n, the discrepancy in each radius is at most 1/(32n), so that the
contribution is at most 17/(16n). We charge the latter amount to all
increasing pairs, and the former amount to the exceptional pairs.
-/

open Finset
namespace LRC

private def increasing (W : Finset ℕ) := (W ×ˢ W).filter fun e => e.1 < e.2

private lemma increasing_card (W : Finset ℕ) : 2 * (increasing W).card ≤ W.card ^ 2 := by
  let f := fun u v : ℕ => if u < v then 1 else 0
  have h : (increasing W).card = ∑ u ∈ W, ∑ v ∈ W, f u v := by
    unfold increasing
    rw [card_filter, sum_product]
  rw [two_mul, h]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ u ∈ W, ∑ v ∈ W, 1 := by
      refine sum_le_sum fun u _ => ?_
      rw [← sum_add_distrib]
      refine sum_le_sum fun v _ => ?_
      unfold f
      split_ifs <;> omega
    _ = _ := by simp [sq]

private lemma pair_gain {n u v : ℕ} {δ : ℝ} (hn : 0 < n) (hu : 0 < u)
    (huv : u < v) (hd : Valid δ) (he : Valid (3 / (4 * (n : ℝ))))
    (hl : 1 / (2 * (n : ℝ)) ≤ δ) :
    gain δ (3 / (4 * (n : ℝ))) u v ≤
      17 / (16 * (n : ℝ)) + (if v ≤ 64 * n * Nat.gcd u v then 3 / (n : ℝ) else 0) := by
  have hv := hu.trans huv
  have h₁ := (pair_mass hu huv.le he).2.2
  have h₂ := pair_mass hu huv.le hd
  unfold gain
  split
  · have h : 4 * (3 / (4 * (n : ℝ))) = 3 / (n : ℝ) := by ring
    rw [h] at h₁
    linarith only [h₁, h₂.1, show 0 ≤ 17 / (16 * (n : ℝ)) by positivity]
  · rename_i h
    have h' : 64 * (n : ℝ) * (Nat.gcd u v : ℝ) ≤ (v : ℝ) := by
      exact_mod_cast (lt_of_not_ge h).le
    have hd' : 2 * (Nat.gcd u v : ℝ) / v ≤ 1 / (32 * (n : ℝ)) := by
      field_simp
      linarith only [h']
    have h₃ : 4 * (3 / (4 * (n : ℝ))) - 4 * (1 / (2 * (n : ℝ))) +
        2 * (1 / (32 * (n : ℝ))) = 17 / (16 * (n : ℝ)) := by ring
    linarith only [h₁, h₂.2.1, hd', h₃, hl]

private lemma pair_sum (W : Finset ℕ) (hp : ∀ v ∈ W, 0 < v) (hn : 0 < W.card)
    {δ : ℝ} (hd : Valid δ) (he : Valid (3 / (4 * (W.card : ℝ))))
    (hl : 1 / (2 * (W.card : ℝ)) ≤ δ) :
    (∑ v ∈ W, ∑ u ∈ earlier W v, gain δ (3 / (4 * (W.card : ℝ))) u v) ≤
      (increasing W).card * (17 / (16 * (W.card : ℝ))) +
      (Graph.edges W).card * (3 / (W.card : ℝ)) := by
  let g := gain δ (3 / (4 * (W.card : ℝ)))
  have hsum : (∑ v ∈ W, ∑ u ∈ earlier W v, g u v) =
      ∑ z ∈ increasing W, g z.1 z.2 := by
    unfold increasing earlier
    simp only [sum_filter, sum_product_right]
  rw [hsum]
  calc
    _ ≤ ∑ z ∈ increasing W, (17 / (16 * (W.card : ℝ)) +
          if z.2 ≤ 64 * W.card * Nat.gcd z.1 z.2 then 3 / (W.card : ℝ) else 0) := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨hm, huv⟩ := mem_filter.mp hz
      exact pair_gain hn (hp z.1 (mem_product.mp hm).1) huv hd he hl
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      unfold increasing Graph.edges
      rw [filter_filter]

/-- Uniform loss throughout the interval of radii used for spillover,
provided fewer than n²/32 increasing pairs have reduced height at most 64n. -/
theorem sparse_loss (W : Finset ℕ) (hp : ∀ v ∈ W, 0 < v) (hn : 2 ≤ W.card)
    (hs : 32 * (Graph.edges W).card < W.card ^ 2) {δ : ℝ} (hd : Valid δ)
    (hl : 1 / (2 * (W.card : ℝ)) ≤ δ) (hr : δ ≤ 3 / (4 * (W.card : ℝ))) :
    (W.card : ℝ) / 24 ≤ loss W δ := by
  have hn' : 0 < W.card := by omega
  have hn₂ : (2 : ℝ) ≤ W.card := by exact_mod_cast hn
  have he : Valid (3 / (4 * (W.card : ℝ))) := by
    refine ⟨by positivity, ?_⟩
    field_simp
    linarith
  have hε : 2 * (W.card : ℝ) / 3 ≤ loss W (3 / (4 * (W.card : ℝ))) := by
    refine le_trans ?_ (loss_lower W hp he)
    field_simp
    linarith
  have h₁ : ((increasing W).card : ℝ) * (17 / (16 * (W.card : ℝ))) ≤
      17 * W.card / 32 := by
    have h : 2 * ((increasing W).card : ℝ) ≤ (W.card : ℝ) ^ 2 :=
      by exact_mod_cast increasing_card W
    field_simp
    linarith only [h]
  have h₂ : ((Graph.edges W).card : ℝ) * (3 / (W.card : ℝ)) ≤ 3 * W.card / 32 := by
    have h : 32 * ((Graph.edges W).card : ℝ) ≤ (W.card : ℝ) ^ 2 :=
      by exact_mod_cast hs.le
    field_simp
    linarith only [h]
  have h := (spill W hp hd he hr).trans (pair_sum W hp hn' hd he hl)
  linarith only [hε, h, h₁, h₂]

end LRC
