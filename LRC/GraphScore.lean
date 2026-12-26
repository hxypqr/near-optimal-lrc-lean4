import LRC.GraphBasic

/-! # Recovering density and area from the penalized graph score -/

open Finset

namespace LRC.Graph

private theorem score_bounds {n e s b K : ℕ} (he : 0 < e)
    (hes : e ≤ s) (hsn : s ≤ n ^ 2) (hschur : e ^ 2 ≤ 16 * s * b)
    (hscore : n ^ 2 * s ^ 29 * b ^ 20 ≤ K * e ^ 50) :
    n ^ 2 ≤ (K * 16 ^ 20) * e ∧ b ≤ (K * 16 ^ 20) * n ^ 2 := by
  have hs := he.trans_le hes
  have hn := hs.trans_le hsn
  have hb : 0 < b := by
    by_contra! hb
    rw [Nat.eq_zero_of_le_zero hb, mul_zero] at hschur
    exact (not_lt_of_ge hschur) (by positivity)
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < s ^ 29 * b ^ 20 by positivity)
    calc
      _ = n ^ 2 * s ^ 29 * b ^ 20 := by ring
      _ ≤ K * e ^ 50 := hscore
      _ = K * ((e ^ 2) ^ 20 * e ^ 9 * e) := by ring
      _ ≤ K * ((16 * s * b) ^ 20 * s ^ 9 * e) := by gcongr
      _ = _ := by ring
  · have h₁ : b ^ 20 ≤ K * n ^ 40 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < n ^ 2 * s ^ 29 by positivity)
      calc
        _ ≤ K * e ^ 50 := hscore
        _ = K * (e ^ 29 * e ^ 21) := by ring
        _ ≤ K * (s ^ 29 * (n ^ 2) ^ 21) := by
          have := hes.trans hsn
          gcongr
        _ = _ := by ring
    apply (Nat.pow_le_pow_iff_left (by decide : 20 ≠ 0)).mp
    calc
      _ ≤ K * n ^ 40 := h₁
      _ ≤ (K * 16 ^ 20) ^ 20 * n ^ 40 := by
        have h₂ : K ≤ K * 16 ^ 20 := Nat.le_mul_of_pos_right _ (by decide)
        exact Nat.mul_le_mul_right _ (h₂.trans (Nat.le_self_pow (by decide) _))
      _ = _ := by ring

/-- Schur's estimate and a lower bound on the score give a fixed proportion
of all pairs and a uniform quadratic bound on the product of the side lengths. -/
theorem conclude (K : ℕ) (hK : 0 < K)
    (schur : ∀ {W : Finset ℕ} (g : Grid W),
      g.E.card ^ 2 ≤ 16 * (g.X.card * g.Y.card) * (g.U * g.V)) :
    ∃ D : ℕ, 0 < D ∧ ∀ {W : Finset ℕ} (g : Grid W), 2 ≤ W.card → 0 < g.E.card →
      W.card ^ 2 * (g.X.card * g.Y.card) ^ 29 * (g.U * g.V) ^ 20 ≤ K * g.E.card ^ 50 →
      W.card ^ 2 ≤ D * g.E.card ∧ g.U * g.V ≤ D * W.card ^ 2 := by
  refine ⟨K * 16 ^ 20, by positivity, ?_⟩
  intro W g _ he hscore
  have hs := Finset.card_le_card g.Esub
  rw [Finset.card_product] at hs
  exact score_bounds he hs (by
    rw [sq]
    exact Nat.mul_le_mul (Finset.card_le_card g.Xsub) (Finset.card_le_card g.Ysub))
    (schur g) hscore

end LRC.Graph
