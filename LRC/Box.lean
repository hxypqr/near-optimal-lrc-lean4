import LRC.BoxSieve
import Mathlib.Tactic.Ring

/-!
# The rational-box lemma

Section 5, combinatorial step of Lemma 5.1. If a rational box of area at most
`K * |U|` contains the speeds in `U`, every subset containing more than half
of them contains two speeds of bounded reduced ratio. See `LRC.BoxSieve` for
the uniform compression of the two coordinates used here.
-/

open Finset

namespace LRC

namespace Box

private theorem height_of_relation {u v i j : ℕ} (hi : 0 < i) (hu : 0 < u)
    (h : u * i = v * j) : v ≤ i * Nat.gcd u v := by
  have hd : v ∣ Nat.gcd (i * u) (i * v) := by
    apply Nat.dvd_gcd
    · rw [mul_comm i, h]
      exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
  rw [Nat.gcd_mul_left] at hd
  exact Nat.le_of_dvd (Nat.mul_pos hi (Nat.gcd_pos_of_pos_left _ hu)) hd

private theorem compressed_relation {M u v a b c d : ℕ}
    (hb : 0 < b) (hc : 0 < c) (h : u * (b * c) = v * (d * a))
    (hac : quotient M a = quotient M c) (hbd : quotient M b = quotient M d) :
    u * (factor M b * factor M c) = v * (factor M d * factor M a) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (quotient_pos M hb) (quotient_pos M hc))
  calc
    _ = u * ((factor M b * quotient M b) * (factor M c * quotient M c)) := by ring
    _ = v * ((factor M d * quotient M d) * (factor M a * quotient M a)) := by
      simp only [factor_quotient, h]
    _ = _ := by rw [hac, hbd]; ring

private theorem small_product {P M A B : ℕ} (hP : 0 < P) (hM : 0 < M)
    (hφ : P * M.totient ≤ M) (hd : ∀ g : ℕ, 0 < g → g ≤ P → g ∣ M) :
    (values M A).card * (values M B).card ≤ 1 ∨
    P * ((values M A).card * (values M B).card) ≤ 3 * (A * B) := by
  by_cases hA : M ≤ A
  · right
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul (card_values hP hM hφ hd hA) (card_values_le _ _)
  by_cases hB : M ≤ B
  · right
    rw [mul_comm (values M A).card, mul_comm A, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul (card_values hP hM hφ hd hB) (card_values_le _ _)
  left
  exact (Nat.mul_le_mul (card_values_short (le_of_not_ge hA))
    (card_values_short (le_of_not_ge hB))).trans (by decide)

end Box

open Box

/-- Every strict majority in a dense rational box has a bounded-height pair.
The constant `S` depends only on the density parameter `K`. -/
theorem box_close_pair (K : ℕ) : ∃ S : ℕ, 0 < S ∧
    ∀ (U T : Finset ℕ) (A B X Y : ℕ) (a b : ℕ → ℕ),
    (∀ u ∈ U, 0 < u) → 2 ≤ U.card → A * B ≤ K * U.card → 0 < X → 0 < Y →
    (∀ u ∈ U, 1 ≤ a u ∧ a u ≤ A ∧ 1 ≤ b u ∧ b u ≤ B ∧ u * b u * Y = X * a u) →
    T ⊆ U → U.card < 2 * T.card → ∃ u ∈ T, ∃ v ∈ T, u < v ∧ v ≤ S * Nat.gcd u v := by
  let P := 6 * K + 1
  have hP : 0 < P := Nat.succ_pos _
  obtain ⟨M, hM, hφ, hd⟩ := exists_modulus P
  let S := (M ^ 2 * M.factorial) * (M ^ 2 * M.factorial)
  refine ⟨S, by dsimp [S]; positivity, ?_⟩
  intro U T A B X Y a b hpos hU harea _ hY hrep hsub hT
  let f := fun u => (quotient M (a u), quotient M (b u))
  have hm : Set.MapsTo f T ((values M A ×ˢ values M B : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro u hu
    obtain ⟨ha, hA, hb, hB, _⟩ := hrep u (hsub hu)
    change (quotient M (a u), quotient M (b u)) ∈ (values M A ×ˢ values M B : Finset (ℕ × ℕ))
    exact mem_product.mpr ⟨mem_image.mpr ⟨a u, mem_Icc.mpr ⟨ha, hA⟩, rfl⟩,
      mem_image.mpr ⟨b u, mem_Icc.mpr ⟨hb, hB⟩, rfl⟩⟩
  have hlt : (values M A ×ˢ values M B).card < T.card := by
    rw [card_product]
    rcases small_product (A := A) (B := B) hP hM hφ hd with h | h
    · omega
    apply Nat.lt_of_mul_lt_mul_left
    calc
      _ ≤ 3 * (A * B) := h
      _ ≤ 3 * (K * U.card) := Nat.mul_le_mul_left _ harea
      _ ≤ 3 * (K * (2 * T.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hT.le)
      _ = 6 * K * T.card := by ring
      _ < P * T.card := by
        rw [show P = 6 * K + 1 from rfl, Nat.add_mul, one_mul]
        omega
  have he : ∀ u ∈ T, ∀ v ∈ T, f u = f v → v ≤ S * Nat.gcd u v := by
    intro u hu v hv hf
    obtain ⟨_, _, hbu, _, heu⟩ := hrep u (hsub hu)
    obtain ⟨hav, _, _, _, hev⟩ := hrep v (hsub hv)
    have h : u * (b u * a v) = v * (b v * a u) := by
      apply Nat.eq_of_mul_eq_mul_left hY
      calc
        _ = u * b u * Y * a v := by ring
        _ = v * b v * Y * a u := by rw [heu, hev]; ring
        _ = _ := by ring
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hf
    have h' := compressed_relation hbu hav h h₁ h₂
    exact (height_of_relation (Nat.mul_pos (factor_pos M hbu) (factor_pos M hav))
      (hpos u (hsub hu)) h').trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (factor_le hM _) (factor_le hM _)))
  obtain ⟨u, hu, v, hv, hne, hf⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt hm
  rcases lt_or_gt_of_ne hne with huv | hvu
  · exact ⟨u, hu, v, hv, huv, he u hu v hv hf⟩
  · exact ⟨v, hv, u, hu, hvu, he v hv u hu hf.symm⟩

end LRC
