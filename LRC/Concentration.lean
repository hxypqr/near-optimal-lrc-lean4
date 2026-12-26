import LRC.ConcentrationBounds

/-! # Normalizing the finite Green–Walker estimate

The two index sets need not coincide. We extend each array by zero to
a common square, normalize by the indicated totals and take
`t = p ^ (-20/50)`. The factor from the tail bound is then exactly
`1 / p ^ (116/105)`.
-/
namespace LRC.Graph
open Finset
noncomputable section
namespace GW

private def theta (p : ℕ) := (p : ℝ) ^ (-(20 / 50 : ℝ))

private lemma theta_nonneg (p : ℕ) : 0 ≤ theta p := by
  unfold theta
  positivity

private lemma theta_pow (p : ℕ) : theta p ^ 50 = ((p : ℝ) ^ 20)⁻¹ := by
  unfold theta
  rw [← Real.rpow_mul_natCast (by positivity)]
  rw [show -(20 / 50 : ℝ) * (50 : ℕ) = -((20 : ℕ) : ℝ) by norm_num]
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

private lemma theta_tail (p : ℕ) :
    theta p ^ (58 / 21 : ℝ) = 1 / (p : ℝ) ^ (116 / 105 : ℝ) := by
  unfold theta
  rw [← Real.rpow_mul (by positivity),
    show -(20 / 50 : ℝ) * (58 / 21 : ℝ) = -(116 / 105 : ℝ) by norm_num,
    Real.rpow_neg (by positivity), one_div]

private lemma theta_bound {p : ℕ} (hp : 2 ≤ p) : theta p ≤ 79 / 100 := by
  apply le_of_pow_le_pow_left₀ (by decide : 50 ≠ 0) (by norm_num)
  rw [theta_pow]
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp
  calc
    _ ≤ ((2 : ℝ) ^ 20)⁻¹ := by gcongr
    _ ≤ _ := by norm_num

private def normalized {ι : Type*} [DecidableEq ι] (T : Finset ι) (f : ι → ℕ)
    (A : ℕ) (x : ι) : ℝ := if x ∈ T then (f x : ℝ) / A else 0

private lemma normalized_nn {ι : Type*} [DecidableEq ι] (T : Finset ι) (f : ι → ℕ)
    (A : ℕ) (x : ι) : 0 ≤ normalized T f A x := by
  unfold normalized
  split <;> positivity

private lemma normalized_sum {ι : Type*} [DecidableEq ι] {T S : Finset ι}
    {f : ι → ℕ} {A : ℕ} (hTS : T ⊆ S) (ha : 0 < A) (h : (∑ x ∈ T, f x) = A) :
    ∑ x ∈ S, normalized T f A x = 1 := by
  unfold normalized
  rw [sum_ite_mem, inter_eq_right.mpr hTS, ← sum_div, ← Nat.cast_sum, h, div_self]
  positivity

private lemma pointwise {p L a b m A B M r : ℕ} (hp : 2 ≤ p)
    (ha : 0 < A) (hb : 0 < B) (hm : 0 < M)
    (h : L ^ 50 * m ^ 50 * (A * B) ^ 29 * (p ^ r) ^ 20 ≤ (a * b) ^ 29 * M ^ 50) :
    ((L : ℝ) * ((m : ℝ) / M)) ^ 50 ≤
      (theta p ^ r) ^ 50 * ((a : ℝ) / A * (b / (B : ℝ))) ^ 29 := by
  have h' : (L : ℝ) ^ 50 * (m : ℝ) ^ 50 * ((A : ℝ) * B) ^ 29 * ((p : ℝ) ^ r) ^ 20 ≤
      ((a : ℝ) * b) ^ 29 * (M : ℝ) ^ 50 := by exact_mod_cast h
  have hp' : 0 < p := by omega
  rw [← pow_mul, Nat.mul_comm r 50, pow_mul, theta_pow, inv_pow,
    ← pow_mul, Nat.mul_comm 20 r, pow_mul]
  field_simp
  convert h' using 1 <;> ring

private lemma transfer_tail {S : Finset (ℕ × ℕ)} {I J : Finset ℕ} {m : ℕ × ℕ → ℕ}
    {M : ℕ} (hsub : I ×ˢ J ⊆ S) (k : ℕ) :
    ((∑ z ∈ I ×ˢ J with 2 ≤ gap z.1 k + gap z.2 k, m z : ℕ) : ℝ) / M =
      ∑ z ∈ S with 2 ≤ gap z.1 k + gap z.2 k, normalized (I ×ˢ J) m M z := by
  rw [Nat.cast_sum, sum_div]
  calc
    _ = ∑ z ∈ I ×ˢ J with 2 ≤ gap z.1 k + gap z.2 k, normalized (I ×ˢ J) m M z := by
      refine sum_congr rfl fun z hz => ?_
      exact (if_pos (mem_filter.mp hz).1).symm
    _ = _ := by
      refine sum_subset (filter_subset_filter _ hsub) ?_
      intro z hz hn
      have hout : z ∉ I ×ˢ J := fun hi => hn (mem_filter.mpr ⟨hi, (mem_filter.mp hz).2⟩)
      exact if_neg hout

private theorem fromTail (htail : ∀ W : Weights, ∃ k : ℕ,
    (∑ z ∈ W.S ×ˢ W.S with 2 ≤ gap z.1 k + gap z.2 k, W.m z) ≤
      (80 * 4000 ^ 58) * W.t ^ (58 / 21 : ℝ)) : GreenWalker := by
  refine ⟨80 * 4000 ^ 58, mul_pos (by norm_num) (pow_pos (by norm_num) _), ?_⟩
  intro p L hp hL I J a b m A B M ha hb hm sa sb sm h
  have hsub : I ×ˢ J ⊆ (I ∪ J) ×ˢ (I ∪ J) :=
    product_subset_product subset_union_left subset_union_right
  let W : Weights := {
    S := I ∪ J
    a := normalized I a A
    b := normalized J b B
    m := normalized (I ×ˢ J) m M
    t := theta p
    L := L
    ha := fun i _ => normalized_nn _ _ _ _
    hb := fun i _ => normalized_nn _ _ _ _
    hm := fun i _ => normalized_nn _ _ _ _
    ht := theta_nonneg p
    ht' := theta_bound hp
    hL := by exact_mod_cast hL
    sa := normalized_sum subset_union_left ha sa
    sb := normalized_sum subset_union_right hb sb
    sm := normalized_sum hsub hm sm
    bound := by
      intro i _ j _
      by_cases hz : (i,j) ∈ I ×ˢ J
      · obtain ⟨hi,hj⟩ := mem_product.mp hz
        rw [normalized, if_pos hz, normalized, if_pos hi, normalized, if_pos hj]
        exact pointwise hp ha hb hm (h i hi j hj)
      · rw [normalized, if_neg hz, mul_zero, zero_pow (by decide)]
        have hθ := theta_nonneg p
        have ha' := normalized_nn I a A i
        have hb' := normalized_nn J b B j
        exact mul_nonneg (pow_nonneg (pow_nonneg hθ _) _)
          (pow_nonneg (mul_nonneg ha' hb') _) }
  constructor
  · have hL' : (L : ℝ) ≤ 48 / 5 := W.small_L
    have : L < 10 := by exact_mod_cast (show (L : ℝ) < 10 by linarith)
    omega
  · obtain ⟨k, hk⟩ := htail W
    refine ⟨k, (div_le_iff₀ (by positivity : (0 : ℝ) < M)).mp ?_⟩
    rw [transfer_tail hsub k, ← theta_tail]
    exact hk

end GW

/-- The integral-weight instance of the Green–Walker concentration lemma
needed for the descent, including the exceptional-prime coefficient bound. -/
theorem greenWalker : GreenWalker := GW.fromTail GW.Weights.tail

end
end LRC.Graph
