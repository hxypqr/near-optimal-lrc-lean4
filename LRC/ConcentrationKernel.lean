import LRC.GraphGW

/-!
# Geometric kernels on valuation slices

Both tails of a geometric series bound each row uniformly, even when the
slice indices omit values. We keep the factor `t ^ r` when the first `r`
diagonals are removed.
-/

open Finset
noncomputable section
namespace LRC.Graph.GW

def kernel (t : ℝ) (r i j : ℕ) : ℝ := if r ≤ gap i j then t ^ gap i j else 0

theorem kernel_nn {t : ℝ} (ht : 0 ≤ t) (r i j : ℕ) : 0 ≤ kernel t r i j := by
  unfold kernel
  split <;> positivity

theorem kernel_symm (t : ℝ) (r i j : ℕ) : kernel t r i j = kernel t r j i := by
  simp [kernel, gap, add_comm]

theorem kernel_row {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 79 / 100)
    (S : Finset ℕ) (r i : ℕ) :
    ∑ j ∈ S, kernel t r i j ≤ 48 / 5 * t ^ r := by
  let T := S.filter fun j => r ≤ gap i j
  let f := fun j => gap i j - r
  have hsum : ∑ j ∈ S, kernel t r i j = ∑ j ∈ T, t ^ gap i j := by
    simp only [T, kernel, sum_filter]
  have hf : ∀ j ∈ T, f j ∈ T.image f := fun _ hj => mem_image_of_mem _ hj
  have hg : ∑ n ∈ T.image f, t ^ n ≤ (1 - t)⁻¹ := by
    have ht1 : t < 1 := by linarith
    rw [← tsum_geometric_of_lt_one ht ht1]
    exact (summable_geometric_of_lt_one ht ht1).sum_le_tsum _ (fun _ _ => by positivity)
  rw [hsum, ← sum_fiberwise_of_maps_to hf]
  calc
    _ ≤ ∑ n ∈ T.image f, 2 * t ^ r * t ^ n := by
      refine sum_le_sum fun n _ => ?_
      have hs : (T.filter fun j => f j = n) ⊆ {i + (r + n), i - (r + n)} := by
        intro j hj
        obtain ⟨hj, he⟩ := mem_filter.mp hj
        have hd := (mem_filter.mp hj).2
        simp only [mem_insert, mem_singleton]
        dsimp [f, gap] at hd he
        omega
      have hc := (card_le_card hs).trans card_le_two
      calc
        _ = ∑ _j ∈ T.filter (fun j => f j = n), t ^ r * t ^ n := by
          refine sum_congr rfl fun j hj => ?_
          obtain ⟨hj, he⟩ := mem_filter.mp hj
          have hd := (mem_filter.mp hj).2
          rw [← pow_add, ← he, show r + f j = gap i j by dsimp [f]; omega]
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ ≤ 2 * t ^ r * (1 - t)⁻¹ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hg (by positivity)
    _ ≤ _ := by
      rw [mul_right_comm]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← div_eq_mul_inv, div_le_iff₀ (show 0 < 1 - t by linarith)]
      linarith

theorem kernel_sum {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 79 / 100)
    (S : Finset ℕ) (r : ℕ) {a b : ℕ → ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i) :
    ∑ z ∈ S ×ˢ S, kernel t r z.1 z.2 * (a z.1 + b z.2) ≤
      48 / 5 * t ^ r * ((∑ i ∈ S, a i) + ∑ j ∈ S, b j) := by
  simp only [mul_add, sum_add_distrib]
  apply add_le_add
  · rw [sum_product, mul_sum]
    exact sum_le_sum fun i hi => by
      dsimp only
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (kernel_row ht ht' S r i) (ha i hi)
  · rw [sum_product_right, mul_sum]
    exact sum_le_sum fun j hj => by
      dsimp only
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (hb j hj)
      exact (sum_congr rfl fun i _ => kernel_symm t r i j).le.trans (kernel_row ht ht' S r j)

end LRC.Graph.GW
end
