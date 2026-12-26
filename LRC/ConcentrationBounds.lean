import LRC.ConcentrationKernel

/-!
# Pointwise bounds for the Green–Walker concentration argument

We keep all powers integral after normalization. For a maximal value of
`w i = (a i + b i) / 2`, put `u ^ 50 = 1 - w k`. Entries with both
indices away from `k` gain `u ^ 8` on top of the remaining mass, while
those with just one such index gain `u ^ 29`.
-/

open Finset
noncomputable section
namespace LRC.Graph.GW

structure Weights where
  S : Finset ℕ
  a : ℕ → ℝ
  b : ℕ → ℝ
  m : ℕ × ℕ → ℝ
  t : ℝ
  L : ℝ
  ha : ∀ i ∈ S, 0 ≤ a i
  hb : ∀ i ∈ S, 0 ≤ b i
  hm : ∀ z ∈ S ×ˢ S, 0 ≤ m z
  ht : 0 ≤ t
  ht' : t ≤ 79 / 100
  hL : 1 ≤ L
  sa : ∑ i ∈ S, a i = 1
  sb : ∑ i ∈ S, b i = 1
  sm : ∑ z ∈ S ×ˢ S, m z = 1
  bound : ∀ i ∈ S, ∀ j ∈ S,
    (L * m (i,j)) ^ 50 ≤ (t ^ gap i j) ^ 50 * (a i * b j) ^ 29

private theorem scaled_amgm {x y M : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hM : (x + y) / 2 ≤ M) : (x * y) ^ 29 ≤ ((x + y) / 2) ^ 50 * M ^ 8 := by
  calc
    _ ≤ (((x + y) / 2) ^ 2) ^ 29 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (x - y)]) _
    _ = ((x + y) / 2) ^ 50 * ((x + y) / 2) ^ 8 := by rw [← pow_add, ← pow_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hM _) (by positivity)

namespace Weights

variable (W : Weights)

def w (i : ℕ) := (W.a i + W.b i) / 2

theorem wn (i : ℕ) (hi : i ∈ W.S) : 0 ≤ W.w i :=
  div_nonneg (add_nonneg (W.ha i hi) (W.hb i hi)) (by norm_num)

theorem ws : ∑ i ∈ W.S, W.w i = 1 := by
  unfold w
  rw [← sum_div, sum_add_distrib, W.sa, W.sb]
  norm_num

theorem a1 (i : ℕ) (hi : i ∈ W.S) : W.a i ≤ 1 :=
  (single_le_sum W.ha hi).trans_eq W.sa

theorem b1 (i : ℕ) (hi : i ∈ W.S) : W.b i ≤ 1 :=
  (single_le_sum W.hb hi).trans_eq W.sb

theorem w1 (i : ℕ) (hi : i ∈ W.S) : W.w i ≤ 1 :=
  (single_le_sum W.wn hi).trans_eq W.ws

theorem small_L : W.L ≤ 48 / 5 := by
  have hp : ∀ z ∈ W.S ×ˢ W.S,
      W.L * W.m z ≤ kernel W.t 0 z.1 z.2 * (W.a z.1 + W.b z.2) / 2 := by
    rintro ⟨i,j⟩ hij
    obtain ⟨hi, hj⟩ := mem_product.mp hij
    have ha := W.ha i hi
    have hb := W.hb j hj
    have ht := W.ht
    have h := scaled_amgm ha hb (M := 1) (by linarith [W.a1 i hi, W.b1 j hj])
    rw [kernel, if_pos (Nat.zero_le _), mul_div_assoc]
    refine le_of_pow_le_pow_left₀ (by decide : 50 ≠ 0) (by positivity) ?_
    conv_rhs => rw [mul_pow]
    refine (W.bound i hi j hj).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (pow_nonneg ht _) _))
    simpa using h
  have h := sum_le_sum hp
  rw [← mul_sum, W.sm, mul_one, ← sum_div] at h
  have h' := kernel_sum W.ht W.ht' W.S 0 W.ha W.hb
  rw [W.sa, W.sb, pow_zero] at h'
  linarith

private theorem entry {i j : ℕ} (hi : i ∈ W.S) (hj : j ∈ W.S) :
    W.m (i,j) ^ 50 ≤ (W.t ^ gap i j) ^ 50 * (W.a i * W.b j) ^ 29 := by
  have nn := W.hm (i,j) (mem_product.mpr ⟨hi, hj⟩)
  exact (pow_le_pow_left₀ nn (le_mul_of_one_le_left nn W.hL) _).trans (W.bound i hi j hj)

theorem diagonal {i k : ℕ} (hi : i ∈ W.S) (hk : k ∈ W.S) (hik : W.w i ≤ W.w k) :
    W.m (i,i) ≤ (1 - (1 - W.w k) / 50) * W.w i := by
  have hw := W.wn k hk
  have hw1 := W.w1 k hk
  have hw' := W.wn i hi
  have h : W.w k ^ 8 ≤ (1 - (1 - W.w k) / 50) ^ 50 := by
    have hpow := one_add_mul_le_pow (show -2 ≤ -((1 - W.w k) / 50) by linarith) 50
    rw [← sub_eq_add_neg] at hpow
    push_cast at hpow
    exact (pow_le_of_le_one hw hw1 (by decide : 8 ≠ 0)).trans (by linarith)
  refine le_of_pow_le_pow_left₀ (by decide : 50 ≠ 0) (mul_nonneg (by linarith) hw') ?_
  have h' := W.entry hi hi
  simp only [gap, Nat.sub_self, zero_add, pow_zero, one_pow, one_mul] at h'
  rw [mul_pow, mul_comm]
  exact h'.trans ((scaled_amgm (W.ha i hi) (W.hb i hi) hik).trans
    (mul_le_mul_of_nonneg_left h (pow_nonneg hw' _)))

def rest (k i : ℕ) := if i = k then 0 else W.w i

def atom (k i : ℕ) : ℝ := if i = k then 1 else 0

theorem rest_nn (k i : ℕ) (hi : i ∈ W.S) : 0 ≤ W.rest k i := by
  unfold rest
  split
  · exact le_rfl
  · exact W.wn i hi

theorem atom_nn (k i : ℕ) : 0 ≤ atom k i := by
  unfold atom
  split <;> norm_num

theorem atom_sum {k : ℕ} (hk : k ∈ W.S) : ∑ i ∈ W.S, atom k i = 1 := by
  simp [atom, hk]

theorem rest_sum {k : ℕ} (hk : k ∈ W.S) : ∑ i ∈ W.S, W.rest k i = 1 - W.w k := by
  rw [eq_sub_iff_add_eq]
  calc
    _ = (∑ i ∈ W.S, W.rest k i) + ∑ i ∈ W.S, if i = k then W.w i else 0 := by simp [hk]
    _ = ∑ i ∈ W.S, W.w i := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold rest
      split <;> simp
    _ = _ := W.ws

theorem away {i k : ℕ} (hi : i ∈ W.S) (hk : k ∈ W.S)
    (hne : i ≠ k) : W.w i ≤ 1 - W.w k := by
  have h := single_le_sum (W.rest_nn k) hi
  rw [W.rest_sum hk, rest, if_neg hne] at h
  exact h

private theorem arm {i j k : ℕ} (hi : i ∈ W.S) (hj : j ∈ W.S) (hk : k ∈ W.S)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ^ 50 = 1 - W.w k) (hne : i ≠ k ∨ j ≠ k) :
    W.m (i,j) ≤ 2 * u ^ 29 * W.t ^ gap i j := by
  have hi' := W.ha i hi
  have hj' := W.hb j hj
  have ht := W.ht
  have hprod : W.a i * W.b j ≤ 2 * u ^ 50 := by
    rw [hu']
    rcases hne with h | h
    · have hw := W.away hi hk h
      unfold w at hw
      exact (mul_le_of_le_one_right hi' (W.b1 j hj)).trans (by unfold w; linarith [W.hb i hi])
    · have hw := W.away hj hk h
      unfold w at hw
      exact (mul_le_of_le_one_left hj' (W.a1 i hi)).trans (by unfold w; linarith [W.ha j hj])
  have hpow : (W.a i * W.b j) ^ 29 ≤ (2 * u ^ 29) ^ 50 := by
    refine (pow_le_pow_left₀ (by positivity) hprod 29).trans ?_
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 50 29]
    exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hu _)
  refine le_of_pow_le_pow_left₀ (by decide : 50 ≠ 0) (by positivity) ?_
  conv_rhs => rw [mul_comm, mul_pow]
  exact (W.entry hi hj).trans (mul_le_mul_of_nonneg_left hpow (pow_nonneg (pow_nonneg ht _) _))

private theorem outer {i j k : ℕ} (hi : i ∈ W.S) (hj : j ∈ W.S) (hk : k ∈ W.S)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ^ 50 = 1 - W.w k) (hik : i ≠ k) (hjk : j ≠ k) :
    W.m (i,j) ≤ 2 * u ^ 8 * (W.t ^ gap i j * (W.w i + W.w j)) := by
  have hi' := W.ha i hi
  have hj' := W.hb j hj
  have ht := W.ht
  have hw := W.wn i hi
  have hw' := W.wn j hj
  have ham : (W.a i + W.b j) / 2 ≤ W.w i + W.w j := by
    unfold w; linarith [W.hb i hi, W.ha j hj]
  have h2 : (W.a i + W.b j) / 2 ≤ 2 * u ^ 50 := by
    rw [hu']
    linarith [W.away hi hk hik, W.away hj hk hjk]
  have hp : (2 * u ^ 50) ^ 8 ≤ (2 * u ^ 8) ^ 50 := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 50 8]
    exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hu _)
  have hpow := (scaled_amgm hi' hj' h2).trans
    (mul_le_mul (pow_le_pow_left₀ (by positivity) ham 50) hp
      (pow_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu _)) _)
      (pow_nonneg (add_nonneg hw hw') _))
  refine le_of_pow_le_pow_left₀ (by decide : 50 ≠ 0) (by positivity) ?_
  refine (W.entry hi hj).trans ((mul_le_mul_of_nonneg_left hpow (pow_nonneg (pow_nonneg ht _) _)).trans_eq ?_)
  simp only [mul_pow, mul_comm, mul_left_comm, mul_assoc]

/-- A common majorant. Use `r = s = 1` for off-diagonal terms and
`r = 2, s = 0` for points outside the central cross. -/
def charge (k r s : ℕ) (u : ℝ) (z : ℕ × ℕ) :=
  2 * u ^ 29 * (kernel W.t r z.1 z.2 * (atom k z.1 + atom k z.2)) +
  2 * u ^ 8 * (kernel W.t s z.1 z.2 * (W.rest k z.1 + W.rest k z.2))

theorem charge_nn {k r s : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (z : ℕ × ℕ) (hz : z ∈ W.S ×ˢ W.S) : 0 ≤ W.charge k r s u z := by
  obtain ⟨hi, hj⟩ := mem_product.mp hz
  exact add_nonneg
    (mul_nonneg (by positivity) (mul_nonneg (kernel_nn W.ht _ _ _)
      (add_nonneg (atom_nn _ _) (atom_nn _ _))))
    (mul_nonneg (by positivity) (mul_nonneg (kernel_nn W.ht _ _ _)
      (add_nonneg (W.rest_nn _ _ hi) (W.rest_nn _ _ hj))))

theorem charge_le {i j k r s : ℕ} (hi : i ∈ W.S) (hj : j ∈ W.S) (hk : k ∈ W.S)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ^ 50 = 1 - W.w k)
    (hne : i ≠ k ∨ j ≠ k)
    (hr : i = k ∨ j = k → r ≤ gap i j) (hs : s ≤ gap i j) :
    W.m (i,j) ≤ W.charge k r s u (i,j) := by
  unfold charge
  dsimp only
  by_cases h : i = k ∨ j = k
  · refine (W.arm hi hj hk hu hu' hne).trans (le_add_of_le_of_nonneg ?_ ?_)
    · rw [kernel, if_pos (hr h)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_mul_of_one_le_right (pow_nonneg W.ht _)
      rcases h with h | h
      · simpa [atom, h] using atom_nn k j
      · simpa [atom, h] using atom_nn k i
    · exact mul_nonneg (by positivity) (mul_nonneg (kernel_nn W.ht _ _ _)
        (add_nonneg (W.rest_nn _ _ hi) (W.rest_nn _ _ hj)))
  · obtain ⟨hik,hjk⟩ := not_or.mp h
    refine (W.outer hi hj hk hu hu' hik hjk).trans (le_add_of_nonneg_of_le ?_ ?_)
    · exact mul_nonneg (by positivity) (mul_nonneg (kernel_nn W.ht _ _ _)
        (add_nonneg (atom_nn _ _) (atom_nn _ _)))
    · rw [kernel, if_pos hs, rest, if_neg hik, rest, if_neg hjk]

theorem total_charge {k : ℕ} (hk : k ∈ W.S) (r s : ℕ)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ^ 50 = 1 - W.w k) :
    ∑ z ∈ W.S ×ˢ W.S, W.charge k r s u z ≤
    40 * (W.t ^ r * u ^ 29 + W.t ^ s * u ^ 58) := by
  have h := kernel_sum W.ht W.ht' W.S r (a := atom k) (b := atom k)
    (fun i _ => atom_nn k i) (fun i _ => atom_nn k i)
  have h' := kernel_sum W.ht W.ht' W.S s (W.rest_nn k) (W.rest_nn k)
  rw [W.atom_sum hk] at h
  rw [W.rest_sum hk, ← hu'] at h'
  unfold charge
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left h (by positivity))
    (mul_le_mul_of_nonneg_left h' (by positivity))).trans ?_
  have ht := W.ht
  linarith [show 0 ≤ W.t ^ r * u ^ 29 by positivity,
    show 0 ≤ W.t ^ s * u ^ 58 from mul_nonneg (pow_nonneg ht _) (pow_nonneg hu _)]

private theorem concentration {k : ℕ} (hk : k ∈ W.S)
    (hmax : ∀ i ∈ W.S, W.w i ≤ W.w k)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ^ 50 = 1 - W.w k) :
    u ^ 21 ≤ 4000 * W.t := by
  let D := fun z : ℕ × ℕ => if z.1 = z.2 then (1 - (1 - W.w k) / 50) * W.w z.1 else 0
  have hD : ∑ z ∈ W.S ×ˢ W.S, D z = 1 - (1 - W.w k) / 50 := by
    rw [sum_product]
    calc
      _ = ∑ i ∈ W.S, (1 - (1 - W.w k) / 50) * W.w i := by
        refine sum_congr rfl fun i hi => ?_
        simp [D, hi]
      _ = _ := by rw [← mul_sum, W.ws, mul_one]
  have hp : ∀ z ∈ W.S ×ˢ W.S, W.m z ≤ D z + W.charge k 1 1 u z := by
    rintro ⟨i,j⟩ hij
    obtain ⟨hi, hj⟩ := mem_product.mp hij
    by_cases h : i = j
    · subst j
      simpa only [D, if_true, add_zero] using
        add_le_add (W.diagonal hi hk (hmax i hi)) (W.charge_nn (k := k) (r := 1) (s := 1)
          hu (i,i) (mem_product.mpr ⟨hi,hi⟩))
    · have hg : 1 ≤ gap i j := by unfold gap; omega
      simp only [D, if_neg h, zero_add]
      exact W.charge_le hi hj hk hu hu' (by omega) (fun _ => hg) hg
  have hsum := sum_le_sum hp
  rw [W.sm, sum_add_distrib, hD] at hsum
  have ht := W.total_charge hk 1 1 hu hu'
  rw [pow_one] at ht
  have hu1 : u ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (by decide : 50 ≠ 0) (by norm_num)
    rw [one_pow, hu']
    linarith [W.wn k hk]
  have hu58 := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hu hu1 (show 29 ≤ 58 by decide)) W.ht
  rcases hu.eq_or_lt with h | h
  · rw [← h, zero_pow (by decide : 21 ≠ 0)]
    exact mul_nonneg (by norm_num) W.ht
  apply le_of_mul_le_mul_right _ (pow_pos h 29)
  rw [← pow_add, show 21 + 29 = 50 by decide, hu']
  linarith

private theorem root_pow {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ≠ 0) :
    (x ^ (1 / (n : ℝ))) ^ n = x := by
  rw [← Real.rpow_mul_natCast hx, one_div, inv_mul_cancel₀ (by exact_mod_cast hn : (n : ℝ) ≠ 0),
    Real.rpow_one]

private theorem powers {t u : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 79/100)
    (hu : 0 ≤ u) (hub : u ^ 21 ≤ 4000 * t) :
    40 * (t ^ 2 * u ^ 29 + t ^ 0 * u ^ 58) ≤ (80 * 4000 ^ 58) * t ^ (58 / 21 : ℝ) := by
  let v := t ^ (1 / 21 : ℝ)
  have hv : 0 ≤ v := Real.rpow_nonneg ht _
  have hv21 : v ^ 21 = t := by
    simpa [v] using root_pow ht (by decide : 21 ≠ 0)
  have hv1 : v ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (by decide : 21 ≠ 0) (by norm_num)
    rw [hv21, one_pow]
    linarith
  have h : u ≤ 4000 * v := by
    apply le_of_pow_le_pow_left₀ (by decide : 21 ≠ 0) (by positivity)
    rw [mul_pow, hv21]
    exact hub.trans (mul_le_mul_of_nonneg_right (by norm_num) ht)
  have ht2 : t ^ 2 ≤ v ^ 29 := by
    rw [← hv21, ← pow_mul]
    exact pow_le_pow_of_le_one hv hv1 (by decide)
  have he : t ^ (58 / 21 : ℝ) = v ^ 58 := by
    unfold v
    rw [← Real.rpow_mul_natCast ht]
    norm_num
  have hu29 := pow_le_pow_left₀ hu h 29
  have hu58 := pow_le_pow_left₀ hu h 58
  rw [mul_pow] at hu29 hu58
  have h29 := mul_le_mul ht2 hu29 (pow_nonneg hu _) (pow_nonneg hv _)
  rw [he, pow_zero, one_mul]
  linarith [show 0 ≤ v ^ 58 from pow_nonneg hv _]

/-- The required instance of the concentration conclusion of Green–Walker:
all but `O(t^(58/21))` of the matrix mass lies in one cross of radius one. -/
theorem tail : ∃ k : ℕ, (∑ z ∈ W.S ×ˢ W.S with 2 ≤ gap z.1 k + gap z.2 k, W.m z) ≤
    (80 * 4000 ^ 58) * W.t ^ (58 / 21 : ℝ) := by
  have hn : W.S.Nonempty := by
    by_contra h
    have h' := W.sa
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at h'
    norm_num at h'
  obtain ⟨k, hk, hmax⟩ := exists_max_image W.S W.w hn
  let u := (1 - W.w k) ^ (1 / 50 : ℝ)
  have hp : 0 ≤ 1 - W.w k := sub_nonneg.mpr (W.w1 k hk)
  have hu : 0 ≤ u := Real.rpow_nonneg hp _
  have hu' : u ^ 50 = 1 - W.w k := by
    simpa [u] using root_pow hp (by decide : 50 ≠ 0)
  have hub := W.concentration hk hmax hu hu'
  refine ⟨k, ?_⟩
  refine le_trans ?_ ((W.total_charge hk 2 0 hu hu').trans (powers W.ht W.ht' hu hub))
  rw [sum_filter]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨i,j⟩ := z
  split
  · rename_i h
    obtain ⟨hi,hj⟩ := mem_product.mp hz
    dsimp only [gap] at h
    exact W.charge_le hi hj hk hu hu' (by omega)
      (by unfold gap; omega) (Nat.zero_le _)
  · exact W.charge_nn hu _ hz

end Weights
end LRC.Graph.GW
end
