import LRC.TypeII
import LRC.Avoidance
import LRC.Box

/-!
# Common centers and the Type I loss

A speed v is charged for the centers a/v already represented by a smaller
speed. These are exactly the discarded intervals in the common-center
reduction, because a smaller speed gives a larger radius. Counting each
discarded interval once makes the loss linear and superadditive.
-/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace LRC

def discarded (W : Finset ℕ) (v : ℕ) : Finset ℕ :=
  (range v).filter fun a : ℕ => covered (earlier W v) 0 ((a:ℝ)/v)

/-- Type I excess at radius δ, summed over the discarded intervals. -/
def R (W : Finset ℕ) (δ : ℝ) : ℝ :=
  ∑ v ∈ W, 2 * δ * (discarded W v).card / v

theorem R_scale (W : Finset ℕ) (δ c : ℝ) : R W (c * δ) = c * R W δ := by
  unfold R
  rw [mul_sum]
  exact sum_congr rfl fun v _ => by ring

theorem discarded_mono {U W : Finset ℕ} (h : U ⊆ W) (v : ℕ) :
    discarded U v ⊆ discarded W v := by
  intro a ha
  obtain ⟨ha,u,hu,ht⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ha,u,filter_subset_filter _ h hu,ht⟩

theorem R_mono {U W : Finset ℕ} (h : U ⊆ W) {δ : ℝ} (hd : 0 ≤ δ) :
    R U δ ≤ R W δ := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun v : ℕ =>
    2 * δ * (discarded W v).card / v) h (fun _ _ _ => by positivity))
  exact sum_le_sum fun v _ => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (discarded_mono h v)))
    (by positivity)) (by positivity)

/-- Lemma 5.2, for any finite collection of disjoint subfamilies. -/
theorem R_disjoint {ι : Type} {W : Finset ℕ} (I : Finset ι) (U : ι → Finset ℕ)
    (hs : ∀ i ∈ I, U i ⊆ W) (hu : Set.PairwiseDisjoint (↑I) U)
    {δ : ℝ} (hd : 0 ≤ δ) : ∑ i ∈ I, R (U i) δ ≤ R W δ := by
  have hsub : I.biUnion U ⊆ W := by
    intro v hv
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hv
    exact hs i hi h
  have hle := R_mono hsub hd
  unfold R at hle
  rw [sum_biUnion hu] at hle
  refine le_trans (sum_le_sum fun i hi => sum_le_sum fun v _ => ?_) hle
  have h : U i ⊆ I.biUnion U := fun _ hv => mem_biUnion.mpr ⟨i,hi,hv⟩
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (discarded_mono h v)))
    (by positivity)) (by positivity)

theorem discarded_le {v : ℕ} (hv : 0 < v) (W : Finset ℕ) {δ : ℝ} (hd : Valid δ) :
    2 * ((discarded W v).card : ℝ) / v ≤ mass v δ (unionFlag (earlier W v) δ) := by
  rw [mass_eq hv hd (union_obs _ _)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hs (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) :
      ((discarded W v).card : ℝ) ≤ sample v δ (unionFlag (earlier W v) δ) x := by
    unfold sample unionFlag
    rw [sum_boole]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro a ha
    obtain ⟨ha,u,hu,ht⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨ha,u,hu,persistent hv (le_of_lt (mem_filter.mp hu).2)
      (abs_le.mpr hx) hd.1.le ?_⟩
    simpa using ht
  have h := intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 1)
    intervalIntegrable_const (sample_int (union_obs _ _) _ _) hs
  rw [intervalIntegral.integral_const, smul_eq_mul, show (1:ℝ) - -1 = 2 by norm_num] at h
  exact h

theorem R_le_w (W : Finset ℕ) (hp : ∀ v ∈ W, 0 < v) {δ : ℝ} (hd : Valid δ) :
    R W δ ≤ w W δ := by
  unfold R w loss
  rw [mul_sum]
  refine sum_le_sum fun v hv => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (discarded_le (hp v hv) W hd) hd.1.le)
  exact le_of_eq (by ring)

/-- The critical radius. -/
def base (W : Finset ℕ) : ℝ := 1 / (2 * (W.card : ℝ))

/-- The uncovered measure at the critical radius. -/
def uncovered (W : Finset ℕ) := volume.real (goodTimes W (base W))

theorem base_valid {W : Finset ℕ} (hn : 2 ≤ W.card) : Valid (base W) := by
  have hn' : (2 : ℝ) ≤ W.card := by exact_mod_cast hn
  have : (0 : ℝ) < W.card := by linarith
  unfold base
  refine ⟨by positivity, ?_⟩
  field_simp
  linarith

/-- Lemma 3.1, with the Type I lower bound. -/
theorem critical_loss {W : Finset ℕ} (hp : ∀ v ∈ W, 0 < v) (hn : 2 ≤ W.card) :
    R W (base W) ≤ uncovered W ∧ uncovered W = w W (base W) := by
  have hd := base_valid hn
  have h : uncovered W = w W (base W) := by
    rw [uncovered, good_measure W hp hd, w]
    have hn' : 0 < W.card := by omega
    rw [show 2 * (W.card:ℝ) * base W = 1 by unfold base; field_simp]
    ring
  exact ⟨(R_le_w W hp hd).trans_eq h.symm, h⟩

theorem common_centers {W : Finset ℕ} {u v : ℕ} (hu : 0 < u) (hw : u ∈ W) (huv : u < v) :
    Nat.gcd u v ≤ (discarded W v).card := by
  have h := (pair_count_bounds (δ := 0) (x := 0) hu huv.le
    le_rfl (by norm_num) (by simp)).2.2
  refine (Nat.cast_le (α := ℝ)).mp (h.trans (Nat.cast_le.mpr (card_le_card ?_)))
  intro a ha
  obtain ⟨ha,ht⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ha,u,mem_filter.mpr ⟨hw,huv⟩,by simpa using ht⟩

def partners (W : Finset ℕ) (S : ℕ) : Finset ℕ :=
  W.filter fun v => ∃ u ∈ W, u < v ∧ v ≤ S * Nat.gcd u v

theorem R_of_partners {W : Finset ℕ} (hp : ∀ v ∈ W, 0 < v) (hn : 2 ≤ W.card)
    {D S : ℕ} (hd : 0 < D) (hs : 0 < S) (h : W.card ≤ D * (partners W S).card) :
    1 / ((D:ℝ) * S) ≤ R W (base W) := by
  have hn' : 0 < W.card := by omega
  have h' : (W.card : ℝ) ≤ (D:ℝ) * (partners W S).card := by exact_mod_cast h
  have hδ := (base_valid hn).1
  calc
    _ ≤ ∑ _v ∈ partners W S, 1 / ((W.card : ℝ) * S) := by
      rw [sum_const, nsmul_eq_mul]
      field_simp
      linarith only [h']
    _ ≤ ∑ v ∈ partners W S, 2 * base W * (discarded W v).card / v := by
      refine sum_le_sum fun v hv => ?_
      obtain ⟨hvw,u,hu,huv,hclose⟩ := mem_filter.mp hv
      have hv' := hp v hvw
      have hb : (v : ℝ) ≤ (S : ℝ) * (discarded W v).card := by
        exact_mod_cast hclose.trans (Nat.mul_le_mul_left _ (common_centers (hp u hu) hu huv))
      unfold base
      field_simp
      linarith only [hb]
    _ ≤ R W (base W) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => by positivity)

/-- Lemma 5.1 with an integer area factor, allowing an arbitrary positive
rational multiplier X/Y and arbitrary representations. -/
theorem rational_box_loss (K : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (U : Finset ℕ) (A B X Y : ℕ) (a b : ℕ → ℕ),
      (∀ u ∈ U, 0 < u) → 2 ≤ U.card → A * B ≤ K * U.card → 0 < X → 0 < Y →
      (∀ u ∈ U, 1 ≤ a u ∧ a u ≤ A ∧ 1 ≤ b u ∧ b u ≤ B ∧ u * b u * Y = X * a u) →
      κ ≤ R U (base U) ∧ κ ≤ uncovered U := by
  obtain ⟨S, hS, h⟩ := box_close_pair K
  refine ⟨1 / (2 * (S:ℝ)), by positivity, ?_⟩
  intro U A B X Y a b hp hn harea hX hY hrep
  have hsub : partners U S ⊆ U := filter_subset _ _
  have hhalf : U.card ≤ 2 * (partners U S).card := by
    by_contra! hfew
    have hc : U.card < 2 * (U \ partners U S).card := by
      rw [card_sdiff_of_subset hsub]
      omega
    obtain ⟨u,hu,v,hv,huv,he⟩ := h U _ A B X Y a b hp hn harea hX hY hrep sdiff_subset hc
    exact (mem_sdiff.mp hv).2 (mem_filter.mpr
      ⟨(mem_sdiff.mp hv).1,u,(mem_sdiff.mp hu).1,huv,he⟩)
  have hr := R_of_partners hp hn (by decide : 0 < 2) hS hhalf
  push_cast at hr
  exact ⟨hr,hr.trans (critical_loss hp hn).1⟩

end LRC
end
