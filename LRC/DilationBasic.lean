import Mathlib

/-!
# Dilation of arbitrary finite families of intervals and arcs

This is the combinatorial part of Hu–Jing, Lemmas 4.2 and 4.3. We charge
each layer of excess multiplicity to the intervals in decreasing order of
radius. Ties are broken by the label. The argument allows coincident centers
and repeated intervals.
-/

open Finset MeasureTheory
open scoped Classical
noncomputable section

namespace LRC.Dilation

variable {ι : Type*} [LinearOrder ι]

/-- `circle = false` gives an ordinary interval. With `circle = true` this is
the periodic lift of an arc of the unit circle. -/
def active (circle : Bool) (c r s t : ℝ) : Prop :=
  ∃ z : ℤ, (circle = true ∨ z = 0) ∧ |t - c - z| ≤ s * r

/-- Multiplicity at a point, with arbitrary labels for the intervals. -/
def multiplicity (circle : Bool) (A : Finset ι) (c r : ι → ℝ) (s t : ℝ) : ℕ :=
  (A.filter fun i => active circle (c i) (r i) s t).card

/-- The amount by which the multiplicity exceeds `k`. -/
def excess (circle : Bool) (A : Finset ι) (c r : ι → ℝ) (k : ℕ) (s t : ℝ) : ℝ :=
  max ((multiplicity circle A c r s t : ℝ) - k) 0

def key (r : ι → ℝ) (i : ι) : ℝ ×ₗ ι := toLex (-r i, i)

def before (A : Finset ι) (r : ι → ℝ) (i : ι) : Finset ι :=
  A.filter fun j => key r j < key r i

theorem radius_le {A : Finset ι} {r : ι → ℝ} {i j : ι} (hj : j ∈ before A r i) :
    r i ≤ r j := by
  have h := (mem_filter.mp hj).2
  simp only [key, Prod.Lex.toLex_lt_toLex] at h
  rcases h with h | ⟨h,_⟩ <;> linarith

omit [LinearOrder ι] in
private theorem key_injective (r : ι → ℝ) : Function.Injective (key r) := by
  intro i j h
  exact congrArg (fun z : ℝ ×ₗ ι => (ofLex z).2) h

private theorem count_ordered (A : Finset ι) (r : ι → ℝ) (k : ℕ) :
    (∑ i ∈ A, if k ≤ (before A r i).card then (1 : ℝ) else 0) =
      max ((A.card : ℝ) - k) 0 := by
  induction A using Finset.induction_on_max_value (key r) with
  | empty => simp
  | insert i A hi hmax ih =>
    have hlt (j : ι) (hj : j ∈ A) : key r j < key r i :=
      lt_of_le_of_ne (hmax _ hj) (fun h => hi (key_injective r h ▸ hj))
    have hlast : before (insert i A) r i = A := by
      rw [before, filter_insert, if_neg (lt_irrefl _), filter_true_of_mem hlt]
    have hold (j : ι) (hj : j ∈ A) : before (insert i A) r j = before A r j := by
      rw [before, filter_insert, if_neg (not_lt.mpr (hmax _ hj)), before]
    rw [sum_insert hi, hlast, card_insert_of_notMem hi]
    rw [sum_congr rfl (fun j hj => by rw [hold j hj] :
      ∀ j ∈ A, (if k ≤ (before (insert i A) r j).card then (1 : ℝ) else 0) =
        (if k ≤ (before A r j).card then 1 else 0)), ih]
    push_cast
    by_cases h : k ≤ A.card
    · have h' : (k : ℝ) ≤ A.card := by exact_mod_cast h
      rw [if_pos h, max_eq_left (by linarith : (0 : ℝ) ≤ A.card - (k : ℝ)),
        max_eq_left (by linarith)]
      ring
    · have h' : (A.card : ℝ) + 1 ≤ k := by exact_mod_cast (show A.card + 1 ≤ k by omega)
      rw [if_neg h, max_eq_right (by linarith : (A.card : ℝ) - k ≤ 0),
        max_eq_right (by linarith), zero_add]

/-- The threshold indicator of the multiplicity on a subfamily. -/
def threshold (circle : Bool) (A : Finset ι) (c r : ι → ℝ) (k : ℕ) (s t : ℝ) : ℝ :=
  if k ≤ multiplicity circle A c r s t then 1 else 0

/-- The contribution charged to label `i`. -/
def charge (circle : Bool) (A : Finset ι) (c r : ι → ℝ) (k : ℕ) (s : ℝ) (i : ι) (t : ℝ) : ℝ :=
  if active circle (c i) (r i) s t then threshold circle (before A r i) c r k s t else 0

theorem excess_eq_sum (circle : Bool) (A : Finset ι) (c r : ι → ℝ) (k : ℕ) (s t : ℝ) :
    excess circle A c r k s t = ∑ i ∈ A, charge circle A c r k s i t := by
  let f := fun i => active circle (c i) (r i) s t
  have he (i : ι) : multiplicity circle (before A r i) c r s t =
      (before (A.filter f) r i).card := by
    unfold multiplicity before
    rw [filter_filter, filter_filter]
    exact congrArg Finset.card (filter_congr fun _ _ => and_comm)
  calc
    _ = ∑ i ∈ A.filter f, if k ≤ (before (A.filter f) r i).card then (1 : ℝ) else 0 :=
      (count_ordered (A.filter f) r k).symm
    _ = ∑ i ∈ A.filter f, threshold circle (before A r i) c r k s t :=
      sum_congr rfl fun i _ => by rw [threshold, he i]
    _ = _ := sum_filter _ _

theorem active_measurable (circle : Bool) (c r s : ℝ) :
    MeasurableSet {t | active circle c r s t} := by
  rw [show {t | active circle c r s t} =
      ⋃ z : ℤ, {t : ℝ | circle = true ∨ z = 0} ∩ {t : ℝ | |t - c - z| ≤ s * r} by
    ext t; simp [active]]
  exact MeasurableSet.iUnion fun z =>
    (MeasurableSet.const _).inter (isClosed_le (by fun_prop) continuous_const).measurableSet

omit [LinearOrder ι] in
theorem threshold_measurable (circle : Bool) (A : Finset ι) (c r : ι → ℝ) (k : ℕ) (s : ℝ) :
    Measurable (threshold circle A c r k s) := by
  have hm : Measurable (multiplicity circle A c r s) := by
    unfold multiplicity
    simp only [card_filter]
    exact Finset.measurable_sum _ fun _ _ =>
      Measurable.ite (active_measurable _ _ _ _) measurable_const measurable_const
  exact Measurable.ite (measurableSet_le measurable_const hm) measurable_const measurable_const

omit [LinearOrder ι] in
theorem threshold_bound (circle : Bool) (A : Finset ι) (c r : ι → ℝ) (k : ℕ) (s t : ℝ) :
    0 ≤ threshold circle A c r k s t ∧ threshold circle A c r k s t ≤ 1 := by
  unfold threshold
  split <;> norm_num

theorem active_periodic (c r s t : ℝ) : active true c r s (t+1) ↔ active true c r s t := by
  constructor
  · rintro ⟨z,_,hz⟩
    refine ⟨z-1,Or.inl rfl,?_⟩
    push_cast
    convert hz using 2
    ring
  · rintro ⟨z,_,hz⟩
    refine ⟨z+1,Or.inl rfl,?_⟩
    push_cast
    convert hz using 2
    ring

theorem charge_periodic (A : Finset ι) (c r : ι → ℝ) (k : ℕ) (s : ℝ) (i : ι) :
    Function.Periodic (charge true A c r k s i) 1 := by
  intro t
  simp only [charge, threshold, multiplicity, active_periodic]
  rfl

theorem threshold_mono {circle : Bool} {A : Finset ι} {c r : ι → ℝ} {k : ℕ}
    {s₁ s₂ x : ℝ} {i : ι} (hs : s₁ ≤ s₂) (hx : |x| ≤ r i) :
    threshold circle (before A r i) c r k s₁ (c i + s₁ * x) ≤
      threshold circle (before A r i) c r k s₂ (c i + s₂ * x) := by
  have h : multiplicity circle (before A r i) c r s₁ (c i + s₁ * x) ≤
      multiplicity circle (before A r i) c r s₂ (c i + s₂ * x) := by
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hj,z,hz,ha⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hj,z,hz,?_⟩
    rw [show c i + s₂ * x - c j - z =
      (c i + s₁ * x - c j - z) + (s₂ - s₁) * x by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs)]
    linarith only [ha, mul_le_mul_of_nonneg_left (hx.trans (radius_le hj)) (sub_nonneg.mpr hs)]
  unfold threshold
  split_ifs <;> norm_num
  omega

end LRC.Dilation
end
