import LRC.DilationBasic

/-!
# A normalized integral for each labeled interval

We integrate in coordinates relative to one center. For a periodic family,
moving the integration window separately for each label avoids a global
cut of the circle.
-/

open Finset MeasureTheory
open scoped Classical
noncomputable section

namespace LRC.Dilation

variable {ι : Type*} [LinearOrder ι]

private theorem line_iff (c r s t : ℝ) :
    active false c r s t ↔ t ∈ Set.Icc (c - s*r) (c + s*r) := by
  simp only [active, Bool.false_eq_true, false_or, exists_eq_left, Int.cast_zero,
    sub_zero, abs_le, Set.mem_Icc]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

private theorem circle_iff {c r s t : ℝ} (hr : s*r < 1/2)
    (ht : t ∈ Set.Icc (c - 1/2) (c + 1/2)) :
    active true c r s t ↔ t ∈ Set.Icc (c - s*r) (c + s*r) := by
  rw [← line_iff]
  constructor
  · rintro ⟨z,_,hz⟩
    have hz₀ : z = 0 := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp hz
      obtain ⟨hl,hu⟩ := ht
      rcases lt_trichotomy z 0 with h | h | h
      · have : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
        linarith
      · exact h
      · have : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
        linarith
    exact ⟨z, Or.inr hz₀, hz⟩
  · rintro ⟨z,_,hz⟩
    exact ⟨z, Or.inl rfl, hz⟩

def domain (circle : Bool) : Set ℝ := if circle then Set.Ioc 0 1 else Set.univ

private theorem line_charge (A : Finset ι) (c r : ι → ℝ) (k : ℕ) (s : ℝ) (i : ι) :
    charge false A c r k s i =
      (Set.Icc (c i - s * r i) (c i + s * r i)).indicator
        (threshold false (before A r i) c r k s) := by
  funext t
  simp only [charge, Set.indicator_apply, line_iff]

private theorem bounded_integrable {S : Set ℝ} (hS : volume S < ⊤)
    {f : ℝ → ℝ} (hm : Measurable f) (hb : ∀ t, 0 ≤ f t ∧ f t ≤ 1) :
    IntegrableOn f S := by
  have h : IntegrableOn (fun _ => (1 : ℝ)) S := integrableOn_const hS.ne
  apply Integrable.mono' h hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hb t).1] using (hb t).2

theorem charge_integrable (circle : Bool) (A : Finset ι) (c r : ι → ℝ) (k : ℕ) (s : ℝ)
    (i : ι) : IntegrableOn (charge circle A c r k s i) (domain circle) := by
  cases circle
  · change IntegrableOn _ (Set.univ : Set ℝ)
    rw [integrableOn_univ, line_charge, integrable_indicator_iff measurableSet_Icc]
    exact bounded_integrable measure_Icc_lt_top (threshold_measurable _ _ _ _ _ _)
      (threshold_bound _ _ _ _ _ _)
  · change IntegrableOn _ (Set.Ioc (0 : ℝ) 1)
    apply bounded_integrable measure_Ioc_lt_top
    · exact Measurable.ite (active_measurable _ _ _ _) (threshold_measurable _ _ _ _ _ _)
        measurable_const
    · intro t
      unfold charge
      split
      · exact threshold_bound _ _ _ _ _ _ _
      · norm_num

private theorem integrate_circle (A : Finset ι) (c r : ι → ℝ) (k : ℕ) (s : ℝ) (i : ι)
    (hsmall : s * r i < 1/2) :
    (∫ t in domain true, charge true A c r k s i t) =
      ∫ t in Set.Icc (c i - s * r i) (c i + s * r i),
        threshold true (before A r i) c r k s t := by
  let F := threshold true (before A r i) c r k s
  let J := Set.Icc (c i - s * r i) (c i + s * r i)
  let g := charge true A c r k s i
  have hp : Function.Periodic g 1 := charge_periodic A c r k s i
  have hab : c i - 1/2 ≤ c i + 1/2 := by linarith
  calc
    _ = ∫ t in (0 : ℝ)..1, g t :=
      (intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)).symm
    _ = ∫ t in (c i - 1/2)..(c i + 1/2), g t := by
      simpa only [zero_add, show c i - 1/2 + 1 = c i + 1/2 by ring] using
        hp.intervalIntegral_add_eq 0 (c i - 1/2)
    _ = ∫ t in (c i - 1/2)..(c i + 1/2), J.indicator F t := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hab]
      intro t ht
      simp only [g, charge, F, J, Set.indicator_apply, circle_iff hsmall ht]
    _ = _ := by
      have hsub : J ⊆ Set.Ioc (c i - 1/2) (c i + 1/2) := by
        intro t ht
        obtain ⟨hl,hu⟩ := ht
        exact ⟨by linarith, by linarith⟩
      rw [intervalIntegral.integral_of_le hab, setIntegral_indicator
        (show MeasurableSet J from measurableSet_Icc), Set.inter_eq_right.mpr hsub]

/-- Integral of a charge in coordinates relative to its own center. -/
theorem normalized_charge (circle : Bool) (A : Finset ι) (c r : ι → ℝ) (k : ℕ)
    {s : ℝ} (i : ι) (hs : 0 < s) (hr : 0 ≤ r i)
    (hsmall : circle = true → s * r i < 1/2) :
    (∫ t in domain circle, charge circle A c r k s i t) / s =
      ∫ x in (-r i)..r i, threshold circle (before A r i) c r k s (c i + s*x) := by
  let F := threshold circle (before A r i) c r k s
  have hwin : (∫ t in domain circle, charge circle A c r k s i t) =
      ∫ t in Set.Icc (c i - s * r i) (c i + s * r i), F t := by
    cases circle
    · simp only [domain, Bool.false_eq_true, if_false, Measure.restrict_univ, line_charge,
        integral_indicator measurableSet_Icc, F]
    · exact integrate_circle A c r k s i (hsmall rfl)
  have hab : c i - s * r i ≤ c i + s * r i := by linarith [mul_nonneg hs.le hr]
  rw [hwin, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_add_mul F hs.ne', smul_eq_mul, mul_neg, ← sub_eq_add_neg,
    div_eq_mul_inv, mul_comm]

private theorem threshold_integrable (circle : Bool) (A : Finset ι) (c r : ι → ℝ) (k : ℕ)
    (s : ℝ) (i : ι) : IntervalIntegrable
      (fun x => threshold circle (before A r i) c r k s (c i + s*x)) volume (-r i) (r i) := by
  have hm := (threshold_measurable circle (before A r i) c r k s).comp
    (show Measurable fun x : ℝ => c i + s*x by fun_prop)
  apply (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  obtain ⟨hl,hu⟩ := threshold_bound circle (before A r i) c r k s (c i + s*x)
  simpa [Real.norm_eq_abs, abs_of_nonneg hl] using hu

theorem normalized_excess_mono (circle : Bool) (A : Finset ι) (c r : ι → ℝ) (k : ℕ)
    {s₁ s₂ : ℝ} (hr : ∀ i ∈ A, 0 ≤ r i) (h₁ : 0 < s₁) (hs : s₁ ≤ s₂)
    (hsmall : circle = true → ∀ i ∈ A, s₂ * r i < 1/2) :
    (∫ t in domain circle, excess circle A c r k s₁ t) / s₁ ≤
      (∫ t in domain circle, excess circle A c r k s₂ t) / s₂ := by
  have hint (s : ℝ) (i : ι) (_ : i ∈ A) :
      Integrable (charge circle A c r k s i) (volume.restrict (domain circle)) :=
    charge_integrable _ _ _ _ _ _ _
  simp_rw [excess_eq_sum]
  rw [integral_finsetSum A (hint s₁), integral_finsetSum A (hint s₂), Finset.sum_div,
    Finset.sum_div]
  refine sum_le_sum fun i hi => ?_
  have hsmall' : circle = true → s₁ * r i < 1/2 :=
    fun h => lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs (hr i hi)) (hsmall h i hi)
  rw [normalized_charge circle A c r k i h₁ (hr i hi) hsmall',
    normalized_charge circle A c r k i (h₁.trans_le hs) (hr i hi) (fun h => hsmall h i hi)]
  exact intervalIntegral.integral_mono_on (neg_le_self (hr i hi))
    (threshold_integrable _ _ _ _ _ _ _) (threshold_integrable _ _ _ _ _ _ _)
    (fun _ hx => threshold_mono hs (abs_le.mpr hx))

/-- Hu–Jing Lemma 4.2. For any family of intervals centered at `c i` with
radii `s * r i`, the integral of `(Nₛ - k)₊` divided by `s` is nondecreasing. -/
theorem line_dilation (A : Finset ι) (c r : ι → ℝ) (k : ℕ) (hr : ∀ i ∈ A, 0 ≤ r i) :
    MonotoneOn (fun s => (∫ t, excess false A c r k s t) / s) (Set.Ioi 0) := by
  intro s₁ h₁ s₂ _ hs
  simpa only [domain, Bool.false_eq_true, if_false, Measure.restrict_univ] using
    normalized_excess_mono false A c r k hr h₁ hs (by simp)

/-- Hu–Jing Lemma 4.3. Integration over one period gives the same monotonicity
for circular arcs, as long as their full lengths are less than one. -/
theorem circle_dilation (A : Finset ι) (c r : ι → ℝ) (k : ℕ) (hr : ∀ i ∈ A, 0 ≤ r i) :
    MonotoneOn (fun s => (∫ t in (0 : ℝ)..1, excess true A c r k s t) / s)
      {s : ℝ | 0 < s ∧ ∀ i ∈ A, 2 * s * r i < 1} := by
  intro s₁ h₁ s₂ h₂ hs
  simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  apply normalized_excess_mono true A c r k hr h₁.1 hs
  intro _ i hi
  linarith only [h₂.2 i hi]

end LRC.Dilation
end
