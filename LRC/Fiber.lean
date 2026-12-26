import LRC.Flag

/-!
# Disintegration over the faster speed

We cut a period into cells centered at the phases `a/v`. On each cell the
closed Bohr condition is a single closed interval. Affine change of variables
expresses its integral using the same parameter `x ∈ [-1,1]` at every radius.
-/

open MeasureTheory Finset Function
open scoped Classical Interval

namespace LRC

private theorem hit_on_cell {v : ℕ} (hv : 0 < v) (a : ℕ) {δ x : ℝ}
    (hd : δ < 1 / 2) (hx : x ∈ Set.Icc (-(1 / 2)) (1 / 2)) :
    hit v δ (((a : ℝ) + x) / v) ↔ x ∈ Set.Icc (-δ) δ := by
  have hv' : (v : ℝ) ≠ 0 := by positivity
  rw [hit, mul_div_cancel₀ _ hv', Set.mem_Icc, ← abs_le]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨hl,hr⟩ := abs_le.mp hz
    obtain ⟨hxl,hxr⟩ := hx
    rcases lt_trichotomy z (a : ℤ) with h | h | h
    · have h' : (z : ℝ) + 1 ≤ a := by exact_mod_cast (show z + 1 ≤ (a : ℤ) by omega)
      linarith
    · simpa [h] using hz
    · have h' : (a : ℝ) + 1 ≤ z := by exact_mod_cast (show (a : ℤ) + 1 ≤ z by omega)
      linarith
  · intro h
    exact ⟨a, by simpa using h⟩

private theorem integrate_cell {v : ℕ} {δ : ℝ} (hv : 0 < v) (hδ : 0 < δ)
    (hd : δ < 1 / 2) (a : ℕ) (f : ℝ → ℝ) :
    (∫ t in ((a : ℝ) - 1/2)/v..((a : ℝ) + 1/2)/v, flag v δ t * f t) =
      δ / v * ∫ x in (-1 : ℝ)..1, f (((a : ℝ) + δ*x) / v) := by
  let g : ℝ → ℝ := fun t => flag v δ t * f t
  let F : ℝ → ℝ := fun x => f (((a : ℝ) + x) / v)
  have hv' : (v : ℝ) ≠ 0 := by positivity
  have hscale :
      (∫ x in (-(1/2) : ℝ)..(1/2), g (((a : ℝ) + x) / v)) =
        (v : ℝ) * ∫ t in ((a : ℝ) - 1/2)/v..((a : ℝ) + 1/2)/v, g t := by
    rw [intervalIntegral.integral_comp_add_left (fun y => g (y / v)),
      intervalIntegral.integral_comp_div g hv', smul_eq_mul, ← sub_eq_add_neg]
  have hrestrict :
      (∫ x in (-(1/2) : ℝ)..(1/2), g (((a : ℝ) + x) / v)) =
        ∫ x in (-δ)..δ, F x := by
    calc
      _ = ∫ x in (-(1/2) : ℝ)..(1/2), (Set.Icc (-δ) δ).indicator F x := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le (by norm_num : (-(1/2) : ℝ) ≤ 1/2)]
        intro x hx
        by_cases h : x ∈ Set.Icc (-δ) δ <;>
          simp [g, F, flag, hit_on_cell hv a hd hx, Set.indicator, h]
      _ = ∫ x in (-δ)..δ, F x := by
        have hsub : Set.Icc (-δ) δ ⊆ Set.Ioc (-(1/2)) (1/2) :=
          fun _ hx => ⟨lt_of_lt_of_le (neg_lt_neg hd) hx.1, hx.2.trans hd.le⟩
        rw [intervalIntegral.integral_of_le (by norm_num : (-(1/2) : ℝ) ≤ 1/2),
          setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub,
          integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)]
  have hfinal :
      (∫ x in (-1 : ℝ)..1, F (δ * x)) = δ⁻¹ * ∫ x in (-δ)..δ, F x := by
    rw [intervalIntegral.integral_comp_mul_left F hδ.ne', smul_eq_mul, mul_neg_one, mul_one]
  change (∫ t in ((a : ℝ) - 1/2)/v..((a : ℝ) + 1/2)/v, g t) =
    δ / v * ∫ x in (-1 : ℝ)..1, F (δ * x)
  rw [hfinal, ← hrestrict, hscale]
  field_simp

/-- Integration over a full period, conditioned on the faster runner lying
in the closed Bohr set. The same `x` can be used before and after dilation. -/
theorem fiber {v : ℕ} {δ : ℝ} (hv : 0 < v) (hδ : 0 < δ) (hd : δ < 1/2)
    (f : ℝ → ℝ) (hf : Function.Periodic f 1) (hm : Measurable f)
    (hb : ∃ C : ℝ, ∀ t, |f t| ≤ C) :
    (∫ t in (0 : ℝ)..1, flag v δ t * f t) =
      δ / v * ∑ a ∈ Finset.range v, ∫ x in (-1 : ℝ)..1, f (((a : ℝ) + δ*x) / v) := by
  let b : ℕ → ℝ := fun a => ((a : ℝ) - 1/2) / v
  let g : ℝ → ℝ := fun t => flag v δ t * f t
  have hint (a : ℕ) (_ : a < v) : IntervalIntegrable g volume (b a) (b (a + 1)) := by
    obtain ⟨C,hC⟩ := hb
    have hg : Measurable g := (flag_measurable v δ).mul hm
    apply (intervalIntegrable_const (c := C)).mono_fun' hg.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro t
    change ‖flag v δ t * f t‖ ≤ C
    by_cases h : hit v δ t
    · simpa [flag, h, Real.norm_eq_abs] using hC t
    · simpa [flag, h] using (abs_nonneg (f t)).trans (hC t)
  have hp : Periodic g 1 := (flag_periodic v δ).mul hf
  have hv' : 0 < (v : ℝ) := by positivity
  have htop : b v = b 0 + 1 := by
    simp only [b, Nat.cast_zero]
    field_simp
    ring
  calc
    _ = ∫ t in b 0..b v, g t := by
      simpa only [htop, zero_add] using hp.intervalIntegral_add_eq 0 (b 0)
    _ = ∑ a ∈ range v, ∫ t in b a..b (a + 1), g t :=
      (intervalIntegral.sum_integral_adjacent_intervals hint).symm
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show b (a + 1) = ((a : ℝ) + 1/2) / v by unfold b; push_cast; ring]
      exact integrate_cell hv hδ hd a f

end LRC
