import LRC.Fiber
import LRC.Pair

/-!
# Normalized intersections on the circle

We integrate over one period on the real line. Dividing by the radius
cancels the exactly linear contribution of common rational centers.
-/
open MeasureTheory Finset Function
open scoped Classical
noncomputable section
namespace LRC

def Valid (δ : ℝ) : Prop := 0 < δ ∧ δ < 1 / 2

def obs (f : ℝ → ℝ) : Prop := Periodic f 1 ∧ Measurable f ∧ ∀ t, f t = 0 ∨ f t = 1

theorem flag_obs (v : ℕ) (δ : ℝ) : obs (flag v δ) :=
  ⟨flag_periodic v δ, flag_measurable v δ, fun t => by unfold flag; split <;> simp⟩

theorem obs.bound {f : ℝ → ℝ} (h : obs f) (t : ℝ) : 0 ≤ f t ∧ f t ≤ 1 := by
  rcases h.2.2 t with h|h <;> simp [h]

theorem obs.int {f : ℝ → ℝ} (h : obs f) {a b : ℝ} :
    IntervalIntegrable f volume a b := by
  apply (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' h.2.1.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  simpa [Real.norm_eq_abs, abs_of_nonneg (h.bound t).1] using (h.bound t).2

theorem obs.mul {f g : ℝ → ℝ} (h : obs f) (k : obs g) :
    obs (fun t => f t * g t) := by
  refine ⟨h.1.mul k.1, h.2.1.mul k.2.1, fun t => ?_⟩
  rcases h.2.2 t with a|a <;> rcases k.2.2 t with b|b <;> simp [a,b]

def mass (v : ℕ) (δ : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1, flag v δ t * f t) / δ

def sample (v : ℕ) (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ a ∈ range v, f (((a : ℝ) + δ*x)/v)

theorem int_sum {ι : Type} {s : Finset ι} {a b : ℝ} {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  rw [show (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, f i by
    funext x; rw [Finset.sum_apply]]
  exact IntervalIntegrable.sum s h

theorem sample_int {f : ℝ → ℝ} (hf : obs f) (v : ℕ) (δ : ℝ) {a b : ℝ} :
    IntervalIntegrable (sample v δ f) volume a b := by
  unfold sample
  apply int_sum
  intro i _
  have hm := hf.2.1.comp (show Measurable (fun x : ℝ => ((i : ℝ) + δ*x)/v) by fun_prop)
  apply (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  rcases hf.2.2 (((i : ℝ) + δ*t)/v) with h|h <;> simp [h]

theorem mass_eq {v : ℕ} {δ : ℝ} (hv : 0 < v) (hd : Valid δ)
    {f : ℝ → ℝ} (hf : obs f) :
    mass v δ f = (∫ x in (-1:ℝ)..1, sample v δ f x) / v := by
  unfold mass sample
  rw [fiber hv hd.1 hd.2 f hf.1 hf.2.1 ⟨1, fun t => by
    rcases hf.2.2 t with h|h <;> simp [h]⟩, intervalIntegral.integral_finsetSum]
  · have := hd.1
    field_simp
  · intro i _
    have hm := hf.2.1.comp (show Measurable (fun x : ℝ => ((i : ℝ) + δ*x)/v) by fun_prop)
    apply (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hm.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro t
    rcases hf.2.2 (((i : ℝ) + δ*t)/v) with h|h <;> simp [h]

theorem flag_integral {v : ℕ} {δ : ℝ} (hv : 0 < v) (hd : Valid δ) :
    (∫ t in (0:ℝ)..1, flag v δ t) = 2 * δ := by
  have h := mass_eq hv hd (f := fun _ => 1)
    ⟨fun _ => rfl, measurable_const, fun _ => Or.inr rfl⟩
  simp only [mass, mul_one, sample, sum_const, card_range, nsmul_eq_mul,
    intervalIntegral.integral_const, smul_eq_mul] at h
  have := hd.1
  field_simp at h
  linarith

/-- Both the discrepancy bound and the contribution of common centers. -/
theorem pair_mass {u v : ℕ} {δ : ℝ} (hu : 0 < u) (huv : u ≤ v) (hd : Valid δ) :
    let P := mass v δ (flag u δ)
    let G := 2 * (Nat.gcd u v : ℝ) / v
    G ≤ P ∧ 4*δ - G ≤ P ∧ P ≤ 4*δ + G := by
  have hv := hu.trans_le huv
  have hv' : 0 < (v : ℝ) := by positivity
  let g := (Nat.gcd u v : ℝ)
  let f := sample v δ (flag u δ)
  have h (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) :
      2 * δ * v - g ≤ f x ∧ f x ≤ 2 * δ * v + g ∧ g ≤ f x := by
    have hx' : |δ*x| ≤ δ := by
      rw [abs_mul, abs_of_pos hd.1]
      exact mul_le_of_le_one_right hd.1.le (abs_le.mpr hx)
    simp only [f, sample, flag, sum_boole]
    exact pair_count_bounds hu huv hd.1.le hd.2 hx'
  have hi : IntervalIntegrable f volume (-1) 1 := sample_int (flag_obs _ _) _ _
  have c := intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 1)
    (intervalIntegrable_const (c := g)) hi (fun x hx => (h x hx).2.2)
  have l := intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 1)
    (intervalIntegrable_const (c := 2*δ*v-g)) hi (fun x hx => (h x hx).1)
  have r := intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 1)
    hi (intervalIntegrable_const (c := 2*δ*v+g)) (fun x hx => (h x hx).2.1)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at c l r
  dsimp only
  rw [mass_eq hv hd (flag_obs _ _)]
  change 2*g/v ≤ (∫ x in (-1:ℝ)..1, f x)/v ∧
    4*δ - 2*g/v ≤ (∫ x in (-1:ℝ)..1, f x)/v ∧
    (∫ x in (-1:ℝ)..1, f x)/v ≤ 4*δ + 2*g/v
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> linarith only [c,l,r]

end LRC
