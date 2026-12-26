import LRC.Measure

/-!
# Dilation spillover by conditioning on the fastest runner

Order speeds increasingly. Charge a hit as wasted if an earlier speed
has already hit. On a fiber of speed v we move t with the radius, keeping
v*t = a + δ*x, |x| ≤ 1. For every u < v this motion is slow enough that
a previous hit survives. The increase of the union indicator is therefore
bounded by the sum of the individual increases. This proves the spillover
estimate directly for the periodic families used in the paper.
-/
open MeasureTheory Finset Function
open scoped Classical
noncomputable section
namespace LRC

def covered (A : Finset ℕ) (δ t : ℝ) : Prop := ∃ u ∈ A, hit u δ t

def unionFlag (A : Finset ℕ) (δ t : ℝ) : ℝ := if covered A δ t then 1 else 0

def earlier (W : Finset ℕ) (v : ℕ) := W.filter (· < v)

def loss (W : Finset ℕ) (δ : ℝ) : ℝ :=
  ∑ v ∈ W, mass v δ (unionFlag (earlier W v) δ)

theorem union_obs (A : Finset ℕ) (δ : ℝ) : obs (unionFlag A δ) := by
  refine ⟨?_, ?_, fun t => by unfold unionFlag; split <;> simp⟩
  · intro t
    have h (u : ℕ) : hit u δ (t+1) ↔ hit u δ t := by
      have h := flag_periodic u δ t
      by_cases a : hit u δ (t+1) <;> by_cases b : hit u δ t <;> simp_all [flag]
    have hh : covered A δ (t+1) ↔ covered A δ t := by simp only [covered, h]
    simp only [unionFlag, hh]
  · have hm : MeasurableSet {t | covered A δ t} := by
      rw [show {t | covered A δ t} = ⋃ u ∈ A, {t | flag u δ t = 1} by
        ext t; simp [covered, flag]]
      exact A.measurableSet_biUnion fun u _ =>
        measurableSet_eq_fun (flag_measurable _ _) measurable_const
    exact Measurable.ite hm measurable_const measurable_const

theorem loss_pointwise (W : Finset ℕ) (δ t : ℝ) :
    ∑ v ∈ W, flag v δ t * unionFlag (earlier W v) δ t =
      (∑ v ∈ W, flag v δ t) - unionFlag W δ t := by
  rw [eq_sub_iff_add_eq', ← eq_sub_iff_add_eq, ← sum_sub_distrib]
  by_cases h : covered W δ t
  · let A := W.filter fun v => hit v δ t
    have hn : A.Nonempty := by
      obtain ⟨u,hu,ht⟩ := h
      exact ⟨u, mem_filter.mpr ⟨hu,ht⟩⟩
    let m := A.min' hn
    obtain ⟨hm,ht⟩ := mem_filter.mp (A.min'_mem hn)
    change hit m δ t at ht
    have he : ¬ covered (earlier W m) δ t := by
      rintro ⟨v,hv,hvt⟩
      exact not_lt_of_ge (A.min'_le v (mem_filter.mpr ⟨(mem_filter.mp hv).1,hvt⟩))
        (mem_filter.mp hv).2
    rw [sum_eq_single_of_mem m hm]
    · simp [flag, unionFlag, h, ht, he]
    · intro v hv hne
      by_cases a : hit v δ t
      · have hmv : m < v := lt_of_le_of_ne
          (A.min'_le v (mem_filter.mpr ⟨hv,a⟩)) (Ne.symm hne)
        have hc : covered (earlier W v) δ t := ⟨m,mem_filter.mpr ⟨hm,hmv⟩,ht⟩
        simp [unionFlag, hc]
      · simp [flag, a]
  · have a : ∀ v ∈ W, ¬ hit v δ t := fun v hv ht => h ⟨v,hv,ht⟩
    rw [sum_eq_zero (fun v hv => by simp [flag, a v hv])]
    simp [unionFlag, h]

theorem loss_eq (W : Finset ℕ) (hp : ∀ v ∈ W, 0 < v) {δ : ℝ} (hd : Valid δ) :
    loss W δ = 2 * W.card - (∫ t in (0:ℝ)..1, unionFlag W δ t) / δ := by
  have h₁ (v : ℕ) (_ : v ∈ W) : IntervalIntegrable
      (fun t => flag v δ t * unionFlag (earlier W v) δ t) volume 0 1 :=
    ((flag_obs _ _).mul (union_obs _ _)).int
  have h₂ (v : ℕ) (_ : v ∈ W) : IntervalIntegrable (flag v δ) volume 0 1 :=
    (flag_obs _ _).int
  unfold loss mass
  rw [← sum_div, ← intervalIntegral.integral_finsetSum h₁]
  simp_rw [loss_pointwise]
  rw [intervalIntegral.integral_sub (int_sum h₂) (union_obs _ _).int,
    intervalIntegral.integral_finsetSum h₂,
    sum_congr rfl (fun v hv => flag_integral (hp v hv) hd), sum_const, nsmul_eq_mul]
  have := hd.1
  field_simp

theorem loss_lower (W : Finset ℕ) (hp : ∀ v ∈ W, 0 < v) {δ : ℝ} (hd : Valid δ) :
    2 * W.card - 1 / δ ≤ loss W δ := by
  rw [loss_eq W hp hd]
  have h := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
    (union_obs W δ).int (intervalIntegrable_const (c := (1 : ℝ)))
    (fun t _ => ((union_obs W δ).bound t).2)
  simp at h
  exact sub_le_sub_left (div_le_div_of_nonneg_right h hd.1.le) _

theorem loss_cover (W : Finset ℕ) (hp : ∀ v ∈ W, 0 < v) {δ : ℝ} (hd : Valid δ)
    (hc : ∀ t, covered W δ t) : loss W δ = 2 * W.card - 1 / δ := by
  rw [loss_eq W hp hd]
  simp [unionFlag, hc]

theorem persistent {u v a : ℕ} {x δ ε : ℝ} (hv : 0 < v) (hu : u ≤ v)
    (hx : |x| ≤ 1) (hδε : δ ≤ ε)
    (h : hit u δ (((a:ℝ) + δ*x)/v)) : hit u ε (((a:ℝ) + ε*x)/v) := by
  obtain ⟨z,hz⟩ := h
  have hv' : (0:ℝ) < v := by positivity
  have hub : (u:ℝ) / v ≤ 1 := (div_le_one hv').mpr (by exact_mod_cast hu)
  refine ⟨z, ?_⟩
  rw [show (u:ℝ)*((a + ε*x)/v)-z = (u*((a + δ*x)/v)-z) + (u/v)*(ε-δ)*x by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hδε))]
  have h₁ := mul_le_of_le_one_right
    (mul_nonneg (show 0 ≤ (u:ℝ)/v by positivity) (sub_nonneg.mpr hδε)) hx
  linarith only [hz,h₁,mul_le_of_le_one_left (sub_nonneg.mpr hδε) hub]

theorem union_growth (A : Finset ℕ) {δ ε t s : ℝ}
    (h : ∀ u ∈ A, hit u δ t → hit u ε s) :
    unionFlag A ε s - unionFlag A δ t ≤
      ∑ u ∈ A, (flag u ε s - flag u δ t) := by
  have hn (u : ℕ) (hu : u ∈ A) : 0 ≤ flag u ε s - flag u δ t := by
    by_cases a : hit u δ t
    · simp [flag, a, h u hu a]
    · simpa [flag, a] using ((flag_obs u ε).bound s).1
  by_cases ht : covered A δ t
  · exact le_trans (by simp [unionFlag, ht]; split <;> norm_num) (sum_nonneg hn)
  by_cases hs : covered A ε s
  · obtain ⟨u,hu,h'⟩ := hs
    have a : ¬ hit u δ t := fun h => ht ⟨u,hu,h⟩
    refine le_trans ?_ (single_le_sum hn hu)
    have b : covered A ε s := ⟨u,hu,h'⟩
    simp [flag, unionFlag, b, ht, a, h']
  · simpa [unionFlag, hs, ht] using sum_nonneg hn

theorem sample_growth (W : Finset ℕ) {v : ℕ} {δ ε x : ℝ}
    (hv : 0 < v) (hδε : δ ≤ ε) (hx : |x| ≤ 1) :
    sample v ε (unionFlag (earlier W v) ε) x - sample v δ (unionFlag (earlier W v) δ) x ≤
      ∑ u ∈ earlier W v, (sample v ε (flag u ε) x - sample v δ (flag u δ) x) := by
  unfold sample
  simp_rw [← sum_sub_distrib]
  rw [sum_comm (s := earlier W v)]
  exact sum_le_sum fun a _ => union_growth _ fun u hu =>
    persistent hv (le_of_lt (mem_filter.mp hu).2) hx hδε

def gain (δ ε : ℝ) (u v : ℕ) : ℝ :=
  mass v ε (flag u ε) - mass v δ (flag u δ)

/-- Normalized spillover on one speed fiber. -/
theorem spill_row (W : Finset ℕ) {v : ℕ} {δ ε : ℝ}
    (hv : 0 < v) (hd : Valid δ) (he : Valid ε) (hδε : δ ≤ ε) :
    mass v ε (unionFlag (earlier W v) ε) - mass v δ (unionFlag (earlier W v) δ) ≤
      ∑ u ∈ earlier W v, gain δ ε u v := by
  let A := earlier W v
  have hi (u : ℕ) (_ : u ∈ A) : IntervalIntegrable
      (fun x => sample v ε (flag u ε) x - sample v δ (flag u δ) x) volume (-1) 1 :=
    (sample_int (flag_obs _ _) _ _).sub (sample_int (flag_obs _ _) _ _)
  have h := intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 1)
    ((sample_int (union_obs A ε) v ε).sub (sample_int (union_obs A δ) v δ))
    (int_sum hi) (fun x hx => sample_growth W hv hδε (abs_le.mpr hx))
  rw [intervalIntegral.integral_sub (sample_int (union_obs _ _) _ _)
    (sample_int (union_obs _ _) _ _), intervalIntegral.integral_finsetSum hi] at h
  simp_rw [intervalIntegral.integral_sub (sample_int (flag_obs _ _) _ _)
    (sample_int (flag_obs _ _) _ _)] at h
  simp only [gain, mass_eq hv he (union_obs _ _), mass_eq hv hd (union_obs _ _),
    mass_eq hv he (flag_obs _ _), mass_eq hv hd (flag_obs _ _), ← sub_div, ← sum_div]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem spill (W : Finset ℕ) (hp : ∀ v ∈ W, 0 < v) {δ ε : ℝ}
    (hd : Valid δ) (he : Valid ε) (hδε : δ ≤ ε) :
    loss W ε - loss W δ ≤ ∑ v ∈ W, ∑ u ∈ earlier W v, gain δ ε u v := by
  unfold loss
  rw [← sum_sub_distrib]
  exact sum_le_sum fun v hv => spill_row W (hp v hv) hd he hδε

end LRC
