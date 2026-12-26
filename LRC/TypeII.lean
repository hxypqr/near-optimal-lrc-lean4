import LRC.Spill

/-!
# Type II intersections and the dilation spillover inequality

The notation here follows Sections 3 and 4 of Hu–Jing. Earlier modules use
masses divided by the radius. This file restores the actual integrals and
the factor two for ordered pairs, including the case of a covering radius.
-/

open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace LRC

/-- At speeds `u < v`, subtract the intervals at the `gcd u v` common
centers, each of length `2δ / v`, from the full pair intersection. -/
def typeII (u v : ℕ) (δ : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1, flag v δ t * flag u δ t) - 2 * δ * (Nat.gcd u v : ℝ) / v

/-- Total Type II intersection measure, counting each pair in both orders. -/
def Q (W : Finset ℕ) (δ : ℝ) : ℝ :=
  2 * ∑ v ∈ W, ∑ u ∈ earlier W v, typeII u v δ

/-- Unnormalized excess multiplicity. See `w_eq_integral`. -/
def w (W : Finset ℕ) (δ : ℝ) : ℝ := δ * loss W δ

/-- The number of active runners at a time `t`, as a real-valued function. -/
def multiplicity (W : Finset ℕ) (δ t : ℝ) : ℝ := ∑ v ∈ W, flag v δ t

/-- The second factorial moment of the multiplicity. -/
def P (W : Finset ℕ) (δ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, multiplicity W δ t * (multiplicity W δ t - 1)

theorem typeII_eq (u v : ℕ) {δ : ℝ} (hd : Valid δ) :
    typeII u v δ = δ * (mass v δ (flag u δ) - 2 * (Nat.gcd u v : ℝ) / v) := by
  unfold typeII mass
  rw [mul_sub, mul_div_cancel₀ _ hd.1.ne']
  ring

/-- Lemma 3.3, equation (3.1), including nonnegativity. -/
theorem typeII_bounds {u v : ℕ} {δ : ℝ} (hu : 0 < u) (huv : u < v) (hd : Valid δ) :
    0 ≤ typeII u v δ ∧
    4 * δ ^ 2 - 4 * δ / height u v ≤ typeII u v δ ∧ typeII u v δ ≤ 4 * δ ^ 2 := by
  obtain ⟨h₀, h₁, h₂⟩ := pair_mass hu huv.le hd
  rw [typeII_eq u v hd]
  have hv : 0 < v := hu.trans huv
  have hh : 0 < height u v := by
    have h := height_mul_gcd u v
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, zero_mul] at h
    omega
  have he : 4 * δ / height u v = δ * (2 * (2 * (Nat.gcd u v : ℝ) / v)) := by
    have h : (height u v : ℝ) * Nat.gcd u v = v := by exact_mod_cast height_mul_gcd u v
    field_simp
    linear_combination -4 * δ * h
  refine ⟨mul_nonneg hd.1.le (sub_nonneg.mpr h₀), ?_, ?_⟩
  · rw [he]
    linarith only [mul_le_mul_of_nonneg_left h₁ hd.1.le]
  · linarith only [mul_le_mul_of_nonneg_left h₂ hd.1.le]

private theorem ordered_sum (W : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (hs : ∀ u v, f u v = f v u) :
    2 * (∑ v ∈ W, ∑ u ∈ earlier W v, f u v) =
      ∑ v ∈ W, ∑ u ∈ W, if u = v then 0 else f u v := by
  simp only [earlier, sum_filter]
  rw [two_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rcases lt_trichotomy u v with h | h | h
  · simp [h, h.ne, not_lt_of_ge h.le]
  · simp [h]
  · simp [h, h.ne', not_lt_of_ge h.le, hs u v]

/-- Lemma 3.3, the global upper bound after summing (3.1). -/
theorem Q_upper (W : Finset ℕ) (hp : ∀ v ∈ W, 0 < v) {δ : ℝ} (hd : Valid δ) :
    Q W δ ≤ 4 * δ ^ 2 * W.card * ((W.card : ℝ) - 1) := by
  let C := 4 * δ ^ 2
  calc
    Q W δ ≤ 2 * (∑ v ∈ W, ∑ _u ∈ earlier W v, C) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => sum_le_sum fun u hu => ?_)
        (by norm_num)
      obtain ⟨hu, huv⟩ := mem_filter.mp hu
      exact (typeII_bounds (hp u hu) huv hd).2.2
    _ = ∑ _v ∈ W, ((W.card : ℝ) * C - C) := by
      rw [ordered_sum W (fun _ _ => C) (fun _ _ => rfl)]
      refine sum_congr rfl fun v hv => ?_
      calc
        _ = ∑ u ∈ W, (C - if u = v then C else 0) := by
          refine sum_congr rfl fun u _ => ?_
          split <;> simp
        _ = _ := by simp [sum_sub_distrib, hv]
    _ = _ := by rw [sum_const, nsmul_eq_mul]; unfold C; ring

private theorem multiplicity_prod (W : Finset ℕ) (δ t : ℝ) :
    multiplicity W δ t * (multiplicity W δ t - 1) =
      2 * (∑ v ∈ W, ∑ u ∈ earlier W v, flag v δ t * flag u δ t) := by
  rw [ordered_sum W (fun u v => flag v δ t * flag u δ t) (fun _ _ => mul_comm _ _)]
  unfold multiplicity
  rw [sum_mul]
  refine sum_congr rfl fun v hv => ?_
  rw [mul_sub, mul_one, mul_sum]
  have he : flag v δ t = ∑ u ∈ W, if u = v then flag v δ t else 0 := by simp [hv]
  conv_lhs => rhs; rw [he]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : u = v
  · subst u
    rcases (flag_obs v δ).2.2 t with h|h <;> simp [h]
  · simp [h]

theorem P_eq (W : Finset ℕ) (δ : ℝ) :
    P W δ = 2 * ∑ v ∈ W, ∑ u ∈ earlier W v,
      ∫ t in (0 : ℝ)..1, flag v δ t * flag u δ t := by
  have hi (v u : ℕ) (_ : u ∈ earlier W v) : IntervalIntegrable
      (fun t => flag v δ t * flag u δ t) volume 0 1 :=
    ((flag_obs _ _).mul (flag_obs _ _)).int
  unfold P
  simp_rw [multiplicity_prod]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun v _ => int_sum (hi v))]
  exact congrArg (fun x : ℝ => 2 * x) (sum_congr rfl fun v _ =>
    intervalIntegral.integral_finsetSum (hi v))

/-- Lemma 3.3, equation (3.2). The equal-center part of the second
factorial moment is linear in the radius. -/
theorem P_sub_Q (W : Finset ℕ) (δ : ℝ) :
    P W δ - Q W δ = 2 * δ *
      ∑ v ∈ W, ∑ u ∈ W, if u = v then 0 else (Nat.gcd u v : ℝ) / (max u v : ℕ) := by
  rw [P_eq, Q, ← ordered_sum W (fun u v => (Nat.gcd u v : ℝ) / (max u v : ℕ))
    (fun u v => by simp only [Nat.gcd_comm u v, max_comm u v])]
  rw [← mul_sub, mul_left_comm (2 * δ)]
  apply congrArg (fun x : ℝ => 2 * x)
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [typeII, max_eq_right (le_of_lt (mem_filter.mp hu).2)]
  ring

/-- The excess multiplicity `w` is exactly the integral of `(N - 1)₊`. -/
theorem w_eq_integral (W : Finset ℕ) {δ : ℝ} (hd : Valid δ) :
    w W δ = ∫ t in (0 : ℝ)..1, max (multiplicity W δ t - 1) 0 := by
  have hi (v : ℕ) (_ : v ∈ W) : IntervalIntegrable
      (fun t => flag v δ t * unionFlag (earlier W v) δ t) volume 0 1 :=
    ((flag_obs _ _).mul (union_obs _ _)).int
  unfold w loss mass
  rw [← sum_div, mul_div_cancel₀ _ hd.1.ne', ← intervalIntegral.integral_finsetSum hi]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [loss_pointwise]
  by_cases hc : covered W δ t
  · obtain ⟨v, hv, hh⟩ := hc
    have h1 : 1 ≤ multiplicity W δ t := by
      have h := single_le_sum (f := fun u => flag u δ t)
        (fun u _ => ((flag_obs u δ).bound t).1) hv
      simpa only [flag, if_pos hh, multiplicity] using h
    rw [max_eq_left (sub_nonneg.mpr h1)]
    simp only [multiplicity, unionFlag, if_pos (show covered W δ t from ⟨v,hv,hh⟩)]
  · have h0 : multiplicity W δ t = 0 :=
      sum_eq_zero fun v hv => by simp [flag, show ¬hit v δ t from fun h => hc ⟨v,hv,h⟩]
    change multiplicity W δ t - unionFlag W δ t = _
    rw [h0, unionFlag, if_neg hc]
    norm_num

private theorem Q_gain (W : Finset ℕ) {δ ε : ℝ} (hd : Valid δ) (he : Valid ε) :
    Q W ε - ε / δ * Q W δ =
      2 * (ε * ∑ v ∈ W, ∑ u ∈ earlier W v, gain δ ε u v) := by
  rw [Q, Q, mul_left_comm (ε / δ) 2, ← mul_sub]
  apply congrArg (fun x : ℝ => 2 * x)
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [typeII_eq u v he, typeII_eq u v hd, gain, ← mul_assoc (ε / δ) δ,
    div_mul_cancel₀ _ hd.1.ne']
  ring

/-- Proposition 4.4, equation (4.1), in the paper's unnormalized units. -/
theorem spillover (W : Finset ℕ) (hp : ∀ v ∈ W, 0 < v) {δ ε : ℝ}
    (hd : Valid δ) (he : Valid ε) (hδε : δ ≤ ε) :
    ε / δ * Q W δ + 2 * (w W ε - ε / δ * w W δ) ≤ Q W ε := by
  rw [add_comm, ← le_sub_iff_add_le, Q_gain W hd he, w, w, ← mul_assoc (ε / δ) δ,
    div_mul_cancel₀ _ hd.1.ne', ← mul_sub]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (spill W hp hd he hδε) he.1.le) (by norm_num)

/-- The covering specialization of Proposition 4.4. -/
theorem spillover_cover (W : Finset ℕ) (hp : ∀ v ∈ W, 0 < v) {δ ε : ℝ}
    (hd : Valid δ) (he : Valid ε) (hδε : δ ≤ ε) (hc : ∀ t, covered W δ t) :
    ε / δ * Q W δ + 2 * (ε / δ - 1) ≤ Q W ε := by
  have hc' : ∀ t, covered W ε t := by
    intro t
    obtain ⟨u, hu, z, hz⟩ := hc t
    exact ⟨u, hu, z, hz.trans hδε⟩
  have hw : w W ε - ε / δ * w W δ = ε / δ - 1 := by
    rw [w, w, loss_cover W hp hd hc, loss_cover W hp he hc']
    have hd0 := hd.1
    have he0 := he.1
    field_simp
    ring
  rw [← hw]
  exact spillover W hp hd he hδε

end LRC
end
