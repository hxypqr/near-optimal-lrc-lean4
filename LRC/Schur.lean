import LRC.GraphBasic

/-! # A rectangular Schur bound -/

open Finset Real
namespace LRC
noncomputable section

private theorem sqrt_harmonic (m : ℕ) :
    ∑ i ∈ Icc 1 m, (√(i : ℝ))⁻¹ ≤ 2 * √(m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    have hp : 0 < √((m : ℝ) + 1) := by positivity
    have step : (√((m : ℝ) + 1))⁻¹ ≤ 2 * √((m : ℝ) + 1) - 2 * √(m : ℝ) := by
      rw [inv_le_iff_one_le_mul₀ hp]
      nlinarith [sq_nonneg (√((m : ℝ) + 1) - √(m : ℝ)),
        sq_sqrt (show 0 ≤ (m : ℝ) + 1 by positivity), sq_sqrt (Nat.cast_nonneg (α := ℝ) m)]
    linarith

private theorem sqrt_row (u a : ℕ) :
    √(a : ℝ) * (∑ i ∈ Icc 1 (u / a), (√(i : ℝ))⁻¹) ≤ 2 * √(u : ℝ) := by
  refine (mul_le_mul_of_nonneg_left (sqrt_harmonic _) (sqrt_nonneg _)).trans ?_
  rw [mul_left_comm, ← sqrt_mul (by positivity)]
  gcongr
  exact_mod_cast Nat.mul_div_le u a

private def wt (i j : ℕ) := √(i : ℝ) * √(j : ℝ)

private theorem rows {ι : Type} (E : Finset ι) (X : Finset ℕ)
    (p : ι → ℕ) (a b : ℕ → ℕ) (c d : ι → ℕ) (U V : ℕ)
    (hp : ∀ e ∈ E, p e ∈ X)
    (ha : ∀ i ∈ X, 0 < a i ∧ 0 < b i)
    (hc : ∀ e ∈ E, 0 < c e ∧ 0 < d e)
    (hb : ∀ e ∈ E, a (p e) * c e ≤ U ∧ b (p e) * d e ≤ V)
    (hin : ∀ e ∈ E, ∀ f ∈ E, p e = p f → c e = c f → d e = d f → e = f) :
    ∑ e ∈ E, wt (a (p e)) (b (p e)) / wt (c e) (d e) ≤
      X.card * (4 * √(U : ℝ) * √(V : ℝ)) := by
  rw [← sum_fiberwise_of_maps_to hp, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi => ?_
  let S := E.filter fun e => p e = i
  let f := fun e => (c e, d e)
  let F := fun z : ℕ × ℕ => wt (a i) (b i) / wt z.1 z.2
  have inj : Set.InjOn f ↑S := by
    intro e he g hg h
    obtain ⟨he, hei⟩ := mem_filter.mp he
    obtain ⟨hg, hgi⟩ := mem_filter.mp hg
    exact hin e he g hg (hei.trans hgi.symm) (congrArg Prod.fst h) (congrArg Prod.snd h)
  have sub : S.image f ⊆ Icc 1 (U / a i) ×ˢ Icc 1 (V / b i) := by
    intro z hz
    obtain ⟨e, he, rfl⟩ := mem_image.mp hz
    obtain ⟨he, hei⟩ := mem_filter.mp he
    have h := hb e he
    rw [hei] at h
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨(hc e he).1, (Nat.le_div_iff_mul_le
        (ha i hi).1).mpr (by simpa [mul_comm] using h.1)⟩,
      mem_Icc.mpr ⟨(hc e he).2, (Nat.le_div_iff_mul_le (ha i hi).2).mpr
        (by simpa [mul_comm] using h.2)⟩⟩
  calc
    _ = ∑ z ∈ S.image f, F z := by
      rw [sum_image inj]
      exact sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]
    _ ≤ ∑ z ∈ Icc 1 (U / a i) ×ˢ Icc 1 (V / b i), F z :=
      sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => by unfold F wt; positivity)
    _ = (√(a i : ℝ) * (∑ j ∈ Icc 1 (U / a i), (√(j : ℝ))⁻¹)) *
        (√(b i : ℝ) * (∑ k ∈ Icc 1 (V / b i), (√(k : ℝ))⁻¹)) := by
      rw [sum_product, mul_sum, mul_sum, sum_mul_sum]
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      simp [F, wt, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    _ ≤ (2 * √(U : ℝ)) * (2 * √(V : ℝ)) :=
      mul_le_mul (sqrt_row _ _) (sqrt_row _ _) (by positivity) (by positivity)
    _ = _ := by ring

private theorem repr_inj {i j r a b c d : ℕ} (hb : 0 < b)
    (hi : i * b = r * a) (hj : j * d = r * c) (hac : a = c) (hbd : b = d) :
    i = j := by
  subst c d
  exact Nat.eq_of_mul_eq_mul_right hb (hi.trans hj.symm)

theorem schur {W : Finset ℕ} (g : Grid W) :
    g.E.card ^ 2 ≤ 16 * (g.X.card * g.Y.card) * (g.U * g.V) := by
  have hx := fun (e : ℕ × ℕ) (he : e ∈ g.E) => (mem_product.mp (g.Esub he)).1
  have hy := fun (e : ℕ × ℕ) (he : e ∈ g.E) => (mem_product.mp (g.Esub he)).2
  let A := fun e : ℕ × ℕ => wt (g.a e.1) (g.b e.1)
  let B := fun e : ℕ × ℕ => wt (g.d e.2) (g.c e.2)
  have h₁ : ∑ e ∈ g.E, A e / B e ≤ g.X.card * (4 * √(g.U : ℝ) * √(g.V : ℝ)) := by
    apply rows g.E g.X Prod.fst g.a g.b (fun e => g.d e.2) (fun e => g.c e.2)
      g.U g.V hx
    · exact fun i hi => ⟨(g.Xrepr i hi).1, (g.Xrepr i hi).2.1⟩
    · exact fun e he => ⟨(g.Yrepr _ (hy e he)).2.1, (g.Yrepr _ (hy e he)).1⟩
    · exact g.bound
    · intro e he f hf h hd hc
      exact Prod.ext h (repr_inj (g.Yrepr _ (hy e he)).2.1 (g.Yrepr _ (hy e he)).2.2
        (g.Yrepr _ (hy f hf)).2.2 hc hd)
  have h₂ : ∑ e ∈ g.E, B e / A e ≤ g.Y.card * (4 * √(g.U : ℝ) * √(g.V : ℝ)) := by
    apply rows g.E g.Y Prod.snd g.d g.c (fun e => g.a e.1) (fun e => g.b e.1)
      g.U g.V hy
    · exact fun i hi => ⟨(g.Yrepr i hi).2.1, (g.Yrepr i hi).1⟩
    · exact fun e he => ⟨(g.Xrepr _ (hx e he)).1, (g.Xrepr _ (hx e he)).2.1⟩
    · intro e he
      simpa only [mul_comm] using g.bound e he
    · intro e he f hf h ha hb
      exact Prod.ext (repr_inj (g.Xrepr _ (hx e he)).2.1 (g.Xrepr _ (hx e he)).2.2
        (g.Xrepr _ (hx f hf)).2.2 ha hb) h
  have cs := Real.sum_sqrt_mul_sqrt_le (f := fun e => A e / B e)
    (g := fun e => B e / A e) g.E (fun _ => by unfold A B wt; positivity)
    (fun _ => by unfold A B wt; positivity)
  have eq : (∑ e ∈ g.E, √(A e / B e) * √(B e / A e)) = (g.E.card : ℝ) := by
    conv_rhs => rw [← mul_one (g.E.card : ℝ), ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun e he => ?_
    obtain ⟨ha,hb,_⟩ := g.Xrepr _ (hx e he)
    obtain ⟨hc,hd,_⟩ := g.Yrepr _ (hy e he)
    have pa : 0 < A e := by unfold A wt; positivity
    have pb : 0 < B e := by unfold B wt; positivity
    rw [← sqrt_mul (by positivity), div_mul_div_cancel₀ pb.ne', div_self pa.ne', sqrt_one]
  rw [eq] at cs
  have c := cs.trans (mul_le_mul (sqrt_le_sqrt h₁) (sqrt_le_sqrt h₂)
    (sqrt_nonneg _) (sqrt_nonneg _))
  have s := pow_le_pow_left₀ (by positivity) c 2
  rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)] at s
  suffices (g.E.card : ℝ)^2 ≤ 16 * (g.X.card * (g.Y.card : ℝ)) * (g.U * (g.V : ℝ)) by
    exact_mod_cast this
  refine s.trans_eq ?_
  ring_nf
  simp only [sq_sqrt (Nat.cast_nonneg _)]
  ring
end
end LRC
