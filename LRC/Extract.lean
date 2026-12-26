import LRC.Schur

/-!
# Extracting a dense rational box from a grid

The Schur bound removes edges on which either product of coordinates is
small. On every surviving edge one endpoint has a large coordinate product.
Taking a high-degree vertex on that side places its neighbors in a box whose
area is linear in the number of speeds.
-/

open Finset

namespace LRC

/-- Positive integer speeds with a common rational-box representation of
area at most `K` times the size of the family. -/
def InBox (T : Finset ℕ) (K : ℕ) : Prop :=
  ∃ (A B r : ℕ) (a b : ℕ → ℕ), 0 < r ∧ A * B ≤ K * T.card ∧
    ∀ t ∈ T, 0 < a t ∧ a t ≤ A ∧ 0 < b t ∧ b t ≤ B ∧ t * b t = r * a t

private theorem few_edges {n e xy b K : ℕ} (hk : 0 < K) (hxy : xy ≤ n ^ 2)
    (hb : (256 * K ^ 3) * b ≤ K * n ^ 2) (hs : e ^ 2 ≤ 16 * xy * b) :
    4 * K * e ≤ n ^ 2 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 16 * K by positivity)
  calc
    _ = 256 * K ^ 3 * e ^ 2 := by ring
    _ ≤ 256 * K ^ 3 * (16 * xy * b) := Nat.mul_le_mul_left _ hs
    _ = 16 * xy * (256 * K ^ 3 * b) := by ring
    _ ≤ 16 * n ^ 2 * (K * n ^ 2) := by gcongr
    _ = _ := by ring

private theorem large_endpoint {a b c d U V L : ℕ} (hl : 0 < L)
    (h₁ : U / L < a * d) (h₂ : V / L < b * c) :
    U * V ≤ (L * (a * b)) ^ 2 ∨ U * V ≤ (L * (c * d)) ^ 2 := by
  have hu := ((Nat.div_lt_iff_lt_mul hl).mp h₁).le
  have hv := ((Nat.div_lt_iff_lt_mul hl).mp h₂).le
  have he : U * V ≤ (L * (a * b)) * (L * (c * d)) :=
    (Nat.mul_le_mul hu hv).trans_eq (by ring)
  rcases le_total (L * (a * b)) (L * (c * d)) with h | h
  · right
    rw [sq]
    exact he.trans (Nat.mul_le_mul_right _ h)
  · left
    rw [sq]
    exact he.trans (Nat.mul_le_mul_left _ h)

private theorem box_area {n a b U V K L : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hUV : U * V ≤ K * n ^ 2) (hlarge : U * V ≤ (L * (a * b)) ^ 2) :
    V / b * (U / a) ≤ K * L * n := by
  have hbound : V / b * (U / a) * (a * b) ≤ U * V := by
    calc
      _ = U / a * a * (V / b * b) := by ring
      _ ≤ U * V := Nat.mul_le_mul (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < a * b by positivity)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ ≤ (U * V) ^ 2 := Nat.pow_le_pow_left hbound _
    _ ≤ (K ^ 2 * n ^ 2) * (L * (a * b)) ^ 2 := by
      rw [sq (U * V)]
      exact Nat.mul_le_mul (hUV.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _))) hlarge
    _ = _ := by ring

private theorem high_degree {W : Finset ℕ} {E : Finset (ℕ × ℕ)} {R : ℕ}
    (hw : 0 < W.card) (src : ℕ × ℕ → ℕ) (he : ∀ e ∈ E, src e ∈ W)
    (hd : W.card ^ 2 ≤ R * E.card) :
    ∃ x ∈ W, W.card ≤ R * (E.filter fun e => src e = x).card := by
  let deg := fun x => (E.filter fun e => src e = x).card
  obtain ⟨x,hx,hmax⟩ := W.exists_max_image deg (card_pos.mp hw)
  refine ⟨x,hx, Nat.le_of_mul_le_mul_left ?_ hw⟩
  have he' : E.card = ∑ y ∈ W, deg y :=
    Finset.card_eq_sum_card_fiberwise (f := src) (s := E) (t := W) (fun e h => he e h)
  have hm := Finset.sum_le_card_nsmul W deg (deg x) hmax
  rw [smul_eq_mul, ← he'] at hm
  calc
    _ = W.card ^ 2 := (sq _).symm
    _ ≤ R * E.card := hd
    _ ≤ R * (W.card * deg x) := Nat.mul_le_mul_left _ hm
    _ = W.card * (R * deg x) := by ring

private theorem oriented {W : Finset ℕ} {K L U V : ℕ} (hk : 0 < K) (hl : 0 < L)
    (hw : 0 < W.card) (hwpos : ∀ x ∈ W, 0 < x)
    (E : Finset (ℕ × ℕ)) (src dst : ℕ × ℕ → ℕ) (a b c d : ℕ → ℕ) (s : ℕ)
    (hinj : ∀ e f, src e = src f → dst e = dst f → e = f)
    (he : ∀ e ∈ E, src e ∈ W ∧ dst e ∈ W)
    (hsrc : ∀ e ∈ E, 0 < a (src e) ∧ 0 < b (src e))
    (hdst : ∀ e ∈ E, 0 < c (dst e) ∧ 0 < d (dst e) ∧ dst e * d (dst e) = s * c (dst e))
    (hb : ∀ e ∈ E, a (src e) * d (dst e) ≤ U ∧ b (src e) * c (dst e) ≤ V)
    (hlarge : ∀ e ∈ E, U * V ≤ (L * (a (src e) * b (src e))) ^ 2)
    (hUV : U * V ≤ K * W.card ^ 2) (hd : W.card ^ 2 ≤ 4 * K * E.card) :
    ∃ T ⊆ W, W.card ≤ K * L * (4 * K) * T.card ∧ InBox T (K * L * (4 * K)) := by
  obtain ⟨x,_,hx⟩ := high_degree hw src (fun e h => (he e h).1) hd
  let F := E.filter fun e => src e = x
  let T := F.image dst
  have hsub : T ⊆ W := by
    intro t ht
    obtain ⟨e,he',rfl⟩ := mem_image.mp ht
    exact (he e (mem_filter.mp he').1).2
  have hcard : T.card = F.card := by
    apply card_image_of_injOn
    intro e h₁ f h₂ h
    exact hinj e f ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm) h
  change W.card ≤ 4 * K * F.card at hx
  have hT : W.card ≤ 4 * K * T.card := hcard.symm ▸ hx
  have hF : 0 < F.card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hx
    omega
  obtain ⟨e₀,he₀⟩ := card_pos.mp hF
  obtain ⟨he₀,hx₀⟩ := mem_filter.mp he₀
  have hpos := hsrc e₀ he₀
  have hbig := hlarge e₀ he₀
  rw [hx₀] at hpos hbig
  have hs : 0 < s := by
    obtain ⟨_,hd₀,heq⟩ := hdst e₀ he₀
    have hp := Nat.mul_pos (hwpos _ (he e₀ he₀).2) hd₀
    rw [heq] at hp
    exact Nat.pos_of_mul_pos_right hp
  refine ⟨T,hsub,hT.trans ?_, V / b x, U / a x, s, c, d, hs, ?_, ?_⟩
  · rw [mul_assoc (K * L)]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hk hl)
  · refine (box_area hpos.1 hpos.2 hUV hbig).trans ?_
    rw [mul_assoc (K * L)]
    exact Nat.mul_le_mul_left _ hT
  · intro t ht
    obtain ⟨e,hf,rfl⟩ := mem_image.mp ht
    obtain ⟨he',hsx⟩ := mem_filter.mp hf
    obtain ⟨hc,hd',heq⟩ := hdst e he'
    have h := hb e he'
    rw [hsx] at h
    exact ⟨hc, (Nat.le_div_iff_mul_le hpos.2).mpr (by rw [mul_comm]; exact h.2),
      hd', (Nat.le_div_iff_mul_le hpos.1).mpr (by rw [mul_comm]; exact h.1), heq⟩

private theorem one_side {n a b c d K : ℕ}
    (hn : n ^ 2 ≤ K * (a + b + (c + d)))
    (ha : 4 * K * a ≤ n ^ 2) (hb : 4 * K * b ≤ n ^ 2) :
    n ^ 2 ≤ 4 * K * c ∨ n ^ 2 ≤ 4 * K * d := by
  by_contra! h
  linarith

/-- A dense grid of quadratic area contains a linear-size family in a
rational box of linear area. -/
theorem extract_box (K : ℕ) (hk : 0 < K) :
    ∃ D : ℕ, 0 < D ∧ ∀ (W : Finset ℕ), (∀ u ∈ W, 0 < u) → 2 ≤ W.card →
      ∀ g : Grid W, W.card ^ 2 ≤ K * g.E.card → g.U * g.V ≤ K * W.card ^ 2 →
      ∃ T ⊆ W, W.card ≤ D * T.card ∧ InBox T D := by
  let L := 256 * K ^ 3
  have hl : 0 < L := by unfold L; positivity
  refine ⟨K * L * (4 * K), by positivity, ?_⟩
  intro W hwpos hn g hd hUV
  have hw : 0 < W.card := by omega
  let A := g.E.filter fun e => g.a e.1 * g.d e.2 ≤ g.U / L
  let B := g.E.filter fun e => g.b e.1 * g.c e.2 ≤ g.V / L
  let C := g.E.filter fun e => g.U * g.V ≤ (L * (g.a e.1 * g.b e.1)) ^ 2
  let D := g.E.filter fun e => g.U * g.V ≤ (L * (g.c e.2 * g.d e.2)) ^ 2
  have hxy : g.X.card * g.Y.card ≤ W.card ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (card_le_card g.Xsub) (card_le_card g.Ysub)
  have ha : 4 * K * A.card ≤ W.card ^ 2 := by
    let ga : Grid W := { g with
      U := g.U / L
      E := A
      Esub := fun _ h => g.Esub (mem_filter.mp h).1
      bound := fun e h => ⟨(mem_filter.mp h).2, (g.bound e (mem_filter.mp h).1).2⟩ }
    apply few_edges hk hxy _ (schur ga)
    change L * (g.U / L * g.V) ≤ K * W.card ^ 2
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)).trans hUV
  have hb : 4 * K * B.card ≤ W.card ^ 2 := by
    let gb : Grid W := { g with
      V := g.V / L
      E := B
      Esub := fun _ h => g.Esub (mem_filter.mp h).1
      bound := fun e h => ⟨(g.bound e (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩ }
    apply few_edges hk hxy _ (schur gb)
    change L * (g.U * (g.V / L)) ≤ K * W.card ^ 2
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)).trans hUV
  have hs : g.E ⊆ (A ∪ B) ∪ (C ∪ D) := by
    intro e he
    by_cases h₁ : g.a e.1 * g.d e.2 ≤ g.U / L
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨he,h₁⟩))))
    by_cases h₂ : g.b e.1 * g.c e.2 ≤ g.V / L
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨he,h₂⟩))))
    refine mem_union.mpr (.inr (mem_union.mpr ?_))
    exact (large_endpoint hl (lt_of_not_ge h₁) (lt_of_not_ge h₂)).imp
      (fun h => mem_filter.mpr ⟨he,h⟩) (fun h => mem_filter.mpr ⟨he,h⟩)
  have hc := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  have hx := fun (e : ℕ × ℕ) (he : e ∈ g.E) => (mem_product.mp (g.Esub he)).1
  have hy := fun (e : ℕ × ℕ) (he : e ∈ g.E) => (mem_product.mp (g.Esub he)).2
  rcases one_side (hd.trans (Nat.mul_le_mul_left _ hc)) ha hb with hC | hD
  · refine oriented (U := g.U) (V := g.V) hk hl hw hwpos C Prod.fst Prod.snd
      g.a g.b g.c g.d g.s (fun _ _ h h' => Prod.ext h h') ?_ ?_ ?_ ?_ ?_ hUV hC
    · exact fun e h => ⟨g.Xsub (hx e (mem_filter.mp h).1), g.Ysub (hy e (mem_filter.mp h).1)⟩
    · intro e h
      have hp := g.Xrepr _ (hx e (mem_filter.mp h).1)
      exact ⟨hp.1,hp.2.1⟩
    · exact fun e h => g.Yrepr _ (hy e (mem_filter.mp h).1)
    · exact fun e h => g.bound _ (mem_filter.mp h).1
    · exact fun e h => (mem_filter.mp h).2
  · refine oriented (U := g.V) (V := g.U) hk hl hw hwpos D Prod.snd Prod.fst
      g.c g.d g.a g.b g.r (fun _ _ h h' => Prod.ext h' h) ?_ ?_ ?_ ?_ ?_ ?_ hD
    · exact fun e h => ⟨g.Ysub (hy e (mem_filter.mp h).1), g.Xsub (hx e (mem_filter.mp h).1)⟩
    · intro e h
      have hp := g.Yrepr _ (hy e (mem_filter.mp h).1)
      exact ⟨hp.1,hp.2.1⟩
    · exact fun e h => g.Xrepr _ (hx e (mem_filter.mp h).1)
    · intro e h
      obtain ⟨h₁,h₂⟩ := g.bound e (mem_filter.mp h).1
      exact ⟨by rw [mul_comm]; exact h₂, by rw [mul_comm]; exact h₁⟩
    · intro e h
      rw [mul_comm g.V g.U]
      exact (mem_filter.mp h).2
    · rw [mul_comm]
      exact hUV

end LRC
