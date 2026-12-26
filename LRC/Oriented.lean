import LRC.Extract

/-!
# One-sided box extraction from a dyadic grid

The dyadic hypothesis on the left vertices puts those of small coordinate
product in a rectangle of comparable area. Removing them leaves a large
fiber on the right. This is the oriented step of Hu–Jing Proposition 7.1.
-/

open Finset

namespace LRC

variable {W : Finset ℕ}

private theorem small_vertices (g : Grid W) (hp : ∀ x ∈ W, 0 < x)
    (hd : ∀ x ∈ g.X, ∀ y ∈ g.X, x ≤ 2 * y)
    (S : Finset ℕ) (hs : S ⊆ g.X)
    (hsmall : ∀ x ∈ S, 4 * g.Y.card * (g.a x * g.b x) ≤ g.E.card) :
    2 * (S.card * g.Y.card) ≤ g.E.card := by
  by_cases h : S.Nonempty
  · obtain ⟨x,hx,hmax⟩ := S.exists_max_image g.a h
    obtain ⟨y,hy,hmax'⟩ := S.exists_max_image g.b h
    have hinj : Set.InjOn (fun t => (g.a t,g.b t)) ↑S := by
      intro u hu v hv huv
      obtain ⟨ha,hb⟩ := Prod.mk.inj huv
      obtain ⟨_,hbu,heu⟩ := g.Xrepr _ (hs hu)
      have hev := (g.Xrepr v (hs hv)).2.2
      apply Nat.eq_of_mul_eq_mul_right hbu
      exact heu.trans (by rw [ha,hb,hev])
    have hsub : S.image (fun t => (g.a t,g.b t)) ⊆ Icc 1 (g.a x) ×ˢ Icc 1 (g.b y) := by
      intro z hz
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
      obtain ⟨ha,hb,_⟩ := g.Xrepr t (hs ht)
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨ha,hmax t ht⟩, mem_Icc.mpr ⟨hb,hmax' t ht⟩⟩
    have hcount : S.card ≤ g.a x * g.b y := by
      have h' := card_le_card hsub
      rw [card_image_of_injOn hinj, card_product, Nat.card_Icc, Nat.card_Icc] at h'
      simpa using h'
    obtain ⟨_,hb,hex⟩ := g.Xrepr _ (hs hx)
    have hey := (g.Xrepr y (hs hy)).2.2
    have hr : 0 < g.r := by
      have h' := Nat.mul_pos (hp _ (g.Xsub (hs hx))) hb
      rw [hex] at h'
      exact Nat.pos_of_mul_pos_right h'
    have hprod : g.a x * g.b y ≤ 2 * (g.a x * g.b x) := by
      apply Nat.le_of_mul_le_mul_left _ hr
      calc
        _ = x * g.b x * g.b y := by rw [hex]; ring
        _ ≤ 2 * y * g.b x * g.b y :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hd x (hs hx) y (hs hy)))
        _ = 2 * (y * g.b y) * g.b x := by ring
        _ = 2 * (g.r * g.a y) * g.b x := by rw [hey]
        _ ≤ 2 * (g.r * g.a x) * g.b x := by gcongr; exact hmax y hy
        _ = _ := by ring
    calc
      _ ≤ 2 * (2 * (g.a x * g.b x) * g.Y.card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hcount.trans hprod))
      _ = 4 * g.Y.card * (g.a x * g.b x) := by ring
      _ ≤ _ := hsmall x hx
  · simp [not_nonempty_iff_eq_empty.mp h]

private theorem large_vertex (g : Grid W) (hp : ∀ x ∈ W, 0 < x)
    (he : g.E.Nonempty) (hd : ∀ x ∈ g.X, ∀ y ∈ g.X, x ≤ 2*y) :
    ∃ x ∈ g.X, g.E.card ≤ 4 * g.Y.card * (g.a x * g.b x) ∧
      g.E.card ≤ 4 * g.X.card * (g.E.filter fun z => z.1 = x).card := by
  let S := g.X.filter fun x => 4 * g.Y.card * (g.a x * g.b x) ≤ g.E.card
  let H := g.E.filter fun z => z.1 ∉ S
  have hS := small_vertices g hp hd S (filter_subset _ _) (fun x hx => (mem_filter.mp hx).2)
  have hsub : g.E ⊆ (S ×ˢ g.Y) ∪ H := by
    intro z hz
    by_cases h : z.1 ∈ S
    · exact mem_union.mpr (.inl (mem_product.mpr ⟨h,(mem_product.mp (g.Esub hz)).2⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hz,h⟩))
  have hcount := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_product] at hcount
  have hl : g.E.card ≤ 2 * H.card := by omega
  have hH : H.Nonempty := by
    apply card_pos.mp
    have := card_pos.mpr he
    omega
  have hsrc : Set.MapsTo (Prod.fst : ℕ × ℕ → ℕ) (H : Set (ℕ × ℕ)) ((g.X \ S : Finset ℕ) : Set ℕ) := by
    intro z hz
    obtain ⟨hz,hs⟩ := mem_filter.mp hz
    exact mem_sdiff.mpr ⟨(mem_product.mp (g.Esub hz)).1, hs⟩
  have hX : (g.X \ S).Nonempty := by
    obtain ⟨z,hz⟩ := hH
    exact ⟨z.1,hsrc hz⟩
  let deg := fun x => (H.filter fun z => z.1 = x).card
  obtain ⟨x,hx,hmax⟩ := (g.X \ S).exists_max_image deg hX
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  refine ⟨x,hx,le_of_not_ge (fun h => hx' (mem_filter.mpr ⟨hx,h⟩)),?_⟩
  have he' : H.card = ∑ y ∈ g.X \ S, deg y := card_eq_sum_card_fiberwise hsrc
  have hm := sum_le_card_nsmul (g.X \ S) deg (deg x) hmax
  rw [smul_eq_mul, ← he'] at hm
  have hdeg : deg x ≤ (g.E.filter fun z => z.1 = x).card :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  calc
    _ ≤ 2 * H.card := hl
    _ ≤ 2 * ((g.X \ S).card * deg x) := Nat.mul_le_mul_left _ hm
    _ = 2 * (g.X \ S).card * deg x := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (by decide) (card_le_card sdiff_subset)) hdeg

/-- Extract a box on the prescribed right side of the graph. The area and
density bounds are written with all denominators cleared. -/
theorem oriented_box (g : Grid W) (hp : ∀ x ∈ W, 0 < x) (he : g.E.Nonempty)
    (hd : ∀ x ∈ g.X, ∀ y ∈ g.X, x ≤ 2*y) :
    ∃ T ⊆ g.Y, ∃ (A B : ℕ), g.E.card ≤ 4 * g.X.card * T.card ∧
      A*B * g.E.card^2 ≤ 16 * (g.U*g.V) * (g.X.card*g.Y.card) * T.card ∧ 0 < g.s ∧
      ∀ t ∈ T, 0 < g.c t ∧ g.c t ≤ A ∧ 0 < g.d t ∧ g.d t ≤ B ∧ t * g.d t = g.s * g.c t := by
  obtain ⟨x,hx,hprod,hdeg⟩ := large_vertex g hp he hd
  obtain ⟨ha,hb,_⟩ := g.Xrepr x hx
  let F := g.E.filter fun z => z.1 = x
  let T := F.image Prod.snd
  have hT : T ⊆ g.Y := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact (mem_product.mp (g.Esub (mem_filter.mp hz).1)).2
  have hcard : T.card = F.card := by
    apply card_image_of_injOn
    intro e h₁ f h₂ h
    exact Prod.ext ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm) h
  change g.E.card ≤ 4 * g.X.card * F.card at hdeg
  rw [← hcard] at hdeg
  refine ⟨T,hT,g.V / g.b x,g.U / g.a x,hdeg,?_,?_,?_⟩
  · have hbound : g.V / g.b x * (g.U / g.a x) * (g.a x * g.b x) ≤ g.U * g.V := by
      calc
        _ = g.U / g.a x * g.a x * (g.V / g.b x * g.b x) := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
    calc
      _ ≤ g.V / g.b x * (g.U / g.a x) *
            (4 * g.Y.card * (g.a x * g.b x) * (4 * g.X.card * T.card)) :=
        Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.mul_le_mul hprod hdeg)
      _ = 16 * (g.V / g.b x * (g.U / g.a x) * (g.a x * g.b x)) *
            (g.X.card*g.Y.card) * T.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbound))
  · obtain ⟨z,hz⟩ := he
    have hy := (mem_product.mp (g.Esub hz)).2
    obtain ⟨_,hd',he'⟩ := g.Yrepr _ hy
    have hs := Nat.mul_pos (hp _ (g.Ysub hy)) hd'
    rw [he'] at hs
    exact Nat.pos_of_mul_pos_right hs
  · intro t ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    obtain ⟨hc,hd',he'⟩ := g.Yrepr _ (mem_product.mp (g.Esub hy)).2
    have h := g.bound y hy
    rw [hy'] at h
    exact ⟨hc,(Nat.le_div_iff_mul_le hb).mpr (by rw [mul_comm]; exact h.2),
      hd',(Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact h.1),he'⟩

end LRC
