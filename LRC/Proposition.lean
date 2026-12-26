import LRC.Quality
import LRC.Oriented
import LRC.Graph
import LRC.Concentration

/-! # Extracting a box on the specified side of a bipartite graph -/

open Finset
namespace LRC

private theorem combine_score {n s z e e₀ t F : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hleft : F^20 * n * t ≤ e₀^50)
    (hright : e₀^50 * (s^29 * z^20) ≤ e^50 * t) :
    F^20 * n * (s^29 * z^20) ≤ e^50 := by
  apply le_of_mul_le_mul_right _ ht
  rw [mul_right_comm (F^20 * n)]
  exact (mul_le_mul_of_nonneg_right hleft (by positivity)).trans hright

private theorem floor_control {x g : ℕ} {A D : ℝ} (hD : 0 < D)
    (hx : (x:ℝ) ≤ 2*A) (hd : D < g) (hdiv : g ∣ x) :
    x ≤ ⌊2*A/D⌋₊ * g := by
  rw [← Nat.div_mul_cancel hdiv]
  refine Nat.mul_le_mul_right _ (Nat.le_floor ?_)
  apply (le_div_iff₀ hD).mpr
  calc
    _ ≤ ((x / g : ℕ):ℝ) * g := by gcongr
    _ = (x:ℝ) := by exact_mod_cast Nat.div_mul_cancel hdiv
    _ ≤ _ := hx

/-- Quantitative extraction with a positive integral multiplier, hence
also a rational one. All absolute losses are absorbed in the quality. -/
def HasBox (Y : Finset ℕ) (F : ℝ) : Prop :=
  ∃ T ⊆ Y, (1/4:ℝ) * (F / 16)^24 * Y.card ≤ T.card ∧
    ∃ (A B r : ℕ) (a b : ℕ → ℕ), 0 < A ∧ 0 < B ∧ 0 < r ∧
      (A:ℝ) * B ≤ (512/F) * T.card ∧
      ∀ t ∈ T, 1 ≤ a t ∧ a t ≤ A ∧ 1 ≤ b t ∧ b t ≤ B ∧ t * b t = r * a t

private theorem finish_box {X Y : Finset ℕ} {F : ℝ} (hf : 0 < F)
    (g : Grid (X ∪ Y)) (hx : g.X ⊆ X) (hy : g.Y ⊆ Y) (he : g.E.Nonempty)
    (hp : ∀ x ∈ X ∪ Y, 0 < x) (hd : ∀ x ∈ g.X, ∀ y ∈ g.X, x ≤ 2 * y)
    (h : F^20 * ((X.card : ℝ) * Y.card) *
      (((g.X.card:ℝ)*g.Y.card)^29 * ((g.U:ℝ)*g.V)^20) ≤ (g.E.card:ℝ)^50) :
    HasBox Y F := by
  let s := (g.X.card:ℝ) * g.Y.card
  let z := (g.U:ℝ)*g.V
  have pe : (0:ℝ) < g.E.card := by exact_mod_cast card_pos.mpr he
  have hs : (g.E.card:ℝ) ≤ s := by
    have h' := card_le_card g.Esub
    rw [card_product] at h'
    unfold s
    exact_mod_cast h'
  have hn : s ≤ (X.card:ℝ) * Y.card := by
    unfold s
    exact_mod_cast Nat.mul_le_mul (card_le_card hx) (card_le_card hy)
  have hsch : (g.E.card:ℝ)^2 ≤ 16 * s * z := by unfold s z; exact_mod_cast schur g
  have ps := pe.trans_le hs
  have pz : 0 < z := pos_of_mul_pos_right ((pow_pos pe 2).trans_le hsch) (by positivity)
  obtain ⟨hn',ha⟩ := Graph.score_estimates hf pe hs hn pz hsch h
  obtain ⟨T,ht,A,B,hdeg,harea,hr,hrep⟩ := oriented_box g hp he hd
  have pT : 0 < T.card := Nat.pos_of_mul_pos_left ((card_pos.mpr he).trans_le hdeg)
  obtain ⟨t,ht'⟩ := card_pos.mp pT
  obtain ⟨ha₁,ha₂,hb₁,hb₂,_⟩ := hrep t ht'
  refine ⟨T,ht.trans hy,?_,A,B,g.s,g.c,g.d,ha₁.trans_le ha₂,hb₁.trans_le hb₂,hr,?_,hrep⟩
  · have px : (0:ℝ) < X.card := pos_of_mul_pos_left (ps.trans_le hn) (by positivity)
    have hc : (g.E.card:ℝ) ≤ 4 * (X.card:ℝ) * T.card := by
      exact_mod_cast hdeg.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_le_card hx)))
    apply le_of_mul_le_mul_left _ px
    linarith only [hn',hc]
  · have ha' : (A:ℝ)*B*(g.E.card:ℝ)^2 ≤ 16*z*s*T.card := by
      unfold s z
      exact_mod_cast harea
    have hq := (mul_le_mul_of_nonneg_left ha (show 0 ≤ (A:ℝ)*B by positivity)).trans ha'
    rw [div_mul_eq_mul_div, le_div_iff₀ hf]
    apply le_of_mul_le_mul_right _ (mul_pos ps pz)
    linarith only [hq,show 0 ≤ s*z*T.card by positivity]

/-- Proposition 7.1. The power 24, area factor 512 and density power 5/2
are as in the paper. The constant K absorbs the small-prime factor. -/
theorem proposition_7_1 :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (A B D : ℝ), 0 < A → 0 < B → 0 < D →
      ∀ (X Y : Finset ℕ) (E : Finset (ℕ × ℕ)),
      (∀ x ∈ X, A ≤ x ∧ (x:ℝ) ≤ 2*A) →
      (∀ y ∈ Y, B ≤ y ∧ (y:ℝ) ≤ 2*B) →
      E ⊆ X ×ˢ Y → E.Nonempty →
      (∀ e ∈ E, D < (Nat.gcd e.1 e.2 : ℝ)) →
      HasBox Y (quality K A B D X Y E) := by
  obtain ⟨k,hk,h⟩ := Graph.bipartite Graph.greenWalker
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨4 * k, by linarith, ?_⟩
  intro A B D ha hb hd X Y E hx hy hE hne hdiv
  let U := ⌊2*A/D⌋₊
  let V := ⌊2*B/D⌋₊
  have px (x) (hm : x ∈ X) : 0 < x := by exact_mod_cast ha.trans_le (hx x hm).1
  have py (y) (hm : y ∈ Y) : 0 < y := by exact_mod_cast hb.trans_le (hy y hm).1
  have hc (e) (hem : e ∈ E) :
      e.1 ≤ U * Nat.gcd e.1 e.2 ∧ e.2 ≤ V * Nat.gcd e.1 e.2 := by
    obtain ⟨hx',hy'⟩ := mem_product.mp (hE hem)
    exact ⟨floor_control hd (hx _ hx').2 (hdiv _ hem) (Nat.gcd_dvd_left _ _),
      floor_control hd (hy _ hy').2 (hdiv _ hem) (Nat.gcd_dvd_right _ _)⟩
  obtain ⟨g,hsx,hsy,hg,hscore⟩ := h X Y E U V px py hE hne hc
  obtain ⟨e,he⟩ := hne
  obtain ⟨hex,hey⟩ := mem_product.mp (hE he)
  have hpe : 0 < E.card := card_pos.mpr ⟨e,he⟩
  have hpx : 0 < X.card := card_pos.mpr ⟨_,hex⟩
  have hpy : 0 < Y.card := card_pos.mpr ⟨_,hey⟩
  have hpu : 0 < U := Nat.pos_of_mul_pos_right ((px _ hex).trans_le (hc _ he).1)
  have hpv : 0 < V := Nat.pos_of_mul_pos_right ((py _ hey).trans_le (hc _ he).2)
  have hq : 0 < quality (4*k) A B D X Y E := by unfold quality; dsimp; positivity
  refine finish_box hq g hsx hsy hg ?_ ?_ ?_
  · intro x hm
    exact (mem_union.mp hm).elim (px x) (py x)
  · intro x hxx y hyy
    have := (hx _ (hsx hxx)).2.trans (mul_le_mul_of_nonneg_left
      (hx _ (hsx hyy)).1 (by norm_num))
    exact_mod_cast this
  · have hu : (U:ℝ)*D ≤ 2*A :=
      (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
    have hv : (V:ℝ)*D ≤ 2*B :=
      (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
    have hs : 0 < (g.X.card:ℝ) * g.Y.card := by
      have hc' := (card_pos.mpr hg).trans_le (card_le_card g.Esub)
      rw [card_product] at hc'
      exact_mod_cast hc'
    have hq' := Graph.quality_power (s := (X.card:ℝ)*Y.card) (e := (E.card:ℝ))
      (by positivity) (by positivity) ha hb hd hk' (by positivity) (by positivity) hu hv
    apply combine_score hs (by positivity) hq'
    exact_mod_cast hscore

end LRC
