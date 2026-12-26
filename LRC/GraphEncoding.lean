import LRC.GraphGW

/-! # Prime-coordinate representation of speed ratios

We keep the actual speeds throughout the descent. When a valuation is fixed,
its contribution moves out of the active prime set into a common factor.
The two orientations of the reduced ratio are tracked separately.
-/
namespace LRC.Graph
open Finset

def val (x p : ℕ) := x.factorization p

def mass (P : Finset ℕ) (f : ℕ → ℕ) := ∏ p ∈ P, p ^ f p

def red (P : Finset ℕ) (x y : ℕ) :=
  mass P (fun p => val x p - val y p)

lemma mass_pos {P : Finset ℕ} (hp : ∀ p ∈ P, 2 ≤ p) (f : ℕ → ℕ) :
    0 < mass P f :=
  prod_pos (fun p h => pow_pos (lt_of_lt_of_le (by decide : 0 < 2) (hp p h)) _)

lemma mass_full {P : Finset ℕ} {x : ℕ} (hx : 0 < x) (h : x.primeFactors ⊆ P) :
    mass P (val x) = x := by
  rw [← Nat.support_factorization] at h
  exact (Finsupp.prod_of_support_subset _ h (fun a b => a ^ b)
    (fun _ _ => pow_zero _)).symm.trans (Nat.prod_factorization_pow_eq_self hx.ne')

lemma red_mul_gcd {P : Finset ℕ} {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : x.primeFactors ⊆ P) : red P x y * Nat.gcd x y = x := by
  let g := Nat.gcd x y
  have hg : 0 < g := Nat.gcd_pos_of_pos_left y hx
  have hd : g ∣ x := Nat.gcd_dvd_left x y
  have hs : g.primeFactors ⊆ P := by
    intro p hp
    obtain ⟨hp, hpg, _⟩ := Nat.mem_primeFactors.mp hp
    exact h (Nat.mem_primeFactors.mpr ⟨hp, hpg.trans hd, hx.ne'⟩)
  change red P x y * g = _
  rw [← mass_full hg hs]
  calc
    _ = mass P (val x) := by
      unfold red mass
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun p _ => ?_
      rw [← pow_add]
      unfold val g
      rw [Nat.factorization_gcd hx.ne' hy.ne', Finsupp.inf_apply]
      congr 1
      dsimp only
      omega
    _ = x := mass_full hx h

lemma mass_erase {P : Finset ℕ} {p : ℕ} (hp : p ∈ P) (f : ℕ → ℕ) :
    p ^ f p * mass (P.erase p) f = mass P f :=
  mul_prod_erase P (fun q => q ^ f q) hp

/-- Speeds in a rectangle, with the valuations outside P already fixed. -/
structure Frame (W P : Finset ℕ) where
  X : Finset ℕ
  Y : Finset ℕ
  E : Finset (ℕ × ℕ)
  U : ℕ
  V : ℕ
  r : ℕ
  s : ℕ
  Xsub : X ⊆ W
  Ysub : Y ⊆ W
  Esub : E ⊆ X ×ˢ Y
  ne : E.Nonempty
  Xrepr : ∀ x ∈ X, x = r * mass P (val x)
  Yrepr : ∀ y ∈ Y, y = s * mass P (val y)
  bound : ∀ e ∈ E, red P e.1 e.2 ≤ U ∧ red P e.2 e.1 ≤ V

variable {W P : Finset ℕ}

lemma Frame.area (F : Frame W P) : F.E.card ≤ F.X.card * F.Y.card := by
  simpa using card_le_card F.Esub

def above (P : Finset ℕ) (k : ℕ → ℕ) (x : ℕ) :=
  mass P (fun p => val x p - k p)

def below (P : Finset ℕ) (k : ℕ → ℕ) (x : ℕ) :=
  mass P (fun p => k p - val x p)

lemma coordinates (hp : ∀ p ∈ P, 2 ≤ p) (k : ℕ → ℕ) {x r : ℕ}
    (h : x = r * mass P (val x)) :
    0 < above P k x ∧ 0 < below P k x ∧ x * below P k x = (r * mass P k) * above P k x := by
  refine ⟨mass_pos hp _, mass_pos hp _, ?_⟩
  calc
    _ = r * mass P (val x) * below P k x := congrArg (· * below P k x) h
    _ = _ := by
      rw [mul_assoc, mul_assoc r (mass P k)]
      unfold above below mass
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      congr 1
      refine prod_congr rfl fun p _ => ?_
      rw [← pow_add, ← pow_add]
      congr 1
      dsimp only
      omega

lemma cross (k : ℕ → ℕ) {x y : ℕ}
    (h : ∀ p ∈ P, gap (val x p) (k p) + gap (val y p) (k p) < 2) :
    above P k x * below P k y = red P x y := by
  unfold above below red mass
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  rw [← pow_add]
  specialize h p hp
  unfold gap at h
  congr 1
  dsimp only
  omega

def Frame.toGrid (F : Frame W P) (hp : ∀ p ∈ P, 2 ≤ p) (k : ℕ → ℕ)
    (E : Finset (ℕ × ℕ)) (hE : E ⊆ F.E)
    (h : ∀ e ∈ E, ∀ p ∈ P, gap (val e.1 p) (k p) + gap (val e.2 p) (k p) < 2) :
    Grid W where
  X := F.X
  Y := F.Y
  E := E
  U := F.U
  V := F.V
  a := above P k
  b := below P k
  c := above P k
  d := below P k
  r := F.r * mass P k
  s := F.s * mass P k
  Xsub := F.Xsub
  Ysub := F.Ysub
  Esub := hE.trans F.Esub
  Xrepr := fun x hx => coordinates hp k (F.Xrepr x hx)
  Yrepr := fun y hy => coordinates hp k (F.Yrepr y hy)
  bound := by
    intro e he
    rw [cross k (h e he), mul_comm (below P k e.1),
      cross k (x := e.2) (y := e.1) (fun p hp => by simpa [add_comm] using h e he p hp)]
    exact F.bound e (hE he)

def slice (X : Finset ℕ) (p i : ℕ) := X.filter fun x => val x p = i

def cell (E : Finset (ℕ × ℕ)) (p i j : ℕ) :=
  E.filter fun e => (val e.1 p, val e.2 p) = (i, j)

lemma slice_repr {p r i : ℕ} {X : Finset ℕ} (hp : p ∈ P)
    (h : ∀ x ∈ X, x = r * mass P (val x)) :
    ∀ x ∈ slice X p i, x = r * p ^ i * mass (P.erase p) (val x) := by
  intro x hx
  obtain ⟨hx, hi⟩ := mem_filter.mp hx
  rw [mul_assoc, ← hi, mass_erase hp]
  exact h x hx

lemma slice_red {p x y u : ℕ} (hp : p ∈ P) (h : red P x y ≤ u)
    (hpp : 2 ≤ p) : red (P.erase p) x y ≤ u / (p ^ (val x p - val y p)) := by
  have hp' : 0 < p := by omega
  rw [Nat.le_div_iff_mul_le (by positivity), mul_comm]
  unfold red
  exact (mass_erase hp (fun q => val x q - val y q)).trans_le h

def Frame.restrict (F : Frame W P) {p : ℕ} (hp : p ∈ P) (hpp : 2 ≤ p) (i j : ℕ)
    (hne : (cell F.E p i j).Nonempty) : Frame W (P.erase p) where
  X := slice F.X p i
  Y := slice F.Y p j
  E := cell F.E p i j
  U := F.U / p ^ (i - j)
  V := F.V / p ^ (j - i)
  r := F.r * p ^ i
  s := F.s * p ^ j
  Xsub := (filter_subset _ _).trans F.Xsub
  Ysub := (filter_subset _ _).trans F.Ysub
  Esub := by
    intro e he
    obtain ⟨he, he'⟩ := mem_filter.mp he
    obtain ⟨hx, hy⟩ := mem_product.mp (F.Esub he)
    obtain ⟨hi, hj⟩ := Prod.mk.inj he'
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hx, hi⟩, mem_filter.mpr ⟨hy, hj⟩⟩
  ne := hne
  Xrepr := slice_repr hp F.Xrepr
  Yrepr := slice_repr hp F.Yrepr
  bound := by
    intro e he
    obtain ⟨he, he'⟩ := mem_filter.mp he
    obtain ⟨hi, hj⟩ := Prod.mk.inj he'
    rw [← hi, ← hj]
    exact ⟨slice_red hp (F.bound e he).1 hpp, slice_red hp (F.bound e he).2 hpp⟩

end LRC.Graph
