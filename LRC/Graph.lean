import LRC.GraphConcentrate
import LRC.GraphScore

/-! # Valuation descent with an explicit cardinality penalty

The objective (without the small-prime factor) is
E^50 / ( (XY)^29 (UV)^20 ). Its twentieth root is the density to
the power 5/2 times (XY)^(21/20)/(UV). The extra power 1/20 of XY
keeps a positive fraction of the original vertices. We avoid a global
maximization and descend as soon as a cell violates the required bound.
-/

namespace LRC.Graph
open Finset

def cost (S P : Finset ℕ) := ∏ p ∈ P, price S p ^ 50

lemma cost_pos (S P : Finset ℕ) : 0 < cost S P :=
  prod_pos (fun p _ => pow_pos (price_pos S p) _)

lemma cost_le (S P : Finset ℕ) : cost S P ≤ 10 ^ (50 * S.card) := by
  have h : cost S P = cost S (P ∩ S) := by
    symm
    apply prod_subset inter_subset_left
    intro p hp h
    have hn : p ∉ S := fun hs => h (mem_inter.mpr ⟨hp, hs⟩)
    simp [price, hn]
  rw [h, cost]
  have hc : ∀ p ∈ P ∩ S, price S p ^ 50 = 10 ^ 50 :=
    fun p hp => by simp [price, (mem_inter.mp hp).2]
  rw [prod_congr rfl hc, prod_const, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (card_le_card inter_subset_right))

variable {W P : Finset ℕ}

def Score (S : Finset ℕ) (N K : ℕ) (F : Frame W P) : Prop :=
  N * (F.X.card * F.Y.card) ^ 29 * (F.U * F.V) ^ 20 * cost S P ≤ K * F.E.card ^ 50

private lemma improve {N A a B b e t l d K c : ℕ}
    (he : 0 < e) (hc : N * A ^ 29 * B ^ 20 * (l ^ 50 * c) ≤ K * e ^ 50)
    (hi : a ^ 29 * e ^ 50 ≤ l ^ 50 * t ^ 50 * A ^ 29 * d ^ 20) (hb : b * d ≤ B) :
    N * a ^ 29 * b ^ 20 * c ≤ K * t ^ 50 := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos he 50)
  calc
    _ = N * b ^ 20 * c * (a ^ 29 * e ^ 50) := by ring
    _ ≤ N * b ^ 20 * c * (l ^ 50 * t ^ 50 * A ^ 29 * d ^ 20) := Nat.mul_le_mul_left _ hi
    _ = N * A ^ 29 * (b * d) ^ 20 * (l ^ 50 * c) * t ^ 50 := by ring
    _ ≤ N * A ^ 29 * B ^ 20 * (l ^ 50 * c) * t ^ 50 := by gcongr
    _ ≤ K * e ^ 50 * t ^ 50 := Nat.mul_le_mul_right _ hc
    _ = _ := by ring

private lemma div_bound (U V p i j : ℕ) :
    (U / p ^ (i - j) * (V / p ^ (j - i))) * p ^ gap i j ≤ U * V := by
  unfold gap
  rw [pow_add, mul_mul_mul_comm]
  exact Nat.mul_le_mul (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)

private theorem descend {S : Finset ℕ} (ht : Terminal S)
    {N K : ℕ} (F : Frame W P) (hp : ∀ p ∈ P, 2 ≤ p) (hc : Score S N K F) :
    ∃ g : Grid W, g.X ⊆ F.X ∧ g.Y ⊆ F.Y ∧ g.E.Nonempty ∧
      N * (g.X.card * g.Y.card) ^ 29 *
      (g.U * g.V) ^ 20 ≤ (K * 2 ^ 50) * g.E.card ^ 50 := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    have he : 0 < F.E.card := card_pos.mpr F.ne
    by_cases h : ∀ p ∈ P, ∀ i j, Cap S F p i j
    · obtain ⟨k, E, hs, hsize, hok⟩ := ht F hp h
      refine ⟨F.toGrid hp k E hs hok, Subset.rfl, Subset.rfl,
        card_pos.mp (show 0 < E.card by omega), ?_⟩
      change N * (F.X.card * F.Y.card) ^ 29 * (F.U * F.V) ^ 20 ≤
        K * 2 ^ 50 * E.card ^ 50
      calc
        _ ≤ K * F.E.card ^ 50 := (Nat.le_mul_of_pos_right _ (cost_pos S P)).trans hc
        _ ≤ K * (2 * E.card) ^ 50 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize _)
        _ = _ := by rw [mul_pow, mul_assoc]
    · push Not at h
      obtain ⟨p, hmem, i, j, hi⟩ := h
      have hne : (cell F.E p i j).Nonempty := by
        by_contra hempty
        simp [Cap, not_nonempty_iff_eq_empty.mp hempty] at hi
      have hcost : cost S P = price S p ^ 50 * cost S (P.erase p) :=
        (mul_prod_erase P (fun q => price S q ^ 50) hmem).symm
      unfold Score at hc
      rw [hcost] at hc
      have hs : Score S N K (F.restrict hmem (hp p hmem) i j hne) :=
        improve he hc (le_of_not_ge hi) (div_bound F.U F.V p i j)
      obtain ⟨g, hx, hy, he', hg⟩ := ih (P.erase p) (erase_ssubset hmem) _
        (fun q hq => hp q (mem_erase.mp hq).2) hs
      exact ⟨g, hx.trans (filter_subset _ _), hy.trans (filter_subset _ _), he', hg⟩

/-- Increasing pairs of height at most C times the number of speeds. -/
def edgesAt (C : ℕ) (W : Finset ℕ) :=
  (W ×ˢ W).filter fun e => e.1 < e.2 ∧ e.2 ≤ C * W.card * Nat.gcd e.1 e.2

def edges (W : Finset ℕ) :=
  (W ×ˢ W).filter fun e => e.1 < e.2 ∧ e.2 ≤ 64 * W.card * Nat.gcd e.1 e.2

def primes (W : Finset ℕ) := W.biUnion Nat.primeFactors

theorem primes_ge_two (W : Finset ℕ) : ∀ p ∈ primes W, 2 ≤ p := by
  intro p hp
  obtain ⟨x, _, h⟩ := mem_biUnion.mp hp
  exact (Nat.mem_primeFactors.mp h).1.two_le

lemma prime_sub {x : ℕ} (hx : x ∈ W) : x.primeFactors ⊆ primes W :=
  fun _ h => mem_biUnion.mpr ⟨x, hx, h⟩

/-- Start the descent with an arbitrary rectangular family of reduced ratios.
The ambient set W can be X ∪ Y or any larger set. -/
def initialOn (X Y : Finset ℕ) (E : Finset (ℕ × ℕ)) (U V : ℕ)
    (hX : X ⊆ W) (hY : Y ⊆ W) (hpX : ∀ x ∈ X, 0 < x) (hpY : ∀ y ∈ Y, 0 < y)
    (hE : E ⊆ X ×ˢ Y) (hne : E.Nonempty)
    (hb : ∀ e ∈ E, e.1 ≤ U * Nat.gcd e.1 e.2 ∧ e.2 ≤ V * Nat.gcd e.1 e.2) :
    Frame W (primes W) where
  X := X
  Y := Y
  E := E
  U := U
  V := V
  r := 1
  s := 1
  Xsub := hX
  Ysub := hY
  Esub := hE
  ne := hne
  Xrepr := fun x hx => by rw [one_mul, mass_full (hpX x hx) (prime_sub (hX hx))]
  Yrepr := fun x hx => by rw [one_mul, mass_full (hpY x hx) (prime_sub (hY hx))]
  bound := by
    intro e he
    obtain ⟨hx, hy⟩ := mem_product.mp (hE he)
    have hpos := Nat.gcd_pos_of_pos_left e.2 (hpX e.1 hx)
    constructor
    · apply Nat.le_of_mul_le_mul_right _ hpos
      rw [red_mul_gcd (hpX _ hx) (hpY _ hy) (prime_sub (hX hx))]
      exact (hb e he).1
    · apply Nat.le_of_mul_le_mul_right _ hpos
      rw [Nat.gcd_comm, red_mul_gcd (hpY _ hy) (hpX _ hx) (prime_sub (hY hy)), Nat.gcd_comm]
      exact (hb e he).2

def initialAt (C : ℕ) (W : Finset ℕ) (hW : ∀ x ∈ W, 0 < x) (hne : (edgesAt C W).Nonempty) :
    Frame W (primes W) :=
  initialOn W W (edgesAt C W) (C * W.card) (C * W.card) Subset.rfl Subset.rfl
    hW hW (filter_subset _ _) hne (fun _ he => by
      obtain ⟨_, hlt, hb⟩ := mem_filter.mp he
      exact ⟨hlt.le.trans hb, hb⟩)

def initial (W : Finset ℕ) (hW : ∀ x ∈ W, 0 < x) (hne : (edges W).Nonempty) :
    Frame W (primes W) := initialAt 64 W hW hne

/-- Unnormalized bipartite extraction. The parameter B depends only on the
concentration estimate. It absorbs the cost of exceptional primes and the
factor two lost when discarding the edges outside the valuation crosses.
The conclusion is the objective inequality with all denominators cleared. -/
theorem bipartite (gw : GreenWalker) :
    ∃ B : ℕ, 0 < B ∧ ∀ (X Y : Finset ℕ) (E : Finset (ℕ × ℕ)) (U V : ℕ),
      (∀ x ∈ X, 0 < x) → (∀ y ∈ Y, 0 < y) → E ⊆ X ×ˢ Y → E.Nonempty →
      (∀ e ∈ E, e.1 ≤ U * Nat.gcd e.1 e.2 ∧ e.2 ≤ V * Nat.gcd e.1 e.2) →
      ∃ g : Grid (X ∪ Y), g.X ⊆ X ∧ g.Y ⊆ Y ∧ g.E.Nonempty ∧
        g.E.card ^ 50 * ((X.card * Y.card) ^ 29 * (U * V) ^ 20 * B) ≥
        E.card ^ 50 * ((g.X.card * g.Y.card) ^ 29 * (g.U * g.V) ^ 20) := by
  obtain ⟨S, hS⟩ := terminal_exists gw
  refine ⟨10 ^ (50 * S.card) * 2 ^ 50, by positivity, ?_⟩
  intro X Y E U V hx hy hE hne hb
  let F := initialOn X Y E U V subset_union_left subset_union_right hx hy hE hne hb
  let K := (X.card * Y.card) ^ 29 * (U * V) ^ 20 * 10 ^ (50 * S.card)
  have hscore : Score S (E.card ^ 50) K F := by
    change E.card ^ 50 * (X.card * Y.card) ^ 29 * (U * V) ^ 20 * cost S (primes (X ∪ Y))
      ≤ K * E.card ^ 50
    refine (Nat.mul_le_mul_left _ (cost_le S (primes (X ∪ Y)))).trans_eq ?_
    unfold K
    ac_rfl
  obtain ⟨g, hX, hY, hg, h⟩ := descend hS F (primes_ge_two _) hscore
  refine ⟨g, hX, hY, hg, ?_⟩
  change E.card ^ 50 * _ ≤ _
  rw [← mul_assoc]
  exact h.trans_eq (by unfold K; ac_rfl)

private def initialCost (C M : ℕ) (S : Finset ℕ) : ℕ := M ^ 50 * C ^ 40 * 10 ^ (50 * S.card)

private lemma initial_score (C M : ℕ) (S : Finset ℕ) (hW : ∀ x ∈ W, 0 < x)
    (hne : (edgesAt C W).Nonempty) (h : W.card ^ 2 ≤ M * (edgesAt C W).card) :
    Score S (W.card ^ 2) (initialCost C M S) (initialAt C W hW hne) := by
  change W.card ^ 2 * (W.card * W.card) ^ 29 * (C * W.card * (C * W.card)) ^ 20 *
    cost S (primes W) ≤ initialCost C M S * (edgesAt C W).card ^ 50
  calc
    _ = (W.card ^ 2) ^ 50 * C ^ 40 * cost S (primes W) := by ring
    _ ≤ (M * (edgesAt C W).card) ^ 50 * C ^ 40 * 10 ^ (50 * S.card) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)) (cost_le _ _)
    _ = _ := by unfold initialCost; ring

/-- A positive density of bounded reduced ratios forces a grid with
quadratic area and quadratically many edges. -/
theorem extract_general (gw : GreenWalker)
    (schur : ∀ {W : Finset ℕ} (g : Grid W),
      g.E.card ^ 2 ≤ 16 * (g.X.card * g.Y.card) * (g.U * g.V))
    (C M : ℕ) (hC : 0 < C) (hM : 0 < M) :
    ∃ K : ℕ, 0 < K ∧ ∀ W : Finset ℕ, (∀ u ∈ W, 0 < u) → 2 ≤ W.card →
      W.card ^ 2 ≤ M * (edgesAt C W).card →
      ∃ g : Grid W, W.card ^ 2 ≤ K * g.E.card ∧ g.U * g.V ≤ K * W.card ^ 2 := by
  obtain ⟨S, hS⟩ := terminal_exists gw
  obtain ⟨D, hD, hfin⟩ := conclude (initialCost C M S * 2 ^ 50)
    (by unfold initialCost; positivity) schur
  refine ⟨D, hD, ?_⟩
  intro W hW hn h
  have hne : (edgesAt C W).Nonempty := by
    apply card_pos.mp
    have : 0 < W.card ^ 2 := pow_pos (by omega) _
    by_contra! hempty
    rw [Nat.eq_zero_of_le_zero hempty, mul_zero] at h
    omega
  obtain ⟨g, _, _, he, hb⟩ := descend hS (initialAt C W hW hne) (primes_ge_two W)
    (initial_score C M S hW hne h)
  exact ⟨g, hfin g hn (card_pos.mpr he) hb⟩

/-- Constants used in the comparison of radii. -/
theorem extract (gw : GreenWalker)
    (schur : ∀ {W : Finset ℕ} (g : Grid W),
      g.E.card ^ 2 ≤ 16 * (g.X.card * g.Y.card) * (g.U * g.V)) :
    ∃ K : ℕ, 0 < K ∧ ∀ W : Finset ℕ, (∀ u ∈ W, 0 < u) → 2 ≤ W.card →
      W.card ^ 2 ≤ 32 * (((W ×ˢ W).filter fun e =>
        e.1 < e.2 ∧ e.2 ≤ 64 * W.card * Nat.gcd e.1 e.2).card) →
      ∃ g : Grid W, W.card ^ 2 ≤ K * g.E.card ∧ g.U * g.V ≤ K * W.card ^ 2 :=
  extract_general gw schur 64 32 (by decide) (by decide)

end LRC.Graph
