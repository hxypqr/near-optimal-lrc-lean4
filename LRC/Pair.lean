import LRC.PairBasic

/-!
# Exact fiber count and two-speed estimates

At phase `x` of the faster speed `v` the possible times in a full period are
`(a + x) / v` with `0 ≤ a < v`. Write `u / v = p / q` in lowest terms. A slower
speed `u` contributes exactly when `p a` modulo `q` lies in the integer window
`|j + p x| ≤ δ q`. The window has width less than `q`, and each residue in it
contributes exactly `gcd u v` times. Its zero offset accounts for common centers.
-/

open Finset
open scoped Classical

namespace LRC

private theorem count_residues {p q : ℕ} (d : ℕ) (hq : 0 < q) (hcop : p.Coprime q)
    (S : Finset ℤ) (hsep : ∀ j ∈ S, ∀ k ∈ S, j ≡ k [ZMOD q] → j = k) :
    ((range (q * d)).filter (fun a : ℕ => ∃ j ∈ S, (p : ℤ) * a ≡ j [ZMOD q])).card
      = d * S.card := by
  obtain ⟨y, hy⟩ := Int.mod_coprime hcop
  have hr₀ (j : ℤ) : ∃ z : ℕ, z < q ∧ (z : ℤ) ≡ y * j [ZMOD q] := by
    obtain ⟨z, hz, hm⟩ := Int.existsUnique_equiv_nat (y * j) (show 0 < (q : ℤ) by exact_mod_cast hq)
    exact ⟨z, Int.ofNat_lt.mp hz, hm⟩
  choose r hr using hr₀
  have inv (j : ℤ) : (p : ℤ) * r j ≡ j [ZMOD q] := by
    calc
      (p : ℤ) * r j ≡ (p : ℤ) * (y * j) [ZMOD q] := (hr j).2.mul_left _
      _ = ((p : ℤ) * y) * j := (mul_assoc _ _ _).symm
      _ ≡ 1 * j [ZMOD q] := hy.mul_right _
      _ = j := one_mul _
  have fmod (i : ℕ) (j : ℤ) : (p : ℤ) * ((r j + q * i : ℕ) : ℤ) ≡ j [ZMOD q] := by
    push_cast
    exact (Int.modEq_add_fac_self.mul_left (p : ℤ)).trans (inv j)
  symm
  rw [show d * S.card = ((range d) ×ˢ S).card by rw [card_product, card_range]]
  refine card_bij (fun ij _ => r ij.2 + q * ij.1) ?_ ?_ ?_
  · rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    refine mem_filter.mpr ⟨mem_range.mpr ?_, j, hj, fmod i j⟩
    change r j + q * i < q * d
    calc
      r j + q * i < q + q * i := Nat.add_lt_add_right (hr j).1 _
      _ = q * (i + 1) := by ring
      _ ≤ q * d := Nat.mul_le_mul_left _ (mem_range.mp hi)
  · rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl he
    change r j + q * i = r l + q * k at he
    have hm := fmod i j
    rw [he] at hm
    have hjl := hsep j (mem_product.mp hij).2 l (mem_product.mp hkl).2
      (hm.symm.trans (fmod k l))
    subst l
    have hik := Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel he)
    subst k
    rfl
  · intro a ha
    obtain ⟨ha',j,hj,hm⟩ := mem_filter.mp ha
    have hi : a / q < d := (Nat.div_lt_iff_lt_mul hq).mpr (by
      rw [mul_comm]; exact mem_range.mp ha')
    have hm' : (a : ℤ) ≡ y * j [ZMOD q] := by
      calc
        (a : ℤ) = 1 * (a : ℤ) := (one_mul _).symm
        _ ≡ (p : ℤ) * y * (a : ℤ) [ZMOD q] := hy.symm.mul_right _
        _ = y * ((p : ℤ) * a) := by ring
        _ ≡ y * j [ZMOD q] := hm.mul_left _
    have hr' : r j = a % q := by
      have hh := Int.natCast_modEq_iff.mp ((hr j).2.trans hm'.symm)
      exact (Nat.mod_eq_of_lt (hr j).1).symm.trans hh
    refine ⟨(a / q,j), mem_product.mpr ⟨mem_range.mpr hi,hj⟩, ?_⟩
    change r j + q * (a / q) = a
    rw [hr', Nat.mod_add_div]

/-- Integer offsets visible to the slower runner at phase `x` of the faster one. -/
noncomputable def offsets (p q : ℕ) (δ x : ℝ) : Finset ℤ :=
  Icc ⌈-(δ * q) - p * x⌉ ⌊δ * q - p * x⌋

theorem mem_offsets {p q : ℕ} {δ x : ℝ} {j : ℤ} :
    j ∈ offsets p q δ x ↔ |(j : ℝ) + p * x| ≤ δ * q := by
  rw [offsets, mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem offsets_card_bounds (p q : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) :
    2 * δ * q - 1 ≤ ((offsets p q δ x).card : ℝ) ∧
    ((offsets p q δ x).card : ℝ) ≤ 2 * δ * q + 1 := by
  let l := -(δ * q) - p * x
  let r := δ * q - p * x
  have hlr : r - l = 2 * δ * q := by unfold l r; ring
  have h : 0 ≤ ⌊r⌋ + 1 - ⌈l⌉ := by
    have hle : l ≤ r := by linarith [show (0 : ℝ) ≤ 2 * δ * q by positivity]
    have hm : ⌈l⌉ ≤ ⌊r⌋ + 1 := Int.ceil_le.mpr (by
      push_cast
      exact hle.trans (Int.lt_floor_add_one r).le)
    exact sub_nonneg.mpr hm
  have hcard : ((offsets p q δ x).card : ℝ) = (⌊r⌋ : ℝ) + 1 - (⌈l⌉ : ℝ) := by
    unfold offsets
    rw [Int.card_Icc]
    exact_mod_cast Int.toNat_of_nonneg h
  rw [hcard, ← hlr]
  constructor
  · linarith [Int.ceil_lt_add_one l, Int.lt_floor_add_one r]
  · linarith [Int.le_ceil l, Int.floor_le r]

private theorem offset_unique {p q : ℕ} {δ x : ℝ} (hq : 0 < q) (hδ : δ < 1 / 2)
    (j : ℤ) (hj : j ∈ offsets p q δ x)
    (k : ℤ) (hk : k ∈ offsets p q δ x) (hm : j ≡ k [ZMOD q]) : j = k := by
  obtain ⟨hjl,hjr⟩ := abs_le.mp (mem_offsets.mp hj)
  obtain ⟨hkl,hkr⟩ := abs_le.mp (mem_offsets.mp hk)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hwidth := mul_lt_mul_of_pos_right hδ hq'
  obtain ⟨t,ht⟩ := Int.modEq_iff_add_fac.mp hm
  have htr : (k : ℝ) = j + (q : ℝ) * t := by exact_mod_cast ht
  rcases lt_trichotomy t 0 with ht' | ht' | ht'
  · have htn : (t : ℝ) ≤ -1 := by exact_mod_cast (show t ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_left htn hq'.le]
  · simp [ht'] at ht
    exact ht.symm
  · have htp : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    linarith [mul_le_mul_of_nonneg_left htp hq'.le]

private theorem hit_iff_offset {u v p q d : ℕ}
    (hu : p * d = u) (hv : q * d = v) (hd : 0 < d) (hq : 0 < q) (a : ℕ) (δ x : ℝ) :
    hit u δ (((a : ℝ) + x) / v) ↔ ∃ j ∈ offsets p q δ x, (p : ℤ) * a ≡ j [ZMOD q] := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hz (z : ℤ) :
      |(u : ℝ) * (((a : ℝ) + x) / v) - z| ≤ δ ↔
      (p : ℤ) * a - q * z ∈ offsets p q δ x := by
    have hcommon :
        (u : ℝ) * (((a : ℝ) + x) / v) - z =
          ((((p : ℤ) * a - q * z : ℤ) : ℝ) + p * x) / q := by
      rw [← hu, ← hv]
      push_cast
      field_simp
      ring
    rw [hcommon, abs_div, abs_of_pos hq', div_le_iff₀ hq', mem_offsets]
  constructor
  · rintro ⟨z,h⟩
    exact ⟨_, (hz z).mp h, Int.modEq_sub_modulus_mul_iff.mpr Int.ModEq.rfl⟩
  · rintro ⟨j,hj,hm⟩
    obtain ⟨z,hz'⟩ := Int.modEq_iff_add_fac.mp hm.symm
    refine ⟨z, (hz z).mpr ?_⟩
    rw [hz', add_sub_cancel_right]
    exact hj

/-- An exact form of the two-speed fiber count. -/
theorem pair_count_eq {u v : ℕ} (hv : 0 < v) {δ : ℝ} (hδ : δ < 1 / 2) (x : ℝ) :
    ((range v).filter (fun a : ℕ => hit u δ (((a : ℝ) + x) / v))).card =
      Nat.gcd u v * (offsets (u / Nat.gcd u v) (height u v) δ x).card := by
  have hd := Nat.gcd_pos_of_pos_right u hv
  have hq : 0 < height u v := Nat.div_pos (Nat.gcd_le_right _ hv) hd
  have hi := hit_iff_offset (Nat.div_mul_cancel (Nat.gcd_dvd_left u v)) (height_mul_gcd u v) hd hq
  have hres := count_residues (Nat.gcd u v) hq (Nat.coprime_div_gcd_div_gcd hd)
    (offsets (u / Nat.gcd u v) (height u v) δ x) (offset_unique hq hδ)
  rw [height_mul_gcd] at hres
  exact (congrArg Finset.card (filter_congr (fun a _ => hi a δ x))).trans hres

/-- For a slower speed and a faster one, the fiber count has discrepancy at most
`gcd u v` from its mean, and it always includes every common center. -/
theorem pair_count_bounds {u v : ℕ} {δ x : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hδ : 0 ≤ δ) (hδ' : δ < 1 / 2) (hx : |x| ≤ δ) :
    let c : ℝ := ((range v).filter (fun a : ℕ => hit u δ (((a : ℝ) + x) / v))).card
    2 * δ * v - (Nat.gcd u v : ℝ) ≤ c ∧ c ≤ 2 * δ * v + (Nat.gcd u v : ℝ) ∧
      (Nat.gcd u v : ℝ) ≤ c := by
  dsimp only
  rw [pair_count_eq (hu.trans_le huv) hδ' x, Nat.cast_mul]
  let d := Nat.gcd u v
  let p := u / d
  let q := height u v
  have hpq : (p : ℝ) ≤ q := by exact_mod_cast Nat.div_le_div_right (c := d) huv
  have hq : (q : ℝ) * d = v := by exact_mod_cast height_mul_gcd u v
  have hd : 0 ≤ (d : ℝ) := by positivity
  have hzero : 0 ∈ offsets p q δ x := by
    rw [mem_offsets, Int.cast_zero, zero_add, abs_mul, Nat.abs_cast]
    exact (mul_le_mul hpq hx (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
  have hcard : (1 : ℝ) ≤ (offsets p q δ x).card := by
    exact_mod_cast (show 1 ≤ (offsets p q δ x).card from Finset.card_pos.mpr ⟨0,hzero⟩)
  obtain ⟨hlo,hhi⟩ := offsets_card_bounds p q hδ x
  change 2 * δ * v - (d : ℝ) ≤ d * ((offsets p q δ x).card : ℝ) ∧
    (d : ℝ) * (offsets p q δ x).card ≤ 2 * δ * v + (d : ℝ) ∧
    (d : ℝ) ≤ d * ((offsets p q δ x).card : ℝ)
  rw [← hq]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hlo hd]
  · linarith only [mul_le_mul_of_nonneg_left hhi hd]
  · simpa using mul_le_mul_of_nonneg_left hcard hd

end LRC
