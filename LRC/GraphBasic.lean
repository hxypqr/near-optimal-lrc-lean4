import Mathlib

/-! # Rectangular encodings of bounded ratio graphs -/

namespace LRC

/-- A bipartite subgraph of the speed set with two rational coordinates
relative to a fixed integer on either side. The two bounds are oriented. -/
structure Grid (W : Finset ℕ) where
  X : Finset ℕ
  Y : Finset ℕ
  E : Finset (ℕ × ℕ)
  U : ℕ
  V : ℕ
  a : ℕ → ℕ
  b : ℕ → ℕ
  c : ℕ → ℕ
  d : ℕ → ℕ
  r : ℕ
  s : ℕ
  Xsub : X ⊆ W
  Ysub : Y ⊆ W
  Esub : E ⊆ X ×ˢ Y
  Xrepr : ∀ x ∈ X, 0 < a x ∧ 0 < b x ∧ x * b x = r * a x
  Yrepr : ∀ y ∈ Y, 0 < c y ∧ 0 < d y ∧ y * d y = s * c y
  bound : ∀ e ∈ E, a e.1 * d e.2 ≤ U ∧ b e.1 * c e.2 ≤ V

end LRC
