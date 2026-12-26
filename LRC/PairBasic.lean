import Mathlib

/-!
# Positive integer speeds and Bohr sets

The parameter `t` ranges over the real line. Membership is periodic with period one.
For speeds ordered as `u ≤ v`, `height u v` is the denominator of the reduced ratio.
-/

namespace LRC

/-- The periodic lift of the closed Bohr set at speed `u` and radius `δ`. -/
def hit (u : ℕ) (δ t : ℝ) : Prop := ∃ z : ℤ, |(u : ℝ) * t - z| ≤ δ

/-- Reduced ratio height for an ordered pair of speeds `u ≤ v`. -/
def height (u v : ℕ) : ℕ := v / Nat.gcd u v

theorem height_mul_gcd (u v : ℕ) : height u v * Nat.gcd u v = v :=
  Nat.div_mul_cancel (Nat.gcd_dvd_right u v)

end LRC
