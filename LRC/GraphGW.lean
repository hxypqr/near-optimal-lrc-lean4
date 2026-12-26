import LRC.GraphBasic

/-! # The finite form of the Green–Walker concentration estimate

Use Lemma 6.1 of Hu–Jing (Green–Walker, Lemma 2.1) with
Q = 50/21, λ = p^(-20/50), c = 1/L.
After normalizing the three arrays by their respective sums and raising
the entrywise inequality to the fiftieth power, the hypothesis involves
only integers. The conclusion uses (2Q-2) · 20/50 = 116/105 > 1.
-/

namespace LRC.Graph
open Finset

def gap (i j : ℕ) := (i - j) + (j - i)

/-- Concentration for a probability matrix and two probability vectors,
written with integer weights and their positive total masses. -/
def GreenWalker : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (p L : ℕ), 2 ≤ p → 1 ≤ L →
    ∀ (I J : Finset ℕ) (a b : ℕ → ℕ) (m : ℕ × ℕ → ℕ) (A B M : ℕ),
    0 < A → 0 < B → 0 < M →
    (∑ i ∈ I, a i) = A → (∑ j ∈ J, b j) = B →
    (∑ z ∈ I ×ˢ J, m z) = M →
    (∀ i ∈ I, ∀ j ∈ J, L ^ 50 * m (i,j) ^ 50 * (A * B) ^ 29 * (p ^ gap i j) ^ 20 ≤
      (a i * b j) ^ 29 * M ^ 50) →
    L ≤ 9 ∧ ∃ k : ℕ,
      ((∑ z ∈ I ×ˢ J with 2 ≤ gap z.1 k + gap z.2 k, m z : ℕ) : ℝ)
        ≤ C * (1 / (p : ℝ) ^ (116 / 105 : ℝ)) * M

end LRC.Graph
