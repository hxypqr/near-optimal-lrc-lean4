# Near optimal gap in the Lonely Runner Conjecture

A Lean 4 formalization of Theorem 1.1 of **Xiyu Hu and Yifan Jing**, [*Near optimal gap in the Lonely Runner Conjecture*](https://arxiv.org/abs/2610.23790v1). The [paper](https://arxiv.org/pdf/2610.23790v1) and the [formal proof](LRC/Main.lean) use the convention that $n$ counts the nonzero speeds.

For every finite set $W$ of $n\ge 2$ distinct positive integers, the result is

$$
\max_{t\in\mathbb R/\mathbb Z}\min_{v\in W}\|vt\|_{\mathbb R/\mathbb Z}
>\frac{1+c}{2n}
$$

for **one absolute constant** $c>0$ independent of the set, its cardinality and its largest element. The conjectured threshold is $1/(n+1)$. This repository proves the paper's uniform improvement over $1/(2n)$.

## Check the result

Install [Elan](https://github.com/leanprover/elan) and Git. Run the following in the repository root. The pinned version is Lean 4.32.1 with mathlib v4.32.1.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
```

In PowerShell, `.\Verify.ps1 -FetchCache -Replay` runs the same checks. The last command loads the project and mathlib separately and can use more memory than a regular build.

[Audit.lean](Audit.lean) restates the three conclusions using only mathlib definitions. It checks the axiom dependencies of every project declaration, including private lemmas. The allowed list is `propext`, `Classical.choice` and `Quot.sound`. [Replay.lean](Replay.lean) replays the logical declarations in a fresh Lean environment containing mathlib and compares the resulting types. [Verification.txt](Verification.txt) records a local run.

## Read the statements

Import `LRC.Main` for the main theorem or `LRC` for all the auxiliary results. The following statement can be checked without using the project's definitions of distances, intervals or maximum loneliness.

```lean
import LRC.Main

example : ∃ c : ℝ, 0 < c ∧ ∀ W : Finset ℕ, (∀ v ∈ W, 0 < v) → 2 ≤ W.card →
    ∃ t ∈ Set.Ioc (0:ℝ) 1, ∀ v ∈ W, ∀ z : ℤ,
      (1+c) / (2 * (W.card : ℝ)) < |(v:ℝ) * t - z| :=
  LRC.lonely_time
```

* [`LRC.theorem_1_1`](LRC/Main.lean) states the strict inequality for `ML` on `UnitAddCircle`. [`LRC.ML_attained`](LRC/Circle.lean) proves that the supremum is attained.
* [`LRC.lonely_time`](LRC/Main.lean) gives a real time in $(0,1]$. Quantifying over all integers makes the nearest-integer convention explicit.
* [`LRC.positive_measure`](LRC/Main.lean) gives a set of good times of Lebesgue measure at least $c$ at the enlarged radius. The argument establishes existence of the constant without computing a practical numerical value.

## Guide to the proof

[Proof notes](Proof.md) explain the two main changes in the formal argument. The geometry conditions on a faster runner. The arithmetic controls the two orientations of a reduced ratio separately and uses a weighted Cauchy–Schwarz estimate. The graph descent uses the paper's exponents $q=5/2$, $\gamma=1/20$ and $Q=50/21$.

| Paper | Formal statements, in namespace `LRC` |
| --- | --- |
| Section 1, Theorem 1.1 and Section 8 | [`uniform_loss`, `positive_measure`, `lonely_time`, `theorem_1_1`](LRC/Main.lean) |
| Section 3, Lemmas 3.1–3.2 | [`critical_loss`, `R_scale`, `R_le_w`](LRC/TypeI.lean) |
| Section 3, Lemma 3.3 | [`pair_count_bounds`](LRC/Pair.lean), [`pair_mass`](LRC/Measure.lean), [`typeII_bounds`, `P_sub_Q`, `Q_upper`](LRC/TypeII.lean) |
| Section 4, Lemmas 4.1–4.3 | [`interval_coloring`](LRC/Coloring.lean), [`Dilation.line_dilation`, `Dilation.circle_dilation`](LRC/Dilation.lean) |
| Section 4, Proposition 4.4 | [`spill`](LRC/Spill.lean), [`spillover`, `spillover_cover`](LRC/TypeII.lean) |
| Section 5, Lemmas 5.1–5.2 and Corollary 5.3 | [`box_close_pair`](LRC/Box.lean), [`rational_box_loss`, `R_disjoint`](LRC/TypeI.lean), [`R_transfer`, `corollary_5_3`](LRC/Transfer.lean) |
| Section 6, Green–Walker inputs | [`Graph.greenWalker`](LRC/Concentration.lean), [`schur`](LRC/Schur.lean) |
| Section 7, Proposition 7.1 | [`Graph.bipartite`](LRC/Graph.lean), [`oriented_box`](LRC/Oriented.lean), [`proposition_7_1`](LRC/Proposition.lean) |
| Section 7, Theorem 7.2 | [`dense_real`](LRC/Dense.lean), [`theorem_7_2`](LRC/Transfer.lean) |
| Section 8, the two cases | [`many_loss`](LRC/Many.lean), [`sparse_loss`](LRC/Sparse.lean) |

The Section 6 concentration lemma is proved for the parameters needed here. The proof bypasses the general external large-GCD theorem (Theorem 6.2) and does not formalize its full parameter range. Proposition 7.1 absorbs the absolute small-prime factor into a single constant. The main theorem has no auxiliary mathematical hypotheses.

## Attribution

The mathematical paper is by Xiyu Hu and Yifan Jing. The Lean implementation and these notes were generated with OpenAI Codex at Xiyu Hu's request. The repository presents a machine-checked implementation with some different intermediate arguments. It makes no claim of independent human review by either author.
