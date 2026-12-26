import LRC

/-!
# Independent statements and axiom audit

The two examples use only mathlib concepts in their types, so neither
example depends on how the project names the Bohr sets or the optimum.
The final check includes all imported LRC declarations, including private
lemmas and compiler-generated declarations.
-/

open MeasureTheory

example : ∃ c : ℝ, 0 < c ∧ ∀ W : Finset ℕ, (∀ v ∈ W, 0 < v) → 2 ≤ W.card →
    ∃ t ∈ Set.Ioc (0:ℝ) 1, ∀ v ∈ W, ∀ z : ℤ,
      (1+c) / (2 * (W.card : ℝ)) < |(v:ℝ) * t - z| :=
  LRC.lonely_time

example : ∃ c : ℝ, 0 < c ∧ ∀ W : Finset ℕ, (∀ v ∈ W, 0 < v) → ∀ hn : 2 ≤ W.card,
    (1+c) / (2 * (W.card : ℝ)) <
      sSup (Set.range (fun t : UnitAddCircle =>
        W.inf' (Finset.card_pos.mp (by omega)) (fun v => ‖v • t‖))) :=
  LRC.theorem_1_1

example : ∃ c : ℝ, 0 < c ∧ ∀ W : Finset ℕ, (∀ v ∈ W, 0 < v) → 2 ≤ W.card →
    c ≤ volume.real {t | t ∈ Set.Ioc (0:ℝ) 1 ∧ ∀ v ∈ W, ∀ z : ℤ,
      (1+c) / (2 * (W.card : ℝ)) < |(v:ℝ) * t - z|} :=
  LRC.positive_measure

#check LRC.theorem_1_1
#check LRC.lonely_time
#print axioms LRC.ML_attained
#print axioms LRC.theorem_1_1
#print axioms LRC.lonely_time
#print axioms LRC.positive_measure
#print axioms LRC.typeII_bounds
#print axioms LRC.interval_coloring
#print axioms LRC.Dilation.line_dilation
#print axioms LRC.Dilation.circle_dilation
#print axioms LRC.spillover
#print axioms LRC.corollary_5_3
#print axioms LRC.Graph.greenWalker
#print axioms LRC.proposition_7_1
#print axioms LRC.theorem_7_2

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut modules : Nat := 0
  let mut statements : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless (`LRC).isPrefixOf m do continue
    modules := modules + 1
    for name in data.constNames do
      count := count + 1
      let some decl := env.find? name | throwError "Missing {name} from {m}"
      if decl.isAxiom then throwError "Axiom in the project {name}"
      if decl.isTheorem then statements := statements + 1
      for ax in (← Lean.collectAxioms name) do
        unless allowed.contains ax do throwError "Unexpected axiom {ax} in {name}"
  if modules == 0 || count == 0 then throwError "No LRC declarations found"
  logInfo m!"Checked {modules} modules and {count} declarations, including {statements} theorem declarations (generated declarations included)."
  logInfo m!"All axiom dependencies belong to {allowed}."
