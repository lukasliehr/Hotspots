import HotSpots
import Lean

/-! Reject unfinished proofs and new mathematical axioms in every support declaration.
This imports the support library without importing the unfinished `Showcase` theorem.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    if (`HotSpots).isPrefixOf name || (`_private.HotSpots).isPrefixOf name then
      let axioms ← Lean.collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError "{name} depends on forbidden axiom {axiomName}"
      checked := checked + 1
  if checked == 0 then
    throwError "No HotSpots declarations were audited"
  logInfo m!"Checked {checked} HotSpots support declarations: only propext, Classical.choice, Quot.sound."
