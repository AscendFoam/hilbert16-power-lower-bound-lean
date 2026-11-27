import Solution
import Lean

example : Hilbert16Target.MainClaim := hilbert16_power_lower_bound
#print axioms hilbert16_power_lower_bound

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some (.thmInfo declaration) := env.find? ``hilbert16_power_lower_bound
    | throwError "hilbert16_power_lower_bound must be a theorem"
  unless declaration.levelParams.isEmpty && declaration.type == mkConst ``Hilbert16Target.MainClaim do
    throwError "hilbert16_power_lower_bound has a different signature from the frozen challenge"
  let deps ← Lean.collectAxioms ``hilbert16_power_lower_bound
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for dep in deps do
    unless allowed.contains dep do
      throwError "Unexpected axiom {dep} in hilbert16_power_lower_bound"
  logInfo "Main theorem axiom check passed"
