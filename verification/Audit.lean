module
import HighDimPolya
import Solution
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Transitive axiom audit of every declaration in the built project modules. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let names : Array Name := env.constants.fold (init := #[]) fun acc n _ =>
    match env.getModuleIdxFor? n with
    | some idx =>
      match modules[idx.toNat]? with
      | some m => if (`HighDimPolya : Name).isPrefixOf m || m == `Solution then acc.push n else acc
      | none => acc
    | none => acc
  if names.isEmpty then throwError "No project declarations found"
  for target in #[``DirichletPolya.counting_bound, ``DirichletPolya.strict_polya,
      ``DirichletPolya.spectral_data] do
    unless names.contains target do throwError "Missing audited result: {target}"
  for n in names do
    let axioms ← collectAxioms n
    let rejected := axioms.filter (fun a => !allowed.contains a)
    unless rejected.isEmpty do
      throwError "{n} depends on disallowed axioms: {rejected.toList}"
  logInfo m!"Axiom audit passed for {names.size} project declarations"

#print axioms HighDimPolya.dirichlet_counting_bound
#print axioms HighDimPolya.strict_dirichlet_polya
#print axioms DirichletPolya.complexTrialLevels_eq
#print axioms DirichletPolya.FreeHeat.generator
#print axioms DirichletPolya.alpha_eq_heat_pairing
#print axioms DirichletPolya.counting_bound
#print axioms DirichletPolya.strict_polya
#print axioms DirichletPolya.spectral_data
