module
import HighDimPolya
import Solution
import Mathlib.Tactic.Ring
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
      ``DirichletPolya.spectral_data, ``DirichletPolya.quantitative_counting_bound,
      ``DirichletPolya.main_theorem, ``DirichletPolya.main_theorem_v19] do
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
#print axioms HighDimPolya.Quantitative.deficit16
#print axioms DirichletPolya.quantitative_counting_bound
#print axioms DirichletPolya.main_theorem
#print axioms DirichletPolya.main_theorem_v19

/-! Check the current manuscript and the earlier v16 results in expanded notation. -/

noncomputable section
open MeasureTheory DirichletPolya
open scoped ENNReal InnerProductSpace
namespace Manuscript

/-- Theorem 1 of v19 with the volumes, heat pairing and inclusive count expanded. -/
theorem main_statement :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ D : ℕ, 0 < D ∧
      C * (D : ℝ) ^ (-γ) < 1 ∧ ∀ d ≥ D, ∀ Ω : Set (EuclideanSpace ℝ (Fin d)),
      ∀ ho : IsOpen Ω, 0 < volume Ω → ∀ hf : volume Ω < ⊤, ∀ E : ℝ, 0 < E →
        let V := (volume Ω).toReal
        let ballVol := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
        let W := ballVol / (2 * Real.pi) ^ d * V * E ^ ((d : ℝ) / 2)
        let N := {n : ℕ | eigenvalue Ω (n + 1) ≤ E}.ncard
        let χ : FreeHeat.State d := indicatorConstLp 2 ho.measurableSet hf.ne 1
        let t := ((d : ℝ) / (8 * E)).toNNReal
        let α := 1 - (⟪χ, FreeHeat.evolution d t χ⟫_ℂ).re / V
        1 - (N : ℝ) / W ≥ (1 - C * (d : ℝ) ^ (-γ)) * α := by
  obtain ⟨C, hC, D, hD, hsmall, h⟩ := main_theorem_v19
  refine ⟨C, 1 / 1024, hC, by norm_num, D, hD, ?_, fun d hd Ω ho hp hf E he => ?_⟩
  · simpa only [neg_div] using hsmall
  have eq := alpha_eq_heat_pairing (hD.trans_le hd) ho.measurableSet hf he
  have bound := h d hd Ω ho hp hf E he
  have hw : weyl Ω E = omega d / (2 * Real.pi) ^ d * vol Ω * E ^ ((d : ℝ) / 2) := by
    unfold weyl
    ring
  dsimp only at eq
  rw [eq, hw, neg_div] at bound
  exact bound

#print axioms main_statement
end Manuscript

namespace DraftV16

/-- Theorem 1 with the inclusive count and the free heat pairing expanded. -/
theorem quantitative :
    ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ, ∀ d ≥ D, ∀ Ω : Set (EuclideanSpace ℝ (Fin d)),
      ∀ ho : IsOpen Ω, 0 < volume Ω → ∀ hf : volume Ω < ⊤, ∀ E : ℝ, 0 < E →
        let V := (volume Ω).toReal
        let ballVol := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
        let W := ballVol / (2 * Real.pi) ^ d * V * E ^ ((d : ℝ) / 2)
        let N := {n : ℕ | eigenvalue Ω (n + 1) ≤ E}.ncard
        let χ : FreeHeat.State d := indicatorConstLp 2 ho.measurableSet hf.ne 1
        let t := ((d : ℝ) / (8 * E)).toNNReal
        let α := 1 - (⟪χ, FreeHeat.evolution d t χ⟫_ℂ).re / V
        W - (N : ℝ) ≥ (1 - C * (d : ℝ) ^ (-(1 : ℝ) / 1024)) * α * W := by
  obtain ⟨C, hC, D, h⟩ := quantitative_counting_bound
  refine ⟨C, hC, max D 1, fun d hd Ω ho hp hf E he => ?_⟩
  have hd' : 0 < d := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right D 1).trans hd)
  have eq := alpha_eq_heat_pairing hd' ho.measurableSet hf he
  have bound := h d ((le_max_left D 1).trans hd) Ω ho hp hf E he
  have hw : weyl Ω E = omega d / (2 * Real.pi) ^ d * vol Ω * E ^ ((d : ℝ) / 2) := by
    unfold weyl
    ring
  dsimp only at eq
  rw [eq, hw] at bound
  exact bound

/-- Corollary 3 with the two Euclidean volumes written out. -/
theorem strict :
    ∃ D : ℕ, ∀ d ≥ D, ∀ Ω : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen Ω → 0 < volume Ω → volume Ω < ⊤ → ∀ j : ℕ, 1 ≤ j →
        let V := (volume Ω).toReal
        let ballVol := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
        eigenvalue Ω j > 4 * Real.pi ^ 2 * ((j : ℝ) / (ballVol * V)) ^ (2 / (d : ℝ)) :=
  DirichletPolya.strict_polya

#print axioms quantitative
#print axioms strict
end DraftV16
end
