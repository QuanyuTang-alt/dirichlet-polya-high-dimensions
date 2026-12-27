/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.IndividualBound
public import HighDimPolya.Quantitative.AveragedReduction
import Mathlib.Tactic

/-! # The remaining rotation estimate suffices for the uniform rate -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {e : Fin L → Fin d}

/-- Only the rotation cost remains in this reduction. The fixed coefficient
theorem is independent of this argument. -/
theorem deficit_of_rotation_cost {B : ℝ} {k : ℕ} (hb : CostEstimate16 B k) :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ Ω : Set (Ambient d),
      IsOpen Ω → 0 < volume Ω → volume Ω < ⊤ → ∀ E : ℝ, 0 < E →
      DirichletPolya.weyl Ω E - (DirichletPolya.countingFunction Ω E : ℝ) ≥
        (1 - C * (d : ℝ) ^ (-(1 : ℝ) / 1024)) * DirichletPolya.alpha Ω E *
          DirichletPolya.weyl Ω E := by
  obtain ⟨_,_,ha⟩ := individualEstimate16
  exact deficit_of_individual_and_cost ha hb

end HighDimPolya.Quantitative
end
end
