/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.GridAverage
public import HighDimPolya.Quantitative.GridReduction
import Mathlib.Tactic

/-! # The uniform high-dimensional Dirichlet counting estimate -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false


/-- Theorem 1 of the manuscript. Both constants are chosen before the
dimension, the domain and the energy. -/
theorem deficit16 :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ Ω : Set (Ambient d),
      IsOpen Ω → 0 < volume Ω → volume Ω < ⊤ → ∀ E : ℝ, 0 < E →
      DirichletPolya.weyl Ω E - (DirichletPolya.countingFunction Ω E : ℝ) ≥
        (1 - C * (d : ℝ) ^ (-(1 : ℝ) / 1024)) * DirichletPolya.alpha Ω E *
          DirichletPolya.weyl Ω E :=
  deficit_of_gridPiece16 gridPieceEstimate16

end HighDimPolya.Quantitative
end
end
