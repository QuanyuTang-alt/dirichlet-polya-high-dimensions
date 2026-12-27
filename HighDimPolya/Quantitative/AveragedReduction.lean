/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.RotationVariation
public import HighDimPolya.Quantitative.VariationReduction
import Mathlib.Tactic.NormNum

/-! # From the two averaged estimates to the uniform power law -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory

/-- The two bounds on actual averages suffice. Both are required uniformly
for the full class of open sets, with fixed constants and logarithmic powers. -/
theorem deficit_of_individual_and_cost {A B : ℝ} {k l : ℕ}
    (ha : IndividualEstimate16 A k) (hb : CostEstimate16 B l) :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ Ω : Set (Ambient d),
      IsOpen Ω → 0 < volume Ω → volume Ω < ⊤ → ∀ E : ℝ, 0 < E →
      DirichletPolya.weyl Ω E - (DirichletPolya.countingFunction Ω E : ℝ) ≥
        (1 - C * (d : ℝ) ^ (-(1 : ℝ) / 1024)) * DirichletPolya.alpha Ω E *
          DirichletPolya.weyl Ω E :=
  deficit_of_variation (variationEstimate16 ha hb)

end HighDimPolya.Quantitative
