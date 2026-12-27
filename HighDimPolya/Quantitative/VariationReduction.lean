/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.Estimates
public import HighDimPolya.Quantitative.CoordinateLimit
import Mathlib.Tactic.NormNum

/-! # Reduction to the trial-count variation estimate -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory

/-- The polynomial trace estimate has been discharged for the actual scaled
compression. A uniform bound for trial-count variation now suffices. -/
theorem deficit_of_variation {A : ℝ} {k : ℕ} (ha : VariationEstimate A k) :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ Ω : Set (Ambient d),
      IsOpen Ω → 0 < volume Ω → volume Ω < ⊤ → ∀ E : ℝ, 0 < E →
      DirichletPolya.weyl Ω E - (DirichletPolya.countingFunction Ω E : ℝ) ≥
        (1 - C * (d : ℝ) ^ (-(1 : ℝ) / 1024)) * DirichletPolya.alpha Ω E *
          DirichletPolya.weyl Ω E :=
  deficit_of_variation_and_trace_derivative ha
    (div_nonneg coordinate16Constant_nonneg (by norm_num)) polynomial_dilation16

end HighDimPolya.Quantitative
