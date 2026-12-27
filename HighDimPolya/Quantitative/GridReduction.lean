/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.GridSeries
public import HighDimPolya.Quantitative.GridIntegral
public import HighDimPolya.Quantitative.GridWindowAverage
public import HighDimPolya.Quantitative.IndexReduction

/-! # Reduction of the uniform power law to the single-piece energy bound -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory
open scoped ENNReal

theorem costEstimate16_of_piece {A : ℝ} (hA : 0 ≤ A) (h : GridPieceEstimate16 A) :
    ∃ B : ℝ, 0 ≤ B ∧ CostEstimate16 B 104 := by
  obtain ⟨C,hC,hW⟩ := gridWindowEstimate16
  have hp := gridEnergyConstant16_nonneg hA
  refine ⟨4*C + 400*gridEnergyConstant16 A,?_,?_⟩
  · exact add_nonneg (mul_nonneg (by norm_num) hC) (mul_nonneg (by norm_num) hp)
  · exact costEstimate16_of_grid hC hp hW (gridEnergyEstimate16_of_piece hA h)

theorem deficit_of_gridPiece16 (h : ∃ A : ℝ, 0 ≤ A ∧ GridPieceEstimate16 A) :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ Ω : Set (Ambient d),
      IsOpen Ω → 0 < volume Ω → volume Ω < ⊤ → ∀ E : ℝ, 0 < E →
      DirichletPolya.weyl Ω E - (DirichletPolya.countingFunction Ω E : ℝ) ≥
        (1 - C * (d : ℝ) ^ (-(1 : ℝ) / 1024)) * DirichletPolya.alpha Ω E *
          DirichletPolya.weyl Ω E := by
  obtain ⟨A,hA,hp⟩ := h
  obtain ⟨_,_,hc⟩ := costEstimate16_of_piece hA hp
  exact deficit_of_rotation_cost hc

end HighDimPolya.Quantitative
end
end
