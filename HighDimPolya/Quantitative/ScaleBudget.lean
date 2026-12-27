/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.Slices
public import HighDimPolya.Quantitative.Variation
import Mathlib.Tactic

/-! # Summable costs for the actual cutoffs and selected entries -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {e : Fin L → Fin d}

def labelCount16 (d n : ℕ) := Fintype.card (Label16 (retainedDim d) (gridSize d n))

theorem labelCount16_budget :
    ∀ᶠ d : ℕ in atTop,
      (Summable fun n => (labelCount16 d n : ℝ) * dyadicStep (width d) n ^ 3) ∧
      (∑' n, (labelCount16 d n : ℝ) * dyadicStep (width d) n ^ 3) ≤ 1 ∧
      (Summable fun n => (labelCount16 d n : ℝ) * dyadicStep (width d) n ^ 4) ∧
      (∑' n, (labelCount16 d n : ℝ) * dyadicStep (width d) n ^ 4) ≤ 1/2 := by
  filter_upwards [cutoff_budget 17424,retainedDim_bounds,width_small] with d hb hL hw
  apply hb
  intro n
  have hm : (dyadicStep (width d) n)⁻¹ = (gridSize d n:ℝ) := dyadicStep_inv_nat _ _
  have hpos : (0:ℝ) < gridSize d n := by
    have hh := hw.1
    rw [← hm,dyadicStep]
    positivity
  rw [hm]
  exact label16_count (by exact lt_of_lt_of_le (by decide) hL.1) (by exact_mod_cast hpos)

def scaleEnergy16 (e : Fin L → Fin d) (J : PlaneList L) (Ω : Set (Ambient d)) (n : ℕ) :=
  ∫⁻ v, ∫⁻ ξ, ∫⁻ z, ENNReal.ofReal
      (∑ p : Piece16 L (gridSize d n), ∑ i, ∑ j, ‖sliceEntry16 e J (width d) n p Ω ξ (ξ-v) z i j‖^2)
      ∂drawLaw d ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d

def pairConstant16 (L : ℕ) : ℝ := planeLoss L * rotationEnergyConstant16 * (L:ℝ)^2

theorem pairConstant16_nonneg (L : ℕ) : 0 ≤ pairConstant16 L := by
  have hc := rotationEnergyConstant16_nonneg
  unfold pairConstant16 planeLoss
  positivity

theorem pairConstant16_log (hd : 1 ≤ (d:ℝ)) :
    pairConstant16 (retainedDim d) ≤
      3840000^16 * rotationEnergyConstant16 * (1+Real.log d)^100 := by
  unfold pairConstant16 planeLoss
  have hc := rotationEnergyConstant16_nonneg
  calc
    _ = 3840000^16 * rotationEnergyConstant16 * (retainedDim d:ℝ)^50 := by ring
    _ ≤ 3840000^16 * rotationEnergyConstant16 * ((1+Real.log d)^2)^50 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (retainedDim_le hd) _) (by positivity)
    _ = _ := by rw [← pow_mul]

/-- The weight h⁻¹² incorporates the two cutoff penalties and two resolvents.
After summation the total cost has just one positive power of the window width. -/
theorem weighted_energy16 (hd : 16 ≤ d) (hL : 0 < L) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    (he : Function.Injective e) (hframe : radialWeylDensity d *
      (∫ v, ‖domainFourierIndicator Ω v‖^2 * frameWeight e v ∂angularFrequencyMeasure d) ≤
        5 * (L:ℝ) / d * quantumHeatScale Ω)
    (J : PlaneList L) (hw : 0 < width d) (hu : 1 ≤ (d:ℝ)*width d ^ 15) :
    (∑' n, ENNReal.ofReal ((dyadicStep (width d) n)⁻¹^12 / width d^2) *
      scaleEnergy16 e J Ω n) ≤ ENNReal.ofReal
        ((16/15) * pairConstant16 L * scale d ^ 22 * width d * quantumHeatScale Ω) := by
  have hK := pairConstant16_nonneg L
  have hH := (quantumHeatScale_pos (show 0 < d by omega) hs hp hf).le
  have hpos (n) : 0 ≤ pairCost d (pairConstant16 L) (quantumHeatScale Ω) n := by
    rw [pairCost,dyadicLoss_eq]
    positivity
  have hsum := summed_pair_cost hK hH hw hu hpos (fun _ => le_rfl)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hsum.2)
  rw [ENNReal.ofReal_tsum_of_nonneg hpos hsum.1]
  refine tsum_le_tsum fun n => ?_
  have h := pieces16 hd hL hs hp hf he hframe J hw
    (show (dyadicStep (width d) n)⁻¹ = (gridSize d n:ℝ) from dyadicStep_inv_nat _ _)
  apply le_trans (mul_le_mul_right h _)
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 1
  unfold pairCost dyadicLoss pairConstant16
  ring

end HighDimPolya.Quantitative
end
end
