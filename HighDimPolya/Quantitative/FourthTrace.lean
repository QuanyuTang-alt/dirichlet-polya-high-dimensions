/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.FourthHeat

/-! # Trace estimate for the low-frequency remainder -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {Ω : Set (Ambient d)}
open scoped ComplexConjugate SchwartzMap

local notation "F₂" => Lp ℂ 2 (angularFrequencyMeasure d)

variable {L : ℕ} {ρ : ℝ} {a : Fin L → Fin d}

def lowGradient16 (a : Fin L → Fin d) (ρ : ℝ) (hs : MeasurableSet Ω)
    (hf : volume Ω < ⊤) (e : Ambient d) :=
  fourthLow16 (fun j => gradientPosition16 (frameProj16 a) (heatTime16 j ρ) hs hf e)

lemma lowGradient16_fourier (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (hρ : 0 < ρ)
    {e : Ambient d} (he : ‖e‖ = 1) (hJe : frameProj16 a e = e) :
    FourierGradient16 (lowPosition16 a ρ hs hf) (lowGradient16 a ρ hs hf e) e :=
  FourierGradient16.fourth_low (fun _ hj _ =>
    gradientPosition16_fourier _ _ (heatTime16_pos hρ hj) hs hf he hJe)

lemma heatTime16_scale (hρ : 0 < ρ) (hL : (L:ℝ) ≤ d * ρ^2) {j : ℕ} (hj : j ≤ 4) :
    heatTime16 j ρ ^ 2 * L ≤ 4 * d := by
  rw [heatTime16_sq,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ 4 by exact_mod_cast hj) (by positivity)).trans
    (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hL (by norm_num))

lemma heatTime16_lower (hρ : 0 < ρ) {j : ℕ} (hj : 1 ≤ j) : 1 / ρ ≤ heatTime16 j ρ := by
  unfold heatTime16
  exact div_le_div_of_nonneg_right
    (Real.one_le_sqrt.mpr (by exact_mod_cast hj)) hρ.le

theorem lowGradient16_bound (hd : 0 < d) (hs : MeasurableSet Ω) (hp : 0 < volume Ω)
    (hf : volume Ω < ⊤) (ha : SelectedFrame16 a Ω) (hρ : 0 < ρ) (hL : (L:ℝ) ≤ d * ρ^2)
    {e : Ambient d} (he : ‖e‖ ≤ 1) :
    (∫ x, |(lowGradient16 a ρ hs hf e).value x|) ≤
      15 * (ρ * (heatLossConstant16 * (quantumHeatScale Ω / radialWeylDensity d))) := by
  apply fourthLow16_norm
  intro j hj hj'
  have h := projectedSmooth16_frame_bound hd hs hp hf ha
    (heatTime16_pos hρ hj) (heatTime16_scale hρ hL hj') he
  rw [← div_le_iff₀' hρ,div_eq_inv_mul]
  apply (mul_le_mul_of_nonneg_right
    (by simpa using heatTime16_lower hρ hj : ρ⁻¹ ≤ heatTime16 j ρ)
    (integral_nonneg (fun _ => abs_nonneg _))).trans
  exact (le_add_of_nonneg_left (integral_nonneg fun _ => abs_nonneg _)).trans h

theorem weightedCommutator16_low (hd : 0 < d) (hs : MeasurableSet Ω) (hp : 0 < volume Ω)
    (hf : volume Ω < ⊤) (ha : SelectedFrame16 a Ω) (hρ : 0 < ρ) (hL : (L:ℝ) ≤ d * ρ^2)
    {e : Ambient d} (he : ‖e‖ = 1) (hJe : frameProj16 a e = e)
    {θ : ℝ → ℂ} {φ : 𝓢(ℝ,ℂ)} (hdθ : ∀ s, HasDerivAt θ (φ s) s)
    {A : EndpointUnitMask d} (hA : ∀ ξ, A.weight ξ = θ ⟪e,ξ⟫_ℝ) (g f : F₂) :
    extendedTraceNorm (weightedCommutator16 (lowPosition16 a ρ hs hf) A g f) ≤
      ENNReal.ofReal (15 * singleCost16 φ * ρ * (quantumHeatScale Ω / radialWeylDensity d) *
        ‖g‖ * ‖f‖) := by
  apply ((lowGradient16_fourier hs hf hρ he hJe).deriv hdθ hA g f).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hl := lowGradient16_bound hd hs hp hf ha hρ hL he.le
  apply (mul_le_mul (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)) hl
    (integral_nonneg fun x => abs_nonneg _)
    (add_nonneg (by norm_num) (segmentCost16_nonneg φ))).trans_eq
  unfold singleCost16
  ring

end HighDimPolya.Quantitative
end
end
