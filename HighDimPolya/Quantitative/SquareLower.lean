/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.GaussianOverlap
public import HighDimPolya.Quantitative.Radial

/-! # Sharp lower bound for the square trace deficit

Gaussian decay of the translated correlation gives the exact square moment
as the coefficient of the heat deficit for every dimension at least four.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set
set_option maxHeartbeats 700000

lemma integral_radialSymbol16_sq_eq {d : ℕ} (hd : 4 ≤ d) :
    (∫ ξ, radialSymbol16 d ξ^2 ∂angularFrequencyMeasure d) =
      radialWeylDensity d * squareMoment ((d:ℝ)/2) := by
  have hp : 2 ≤ (d:ℝ)/2 := by linarith only [show (4:ℝ) ≤ d by exact_mod_cast hd]
  rw [← overlap_zero hp]
  exact integral_radialSymbol16_sq hd

lemma radialSymbol16_correlation_gaussian {d : ℕ} (hd : 4 ≤ d) (v : Ambient d) :
    (∫ ξ, radialSymbol16 d ξ * radialSymbol16 d (ξ+v) ∂angularFrequencyMeasure d) ≤
      radialWeylDensity d * (squareMoment ((d:ℝ)/2) * Real.exp (-‖v‖^2/4)) := by
  have hp : 2 ≤ (d:ℝ)/2 := by linarith only [show (4:ℝ) ≤ d by exact_mod_cast hd]
  rw [neg_div]
  exact (radialSymbol16_correlation_le hd v).trans
    (mul_le_mul_of_nonneg_left (overlap_le hp (by positivity : 0 ≤ ‖v‖^2/4))
      (radialWeylDensity_pos (by omega : 0 < d)).le)

lemma radialSymbol16_difference_lower {d : ℕ} (hd : 4 ≤ d) (v : Ambient d) :
    2 * radialWeylDensity d * squareMoment ((d:ℝ)/2) * (1-Real.exp (-‖v‖^2/4)) ≤
      ∫ ξ, (radialSymbol16 d (ξ+v)-radialSymbol16 d ξ)^2 ∂angularFrequencyMeasure d := by
  rw [integral_radialSymbol16_difference_sq, integral_radialSymbol16_sq_eq hd]
  linarith only [radialSymbol16_correlation_gaussian hd v]

/-- The commutator energy is at least twice the square moment times the
Weyl term times the heat deficit. -/
theorem radial16_commutator_lower {d : ℕ} (hd : 4 ≤ d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {κ : Type*} [Countable κ] (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    ENNReal.ofReal (2 * squareMoment ((d:ℝ)/2) * weylTerm Ω ((d:ℝ)/2) *
      heatDeficit Ω ((d:ℝ)/2)) ≤
      hilbertSchmidtEnergy (fourierMultiplierCommutator hs (radialSymbol16Top d)) c := by
  have hdim : 0 < d := by omega
  have hp' : 2 ≤ (d:ℝ)/2 := by linarith only [show (4:ℝ) ≤ d by exact_mod_cast hd]
  have hlower := radialSymbol16_difference_lower hd
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let : IsProbabilityMeasure (fourierIntensityMeasure Ω) := fourierIntensityMeasure_isProbability hs hp hf
  let C : ℝ := 2 * radialWeylDensity d * squareMoment ((d:ℝ)/2)
  let L : Ambient d → ℝ := fun v => 1-Real.exp (-‖v‖^2/4)
  have hL0 (v : Ambient d) : 0 ≤ L v := by
    have hh := Real.exp_le_one_iff.mpr (show -‖v‖^2/4 ≤ 0 by
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
    dsimp only [L]
    linarith only [hh]
  have hC : 0 ≤ C :=
    mul_nonneg (mul_nonneg (by norm_num) (radialWeylDensity_pos hdim).le)
      (by linarith only [squareMoment_lower hp'])
  have hiL : Integrable L (fourierIntensityMeasure Ω) := by
    apply Integrable.of_bound (by fun_prop) 1
    apply Filter.Eventually.of_forall
    intro v
    rw [Real.norm_of_nonneg (hL0 v)]
    dsimp only [L]
    linarith only [(Real.exp_pos (-‖v‖^2/4)).le]
  have hInt : ENNReal.ofReal (C * heatDeficit Ω ((d:ℝ)/2)) =
      ∫⁻ v, ENNReal.ofReal (C * L v) ∂fourierIntensityMeasure Ω := by
    rw [heatDeficit_at_half_dimension hdim hs hp hf]
    change ENNReal.ofReal (C * ∫ v, L v ∂fourierIntensityMeasure Ω) = _
    rw [← integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal (hiL.const_mul C)
      (Filter.Eventually.of_forall fun v => mul_nonneg hC (hL0 v))
  have hle := lintegral_mono (μ := fourierIntensityMeasure Ω) (fun v =>
    ENNReal.ofReal_le_ofReal (hlower v))
  change (∫⁻ v, ENNReal.ofReal (C * L v) ∂fourierIntensityMeasure Ω) ≤ _ at hle
  rw [← hInt] at hle
  have hm := mul_le_mul_right hle (volume Ω)
  rw [← radial16_commutator_energy_integral hs hp hf c] at hm
  have hV : ENNReal.ofReal (realVolume Ω) = volume Ω := by
    rw [realVolume, domainVolume, ENNReal.ofReal_toReal hf.ne]
  rw [← hV, ← ENNReal.ofReal_mul (realVolume_pos hp hf).le] at hm
  have he : realVolume Ω * (C * heatDeficit Ω ((d:ℝ)/2)) =
      2 * squareMoment ((d:ℝ)/2) * weylTerm Ω ((d:ℝ)/2) *
        heatDeficit Ω ((d:ℝ)/2) := by
    dsimp only [C, radialWeylDensity, weylTerm]
    ring
  rwa [he] at hm

end HighDimPolya.Quantitative
end
end
