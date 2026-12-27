/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.RotationDifference
public import HighDimPolya.Quantitative.EnvelopeMultiplier
public import HighDimPolya.Quantitative.Frame
import Mathlib.Tactic

/-! # Energy of the first L rows of the rotation defect -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Real
open scoped ENNReal
set_option maxHeartbeats 1000000

variable {d L : ℕ} {Ω : Set (Ambient d)} {e : Fin L → Fin d}

/-- The relative displacement is ξ - η, so η = ξ - v. -/
def rotationEnergy16 (e : Fin L → Fin d) (Ω : Set (Ambient d)) (ξ v : Ambient d) :=
  envelope16 (coordinateAverage16 e) ξ * envelope16 (coordinateAverage16 e) (ξ-v) *
    (∑ i : Fin L, ∑ j, (rotationDelta16 e ξ (ξ-v) (some (firstSlot16 d i)) j)^2) *
    ‖domainFourierIndicator Ω v‖^2

theorem rotationEnergy16_nonneg (e : Fin L → Fin d) (Ω : Set (Ambient d)) (ξ v : Ambient d) :
    0 ≤ rotationEnergy16 e Ω ξ v :=
  mul_nonneg (mul_nonneg (mul_nonneg (envelope16_nonneg _ _) (envelope16_nonneg _ _))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)

def rotationEnergyConstant16 := 20 * selectedAngleConstant16 * envelopeOverlapConstant16

theorem rotationEnergyConstant16_nonneg : 0 ≤ rotationEnergyConstant16 :=
  mul_nonneg (mul_nonneg (by norm_num) selectedAngleConstant16_nonneg)
    envelopeOverlapConstant16_nonneg

theorem rotationEnergy16_at_shift (hd : 16 ≤ d) (hL : 0 < L)
    (Ω : Set (Ambient d)) (e : Fin L → Fin d) (v : Ambient d) :
    (∫⁻ ξ, ENNReal.ofReal (rotationEnergy16 e Ω ξ v) ∂angularFrequencyMeasure d) ≤
      ENNReal.ofReal (rotationEnergyConstant16 / 5 * scale d ^ 22 * L * radialWeylDensity d *
        (‖domainFourierIndicator Ω v‖^2 * frameWeight e v)) := by
  let b := envelope16 (coordinateAverage16 e)
  let A := (L:ℝ) * selectedAngleConstant16 * (∑ j, v (e j) ^ 2)
  let B := ‖domainFourierIndicator Ω v‖^2
  have hA : 0 ≤ A := mul_nonneg
    (mul_nonneg (by positivity) selectedAngleConstant16_nonneg)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hB : 0 ≤ B := sq_nonneg _
  obtain ⟨hi,hb⟩ := envelope16_overlap hd hL e (-v)
  have h := (hi.mul_const A).mul_const B
  calc
    _ ≤ ∫⁻ ξ, ENNReal.ofReal (b ξ * b (ξ + -v) * A * B) ∂angularFrequencyMeasure d := by
      refine lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal ?_
      have hδ : (∑ i : Fin L, ∑ j,
          (rotationDelta16 e ξ (ξ-v) (some (firstSlot16 d i)) j)^2) ≤ A := by
        simpa only [A,sub_eq_add_neg,PiLp.neg_apply,neg_sq] using rotationDelta16_shift e ξ (-v)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ
        (mul_nonneg (envelope16_nonneg _ _) (envelope16_nonneg _ _))) hB
    _ = ENNReal.ofReal ((∫ ξ, b ξ * b (ξ + -v) ∂angularFrequencyMeasure d) * A * B) := by
      rw [← ofReal_integral_eq_lintegral_ofReal h
        (ae_of_all _ fun ξ => mul_nonneg (mul_nonneg (mul_nonneg (envelope16_nonneg _ _)
          (envelope16_nonneg _ _)) hA) hB),integral_mul_const,integral_mul_const]
    _ ≤ _ := by
      rw [norm_neg] at hb
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hA) hB).trans_eq ?_
      unfold A B rotationEnergyConstant16 frameWeight
      ring

theorem rotationEnergy16_bound (hd : 16 ≤ d) (hL : 0 < L)
    (hs : MeasurableSet Ω) (_hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    (he : Function.Injective e) (hframe : radialWeylDensity d *
      (∫ v, ‖domainFourierIndicator Ω v‖^2 * frameWeight e v ∂angularFrequencyMeasure d) ≤
        5 * (L:ℝ) / d * quantumHeatScale Ω) :
    (∫⁻ v, ∫⁻ ξ, ENNReal.ofReal (rotationEnergy16 e Ω ξ v)
      ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d) ≤
    ENNReal.ofReal (rotationEnergyConstant16 * scale d ^ 22 * (L:ℝ)^2 / d *
      quantumHeatScale Ω) := by
  have hc : Continuous (frameWeight e) := by
    unfold frameWeight
    refine Continuous.div ?_ ?_ ?_
    · exact continuous_finsetSum (f := fun i (v : Ambient d) => v (e i) ^ 2) Finset.univ
        fun i _ => (PiLp.continuous_apply 2 (fun _ => ℝ) (e i)).pow 2
    · exact continuous_const.add (continuous_norm.pow 2)
    · intro v
      change 1 + ‖v‖^2 ≠ 0
      positivity
  have hi : Integrable (fun v => ‖domainFourierIndicator Ω v‖^2 * frameWeight e v)
      (angularFrequencyMeasure d) := by
    apply (integrable_domainFourierIndicator_sq hs hf).mul_bdd (c := 1)
      hc.aestronglyMeasurable
    filter_upwards with v
    rw [Real.norm_of_nonneg (frameWeight_bounds he v).1]
    exact (frameWeight_bounds he v).2
  let C := rotationEnergyConstant16 / 5 * scale d ^ 22 * L
  have hC : 0 ≤ C := by
    have h := rotationEnergyConstant16_nonneg
    unfold C
    positivity
  have hW := (radialWeylDensity_pos (by omega : 0 < d)).le
  refine (lintegral_mono (rotationEnergy16_at_shift hd hL Ω e)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul (C * radialWeylDensity d))
    (ae_of_all _ fun v => mul_nonneg (mul_nonneg hC hW)
      (mul_nonneg (sq_nonneg _) (frameWeight_bounds he v).1)),integral_const_mul,mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left hframe hC).trans_eq (by unfold C; ring)


/-- Individual matrix entry before pair restrictions. -/
def rotationKernel16 (e : Fin L → Fin d) (Ω : Set (Ambient d))
    (i j : Option (RotationIndex16 d L)) (ξ η : Ambient d) : ℂ :=
  (↑(√(envelope16 (coordinateAverage16 e) ξ * envelope16 (coordinateAverage16 e) η)) : ℂ) *
    (rotationDelta16 e ξ η i j : ℂ) * domainFourierIndicator Ω (ξ-η)

theorem rotationKernel16_norm (e : Fin L → Fin d) (Ω : Set (Ambient d)) (ξ v : Ambient d) :
    (∑ i : Fin L, ∑ j, ‖rotationKernel16 e Ω (some (firstSlot16 d i)) j ξ (ξ-v)‖^2) =
      rotationEnergy16 e Ω ξ v := by
  simp only [rotationKernel16,rotationEnergy16,sub_sub_self,norm_mul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (mul_nonneg (envelope16_nonneg _ _) (envelope16_nonneg _ _)),
    ← Finset.sum_mul,← Finset.mul_sum]

end HighDimPolya.Quantitative
end
end
