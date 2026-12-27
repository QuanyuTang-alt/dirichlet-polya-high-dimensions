/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.ProjectedFourier

/-! # Segment formula for the difference of a one-variable mask -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {Ω : Set (Ambient d)}
open scoped ComplexConjugate SchwartzMap

def segmentMeasure16 : Measure (ℝ × ℝ) := (volume.restrict (Ioc (0:ℝ) 1)).prod volume

instance : SFinite segmentMeasure16 := by unfold segmentMeasure16;infer_instance

def segmentWeight16 (φ : 𝓢(ℝ,ℂ)) (z : ℝ × ℝ) :=
  -Complex.I * lineAngularFourierCoefficient φ z.2

def segmentPhase16 (z : ℝ × ℝ) (x y : ℝ) :=
  Complex.exp ((z.2*(z.1*x+(1-z.1)*y):ℝ) * Complex.I)

lemma segmentPhase16_norm (z : ℝ × ℝ) (x y : ℝ) : ‖segmentPhase16 z x y‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma segmentWeight16_integrable (φ : 𝓢(ℝ,ℂ)) : Integrable (segmentWeight16 φ) segmentMeasure16 :=
  (integrableOn_const (by simp : volume (Ioc (0:ℝ) 1) ≠ ⊤) (C := -Complex.I)).mul_prod
    (lineAngularFourierCoefficient_integrable φ)

def segmentCost16 (φ : 𝓢(ℝ,ℂ)) := ∫ τ, ‖lineAngularFourierCoefficient φ τ‖

lemma segmentCost16_nonneg (φ : 𝓢(ℝ,ℂ)) : 0 ≤ segmentCost16 φ :=
  integral_nonneg fun _ => norm_nonneg _

lemma segmentWeight16_norm_integral (φ : 𝓢(ℝ,ℂ)) :
    (∫ z, ‖segmentWeight16 φ z‖ ∂segmentMeasure16) = segmentCost16 φ := by
  simp only [segmentMeasure16,segmentWeight16,norm_mul]
  rw [integral_prod_mul (fun _ : ℝ => ‖-Complex.I‖) (fun τ => ‖lineAngularFourierCoefficient φ τ‖)]
  simp [Measure.real,segmentCost16]

lemma segment_fourier_integral (φ : 𝓢(ℝ,ℂ)) (x y : ℝ) :
    (∫ z, segmentWeight16 φ z * segmentPhase16 z x y ∂segmentMeasure16) =
      -Complex.I * ∫ t in (0:ℝ)..1, φ (t*x+(1-t)*y) := by
  have hi := (segmentWeight16_integrable φ).mul_bdd (c := 1)
    (show Continuous (fun z => segmentPhase16 z x y) by unfold segmentPhase16;fun_prop).aestronglyMeasurable
    (ae_of_all _ (fun z => (segmentPhase16_norm z x y).le))
  rw [segmentMeasure16,integral_prod _ hi,intervalIntegral.integral_of_le zero_le_one,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  dsimp only [segmentWeight16,segmentPhase16]
  rw [← lineFourierSynthesis_angularFourierCoefficient φ,lineFourierSynthesis]
  simp only [mul_assoc,integral_const_mul]

lemma segment_ftc16 {θ : ℝ → ℂ} {φ : 𝓢(ℝ,ℂ)} (hd : ∀ s, HasDerivAt θ (φ s) s)
    (x y : ℝ) :
    θ x - θ y = (∫ t in (0:ℝ)..1, φ (t*x+(1-t)*y)) * ((x-y:ℝ):ℂ) := by
  have hi : Continuous (fun t : ℝ => φ (t*x+(1-t)*y) * ((x-y:ℝ):ℂ)) := by fun_prop
  have hh (t : ℝ) : HasDerivAt (fun t => θ (t*x+(1-t)*y))
      (φ (t*x+(1-t)*y) * ((x-y:ℝ):ℂ)) t := by
    have hc : HasDerivAt (fun t => t*x+(1-t)*y) (x-y) t := by
      convert! ((hasDerivAt_id' t).mul_const x).add
        (((hasDerivAt_id' t).const_sub 1).mul_const y) using 1
      ring
    simpa [Function.comp_def,Complex.real_smul,mul_comm] using (hd _).scomp t hc
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hh t)
    (hi.intervalIntegrable 0 1)
  simpa [intervalIntegral.integral_mul_const] using he.symm

lemma FourierGradient16.segment {r r' : SignedPositionData d} {e : Ambient d}
    (h : FourierGradient16 r r' e) {θ : ℝ → ℂ} {φ : 𝓢(ℝ,ℂ)}
    (hd : ∀ s, HasDerivAt θ (φ s) s) (ξ η : Ambient d) :
    (θ ⟪e,ξ⟫_ℝ - θ ⟪e,η⟫_ℝ) * angularFourier (fun x => (r.value x:ℂ)) (ξ-η) =
      (∫ z, segmentWeight16 φ z * segmentPhase16 z ⟪e,ξ⟫_ℝ ⟪e,η⟫_ℝ ∂segmentMeasure16) *
        angularFourier (fun x => (r'.value x:ℂ)) (ξ-η) := by
  rw [segment_fourier_integral,segment_ftc16 hd,h,inner_sub_right]
  generalize (∫ t in (0:ℝ)..1, φ (t*⟪e,ξ⟫_ℝ+(1-t)*⟪e,η⟫_ℝ)) = a
  linear_combination a * ((⟪e,ξ⟫_ℝ - ⟪e,η⟫_ℝ:ℝ):ℂ) *
    angularFourier (fun x => (r.value x:ℂ)) (ξ-η) * Complex.I_sq

end HighDimPolya.Quantitative
end
end
