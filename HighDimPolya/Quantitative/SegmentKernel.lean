/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.Segment

/-! # Duhamel formula for a signed Fourier product -/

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
local notation "ν₂" => Measure.prod (angularFrequencyMeasure d) (angularFrequencyMeasure d)

def phaseMask16 (e : Ambient d) (t : ℝ) : EndpointUnitMask d where
  weight ξ := Complex.exp ((t*⟪e,ξ⟫_ℝ:ℝ)*Complex.I)
  measurable_weight := by fun_prop
  norm_le_one _ := (Complex.norm_exp_ofReal_mul_I _).le

lemma phaseMask16_segment (e ξ η : Ambient d) (z : ℝ × ℝ) :
    (phaseMask16 e (z.2*z.1)).weight ξ * (phaseMask16 e (z.2*(1-z.1))).weight η =
      segmentPhase16 z ⟪e,ξ⟫_ℝ ⟪e,η⟫_ℝ := by
  dsimp only [phaseMask16,segmentPhase16]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

def pairKernel16 (r : SignedPositionData d) (g f u v : F₂) (p : Ambient d × Ambient d) :=
  conj (g p.1*v p.1)*(f p.2*u p.2)*angularFourier (fun x => (r.value x:ℂ)) (p.1-p.2)

lemma pairKernel16_integrable (r : SignedPositionData d) (g f u v : F₂) :
    Integrable (pairKernel16 r g f u v) ν₂ := r.fourierProduct_double_kernel_integrable g f u v

lemma pairKernel16_masked (r : SignedPositionData d) (A B : EndpointUnitMask d) (g f u v : F₂) :
    pairKernel16 r (A.conjugate.multiplier g) (B.multiplier f) u v =ᵐ[ν₂]
      fun p => A.weight p.1 * B.weight p.2 * pairKernel16 r g f u v p := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (A.conjugate.multiplier_actual g),
    Measure.quasiMeasurePreserving_snd.ae (B.multiplier_actual f)] with p hp hq
  simp only [pairKernel16,hp,hq]
  simp only [EndpointUnitMask.conjugate,map_mul,starRingEnd_self_apply]
  ring

def weightedCommutator16 (r : SignedPositionData d) (A : EndpointUnitMask d)
    (g f : F₂) : F₂ →L[ℂ] F₂ :=
  r.fourierProduct (A.conjugate.multiplier g) f - r.fourierProduct g (A.multiplier f)

lemma weightedCommutator16_eq (r : SignedPositionData d) (A : EndpointUnitMask d) (g f : F₂) :
    weightedCommutator16 r A g f =
      A.multiplier * r.fourierProduct g f - r.fourierProduct g f * A.multiplier := by
  have hone (x : F₂) : (1 : F₂ →L[ℂ] F₂) x = x := rfl
  have ha := r.fourierProduct_endpoints A.conjugate .one g f
  have hb := r.fourierProduct_endpoints .one A g f
  simp only [EndpointUnitMask.multiplier_one,EndpointUnitMask.multiplier_conjugate,
    ContinuousLinearMap.adjoint_adjoint,hone,
    ContinuousLinearMap.adjoint_one] at ha hb
  rw [weightedCommutator16,EndpointUnitMask.multiplier_conjugate,ha,hb]
  rfl

lemma weightedCommutator16_inner (r : SignedPositionData d) (A : EndpointUnitMask d) (g f u v : F₂) :
    ⟪v,weightedCommutator16 r A g f u⟫_ℂ =
      ∫ p, (A.weight p.1 - A.weight p.2) * pairKernel16 r g f u v p ∂ν₂ := by
  have hone (x : F₂) : (1 : F₂ →L[ℂ] F₂) x = x := rfl
  have h₁ := pairKernel16_masked r A .one g f u v
  have h₂ := pairKernel16_masked r .one A g f u v
  simp only [EndpointUnitMask.multiplier_one,EndpointUnitMask.multiplier_conjugate,
    hone,ContinuousLinearMap.adjoint_one] at h₂
  simp only [EndpointUnitMask.multiplier_one,hone] at h₁
  rw [weightedCommutator16,sub_apply,inner_sub_right,
    r.fourierProduct_double_kernel,r.fourierProduct_double_kernel,← integral_sub
    (r.fourierProduct_double_kernel_integrable _ _ _ _) (r.fourierProduct_double_kernel_integrable _ _ _ _)]
  apply integral_congr_ae
  filter_upwards [h₁,h₂] with p h₁ h₂
  change pairKernel16 r _ _ u v p - pairKernel16 r _ _ u v p = _
  rw [h₁,h₂]
  simp [EndpointUnitMask.one,sub_mul]

def segmentProduct16 (r : SignedPositionData d) (e : Ambient d) (g f : F₂) (z : ℝ × ℝ) :
    F₂ →L[ℂ] F₂ :=
  r.fourierProduct ((phaseMask16 e (z.2*z.1)).conjugate.multiplier g)
    ((phaseMask16 e (z.2*(1-z.1))).multiplier f)

def segmentKernel16 (r : SignedPositionData d) (e : Ambient d) (φ : 𝓢(ℝ,ℂ)) (g f u v : F₂)
    (z : ℝ × ℝ) (p : Ambient d × Ambient d) :=
  segmentWeight16 φ z * segmentPhase16 z ⟪e,p.1⟫_ℝ ⟪e,p.2⟫_ℝ * pairKernel16 r g f u v p

lemma segmentProduct16_inner (r : SignedPositionData d) (e : Ambient d) (φ : 𝓢(ℝ,ℂ))
    (g f u v : F₂) (z : ℝ × ℝ) :
    segmentWeight16 φ z * ⟪v,segmentProduct16 r e g f z u⟫_ℂ =
      ∫ p, segmentKernel16 r e φ g f u v z p ∂ν₂ := by
  rw [segmentProduct16,r.fourierProduct_double_kernel,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [pairKernel16_masked r (phaseMask16 e (z.2*z.1))
    (phaseMask16 e (z.2*(1-z.1))) g f u v] with p hp
  change segmentWeight16 φ z * pairKernel16 r _ _ u v p = _
  rw [hp,phaseMask16_segment,segmentKernel16,mul_assoc]

lemma segmentKernel16_integrable (r : SignedPositionData d) (e : Ambient d) (φ : 𝓢(ℝ,ℂ))
    (g f u v : F₂) :
    Integrable (Function.uncurry (segmentKernel16 r e φ g f u v)) (segmentMeasure16.prod ν₂) := by
  have hi := (segmentWeight16_integrable φ).mul_prod (pairKernel16_integrable r g f u v)
  have hc : Continuous (fun p : (ℝ × ℝ) × (Ambient d × Ambient d) =>
      segmentPhase16 p.1 ⟪e,p.2.1⟫_ℝ ⟪e,p.2.2⟫_ℝ) := by unfold segmentPhase16;fun_prop
  refine (hi.mul_bdd (c := 1) hc.aestronglyMeasurable
    (ae_of_all _ (fun p => (segmentPhase16_norm _ _ _).le))).congr ?_
  exact ae_of_all _ fun p => by dsimp only [Function.uncurry,segmentKernel16];ring

theorem segmentProduct16_inner_integrable (r : SignedPositionData d) (e : Ambient d)
    (φ : 𝓢(ℝ,ℂ)) (g f u v : F₂) :
    Integrable (fun z => segmentWeight16 φ z * ⟪v,segmentProduct16 r e g f z u⟫_ℂ)
      segmentMeasure16 := by
  simp_rw [segmentProduct16_inner]
  exact (segmentKernel16_integrable r e φ g f u v).integral_prod_left

theorem FourierGradient16.commutator {r r' : SignedPositionData d} {e : Ambient d}
    (h : FourierGradient16 r r' e) {θ : ℝ → ℂ} {φ : 𝓢(ℝ,ℂ)}
    (hd : ∀ s, HasDerivAt θ (φ s) s) {A : EndpointUnitMask d}
    (hA : ∀ ξ, A.weight ξ = θ ⟪e,ξ⟫_ℝ) (g f u v : F₂) :
    ⟪v,weightedCommutator16 r A g f u⟫_ℂ =
      ∫ z, segmentWeight16 φ z * ⟪v,segmentProduct16 r' e g f z u⟫_ℂ ∂segmentMeasure16 := by
  rw [weightedCommutator16_inner]
  simp_rw [segmentProduct16_inner]
  rw [integral_integral_swap (segmentKernel16_integrable r' e φ g f u v)]
  apply integral_congr_ae
  refine ae_of_all _ (fun p => ?_)
  simp only [hA,segmentKernel16,integral_mul_const,pairKernel16]
  rw [mul_left_comm _ (conj _ * _),h.segment hd,mul_left_comm]

end HighDimPolya.Quantitative
end
end
