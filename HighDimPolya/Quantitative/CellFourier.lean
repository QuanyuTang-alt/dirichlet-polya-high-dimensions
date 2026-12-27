/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.TurnSum
public import HighDimPolya.Quantitative.GridSquares

/-! # The Fourier cost of scaled and translated cutoff derivatives -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {Ω : Set (Ambient d)}
open scoped ComplexConjugate SchwartzMap

open ContinuousLinearMap

open FourierTransform
open scoped ContDiff

lemma segmentFourier16 (φ : 𝓢(ℝ,ℂ)) (τ : ℝ) :
    lineAngularFourierCoefficient φ τ =
      (((2*π)⁻¹:ℝ):ℂ) * ∫ x, Complex.exp ((-τ*x:ℝ)*Complex.I) * φ x := by
  rw [lineAngularFourierCoefficient_apply,SchwartzMap.fourier_coe,Real.fourier_eq']
  refine congrArg (fun z : ℂ => (((2*π)⁻¹:ℝ):ℂ) * z) ?_
  apply integral_congr_ae
  refine ae_of_all _ (fun x => ?_)
  dsimp only
  rw [smul_eq_mul]
  have he : ⟪x,τ/(2*π)⟫_ℝ = τ/(2*π)*x := rfl
  rw [he,show -2 * π * (τ/(2*π)*x) = -τ*x by field_simp]

lemma segmentFourier16_affine (φ ψ : 𝓢(ℝ,ℂ)) {c : ℝ} (hc : 0 < c) (a : ℝ)
    (hψ : ∀ x, ψ x = c * φ ((x-a)*c)) (τ : ℝ) :
    lineAngularFourierCoefficient ψ τ =
      Complex.exp ((-τ*a:ℝ)*Complex.I) * lineAngularFourierCoefficient φ (τ*c⁻¹) := by
  let F := fun x : ℝ => Complex.exp ((-(τ*c⁻¹)*x:ℝ)*Complex.I) * φ x
  have he : (∫ x, F (x*c)) = (c⁻¹:ℝ) • ∫ x, F x := by
    rw [Measure.integral_comp_mul_right,abs_of_pos (inv_pos.mpr hc)]
  have hp (x : ℝ) : Complex.exp ((-τ*(x+a):ℝ)*Complex.I) * ψ (x+a) =
      (Complex.exp ((-τ*a:ℝ)*Complex.I) * (c:ℂ)) * F (x*c) := by
    have heq : -τ*(x+a) = -τ*a + (-(τ*c⁻¹)*(x*c)) := by field_simp; ring
    rw [hψ,add_sub_cancel_right,heq,Complex.ofReal_add,add_mul,Complex.exp_add]
    unfold F
    ring
  rw [segmentFourier16,segmentFourier16,
    ← integral_add_right_eq_self (fun x => Complex.exp ((-τ*x:ℝ)*Complex.I) * ψ x) a]
  simp_rw [hp]
  rw [integral_const_mul,he,Complex.real_smul,Complex.ofReal_inv c]
  change _ = _ * (_ * (∫ x, F x))
  have hn : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [← mul_assoc _ ((c:ℂ)⁻¹),mul_inv_cancel_right₀ hn]
  ring

lemma segmentCost16_affine (φ ψ : 𝓢(ℝ,ℂ)) {c : ℝ} (hc : 0 < c) (a : ℝ)
    (hψ : ∀ x, ψ x = c * φ ((x-a)*c)) :
    segmentCost16 ψ = c * segmentCost16 φ := by
  simp only [segmentCost16,segmentFourier16_affine φ ψ hc a hψ,norm_mul,
    Complex.norm_exp_ofReal_mul_I,one_mul]
  rw [Measure.integral_comp_mul_right (fun t => ‖lineAngularFourierCoefficient φ t‖),
    inv_inv,abs_of_pos hc,smul_eq_mul]

def complexGate16 (x : ℝ) := (gridGate16 x:ℂ)

lemma complexGate16_compact : HasCompactSupport complexGate16 :=
  gridGate16_compact.comp_left (g := Complex.ofReal) Complex.ofReal_zero

lemma complexGate16_smooth : ContDiff ℝ ∞ complexGate16 :=
  Complex.ofRealCLM.contDiff.comp gridGate16_smooth

def gridDerivative16 : 𝓢(ℝ,ℂ) :=
  complexGate16_compact.deriv.toSchwartzMap (contDiff_infty_iff_deriv.mp complexGate16_smooth).2

lemma complexGate16_deriv (x : ℝ) : HasDerivAt complexGate16 (gridDerivative16 x) x :=
  ((contDiff_infty_iff_deriv.mp complexGate16_smooth).1 x).hasDerivAt

lemma gateDerivative16_compact {c : ℝ} (hc : 0 < c) (a : ℝ) :
    HasCompactSupport (fun x => (c:ℂ) * gridDerivative16 ((x-a)*c)) := by
  have hp : HasCompactSupport (gridDerivative16 : ℝ → ℂ) := complexGate16_compact.deriv
  exact (hp.comp_homeomorph ((Homeomorph.subRight a).trans
    (Homeomorph.mulRight₀ c hc.ne'))).mul_left (f := fun _ => (c:ℂ))

def scaledGateDerivative16 {c : ℝ} (hc : 0 < c) (a : ℝ) : 𝓢(ℝ,ℂ) :=
  (gateDerivative16_compact hc a).toSchwartzMap
    (contDiff_const.mul (gridDerivative16.smooth'.comp
      ((contDiff_id.sub contDiff_const).mul contDiff_const)))

lemma scaledGateDerivative16_cost {c : ℝ} (hc : 0 < c) (a : ℝ) :
    segmentCost16 (scaledGateDerivative16 hc a) = c * segmentCost16 gridDerivative16 :=
  segmentCost16_affine gridDerivative16 _ hc a fun _ => rfl

variable {L m : ℕ} {h : ℝ}

lemma cellCut16_derivative (hh : 0 < h) (a : Cell16 L m) (x : ℝ) :
    HasDerivAt (fun y => (cellCut16 h a y:ℂ))
      (scaledGateDerivative16 (by positivity : 0 < 16 / h) (cellLeft16 h a) x) x := by
  have hh' := (((hasDerivAt_id' x).sub_const (cellLeft16 h a)).mul_const (16 / h))
  have hd := (complexGate16_deriv _).scomp x hh'
  simp only [Function.comp_def,one_mul,Complex.real_smul] at hd
  simp only [cellCut16,mul_div_assoc]
  exact hd

def cellMask16 (i : Fin d) (h : ℝ) (a : Cell16 L m) : EndpointUnitMask d where
  weight ξ := (cellCut16 h a (ξ i):ℂ)
  measurable_weight := (Complex.continuous_ofReal.comp ((cellCut16_continuous h a).comp
    (PiLp.continuous_apply 2 (fun _ => ℝ) i))).measurable
  norm_le_one ξ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cellCut16_mem _ _ _).1]
    exact (cellCut16_mem _ _ _).2

def cellCost16 := (2 + 16 * segmentCost16 gridDerivative16) * heatLossConstant16

lemma cellCost16_pos : 0 < cellCost16 :=
  mul_pos (add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (by norm_num)
    (segmentCost16_nonneg gridDerivative16))) heatLossConstant16_pos

theorem cellMask16_trace (hd : 0 < d) (hs : MeasurableSet Ω)
    (hp : 0 < volume Ω) (hf : volume Ω < ⊤) (hh : 0 < h) (hh' : h ≤ 1)
    (i : Fin d) (a : Cell16 L m) (g f : Lp ℂ 2 (angularFrequencyMeasure d)) :
    extendedTraceNorm (weightedCommutator16 (domainPositionData hs hf) (cellMask16 i h a) g f) ≤
      ENNReal.ofReal (cellCost16 * h⁻¹ * (quantumHeatScale Ω / radialWeylDensity d) * ‖g‖ * ‖f‖) := by
  have ha (ξ : Ambient d) : (cellMask16 i h a).weight ξ =
      (cellCut16 h a ⟪axis16 i,ξ⟫_ℝ:ℂ) := by rw [axis16_inner];rfl
  apply (weightedCommutator16_single hd hs hp hf (axis16_norm i)
    (cellCut16_derivative hh a) ha g f).trans
  apply ENNReal.ofReal_le_ofReal
  have hc := heatLossConstant16_pos
  have hq := quantumHeatScale_pos hd hs hp hf
  have hw := radialWeylDensity_pos hd
  gcongr
  rw [singleCost16,scaledGateDerivative16_cost,cellCost16,mul_right_comm _ heatLossConstant16]
  apply mul_le_mul_of_nonneg_right _ hc.le
  rw [div_eq_mul_inv]
  linarith only [(one_le_inv₀ hh).mpr hh']

end HighDimPolya.Quantitative
end
end
