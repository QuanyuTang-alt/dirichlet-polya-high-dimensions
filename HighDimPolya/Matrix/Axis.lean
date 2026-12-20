/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Matrix.Averaging
import Mathlib.Tactic

/-! # Axis averages and translated mask estimates -/

/-! ## Matrix Average Axis -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m) {Ω : Set (Ambient d)}
  [IsFiniteMeasure (volume.restrict Ω)] (hs : MeasurableSet Ω)
  {l : ℝ} (hl : 0<l) (γ : ℝ) (hg : |γ| * (1+4/l)≤1/2)
  (width : Fin d → ℝ) (hw : ∀ i,0<width i)
  (hr : AdmissibleFrozenShift {D.j} width D.r)
  (J : ℕ) (hJ : width D.j = sourceYShiftWidth J)

include hw hr hJ in
theorem matrixRelativeCountAverage_axis (a : ℝ) (f : Ambient d → ℝ)
    (hf : ∀ r∈allowedFrequencyShifts width,
      let q := physicalQuantumSymbol D.E D.t D.R D.hscale D.e D.he r hl γ hg
      f r = (q.mask D.b D.hb D.hb_bound).unitRelative Ω D.R D.radius_ne_zero D.e a) :
    axisAverage D.j D.σ (width D.j) f D.r =
      D.matrixRelativeCountAverage hs hl (pairedCoordinateDensity (sourceYShiftWidth J)) a γ
        (-(1/2000)) (1/2000) := by
  let φ := pairedCoordinateDensity (width D.j)
  have hzero (x : ℝ) (hx : φ x≠0) : |x|<1/2000 := by
    have hp := pairedCoordinateDensity_support (hw D.j) hx
    have hw' := sourceYShiftWidth_le_default J
    rw [hJ] at hp
    linarith
  change (∫ x,φ x*f (D.translatedPoint x)) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-(1/2000:ℝ)) (1/2000))
    (f := fun x => φ x*f (D.translatedPoint x)) (by
      intro x hx
      have he : φ x=0 := by_contra fun h => hx (abs_le.mp (hzero x h).le)
      rw [he,zero_mul])]
  rw [← hJ]
  apply integral_congr_ae
  filter_upwards with x
  change φ x*f (D.translatedPoint x) = φ x*D.matrixRelativeValue hs hl γ a x
  by_cases hφ : φ x=0
  · rw [hφ,zero_mul,zero_mul]
  have ha := (pairedCoordinateDensity_support (hw D.j) hφ).le.trans (half_le_self (hw D.j).le)
  have ht : D.translatedPoint x∈allowedFrequencyShifts width :=
    hr.single_insert D.j D.hσ width ha
  exact congrArg (φ x*·) ((hf _ ht).trans
    (D.matrixRelativeValue_eq hs hl γ hg a x ((hzero x hφ).trans (by norm_num))).symm)

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Exact probability identity for the two-endpoint mask error

The matrices, both endpoint weights and the finite squared-mask difference
remain in the integrand. No integrability or small-error estimate is assumed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false

namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)

def matrixMaskTranslationError {ι : Type*} (s : Finset ι)
    (u : ι → Ambient d → ℝ) (l : ℝ) (γ z : ℂ) (v ξ : Ambient d) : ℝ :=
  (D.weight z (ξ+v)+D.weight z ξ)^12*
    (‖D.correctedMatrix l γ z (ξ+v)‖*‖D.correctedMatrix l γ z ξ‖*
      (∑ i ∈ s,(u i (ξ+v)^2-u i ξ^2)^2))

lemma matrixMaskTranslationError_nonneg {ι : Type*} (s : Finset ι)
    (u : ι → Ambient d → ℝ) (l : ℝ) (γ z : ℂ) (v ξ : Ambient d) :
    0≤D.matrixMaskTranslationError s u l γ z v ξ := by
  unfold matrixMaskTranslationError
  positivity

lemma matrixMaskTranslationError_measurable {ι : Type*} (s : Finset ι)
    (u : ι → Ambient d → ℝ) (hu : ∀ i,Measurable (u i))
    (l : ℝ) (γ z : ℂ) :
    Measurable (fun p : Ambient d × Ambient d =>
      D.matrixMaskTranslationError s u l γ z p.1 p.2) := by
  let a : Ambient d × Ambient d → Ambient d := fun p => p.2+p.1
  have ha : Measurable a := measurable_snd.add measurable_fst
  have hW := (((D.measurable_weight z).comp ha).add
    ((D.measurable_weight z).comp measurable_snd)).pow_const 12
  have hM := ((D.measurable_correctedMatrix l γ z).comp ha).norm.mul
    ((D.measurable_correctedMatrix l γ z).comp measurable_snd).norm
  have hU : Measurable (fun p : Ambient d × Ambient d =>
      ∑ i ∈ s,(u i (a p)^2-u i p.2^2)^2) :=
    Finset.measurable_sum s fun i _ =>
      ((((hu i).comp ha).pow_const 2).sub
        (((hu i).comp measurable_snd).pow_const 2)).pow_const 2
  exact hW.mul (hM.mul hU)

set_option maxHeartbeats 1000000 in
/-- Exact change to the Fourier-intensity probability measure,
including the original volume factor. Both endpoint matrices are retained. -/
theorem matrixMaskKernelError_probability {ι : Type*} (s : Finset ι)
    (u : ι → Ambient d → ℝ) (hu : ∀ i,Measurable (u i))
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0<volume Ω)
    (hf : volume Ω<⊤) (l : ℝ) (γ z : ℂ) :
    D.matrixMaskKernelError s u Ω l γ z=
      volume Ω*(∫⁻ v,∫⁻ ξ,
        ENNReal.ofReal (D.matrixMaskTranslationError s u l γ z v ξ)
        ∂angularFrequencyMeasure d ∂fourierIntensityMeasure Ω) := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let G := fun v ξ : Ambient d =>
    ENNReal.ofReal (D.matrixMaskTranslationError s u l γ z v ξ)
  have hm : Measurable (fun p : Ambient d × Ambient d => G p.1 p.2) :=
    (D.matrixMaskTranslationError_measurable s u hu l γ z).ennreal_ofReal
  have hprod : D.matrixMaskKernelError s u Ω l γ z=
      ∫⁻ ξ,∫⁻ η,ENNReal.ofReal
        ((D.weight z ξ+D.weight z η)^12*
          (‖D.correctedMatrix l γ z ξ‖*‖D.correctedMatrix l γ z η‖*
            (∑ i ∈ s,(u i ξ^2-u i η^2)^2))*
              ‖domainFourierIndicator Ω (ξ-η)‖^2)
        ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d := by
    unfold matrixMaskKernelError
    apply lintegral_prod
    have hW := (((D.measurable_weight z).comp measurable_fst).add
      ((D.measurable_weight z).comp measurable_snd)).pow_const 12
    have hM := ((D.measurable_correctedMatrix l γ z).comp measurable_fst).norm.mul
      ((D.measurable_correctedMatrix l γ z).comp measurable_snd).norm
    have hU : Measurable (fun p : Ambient d × Ambient d =>
        ∑ i ∈ s,(u i p.1^2-u i p.2^2)^2) :=
      Finset.measurable_sum s fun i _ =>
        ((((hu i).comp measurable_fst).pow_const 2).sub
          (((hu i).comp measurable_snd).pow_const 2)).pow_const 2
    have hI := ((domainFourierIndicator_continuous hs hf).measurable.comp
      (measurable_fst.sub measurable_snd)).norm.pow_const 2
    exact ((hW.mul (hM.mul hU)).mul hI).ennreal_ofReal.aemeasurable
  have ht (ξ : Ambient d) :
      (∫⁻ η,ENNReal.ofReal
        ((D.weight z ξ+D.weight z η)^12*
          (‖D.correctedMatrix l γ z ξ‖*‖D.correctedMatrix l γ z η‖*
            (∑ i ∈ s,(u i ξ^2-u i η^2)^2))*
              ‖domainFourierIndicator Ω (ξ-η)‖^2) ∂angularFrequencyMeasure d)=
      ∫⁻ v,G v ξ*ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2)
        ∂angularFrequencyMeasure d := by
    rw [← lintegral_add_left_eq_self (μ := angularFrequencyMeasure d) _ ξ]
    apply lintegral_congr
    intro v
    rw [show ξ-(ξ+v)=-v by abel,domainFourierIndicator_norm_neg,
      ENNReal.ofReal_mul (by positivity :
        0≤(D.weight z ξ+D.weight z (ξ+v))^12*
          (‖D.correctedMatrix l γ z ξ‖*‖D.correctedMatrix l γ z (ξ+v)‖*
            (∑ i ∈ s,(u i ξ^2-u i (ξ+v)^2)^2)))]
    congr 1
    unfold G matrixMaskTranslationError
    rw [add_comm (D.weight z ξ),mul_comm ‖D.correctedMatrix l γ z ξ‖]
    congr 3
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hprod]
  simp_rw [ht]
  rw [lintegral_lintegral_swap]
  · have he : (∫⁻ v,∫⁻ ξ,G v ξ*ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2)
        ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d)=
        ∫⁻ v,ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2)*
          (∫⁻ ξ,G v ξ ∂angularFrequencyMeasure d) ∂angularFrequencyMeasure d := by
      apply lintegral_congr
      intro v
      rw [lintegral_mul_const',mul_comm]
      exact ENNReal.ofReal_ne_top
    rw [he]
    exact (lintegral_fourierIntensityMeasure hs hp hf _ hm.lintegral_prod_right').symm
  · exact (hm.comp measurable_swap |>.mul
      (((domainFourierIndicator_continuous hs hf).norm.pow 2).measurable.comp measurable_snd
        |>.ennreal_ofReal)).aemeasurable

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Squared masks depending on the retained lift coordinates

The finite derivative constants may depend on the refinement. The displacement
cost is the norm of the retained projection, not the full momentum norm.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real NNReal ENNReal InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false

lemma square_mask_difference_bound {X : Type*} [NormedAddCommGroup X]
    {u : X → ℝ} {C : ℝ≥0} (hu : LipschitzWith C u)
    (hb : ∀ x,|u x|≤1) (x y : X) :
    (u x^2-u y^2)^2≤(2*(C:ℝ))^2*‖x-y‖^2 := by
  have hxy := hu.norm_sub_le x y
  rw [Real.norm_eq_abs] at hxy
  have hs : |u x+u y|≤2 := (abs_add_le _ _).trans (by linarith [hb x,hb y])
  have he : |u x^2-u y^2|≤2*(C:ℝ)*‖x-y‖ := by
    rw [show u x^2-u y^2=(u x-u y)*(u x+u y) by ring,abs_mul]
    have hh := mul_le_mul hxy hs (abs_nonneg _) (by positivity : 0≤(C:ℝ)*‖x-y‖)
    exact hh.trans_eq (by ring)
  have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
  simpa only [sq_abs,mul_pow,mul_assoc] using hh

set_option maxHeartbeats 600000 in
/-- The finite mean-value estimate for bounded smooth masks. All Lipschitz
bounds are deduced from the derivatives of the masks. -/
theorem finite_squared_masks_derivative_bound {ι X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (s : Finset ι) (u : ι → X → ℝ) (C : ι → ℝ≥0)
    (hu : ∀ i,Differentiable ℝ (u i)) (hb : ∀ i x,|u i x|≤1)
    (hC : ∀ i x,‖fderiv ℝ (u i) x‖₊≤C i) (x y : X) :
    (∑ i ∈ s,(u i x^2-u i y^2)^2)≤
      (∑ i ∈ s,(2*(C i:ℝ))^2)*‖x-y‖^2 := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  exact square_mask_difference_bound
    (lipschitzWith_of_nnNorm_fderiv_le (hu i) (hC i)) (hb i) x y

set_option maxHeartbeats 600000 in
/-- Evaluate the masks in the K lifted coordinates of the primary frame.
The displacement has zero component in the active y coordinate. -/
theorem primary_lift_squared_masks_difference {n J K : ℕ} {ι : Type*}
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (s : Finset ι) (u : ι → Ambient K → ℝ) (C : ι → ℝ≥0)
    (hu : ∀ i,Differentiable ℝ (u i)) (hb : ∀ i x,|u i x|≤1)
    (hC : ∀ i x,‖fderiv ℝ (u i) x‖₊≤C i)
    (ξ v : Ambient (n+((J+1)+K))) :
    (∑ i ∈ s,(u i (primarySupportFrame e he (ξ+v)).1.1^2-
      u i (primarySupportFrame e he ξ).1.1^2)^2)≤
        (∑ i ∈ s,(2*(C i:ℝ))^2)*‖(primarySupportFrame e he v).1.1‖^2 := by
  have hh := finite_squared_masks_derivative_bound s u C hu hb hC
    (primarySupportFrame e he (ξ+v)).1.1 (primarySupportFrame e he ξ).1.1
  simpa only [map_add,Prod.fst_add,add_sub_cancel_left] using hh

namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)

/-- Separating the two endpoint weights retains the matrix norm at each
endpoint. The numerical constant does not depend on the masks. -/
lemma two_endpoint_weighted_matrix_product (l : ℝ) (γ z : ℂ) (ξ η : Ambient d) :
    (D.weight z ξ+D.weight z η)^12*
      (‖D.correctedMatrix l γ z ξ‖*‖D.correctedMatrix l γ z η‖)≤
        2^12*(D.weight z ξ^12*‖D.correctedMatrix l γ z ξ‖)*
          (D.weight z η^12*‖D.correctedMatrix l γ z η‖) := by
  have hx := D.weight_one_le z ξ
  have hy := D.weight_one_le z η
  have ha : 0≤D.weight z ξ := by linarith
  have hb : 0≤D.weight z η := by linarith
  have hs : D.weight z ξ+D.weight z η≤2*(D.weight z ξ*D.weight z η) := by
    nlinarith only [hx,hy,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  have hp := pow_le_pow_left₀ (add_nonneg ha hb) hs 12
  have hh := mul_le_mul_of_nonneg_right hp
    (mul_nonneg (norm_nonneg (D.correctedMatrix l γ z ξ))
      (norm_nonneg (D.correctedMatrix l γ z η)))
  convert hh using 1; (simp only [mul_pow]); ring

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Uniform weighted matrix endpoint envelope in the upper strip

This is the manuscript’s m=13 majorant step. The clipped profile is compared
to its actual real translation, without replacing the matrix operator.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false

def primaryEndpointExponent (t : ℝ) : ℝ := 12+52/profileRatio t

lemma primaryEndpointExponent_pos (t : ℝ) : 0<primaryEndpointExponent t := by
  unfold primaryEndpointExponent
  positivity [profileRatio_pos t]

def primaryEndpointEnvelopeConstant (t : ℝ) (γ : ℂ) : ℝ :=
  (2^11*(4*Real.exp 8*(1+‖γ‖)))*
    (liftedEnvelopeConstant t+liftedEnvelopeConstant t^13)

lemma primaryEndpointEnvelopeConstant_pos (t : ℝ) (γ : ℂ) :
    0<primaryEndpointEnvelopeConstant t γ := by
  unfold primaryEndpointEnvelopeConstant
  positivity [liftedEnvelopeConstant_pos t]

set_option maxHeartbeats 700000 in
lemma liftedProfile_weighted_common_thirteen (t : ℝ) (B : {b : ℝ // 0<b})
    (hB : (1:ℝ)/2≤B.val) (s : ℝ) {M k : ℕ} (hM : M≤12)
    (hk : 1≤k) (hk' : k≤13) :
    (1+B.val)^M*liftedProfile t B s^k≤
      liftedEnvelopeConstant t^k*Real.exp (primaryEndpointExponent t*B.val)*
        fixedPowerShell 13 s := by
  have hq := liftedProfile_weighted_power_shell t B hB s M 0 hk
  simp only [pow_zero,mul_one,zero_add] at hq
  have he : ((M:ℝ)+4*(k:ℝ)/profileRatio t)≤primaryEndpointExponent t := by
    have hMR : (M:ℝ)≤12 := by exact_mod_cast hM
    have hkR : (k:ℝ)≤13 := by exact_mod_cast hk'
    unfold primaryEndpointExponent
    have hh := div_le_div_of_nonneg_right
      (show 4*(k:ℝ)≤52 by linarith only [hkR]) (profileRatio_pos t).le
    linarith only [hh,hMR]
  have hpow : fixedPowerShell k s≤fixedPowerShell 13 s := by
    unfold fixedPowerShell
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith [abs_nonneg s] : 1≤1+|s|) hk')
      (Real.exp_pos _).le
  have hex := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right he B.property.le))
    (pow_nonneg (liftedEnvelopeConstant_pos t).le k)
  exact hq.trans (mul_le_mul hex hpow (fixedPowerShell_pos k s).le
    (mul_nonneg (pow_nonneg (liftedEnvelopeConstant_pos t).le k) (Real.exp_pos _).le))

namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)

set_option maxHeartbeats 700000 in
/-- The rank-one corrected matrix has norm bounded by the actual
real translated profile, uniformly in the upper strip and complex gamma. -/
lemma correctedMatrix_source_realProfile_bound (hR : D.R≠0)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (hu : 0≤z.im) (ξ : Ambient d) :
    ‖D.correctedMatrix l γ z ξ‖≤
      (4*Real.exp 8*(1+‖γ‖))*D.realProfile z ξ := by
  by_cases hb : D.b ξ=0
  · have hm : D.correctedMatrix l γ z ξ=0 := by
      simp [correctedMatrix,correctedExtension,correctedRaw,hb]
    rw [hm,norm_zero]
    exact mul_nonneg (by positivity)
      (liftedTrialSymbol_pos D.E D.t D.R D.e (D.realTranslation z) ξ).le
  · have hs := (D.profile_source_sector hb hz hu).1
    have hq := correctedProfile_norm_le hl (D.B ξ) γ
      (D.profile_re_pos hb hz.1.le hz.2.le).le
    have hb' : |D.b ξ|^2≤1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (D.hb_bound ξ) 2
    rw [D.correctedMatrix_norm hR,correctedExtension,primaryClip_eq hz,correctedRaw,
      norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    have hh := mul_le_mul hb' hq (norm_nonneg _) zero_le_one
    simp only [one_mul] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left hs (by positivity : 0≤1+‖γ‖)).trans_eq
      (by ring))

set_option maxHeartbeats 800000 in
/-- Source thirteen-power endpoint majorant for F0^12 times the full
Frobenius norm. Its constant is independent of domain, dimension, primary
label, frame and the real/complex parameters in the allowed strip. -/
theorem weightedMatrix_endpoint_envelope (hR : D.R≠0)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (hu : 0≤z.im) (ξ : Ambient d) :
    D.weight z ξ^12*‖D.correctedMatrix l γ z ξ‖≤
      primaryEndpointEnvelopeConstant D.t γ*
        Real.exp (primaryEndpointExponent D.t*(D.B ξ).val)*
          fixedPowerShell 13 (‖ξ+D.realTranslation z‖^2-D.E) := by
  let B := D.B ξ
  let q := D.realProfile z ξ
  let s := ‖ξ+D.realTranslation z‖^2-D.E
  let A := primaryEndpointExponent D.t
  let L := liftedEnvelopeConstant D.t
  let C := 4*Real.exp 8*(1+‖γ‖)
  let H := Real.exp (A*B.val)*fixedPowerShell 13 s
  have hq : 0<q := liftedTrialSymbol_pos _ _ _ _ _ _
  have hB : (1:ℝ)/2≤B.val := gradientLiftWeight_half_le _ _ _
  have hC : 0≤C := by dsimp [C]; positivity
  have hx : 0≤(1+B.val)*q := by positivity
  have hw : D.weight z ξ^12≤2^11*(1+((1+B.val)*q)^12) := by
    have hh := add_pow_le (by norm_num : (0:ℝ)≤1) hx 12
    simpa only [weight,B,q,pow_one,one_pow] using hh
  have hm := mul_le_mul hw (D.correctedMatrix_source_realProfile_bound hR hl γ hz hu ξ)
    (norm_nonneg _) (by positivity : 0≤2^11*(1+((1+B.val)*q)^12))
  have h₁ : q≤L*H := by
    have hh := liftedProfile_weighted_common_thirteen D.t B hB s
      (M := 0) (k := 1) (by norm_num) (by norm_num) (by norm_num)
    simpa only [realProfile,liftedTrialSymbol,q,B,s,L,H,A,PrimaryProfileData.B,
      pow_zero,pow_one,one_mul,mul_assoc] using! hh
  have h₁₃ : (1+B.val)^12*q^13≤L^13*H := by
    have hh := liftedProfile_weighted_common_thirteen D.t B hB s
      (M := 12) (k := 13) (by norm_num) (by norm_num) (by norm_num)
    simpa only [realProfile,liftedTrialSymbol,q,B,s,L,H,A,PrimaryProfileData.B,mul_assoc] using! hh
  have hh := mul_le_mul_of_nonneg_left (add_le_add h₁ h₁₃)
    (show 0≤2^11*C by positivity)
  have hm' : D.weight z ξ^12*‖D.correctedMatrix l γ z ξ‖≤
      (2^11*C)*(q+(1+B.val)^12*q^13) := by
    convert hm using 1; (rw [mul_pow]); dsimp only [C,q]; ring
  exact hm'.trans (hh.trans_eq (by
    dsimp only [primaryEndpointEnvelopeConstant,C,L,H,A,B,s]
    ring))

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Gaussian decay of the weighted matrix endpoint correlation

Both corrected matrices and both uncut F0 weights are kept. The midpoint
estimate and retained radial integration prove the bound from geometry.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false

def primaryEndpointMidpointConstant (t : ℝ) (γ : ℂ) : ℝ :=
  primaryEndpointEnvelopeConstant t γ^2*fixedPowerMidpointConstant 13*
    retainedFixedPowerMassConstant (2*primaryEndpointExponent t) 26

lemma primaryEndpointMidpointConstant_nonneg (t : ℝ) (γ : ℂ) :
    0≤primaryEndpointMidpointConstant t γ :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (fixedPowerMidpointConstant_pos _).le)
    (retainedFixedPowerMassConstant_nonneg _ _)

namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)

def weightedMatrixEndpointProduct (l : ℝ) (γ z : ℂ) (v ξ : Ambient d) : ℝ :=
  (D.weight z (ξ+v)^12*‖D.correctedMatrix l γ z (ξ+v)‖)*
    (D.weight z ξ^12*‖D.correctedMatrix l γ z ξ‖)

lemma weightedMatrixEndpointProduct_nonneg (l : ℝ) (γ z : ℂ) (v ξ : Ambient d) :
    0≤D.weightedMatrixEndpointProduct l γ z v ξ := by
  unfold weightedMatrixEndpointProduct
  positivity

lemma weightedMatrixEndpointProduct_measurable (l : ℝ) (γ z : ℂ) (v : Ambient d) :
    Measurable (D.weightedMatrixEndpointProduct l γ z v) :=
  ((((D.measurable_weight z).comp (measurable_id.add measurable_const)).pow_const 12).mul
    ((D.measurable_correctedMatrix l γ z).comp
      (measurable_id.add measurable_const)).norm).mul
        (((D.measurable_weight z).pow_const 12).mul
          (D.measurable_correctedMatrix l γ z).norm)

set_option maxHeartbeats 1500000 in
/-- Two-endpoint correlation at E=d/2. Every analytic estimate is
proved from the numerical scale and retained-translation conditions. -/
theorem weightedMatrixEndpointProduct_gaussian (hK : 1≤K)
    (hE : D.E=(d:ℝ)/2) (hR : D.R^2=(K:ℝ)/2)
    (hscale : 16*primaryEndpointExponent D.t≤(K:ℝ))
    (hdim : 4*K*(K+2)≤d) {l : ℝ} (hl : 0<l) (γ : ℂ)
    {z : ℂ} (hz : z∈primaryStrip m) (hu : 0≤z.im)
    (hr : (∑ j : Fin K,⟪D.realTranslation z,coordinate (D.e j)⟫_ℝ^2)≤1/(K:ℝ))
    (v : Ambient d) :
    Integrable (D.weightedMatrixEndpointProduct l γ z v) (angularFrequencyMeasure d) ∧
    (∫ ξ,D.weightedMatrixEndpointProduct l γ z v ξ ∂angularFrequencyMeasure d)≤
      radialWeylDensity d*primaryEndpointMidpointConstant D.t γ*
        Real.exp (-‖v‖^2/16) := by
  let A := primaryEndpointExponent D.t
  let C := primaryEndpointEnvelopeConstant D.t γ
  let S := ∑ j : Fin K,⟪v,coordinate (D.e j)⟫_ℝ^2
  let c := C^2*fixedPowerMidpointConstant 13*Real.exp (A*S/(2*(K:ℝ)))
  let F := fun x : Ambient d => Real.exp (2*A*gradientLiftWeight D.R D.e x)*
    fixedPowerShell 26 (‖x+D.realTranslation z‖^2-(d:ℝ)/2+‖v‖^2/4)
  have hK0 : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  have hR0 : D.R≠0 := by
    intro hh
    rw [hh,zero_pow (by norm_num : 2≠0)] at hR
    linarith only [hR,hK0]
  have hA : 0≤A := (primaryEndpointExponent_pos _).le
  have hc : 0≤c := by dsimp [c]; positivity [fixedPowerMidpointConstant_pos 13]
  have hF := angular_retainedFrame_fixedPowerShift_bound hK (2*A) D.R 26
    (by positivity) hR (by change 16*A≤(K:ℝ) at hscale; linarith only [hscale])
    hdim D.e D.he (D.realTranslation z) hr (‖v‖^2/4) (by positivity)
  have hF0 (x : Ambient d) : 0≤F x := by
    dsimp [F]
    exact mul_nonneg (Real.exp_pos _).le (fixedPowerShell_pos _ _).le
  have hpoint (ξ : Ambient d) :
      D.weightedMatrixEndpointProduct l γ z v ξ≤c*F (ξ+(1/2:ℝ) • v) := by
    let x := ‖ξ+v+D.realTranslation z‖^2-D.E
    let y := ‖ξ+D.realTranslation z‖^2-D.E
    have h₁ := D.weightedMatrix_endpoint_envelope hR0 hl γ hz hu (ξ+v)
    have h₂ := D.weightedMatrix_endpoint_envelope hR0 hl γ hz hu ξ
    have hp := mul_le_mul h₁ h₂ (by positivity :
      0≤D.weight z ξ^12*‖D.correctedMatrix l γ z ξ‖)
      (by positivity [primaryEndpointEnvelopeConstant_pos D.t γ,fixedPowerShell_pos 13 x] :
        0≤primaryEndpointEnvelopeConstant D.t γ*
          Real.exp (primaryEndpointExponent D.t*(D.B (ξ+v)).val)*fixedPowerShell 13 x)
    have hmid : (x+y)/2=
        ‖ξ+(1/2:ℝ) • v+D.realTranslation z‖^2-D.E+‖v‖^2/4 := by
      have hh := norm_sq_midpoint_shift (ξ+D.realTranslation z) v
      dsimp [x,y]
      rw [add_right_comm ξ v (D.realTranslation z),
        add_right_comm ξ ((1/2:ℝ) • v) (D.realTranslation z)]
      linarith only [hh]
    have hB : A*(D.B (ξ+v)).val+A*(D.B ξ).val=
        A*S/(2*(K:ℝ))+2*A*gradientLiftWeight D.R D.e (ξ+(1/2:ℝ) • v) := by
      have hh := gradientLiftWeight_midpoint D.R D.e ξ v
      rw [hR] at hh
      dsimp only [PrimaryProfileData.B,S]
      linear_combination A*hh
    have hh := mul_le_mul_of_nonneg_left (fixedPowerShell_midpoint 13 x y)
      (show 0≤C^2*Real.exp (A*(D.B (ξ+v)).val+A*(D.B ξ).val) by positivity)
    have hp' : D.weightedMatrixEndpointProduct l γ z v ξ≤
        C^2*Real.exp (A*(D.B (ξ+v)).val+A*(D.B ξ).val)*
          (fixedPowerShell 13 x*fixedPowerShell 13 y) := by
      convert hp using 1 <;> dsimp only [weightedMatrixEndpointProduct,C,A,x,y];
        (rw [Real.exp_add]); ring
    exact hp'.trans (hh.trans_eq (by
      rw [hmid,hB,hE,Real.exp_add]
      dsimp only [c,F]
      norm_num
      ring))
  have hi := (hF.1.const_mul c).comp_add_right ((1/2:ℝ) • v)
  have hPi : Integrable (D.weightedMatrixEndpointProduct l γ z v) (angularFrequencyMeasure d) :=
    hi.mono' (D.weightedMatrixEndpointProduct_measurable l γ z v).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => by
        rw [Real.norm_of_nonneg (D.weightedMatrixEndpointProduct_nonneg l γ z v ξ)]
        exact hpoint ξ)
  refine ⟨hPi,?_⟩
  have hm := integral_mono hPi hi hpoint
  change (∫ ξ,D.weightedMatrixEndpointProduct l γ z v ξ ∂angularFrequencyMeasure d)≤
    ∫ ξ,c*F (ξ+(1/2:ℝ) • v) ∂angularFrequencyMeasure d at hm
  rw [integral_const_mul,integral_add_right_eq_self] at hm
  have hmass := mul_le_mul_of_nonneg_left hF.2 hc
  apply hm.trans (hmass.trans _)
  have hS := coordinateSelection_sq_le D.e D.he v
  have hcost : A*S/(2*(K:ℝ))≤‖v‖^2/32 := by
    apply (div_le_iff₀ (mul_pos (by norm_num) hK0)).mpr
    change 16*A≤(K:ℝ) at hscale
    have hh := mul_le_mul_of_nonneg_left hS hA
    nlinarith only [hh,mul_le_mul_of_nonneg_right hscale (sq_nonneg ‖v‖)]
  have he : A*S/(2*(K:ℝ))+(-((‖v‖^2/4)/2))≤-‖v‖^2/16 := by
    linarith only [hcost,sq_nonneg ‖v‖]
  have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
    (show 0≤radialWeylDensity d*C^2*fixedPowerMidpointConstant 13*
      retainedFixedPowerMassConstant (2*A) 26 from
        mul_nonneg (mul_nonneg (mul_nonneg (radialWeylDensity_pos (by
          have hh : 0<4*K*(K+2) := by positivity
          omega)).le (sq_nonneg _)) (fixedPowerMidpointConstant_pos _).le)
          (retainedFixedPowerMassConstant_nonneg _ _))
  convert hh using 1 <;> dsimp only [c,A,C,primaryEndpointMidpointConstant] <;>
    (try rw [Real.exp_add]) <;> ring_nf

end PrimaryProfileData
end HighDimPolya

end
end
