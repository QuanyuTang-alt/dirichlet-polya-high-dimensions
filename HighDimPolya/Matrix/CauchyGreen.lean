/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Matrix.Logarithms
import Mathlib.Tactic

/-! # Resolvent holomorphy and Cauchy–Green identities -/

/-! ## Matrix log trace at an independent spectral level

The exact reciprocal Jacobian converts the vector ray log
to the integral of the same matrix relative resolvent trace.
The correction level stays fixed while the spectral level varies.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
theorem correctedMatrixPrincipalLogTrace_spectral_identity {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    D.correctedMatrixPrincipalLogTrace hs b hl γ a z=
      -(∫ s in Ioi a,D.correctedMatrixRelativeTrace hs b hl γ (s:ℂ) z) := by
  rw [(D.correctedMatrixPrincipalLogTrace_ray_identity hs b c hl ha γ₀ hγ₀ hz hu hγ).2,
    spectralIntegral_eq_reciprocalRay ha]
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    integral_Ioc_eq_integral_Ioo,← integral_neg]
  apply integral_congr_ae
  exact ae_of_all _ (fun t => by
    change -((a/t^2:ℝ):ℂ)*_= -((a/t^2) • _)
    rw [Complex.real_smul,neg_mul])

include c in
theorem correctedMatrixRelativeTrace_level_continuousOn {l : ℝ} (hl : 0<l)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    ContinuousOn (fun s : ℝ => D.correctedMatrixRelativeTrace hs b hl γ (s:ℂ) z)
      (Ioi (0:ℝ)) := by
  let U := D.matrixFourierIsometry hs
  let M := D.correctedMatrixMultiplier hl γ z
  have hHS := D.correctedMatrixOffDiagonal_lt_top hs b c hl γ z
  have hc := (relativeCompressionResolventTrace_holomorphic U M
    (finiteHilbertBasis b) (finiteHilbertBasis c) hHS.1 hHS.2).continuousOn
  exact hc.comp Complex.continuous_ofReal.continuousOn (fun s hs' =>
    ⟨D.correctedMatrixMultiplier_disk_resolvent hl hs' γ₀ hγ₀ hz hu hγ,
      D.correctedMatrixCompression_disk_resolvent hs b hl γ₀ hγ₀ hz hu hγ
        (Complex.ofReal_ne_zero.mpr hs'.ne') (by simp)⟩)

include c in
theorem correctedMatrixRelativeTrace_level_integrableOn {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    IntegrableOn (fun s : ℝ => D.correctedMatrixRelativeTrace hs b hl γ (s:ℂ) z)
      (Ioi a) := by
  have h3 : IntegrableOn (fun s : ℝ => s⁻¹^3) (Ioi a) := by
    simpa only [Real.rpow_neg_ofNat,zpow_neg,zpow_ofNat,inv_pow] using
      integrableOn_Ioi_rpow_of_lt (a := -(3:ℝ)) (by norm_num) ha
  have h4 : IntegrableOn (fun s : ℝ => s⁻¹^4) (Ioi a) := by
    simpa only [Real.rpow_neg_ofNat,zpow_neg,zpow_ofNat,inv_pow] using
      integrableOn_Ioi_rpow_of_lt (a := -(4:ℝ)) (by norm_num) ha
  let B := (4*(1+2*(8*Real.exp 8)))*(D.gammaDiskSector z)⁻¹^3*
    (D.weightedMatrixKernel Ω l γ z).toReal
  have hi : IntegrableOn (fun s : ℝ => B*(s⁻¹^3+s⁻¹^4)) (Ioi a) :=
    (h3.add h4).const_mul B
  apply hi.mono'
    (((D.correctedMatrixRelativeTrace_level_continuousOn hs b c hl γ₀ hγ₀ hz hu hγ).mono
      (Ioi_subset_Ioi ha.le)).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs'
  exact (D.correctedMatrixRelativeTrace_disk_kernel_power_bound hs b c hl
    (ha.trans hs') γ₀ hγ₀ hz hu hγ).trans_eq (by dsimp only [B]; ring)

include c in
/-- The matrix log bound integrates the already proved power-three
resolvent bound; it has no global F₀ norm or coordinate factor. -/
theorem correctedMatrixPrincipalLogTrace_weighted_bound {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    ‖D.correctedMatrixPrincipalLogTrace hs b hl γ a z‖≤
      (4*(1+2*(8*Real.exp 8)))*(D.gammaDiskSector z)⁻¹^3*
        (a⁻¹^2/2+a⁻¹^3/3)*(D.weightedMatrixKernel Ω l γ z).toReal := by
  let B := (4*(1+2*(8*Real.exp 8)))*(D.gammaDiskSector z)⁻¹^3*
    (D.weightedMatrixKernel Ω l γ z).toReal
  have h3 : IntegrableOn (fun s : ℝ => s⁻¹^3) (Ioi a) := by
    simpa only [Real.rpow_neg_ofNat,zpow_neg,zpow_ofNat,inv_pow] using
      integrableOn_Ioi_rpow_of_lt (a := -(3:ℝ)) (by norm_num) ha
  have h4 : IntegrableOn (fun s : ℝ => s⁻¹^4) (Ioi a) := by
    simpa only [Real.rpow_neg_ofNat,zpow_neg,zpow_ofNat,inv_pow] using
      integrableOn_Ioi_rpow_of_lt (a := -(4:ℝ)) (by norm_num) ha
  have hv3 : (∫ s in Ioi a,s⁻¹^3)=a⁻¹^2/2 := by
    convert integral_Ioi_rpow_of_lt (a := -(3:ℝ)) (by norm_num) ha using 1 <;>
      norm_num [Real.rpow_neg,Real.rpow_natCast,inv_pow]
  have hv4 : (∫ s in Ioi a,s⁻¹^4)=a⁻¹^3/3 := by
    convert integral_Ioi_rpow_of_lt (a := -(4:ℝ)) (by norm_num) ha using 1 <;>
      norm_num [Real.rpow_neg,Real.rpow_natCast,inv_pow]
  rw [D.correctedMatrixPrincipalLogTrace_spectral_identity hs b c hl ha γ₀ hγ₀ hz hu hγ,norm_neg]
  have hb : ∀ᵐ (s : ℝ) ∂(volume.restrict (Ioi a)),
      ‖D.correctedMatrixRelativeTrace hs b hl γ (s:ℂ) z‖≤B*(s⁻¹^3+s⁻¹^4) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs'
    exact (D.correctedMatrixRelativeTrace_disk_kernel_power_bound hs b c hl
      (ha.trans hs') γ₀ hγ₀ hz hu hγ).trans_eq (by dsimp only [B]; ring)
  have h := norm_integral_le_of_norm_le ((h3.add h4).const_mul B) hb
  rw [integral_const_mul] at h
  simp only [Pi.add_apply] at h
  rw [integral_add h3 h4,hv3,hv4] at h
  exact h.trans_eq (by dsimp only [B]; ring)

include c in
/-- The independent spectral-level derivative is exactly the actual
relative matrix resolvent trace, with the correction level fixed. -/
theorem correctedMatrixPrincipalLogTrace_level_hasDerivAt {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    HasDerivAt (fun a' : ℝ => D.correctedMatrixPrincipalLogTrace hs b hl γ a' z)
      (D.correctedMatrixRelativeTrace hs b hl γ (a:ℂ) z) a := by
  let g (s : ℝ) := D.correctedMatrixRelativeTrace hs b hl γ (s:ℂ) z
  have hc : ContinuousOn g (Ioi (0:ℝ)) :=
    D.correctedMatrixRelativeTrace_level_continuousOn hs b c hl γ₀ hγ₀ hz hu hγ
  have hca : ContinuousAt g a := (hc a ha).continuousAt (isOpen_Ioi.mem_nhds ha)
  have hm : StronglyMeasurableAtFilter g (𝓝 a) := by
    rw [← nhdsWithin_eq_nhds.mpr (isOpen_Ioi.mem_nhds ha)]
    exact hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi a
  have hcc : ContinuousOn g (Icc (a/2) a) := hc.mono (fun s hs' => by
    exact lt_of_lt_of_le (by positivity : 0<a/2) hs'.1)
  have hi : IntervalIntegrable g volume (a/2) a :=
    hcc.intervalIntegrable_of_Icc (by linarith)
  have hp := intervalIntegral.integral_hasDerivAt_right hi hm hca
  have hbase : IntegrableOn g (Ioi (a/2)) :=
    D.correctedMatrixRelativeTrace_level_integrableOn hs b c hl (by positivity) γ₀ hγ₀ hz hu hγ
  have hd : HasDerivAt
      (fun a' : ℝ => -(∫ s in Ioi (a/2),g s)+∫ s in (a/2)..a',g s) (g a) a := by
    simpa only [Pi.add_def,zero_add] using
      (hasDerivAt_const a (-(∫ s in Ioi (a/2),g s))).add hp
  have he : (fun a' : ℝ => D.correctedMatrixPrincipalLogTrace hs b hl γ a' z)=ᶠ[𝓝 a]
      (fun a' : ℝ => -(∫ s in Ioi (a/2),g s)+∫ s in (a/2)..a',g s) := by
    filter_upwards [isOpen_Ioi.mem_nhds ha] with a' ha'
    rw [D.correctedMatrixPrincipalLogTrace_spectral_identity hs b c hl ha' γ₀ hγ₀ hz hu hγ]
    change -(∫ s in Ioi a',g s)=_
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' hbase
      (D.correctedMatrixRelativeTrace_level_integrableOn hs b c hl ha' γ₀ hγ₀ hz hu hγ)]
    abel
  exact hd.congr_of_eventuallyEq he

include c in
theorem correctedMatrixPrincipalLogTrace_level_derivative_bound {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    ‖deriv (fun a' : ℝ => D.correctedMatrixPrincipalLogTrace hs b hl γ a' z) a‖≤
      (4*(1+2*(8*Real.exp 8)))*(D.gammaDiskSector z)⁻¹^3*(a⁻¹^3+a⁻¹^4)*
        (D.weightedMatrixKernel Ω l γ z).toReal := by
  rw [(D.correctedMatrixPrincipalLogTrace_level_hasDerivAt hs b c hl ha γ₀ hγ₀ hz hu hγ).deriv]
  exact D.correctedMatrixRelativeTrace_disk_kernel_power_bound hs b c hl ha γ₀ hγ₀ hz hu hγ

end PrimaryProfileData

set_option maxHeartbeats 1000000 in
/-- Source main-band W alpha decay for the vector principal log. -/
theorem actual_primary_matrix_principal_log_trace_bound {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 8*((24:ℝ)+96/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    {l a : ℝ} (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2)
    {γ z : ℂ} (hz : z∈primaryStrip m) (hu : 0<z.im)
    {Ω : Set (Ambient (n+((J+1)+K)))}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    {ι κ : Type*} [Countable ι] [Countable κ]
    (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure (n+((J+1)+K))))) :
    let D := actualPrimaryProfileData (m := m) hK e he t
      (primaryProfile_scale_of_power (k := 24) (M := 24) (by norm_num)
        (by norm_num at hscale ⊢; exact hscale)) hρ hρ' hσ
    ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z →
    ‖D.correctedMatrixPrincipalLogTrace hs b hl γ a z‖≤
      (4*(1+2*(8*Real.exp 8)))*(D.gammaDiskSector z)⁻¹^3*(a⁻¹^2/2+a⁻¹^3/3)*
        (ENNReal.ofReal (5*primaryWeightedTranslationMassConstant ρ t l γ*
          Real.exp (-(J:ℝ)/32-(m:ℝ)^2/16)*
            weylTerm Ω (((n+((J+1)+K):ℕ):ℝ)/2)*
              heatDeficit Ω (((n+((J+1)+K):ℕ):ℝ)/2))).toReal := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t
    (primaryProfile_scale_of_power (k := 24) (M := 24) (by norm_num)
      (by norm_num at hscale ⊢; exact hscale)) hρ hρ' hσ
  intro hγ
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  have hbound := actual_primary_weighted_matrix_kernel_bound hn hK e he t hscale
    hdim hretain hρ hρ' hσ hl γ hz hs hp hf
  have hη := (D.gammaDiskSector_pos hu).le
  exact (D.correctedMatrixPrincipalLogTrace_weighted_bound hs b c hl ha γ₀ hγ₀ hz hu hγ).trans
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound)
      (by positivity))

end HighDimPolya

end
end

/-! ## Complex correction holomorphy of the vector principal log

The ray trace uses the two vector resolvents and actual
rectangular HS columns. The smaller closed circle lies strictly
inside the disk on which those resolvents were proved.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter Metric Set
open scoped Topology InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
set_option maxHeartbeats 1000000 in
theorem correctedMatrixPrincipalLogTrace_gamma_differentiableAt {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2)
    {γ z : ℂ} (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖<D.gammaDiskRadius z) :
    DifferentiableAt ℂ (fun w => D.correctedMatrixPrincipalLogTrace hs b hl w a z) γ := by
  let U := D.matrixFourierIsometry hs
  let B := finiteHilbertBasis (N := K+1) b
  let Cb := finiteHilbertBasis (N := K+1) c
  let M (w : ℂ) := D.correctedMatrixMultiplier hl w z
  let A (w : ℂ) := D.correctedMatrixCompression hs hl w z
  let X (w : ℂ) := D.correctedMatrixOffLeftColumns hs b c hl w z
  let Y (w : ℂ) := D.correctedMatrixOffRightColumns hs b c hl w z
  let S := closedBall (γ₀:ℂ) (D.gammaDiskRadius z) ×ˢ Icc (0:ℝ) 1
  let R (w : ℂ) (t : ℝ) := logRayInverse ((a:ℂ)⁻¹ • M w) t
  let C (w : ℂ) (t : ℝ) := logRayInverse ((a:ℂ)⁻¹ • A w) t
  let Rp (w : ℂ) (t : ℝ) :=
    R w t*(((t:ℂ)*(a:ℂ)⁻¹) • deriv M w)*R w t
  let Cp (w : ℂ) (t : ℝ) :=
    C w t*(((t:ℂ)*(a:ℂ)⁻¹) • deriv A w)*C w t
  let x (w : ℂ) (t : ℝ) := ((t/a^2:ℝ):ℂ) • hsColumnsLeftAction Cb (C w t) (X w)
  let y (w : ℂ) (t : ℝ) :=
    hsColumnsLeftAction B (R w t) (hsColumnsRightAction B (Y w) (C w t))
  let xp (w : ℂ) (t : ℝ) := ((t/a^2:ℝ):ℂ) •
    (hsColumnsLeftAction Cb (Cp w t) (X w)+hsColumnsLeftAction Cb (C w t) (deriv X w))
  let yp (w : ℂ) (t : ℝ) :=
    hsColumnsLeftAction B (Rp w t) (hsColumnsRightAction B (Y w) (C w t))+
      hsColumnsLeftAction B (R w t)
        (hsColumnsRightAction B (deriv Y w) (C w t)+
          hsColumnsRightAction B (Y w) (Cp w t))
  let F (w : ℂ) (t : ℝ) := hsRectangularTrace B Cb (x w t) (y w t)
  let Fp (w : ℂ) (t : ℝ) :=
    hsRectangularTrace B Cb (xp w t) (y w t)+hsRectangularTrace B Cb (x w t) (yp w t)
  have hM : Differentiable ℂ M := D.correctedMatrixMultiplier_gamma_differentiable hl z
  have hA : Differentiable ℂ A := D.correctedMatrixCompression_gamma_differentiable hs hl z
  have hX : Differentiable ℂ X := D.correctedMatrixOffLeftColumns_gamma_differentiable hs b c hl z
  have hY : Differentiable ℂ Y := D.correctedMatrixOffRightColumns_gamma_differentiable hs b c hl z
  have hreg (w : ℂ) (hw : w∈closedBall (γ₀:ℂ) (D.gammaDiskRadius z)) :
      LogRayRegular ((a:ℂ)⁻¹ • M w) ∧ LogRayRegular ((a:ℂ)⁻¹ • A w) :=
    D.correctedMatrixPrincipalLog_ray_regular hs b hl ha γ₀ hγ₀ hz hu
      (mem_closedBall_iff_norm.mp hw)
  have hRc : ContinuousOn (fun p : ℂ × ℝ => R p.1 p.2) S :=
    logRayInverse_uncurry_continuousOn hM.continuous (a:ℂ)⁻¹
      (fun p hp => (hreg p.1 hp.1).1 p.2 hp.2)
  have hCc : ContinuousOn (fun p : ℂ × ℝ => C p.1 p.2) S :=
    logRayInverse_uncurry_continuousOn hA.continuous (a:ℂ)⁻¹
      (fun p hp => (hreg p.1 hp.1).2 p.2 hp.2)
  have hMc : ContinuousOn (fun p : ℂ × ℝ => deriv M p.1) S :=
    (hM.deriv.continuous.comp continuous_fst).continuousOn
  have hAc : ContinuousOn (fun p : ℂ × ℝ => deriv A p.1) S :=
    (hA.deriv.continuous.comp continuous_fst).continuousOn
  have hcoef : ContinuousOn (fun p : ℂ × ℝ => (p.2:ℂ)*(a:ℂ)⁻¹) S := by fun_prop
  have hscale : ContinuousOn (fun p : ℂ × ℝ => ((p.2/a^2:ℝ):ℂ)) S := by fun_prop
  have hRpc : ContinuousOn (fun p : ℂ × ℝ => Rp p.1 p.2) S :=
    (hRc.mul (hcoef.smul hMc)).mul hRc
  have hCpc : ContinuousOn (fun p : ℂ × ℝ => Cp p.1 p.2) S :=
    (hCc.mul (hcoef.smul hAc)).mul hCc
  have hXc : ContinuousOn (fun p : ℂ × ℝ => X p.1) S :=
    (hX.continuous.comp continuous_fst).continuousOn
  have hYc : ContinuousOn (fun p : ℂ × ℝ => Y p.1) S :=
    (hY.continuous.comp continuous_fst).continuousOn
  have hXpc : ContinuousOn (fun p : ℂ × ℝ => deriv X p.1) S :=
    (hX.deriv.continuous.comp continuous_fst).continuousOn
  have hYpc : ContinuousOn (fun p : ℂ × ℝ => deriv Y p.1) S :=
    (hY.deriv.continuous.comp continuous_fst).continuousOn
  have hxc : ContinuousOn (fun p : ℂ × ℝ => x p.1 p.2) S :=
    hscale.smul (hsColumnsLeftAction_continuousOn Cb hCc hXc)
  have hyc : ContinuousOn (fun p : ℂ × ℝ => y p.1 p.2) S :=
    hsColumnsLeftAction_continuousOn B hRc (hsColumnsRightAction_continuousOn B hYc hCc)
  have hxpc : ContinuousOn (fun p : ℂ × ℝ => xp p.1 p.2) S :=
    hscale.smul ((hsColumnsLeftAction_continuousOn Cb hCpc hXc).add
      (hsColumnsLeftAction_continuousOn Cb hCc hXpc))
  have hypc : ContinuousOn (fun p : ℂ × ℝ => yp p.1 p.2) S :=
    (hsColumnsLeftAction_continuousOn B hRpc
      (hsColumnsRightAction_continuousOn B hYc hCc)).add
        (hsColumnsLeftAction_continuousOn B hRc
          ((hsColumnsRightAction_continuousOn B hYpc hCc).add
            (hsColumnsRightAction_continuousOn B hYc hCpc)))
  have htrace {v : ℂ × ℝ → ℓ²(Fin (K+1) × κ,
        PiLp 2 (fun _ : Fin (K+1) => ComplexDomainL2 Ω))}
      {w : ℂ × ℝ → ℓ²(Fin (K+1) × ι,
        PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)))}
      (hv : ContinuousOn v S) (hw : ContinuousOn w S) :
      ContinuousOn (fun p => hsRectangularTrace B Cb (v p) (w p)) S := by
    simpa only [Function.comp_def,hsRectangularTraceMap_apply] using
      ((hsRectangularTraceMap B Cb).continuous.comp_continuousOn hv).clm_apply hw
  have hFc : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2) S := htrace hxc hyc
  have hFpc : ContinuousOn (fun p : ℂ × ℝ => Fp p.1 p.2) S :=
    (htrace hxpc hyc).add (htrace hxc hypc)
  have hFd (w : ℂ) (hw : w∈closedBall (γ₀:ℂ) (D.gammaDiskRadius z))
      (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      HasDerivAt (fun w => F w t) (Fp w t) w := by
    have hr : HasDerivAt (fun w => R w t) (Rp w t) w :=
      logRayInverse_parameter_hasDerivAt (a:ℂ)⁻¹ t (hM w).hasDerivAt
        ((hreg w hw).1 t ht)
    have hc : HasDerivAt (fun w => C w t) (Cp w t) w :=
      logRayInverse_parameter_hasDerivAt (a:ℂ)⁻¹ t (hA w).hasDerivAt
        ((hreg w hw).2 t ht)
    have hx : HasDerivAt (fun w => x w t) (xp w t) w := by
      convert (hsColumnsLeftAction_complex_hasDerivAt Cb hc (hX w).hasDerivAt).const_smul
        ((t/a^2:ℝ):ℂ) using 1
    have hy : HasDerivAt (fun w => y w t) (yp w t) w :=
      hsColumnsLeftAction_complex_hasDerivAt B hr
        (hsColumnsRightAction_complex_hasDerivAt B (hY w).hasDerivAt hc)
    exact hsRectangularTrace_complex_hasDerivAt B Cb hx hy
  have hInt := intervalIntegral_hasDerivAt_of_continuousOn_disk_prod
    (mem_ball_iff_norm.mpr hγ) hFc hFpc hFd
  have heq (w : ℂ) (hw : w∈closedBall (γ₀:ℂ) (D.gammaDiskRadius z)) :
      D.correctedMatrixPrincipalLogTrace hs b hl w a z=∫ t in (0:ℝ)..1,F w t := by
    have hw' := mem_closedBall_iff_norm.mp hw
    rw [(D.correctedMatrixPrincipalLogTrace_ray_identity hs b c hl ha γ₀ hγ₀ hz hu hw').2]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hF (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
        (columnOperator Cb (x w t)).comp (columnOperator B (y w t))=
          relativeRayLogIntegrand U (M w) a t := by
      dsimp only [x,y,X,Y,B,Cb]
      simp only [map_smul,columnOperator_leftAction,columnOperator_rightAction,
        D.correctedMatrixOffLeftColumns_operator hs b c,
        D.correctedMatrixOffRightColumns_operator hs b c,smul_comp,comp_assoc]
      exact (relativeRayLogIntegrand_fixed_HS_factor U (M w) ha
        (fun s hs' => D.correctedMatrixMultiplier_disk_resolvent hl hs' γ₀ hγ₀ hz hu hw')
        (fun s hs' => D.correctedMatrixCompression_disk_resolvent hs b hl γ₀ hγ₀ hz hu hw'
          (Complex.ofReal_ne_zero.mpr hs'.ne') (by simp)) ht).symm
    dsimp only [F]
    rw [hsRectangularTrace_eq]
    simp_rw [hF t ⟨ht.1.le,ht.2⟩,
      relativeRayLogIntegrand_eq_resolvent U (M w) ha ht.1
        (D.correctedMatrixMultiplier_disk_resolvent hl (div_pos ha ht.1) γ₀ hγ₀ hz hu hw')
        (D.correctedMatrixCompression_disk_resolvent hs b hl γ₀ hγ₀ hz hu hw'
          (Complex.ofReal_ne_zero.mpr (div_pos ha ht.1).ne') (by simp)),
      smul_apply,inner_smul_right]
    rw [tsum_mul_left]
    rfl
  have he : (fun w => D.correctedMatrixPrincipalLogTrace hs b hl w a z)=ᶠ[𝓝 γ]
      (fun w => ∫ t in (0:ℝ)..1,F w t) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_iff_norm.mpr hγ)] with w hw
    exact heq w (ball_subset_closedBall hw)
  exact hInt.differentiableAt.congr_of_eventuallyEq he

include c in
theorem correctedMatrixPrincipalLogTrace_gamma_openDisk_holomorphic {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2)
    {z : ℂ} (hz : z∈primaryStrip m) (hu : 0<z.im) :
    DifferentiableOn ℂ (fun w => D.correctedMatrixPrincipalLogTrace hs b hl w a z)
      (ball (γ₀:ℂ) (D.gammaDiskRadius z)) := by
  intro w hw
  exact (D.correctedMatrixPrincipalLogTrace_gamma_differentiableAt hs b c hl ha γ₀ hγ₀ hz hu
    (mem_ball_iff_norm.mp hw)).differentiableWithinAt

include c in
theorem correctedMatrixPrincipalLogTrace_gamma_halfDisk_holomorphic {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2)
    {z : ℂ} (hz : z∈primaryStrip m) (hu : 0<z.im) :
    DifferentiableOn ℂ (fun w => D.correctedMatrixPrincipalLogTrace hs b hl w a z)
      (closedBall (γ₀:ℂ) (D.gammaDiskRadius z/2)) := by
  apply (D.correctedMatrixPrincipalLogTrace_gamma_openDisk_holomorphic hs b c hl ha
    γ₀ hγ₀ hz hu).mono
  intro w hw
  exact mem_ball_iff_norm.mpr ((mem_closedBall_iff_norm.mp hw).trans_lt
    (by linarith [D.gammaDiskRadius_pos hu]))

include c in
/-- Cauchy's formula for the derivative of the original actual
vector trace-log, with its exact reciprocal-square and 2π constants. -/
theorem correctedMatrixPrincipalLogTrace_gamma_cauchy {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2)
    {z : ℂ} (hz : z∈primaryStrip m) (hu : 0<z.im) :
    ∮ w in C((γ₀:ℂ),D.gammaDiskRadius z/2),
      (1/(w-(γ₀:ℂ))^2) • D.correctedMatrixPrincipalLogTrace hs b hl w a z=
      (2*Real.pi*Complex.I) •
        deriv (fun w => D.correctedMatrixPrincipalLogTrace hs b hl w a z) (γ₀:ℂ) := by
  exact DifferentiableOn.deriv_eq_smul_circleIntegral
    (div_pos (D.gammaDiskRadius_pos hu) (by norm_num))
    (D.correctedMatrixPrincipalLogTrace_gamma_halfDisk_holomorphic hs b c hl ha γ₀ hγ₀ hz hu)

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Cauchy circle average for the vector trace-log

The independent spectral level, radius and exact 2π remain explicit.
The right side integrates the full actual matrix Fourier kernel.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Filter Metric Set
open scoped Topology InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
theorem correctedMatrixPrincipalLogTrace_gamma_circle_average_bound {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2)
    {z : ℂ} (hz : z∈primaryStrip m) (hu : 0<z.im) :
    ‖deriv (fun γ => D.correctedMatrixPrincipalLogTrace hs b hl γ a z) (γ₀:ℂ)‖≤
      ((4*(1+2*(8*Real.exp 8)))*(D.gammaDiskSector z)⁻¹^3*
        (a⁻¹^2/2+a⁻¹^3/3))/(2*Real.pi*(D.gammaDiskRadius z/2))*
          ∫ θ in (0:ℝ)..2*Real.pi,
            (D.weightedMatrixKernel Ω l
              (circleMap (γ₀:ℂ) (D.gammaDiskRadius z/2) θ) z).toReal := by
  let r := D.gammaDiskRadius z/2
  let B := (4*(1+2*(8*Real.exp 8)))*(D.gammaDiskSector z)⁻¹^3*
    (a⁻¹^2/2+a⁻¹^3/3)
  let G (γ : ℂ) := D.correctedMatrixPrincipalLogTrace hs b hl γ a z
  let w (θ : ℝ) := circleMap (γ₀:ℂ) r θ
  let J (θ : ℝ) := deriv (circleMap (γ₀:ℂ) r) θ • ((1/(w θ-(γ₀:ℂ))^2) • G (w θ))
  let F (θ : ℝ) := (D.weightedMatrixKernel Ω l (w θ) z).toReal
  have hr : 0<r := div_pos (D.gammaDiskRadius_pos hu) (by norm_num)
  have hrR : r<D.gammaDiskRadius z := by
    dsimp only [r]
    linarith [D.gammaDiskRadius_pos hu]
  have hw (θ : ℝ) : ‖w θ-(γ₀:ℂ)‖=r :=
    mem_sphere_iff_norm.mp (circleMap_mem_sphere (γ₀:ℂ) hr.le θ)
  have hJ (θ : ℝ) : ‖J θ‖=r⁻¹*‖G (w θ)‖ := by
    dsimp only [J]
    rw [norm_smul,norm_smul,deriv_circleMap,norm_mul,norm_circleMap_zero,
      abs_of_pos hr,Complex.norm_I,mul_one,norm_div,norm_one,norm_pow,hw]
    field_simp
  have hGc : Continuous (fun θ : ℝ => G (w θ)) := by
    rw [continuous_iff_continuousAt]
    intro θ
    exact (D.correctedMatrixPrincipalLogTrace_gamma_differentiableAt hs b c hl ha
      γ₀ hγ₀ hz hu ((hw θ).trans_lt hrR)).continuousAt.comp
        (continuous_circleMap (γ₀:ℂ) r).continuousAt
  have hJi : IntervalIntegrable (fun θ => ‖J θ‖) volume 0 (2*Real.pi) := by
    have he : (fun θ => ‖J θ‖)=(fun θ => r⁻¹*‖G (w θ)‖) := funext hJ
    rw [he]
    exact (continuous_const.mul hGc.norm).intervalIntegrable _ _
  have hFi : IntervalIntegrable F volume 0 (2*Real.pi) :=
    D.weightedMatrixKernel_circle_intervalIntegrable hs b c hl z (γ₀:ℂ) r
  have hbound (θ : ℝ) : ‖J θ‖≤(r⁻¹*B)*F θ := by
    rw [hJ]
    exact (mul_le_mul_of_nonneg_left
      (D.correctedMatrixPrincipalLogTrace_weighted_bound hs b c hl ha γ₀ hγ₀ hz hu
        ((hw θ).le.trans hrR.le)) (inv_nonneg.mpr hr.le)).trans_eq (by
          dsimp only [G,B,F]
          ring)
  have hI : ‖∫ θ in (0:ℝ)..2*Real.pi,J θ‖≤
      (r⁻¹*B)*(∫ θ in (0:ℝ)..2*Real.pi,F θ) := by
    calc
      _ ≤ ∫ θ in (0:ℝ)..2*Real.pi,‖J θ‖ :=
        intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le
      _ ≤ ∫ θ in (0:ℝ)..2*Real.pi,(r⁻¹*B)*F θ :=
        intervalIntegral.integral_mono_on Real.two_pi_pos.le hJi
          (hFi.const_mul _) (fun θ _ => hbound θ)
      _ = _ := intervalIntegral.integral_const_mul _ _
  have hC := congrArg norm
    (D.correctedMatrixPrincipalLogTrace_gamma_cauchy hs b c hl ha γ₀ hγ₀ hz hu)
  have hpi : ‖(2*Real.pi*Complex.I:ℂ)‖=2*Real.pi := by simp
  change ‖∫ θ in (0:ℝ)..2*Real.pi,J θ‖=‖(2*Real.pi*Complex.I:ℂ) • deriv G (γ₀:ℂ)‖ at hC
  rw [norm_smul,hpi] at hC
  rw [hC] at hI
  have hdiv : ‖deriv G (γ₀:ℂ)‖≤
      ((r⁻¹*B)*(∫ θ in (0:ℝ)..2*Real.pi,F θ))/(2*Real.pi) :=
    (le_div_iff₀ Real.two_pi_pos).mpr (by
      rw [mul_comm ‖deriv G (γ₀:ℂ)‖]
      exact hI)
  exact hdiv.trans_eq (by dsimp only [B,r,F,w]; field_simp)

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Active upper-strip holomorphy of the matrix principal log

The original vector multiplier, domain compression and both actual
HS factors vary together on a local closed disk inside the strip.
The differentiated ray integral is the original absolute diagonal trace.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter Metric Set
open scoped Topology InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
set_option maxHeartbeats 1000000 in
theorem correctedMatrixPrincipalLogTrace_upper_differentiableAt {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {z₀ : ℂ} (hz₀ : z₀∈primaryUpperStrip m) :
    DifferentiableAt ℂ (fun z => D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a z) z₀ := by
  let U := D.matrixFourierIsometry hs
  let B := finiteHilbertBasis (N := K+1) b
  let Cb := finiteHilbertBasis (N := K+1) c
  let T := primaryUpperStrip m
  let M := D.correctedMatrixMultiplier hl (γ:ℂ)
  let A := D.correctedMatrixCompression hs hl (γ:ℂ)
  let X := D.correctedMatrixOffLeftColumns hs b c hl (γ:ℂ)
  let Y := D.correctedMatrixOffRightColumns hs b c hl (γ:ℂ)
  have hT : IsOpen T := primaryUpperStrip_isOpen m
  obtain ⟨ε,hε,hεT⟩ := Metric.isOpen_iff.mp hT z₀ hz₀
  let r := ε/2
  have hr : 0<r := div_pos hε (by norm_num)
  have hdisk : closedBall z₀ r⊆T := by
    intro z hz
    exact hεT (mem_ball_iff_norm.mpr ((mem_closedBall_iff_norm.mp hz).trans_lt
      (by dsimp only [r]; linarith)))
  let S := closedBall z₀ r ×ˢ Icc (0:ℝ) 1
  let R (z : ℂ) (t : ℝ) := logRayInverse ((a:ℂ)⁻¹ • M z) t
  let C (z : ℂ) (t : ℝ) := logRayInverse ((a:ℂ)⁻¹ • A z) t
  let Rp (z : ℂ) (t : ℝ) :=
    R z t*(((t:ℂ)*(a:ℂ)⁻¹) • deriv M z)*R z t
  let Cp (z : ℂ) (t : ℝ) :=
    C z t*(((t:ℂ)*(a:ℂ)⁻¹) • deriv A z)*C z t
  let x (z : ℂ) (t : ℝ) := ((t/a^2:ℝ):ℂ) • hsColumnsLeftAction Cb (C z t) (X z)
  let y (z : ℂ) (t : ℝ) :=
    hsColumnsLeftAction B (R z t) (hsColumnsRightAction B (Y z) (C z t))
  let xp (z : ℂ) (t : ℝ) := ((t/a^2:ℝ):ℂ) •
    (hsColumnsLeftAction Cb (Cp z t) (X z)+hsColumnsLeftAction Cb (C z t) (deriv X z))
  let yp (z : ℂ) (t : ℝ) :=
    hsColumnsLeftAction B (Rp z t) (hsColumnsRightAction B (Y z) (C z t))+
      hsColumnsLeftAction B (R z t)
        (hsColumnsRightAction B (deriv Y z) (C z t)+
          hsColumnsRightAction B (Y z) (Cp z t))
  let F (z : ℂ) (t : ℝ) := hsRectangularTrace B Cb (x z t) (y z t)
  let Fp (z : ℂ) (t : ℝ) :=
    hsRectangularTrace B Cb (xp z t) (y z t)+hsRectangularTrace B Cb (x z t) (yp z t)
  have hM : DifferentiableOn ℂ M T :=
    (D.correctedMatrixMultiplier_holomorphic hl (γ:ℂ)).mono inter_subset_left
  have hA : DifferentiableOn ℂ A T :=
    (D.correctedMatrixCompression_holomorphic hs hl (γ:ℂ)).mono inter_subset_left
  have hX : DifferentiableOn ℂ X T :=
    (D.correctedMatrixOffLeftColumns_holomorphic hs b c hl (γ:ℂ)).mono inter_subset_left
  have hY : DifferentiableOn ℂ Y T :=
    (D.correctedMatrixOffRightColumns_holomorphic hs b c hl (γ:ℂ)).mono inter_subset_left
  have hγdisk (z : ℂ) (hz : z∈T) : ‖(γ:ℂ)-(γ:ℂ)‖≤D.gammaDiskRadius z := by
    simp only [sub_self,norm_zero]
    exact (D.gammaDiskRadius_pos hz.2).le
  have hMpos (z : ℂ) (hz : z∈T) (s : ℝ) (hs' : 0<s) :
      (s:ℂ)∈resolventSet ℂ (M z) :=
    D.correctedMatrixMultiplier_disk_resolvent hl hs' γ hγ hz.1 hz.2 (hγdisk z hz)
  have hApos (z : ℂ) (hz : z∈T) (s : ℝ) (hs' : 0<s) :
      (s:ℂ)∈resolventSet ℂ (A z) :=
    D.correctedMatrixCompression_disk_resolvent hs b hl γ hγ hz.1 hz.2 (hγdisk z hz)
      (Complex.ofReal_ne_zero.mpr hs'.ne') (by simp)
  have hreg (z : ℂ) (hz : z∈T) :
      LogRayRegular ((a:ℂ)⁻¹ • M z) ∧ LogRayRegular ((a:ℂ)⁻¹ • A z) :=
    ⟨logRayRegular_of_positive_resolvent _ ha (hMpos z hz),
      logRayRegular_of_positive_resolvent _ ha (hApos z hz)⟩
  have hproj : ∀ p∈S,p.1∈T := fun p hp => hdisk hp.1
  have hRc : ContinuousOn (fun p : ℂ × ℝ => R p.1 p.2) S :=
    logRayInverse_uncurry_continuousOn_local
      (hM.continuousOn.comp continuous_fst.continuousOn hproj) (a:ℂ)⁻¹
      (fun p hp => (hreg p.1 (hproj p hp)).1 p.2 hp.2)
  have hCc : ContinuousOn (fun p : ℂ × ℝ => C p.1 p.2) S :=
    logRayInverse_uncurry_continuousOn_local
      (hA.continuousOn.comp continuous_fst.continuousOn hproj) (a:ℂ)⁻¹
      (fun p hp => (hreg p.1 (hproj p hp)).2 p.2 hp.2)
  have hMc : ContinuousOn (fun p : ℂ × ℝ => deriv M p.1) S :=
    (hM.deriv hT).continuousOn.comp continuous_fst.continuousOn hproj
  have hAc : ContinuousOn (fun p : ℂ × ℝ => deriv A p.1) S :=
    (hA.deriv hT).continuousOn.comp continuous_fst.continuousOn hproj
  have hcoef : ContinuousOn (fun p : ℂ × ℝ => (p.2:ℂ)*(a:ℂ)⁻¹) S := by fun_prop
  have hscale : ContinuousOn (fun p : ℂ × ℝ => ((p.2/a^2:ℝ):ℂ)) S := by fun_prop
  have hRpc : ContinuousOn (fun p : ℂ × ℝ => Rp p.1 p.2) S :=
    (hRc.mul (hcoef.smul hMc)).mul hRc
  have hCpc : ContinuousOn (fun p : ℂ × ℝ => Cp p.1 p.2) S :=
    (hCc.mul (hcoef.smul hAc)).mul hCc
  have hXc : ContinuousOn (fun p : ℂ × ℝ => X p.1) S :=
    hX.continuousOn.comp continuous_fst.continuousOn hproj
  have hYc : ContinuousOn (fun p : ℂ × ℝ => Y p.1) S :=
    hY.continuousOn.comp continuous_fst.continuousOn hproj
  have hXpc : ContinuousOn (fun p : ℂ × ℝ => deriv X p.1) S :=
    (hX.deriv hT).continuousOn.comp continuous_fst.continuousOn hproj
  have hYpc : ContinuousOn (fun p : ℂ × ℝ => deriv Y p.1) S :=
    (hY.deriv hT).continuousOn.comp continuous_fst.continuousOn hproj
  have hxc : ContinuousOn (fun p : ℂ × ℝ => x p.1 p.2) S :=
    hscale.smul (hsColumnsLeftAction_continuousOn Cb hCc hXc)
  have hyc : ContinuousOn (fun p : ℂ × ℝ => y p.1 p.2) S :=
    hsColumnsLeftAction_continuousOn B hRc (hsColumnsRightAction_continuousOn B hYc hCc)
  have hxpc : ContinuousOn (fun p : ℂ × ℝ => xp p.1 p.2) S :=
    hscale.smul ((hsColumnsLeftAction_continuousOn Cb hCpc hXc).add
      (hsColumnsLeftAction_continuousOn Cb hCc hXpc))
  have hypc : ContinuousOn (fun p : ℂ × ℝ => yp p.1 p.2) S :=
    (hsColumnsLeftAction_continuousOn B hRpc
      (hsColumnsRightAction_continuousOn B hYc hCc)).add
        (hsColumnsLeftAction_continuousOn B hRc
          ((hsColumnsRightAction_continuousOn B hYpc hCc).add
            (hsColumnsRightAction_continuousOn B hYc hCpc)))
  have htrace {v : ℂ × ℝ → ℓ²(Fin (K+1) × κ,
        PiLp 2 (fun _ : Fin (K+1) => ComplexDomainL2 Ω))}
      {w : ℂ × ℝ → ℓ²(Fin (K+1) × ι,
        PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)))}
      (hv : ContinuousOn v S) (hw : ContinuousOn w S) :
      ContinuousOn (fun p => hsRectangularTrace B Cb (v p) (w p)) S := by
    simpa only [Function.comp_def,hsRectangularTraceMap_apply] using
      ((hsRectangularTraceMap B Cb).continuous.comp_continuousOn hv).clm_apply hw
  have hFc : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2) S := htrace hxc hyc
  have hFpc : ContinuousOn (fun p : ℂ × ℝ => Fp p.1 p.2) S :=
    (htrace hxpc hyc).add (htrace hxc hypc)
  have hFd (z : ℂ) (hz : z∈closedBall z₀ r) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      HasDerivAt (fun z => F z t) (Fp z t) z := by
    have hMz := (hM z (hdisk hz)).differentiableAt (hT.mem_nhds (hdisk hz))
    have hAz := (hA z (hdisk hz)).differentiableAt (hT.mem_nhds (hdisk hz))
    have hXz := (hX z (hdisk hz)).differentiableAt (hT.mem_nhds (hdisk hz))
    have hYz := (hY z (hdisk hz)).differentiableAt (hT.mem_nhds (hdisk hz))
    have hrz : HasDerivAt (fun z => R z t) (Rp z t) z :=
      logRayInverse_parameter_hasDerivAt (a:ℂ)⁻¹ t hMz.hasDerivAt
        ((hreg z (hdisk hz)).1 t ht)
    have hcz : HasDerivAt (fun z => C z t) (Cp z t) z :=
      logRayInverse_parameter_hasDerivAt (a:ℂ)⁻¹ t hAz.hasDerivAt
        ((hreg z (hdisk hz)).2 t ht)
    have hx : HasDerivAt (fun z => x z t) (xp z t) z := by
      convert (hsColumnsLeftAction_complex_hasDerivAt Cb hcz hXz.hasDerivAt).const_smul
        ((t/a^2:ℝ):ℂ) using 1
    have hy : HasDerivAt (fun z => y z t) (yp z t) z :=
      hsColumnsLeftAction_complex_hasDerivAt B hrz
        (hsColumnsRightAction_complex_hasDerivAt B hYz.hasDerivAt hcz)
    exact hsRectangularTrace_complex_hasDerivAt B Cb hx hy
  have hInt := intervalIntegral_hasDerivAt_of_continuousOn_disk_prod
    (mem_ball_self hr) hFc hFpc hFd
  have heq (z : ℂ) (hz : z∈T) :
      D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a z=∫ t in (0:ℝ)..1,F z t := by
    rw [(D.correctedMatrixPrincipalLogTrace_ray_identity hs b c hl ha γ hγ
      hz.1 hz.2 (hγdisk z hz)).2]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hF (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
        (columnOperator Cb (x z t)).comp (columnOperator B (y z t))=
          relativeRayLogIntegrand U (M z) a t := by
      dsimp only [x,y,X,Y,B,Cb]
      simp only [map_smul,columnOperator_leftAction,columnOperator_rightAction,
        D.correctedMatrixOffLeftColumns_operator hs b c,
        D.correctedMatrixOffRightColumns_operator hs b c,smul_comp,comp_assoc]
      exact (relativeRayLogIntegrand_fixed_HS_factor U (M z) ha
        (hMpos z hz) (hApos z hz) ht).symm
    dsimp only [F]
    rw [hsRectangularTrace_eq]
    simp_rw [hF t ⟨ht.1.le,ht.2⟩,
      relativeRayLogIntegrand_eq_resolvent U (M z) ha ht.1
        (hMpos z hz (a/t) (div_pos ha ht.1)) (hApos z hz (a/t) (div_pos ha ht.1)),
      smul_apply,inner_smul_right]
    rw [tsum_mul_left]
    rfl
  have he : (fun z => D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a z)=ᶠ[𝓝 z₀]
      (fun z => ∫ t in (0:ℝ)..1,F z t) := by
    filter_upwards [hT.mem_nhds hz₀] with z hz
    exact heq z hz
  exact hInt.differentiableAt.congr_of_eventuallyEq he

include c in
theorem correctedMatrixPrincipalLogTrace_upper_holomorphic {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2) :
    DifferentiableOn ℂ (fun z => D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a z)
      (primaryUpperStrip m) := by
  intro z hz
  exact (D.correctedMatrixPrincipalLogTrace_upper_differentiableAt hs b c hl ha γ hγ hz).differentiableWithinAt

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Cauchy–Green for the original full vector trace-log

The matrix multiplier and its domain compression are retained.
All analytic premises are consumed from their proved upper-strip
holomorphy. Correction level and spectral level remain independent.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Complex Set
open scoped Topology InnerProductSpace ENNReal ContDiff
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
theorem correctedMatrixPrincipalLogTrace_cauchyGreen {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {x₀ x₁ u₀ η : ℝ} (hxx : x₀ ≤ x₁)
    (hx₀ : -(1/1000:ℝ) < x₀) (hx₁ : x₁ < (1/1000:ℝ))
    (hu₀ : 0 < u₀) (huHeight : u₀ < primaryStripHeight n)
    (hη : 0 < η) (hηu : η ≤ u₀) (hφ₀ : x₀ ∉ tsupport φ) (hφ₁ : x₁ ∉ tsupport φ) :
    (∫ x in x₀..x₁,averagingDensityExtension densityVerticalBump φ u₀ (x+η*I)*
      D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a (x+η*I))=
        ∫ x in x₀..x₁,∫ y in η..u₀,
          D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a (x+y*I)*
            greenDerivative (averagingDensityExtension densityVerticalBump φ u₀) (x+y*I) := by
  have hrect : Icc x₀ x₁ ×ℂ Icc η u₀ ⊆ primaryUpperStrip n := by
    intro z hz
    rcases mem_reProdIm.mp hz with ⟨hx,hy⟩
    have him : 0 < z.im := hη.trans_le hy.1
    refine ⟨⟨abs_lt.mpr ⟨hx₀.trans_le hx.1,hx.2.trans_lt hx₁⟩,?_⟩,him⟩
    rw [abs_of_pos him]
    exact hy.2.trans_lt huHeight
  have hG := D.correctedMatrixPrincipalLogTrace_upper_holomorphic hs b c hl ha γ hγ
  apply averagingDensity_cauchyGreen hφ hxx hu₀ hη hηu hφ₀ hφ₁
  · exact hG.continuousOn.mono hrect
  · intro z hz
    have hz' : z ∈ Icc x₀ x₁ ×ℂ Icc η u₀ :=
      mem_reProdIm.mpr ⟨⟨hz.1.1.le,hz.1.2.le⟩,⟨hz.2.1.le,hz.2.2.le⟩⟩
    exact D.correctedMatrixPrincipalLogTrace_upper_differentiableAt hs b c hl ha γ hγ (hrect hz')

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Cauchy–Green for the primary principal log trace

Every holomorphy and continuity premise of the analytic identity is
proved here for the original diagonal trace. The lower height remains
strictly positive; no real-boundary count is assumed or asserted.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Complex Set
open scoped Topology InnerProductSpace ENNReal ContDiff
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
omit [Countable κ] in
/-- The finite-height averaging identity, for a rectangle
inside the proved actual strip. No analytic or trace estimate is a
caller hypothesis. Correction level l and spectral level a are separate. -/
theorem correctedPrincipalLogTrace_cauchyGreen {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {x₀ x₁ u₀ η : ℝ} (hxx : x₀≤x₁)
    (hx₀ : -(1/1000:ℝ)<x₀) (hx₁ : x₁<(1/1000:ℝ))
    (hu₀ : 0<u₀) (huHeight : u₀<primaryStripHeight n)
    (hη : 0<η) (hηu : η≤u₀) (hφ₀ : x₀∉tsupport φ) (hφ₁ : x₁∉tsupport φ) :
    (∫ x in x₀..x₁,averagingDensityExtension densityVerticalBump φ u₀ (x+η*I)*
      D.correctedPrincipalLogTrace hs b hl (γ:ℂ) a (x+η*I))=
        ∫ x in x₀..x₁,∫ y in η..u₀,
          D.correctedPrincipalLogTrace hs b hl (γ:ℂ) a (x+y*I)*
            greenDerivative (averagingDensityExtension densityVerticalBump φ u₀) (x+y*I) := by
  have hrect : Icc x₀ x₁ ×ℂ Icc η u₀⊆primaryUpperStrip n := by
    intro z hz
    rcases mem_reProdIm.mp hz with ⟨hx,hy⟩
    have him : 0<z.im := hη.trans_le hy.1
    refine ⟨⟨abs_lt.mpr ⟨hx₀.trans_le hx.1,hx.2.trans_lt hx₁⟩,?_⟩,him⟩
    rw [abs_of_pos him]
    exact hy.2.trans_lt huHeight
  have hG := D.correctedPrincipalLogTrace_upper_holomorphic hs b c hl ha γ hγ
  apply averagingDensity_cauchyGreen hφ hxx hu₀ hη hηu hφ₀ hφ₁
  · exact hG.continuousOn.mono hrect
  · intro z hz
    have hz' : z ∈ Icc x₀ x₁ ×ℂ Icc η u₀ :=
      mem_reProdIm.mpr ⟨⟨hz.1.1.le,hz.1.2.le⟩,⟨hz.2.1.le,hz.2.2.le⟩⟩
    exact D.correctedPrincipalLogTrace_upper_differentiableAt hs b c hl ha γ hγ (hrect hz')

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## The Cauchy–Green bound for the inclusive relative count

Apply the trace estimate before sending the lower height to zero.
Keeping all twelve weights in the Fourier kernel allows the primary and
divided families to be summed before averaging. The next estimates
control the mass of the kernel.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal ContDiff
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)

def primaryAveragingFactor (a u₀ C H : ℝ) : ℝ :=
  (4*(1+2*(8*Real.exp 8)))*
    (4800*(Real.exp 8)^2/profileSlope D.t)^3*
    (a⁻¹^2/2+a⁻¹^3/3)*(C+192*C*H/u₀^6)

lemma primaryAveragingFactor_nonneg (a u₀ : ℝ) {C H : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H) (ha : 0 < a) :
    0 ≤ D.primaryAveragingFactor a u₀ C H := by
  unfold primaryAveragingFactor
  have hSlope := profileSlope_pos D.t
  positivity

def primaryAveragingKernelMass {Ω : Set (Ambient d)} {l : ℝ} (hl : 0 < l)
    (γ x₀ x₁ u₀ : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioc x₀ x₁,∫⁻ u in Ioc (0:ℝ) u₀,
    ENNReal.ofReal (u^2)*
      D.weightedKernel (Ω := Ω) hl (γ:ℂ) ((x:ℂ)+u*Complex.I)

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
lemma primaryGreenTrace_norm_le_kernel {l a : ℝ} (hl : 0 < l) (ha : 0 < a)
    (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {C H : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hb : ∀ k ≤ 6,∀ x,|iteratedDeriv k φ x| ≤ C)
    (hHbound : ∀ x,|deriv (densityVerticalBump : ℝ → ℝ) x| ≤ H)
    {u₀ : ℝ} (hu₀ : 0 < u₀) (hu₁ : u₀ ≤ 1)
    {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0 < z.im) (hheight : z.im ≤ u₀) :
    ‖D.correctedPrincipalLogTrace hs b hl (γ:ℂ) a z*
      greenDerivative (averagingDensityExtension densityVerticalBump φ u₀) z‖ ≤
        D.primaryAveragingFactor a u₀ C H*z.im^2*
          (D.weightedKernel (Ω := Ω) hl (γ:ℂ) z).toReal := by
  have hdisk : ‖(γ:ℂ)-(γ:ℂ)‖ ≤ D.gammaDiskRadius z :=
    by simpa using (D.gammaDiskRadius_pos hu).le
  have hG := D.correctedPrincipalLogTrace_weighted_bound hs b c
    hl ha γ hγ hz hu hdisk
  have hΦ := averagingDensityExtension_bound hφ hC hH hb hHbound
    hu₀ hu₁ ⟨hu.le,hheight⟩
  have hSector := D.gammaDiskSector_pos hu
  have hm := mul_le_mul hG hΦ (norm_nonneg _)
    (by positivity : 0 ≤ (4*(1+2*(8*Real.exp 8)))*(D.gammaDiskSector z)⁻¹^3*
      (a⁻¹^2/2+a⁻¹^3/3)*(D.weightedKernel (Ω := Ω) hl (γ:ℂ) z).toReal)
  rw [norm_mul]
  refine hm.trans_eq ?_
  unfold primaryAveragingFactor gammaDiskSector sectorScale
  field_simp;
   ring

include c in
set_option maxHeartbeats 1200000 in
theorem correctedPrincipalLogTrace_finiteHeight_kernel_bound {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {C H : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hb : ∀ k ≤ 6,∀ x,|iteratedDeriv k φ x| ≤ C)
    (hHbound : ∀ x,|deriv (densityVerticalBump : ℝ → ℝ) x| ≤ H)
    {x₀ x₁ u₀ η : ℝ} (hxx : x₀ ≤ x₁)
    (hx₀ : -(1/1000:ℝ) < x₀) (hx₁ : x₁ < (1/1000:ℝ))
    (hu₀ : 0 < u₀) (huHeight : u₀ < primaryStripHeight n)
    (hη : 0 < η) (hηu : η ≤ u₀) (hφ₀ : x₀ ∉ tsupport φ) (hφ₁ : x₁ ∉ tsupport φ) :
    ENNReal.ofReal (|(∫ x in Icc x₀ x₁,
      averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+η*Complex.I)*
        D.correctedPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+η*Complex.I)).im|) ≤
      ENNReal.ofReal (D.primaryAveragingFactor a u₀ C H)*
        D.primaryAveragingKernelMass (Ω := Ω) hl γ x₀ x₁ u₀ := by
  let F (x u : ℝ) : ℂ := D.correctedPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)*
    greenDerivative (averagingDensityExtension densityVerticalBump φ u₀) ((x:ℂ)+u*Complex.I)
  have hCG := D.correctedPrincipalLogTrace_cauchyGreen hs b c
    hl ha γ hγ hφ hxx hx₀ hx₁ hu₀ huHeight hη hηu hφ₀ hφ₁
  rw [intervalIntegral.integral_of_le hxx,← integral_Icc_eq_integral_Ioc] at hCG
  have he : (∫ x in Icc x₀ x₁,
      averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+η*Complex.I)*
        D.correctedPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+η*Complex.I))=
      ∫ x in Ioc x₀ x₁,∫ u in Ioc η u₀,F x u := by
    rw [hCG,intervalIntegral.integral_of_le hxx]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => intervalIntegral.integral_of_le hηu
  rw [he]
  calc
    _ ≤ ‖∫ x in Ioc x₀ x₁,∫ u in Ioc η u₀,F x u‖ₑ := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (Complex.abs_im_le_norm _)
    _ ≤ ∫⁻ x in Ioc x₀ x₁,‖∫ u in Ioc η u₀,F x u‖ₑ :=
      eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ x in Ioc x₀ x₁,∫⁻ u in Ioc η u₀,‖F x u‖ₑ :=
      lintegral_mono fun x => eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ x in Ioc x₀ x₁,∫⁻ u in Ioc η u₀,
        ENNReal.ofReal (D.primaryAveragingFactor a u₀ C H)*
          (ENNReal.ofReal (u^2)*D.weightedKernel (Ω := Ω) hl (γ:ℂ) ((x:ℂ)+u*Complex.I)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hup : 0 < u := hη.trans hu.1
      have hz : (x:ℂ)+u*Complex.I ∈ primaryStrip n :=
        ⟨by simpa using abs_lt.mpr ⟨hx₀.trans hx.1,hx.2.trans_lt hx₁⟩,
          by simpa [abs_of_pos hup] using hu.2.trans_lt huHeight⟩
      have hnorm := D.primaryGreenTrace_norm_le_kernel hs b c hl ha γ hγ hφ
        hC hH hb hHbound hu₀ (huHeight.le.trans (primaryStripHeight_le_one n)) hz
        (by simpa using hup) (by simpa using hu.2)
      change ‖F x u‖ ≤ _ at hnorm
      rw [← ofReal_norm]
      have hi := ENNReal.ofReal_le_ofReal hnorm
      simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
        Complex.I_im,Complex.I_re,mul_one,mul_zero,zero_mul,sub_zero,add_zero,zero_add,
        ENNReal.ofReal_mul (mul_nonneg (D.primaryAveragingFactor_nonneg a u₀ hC hH ha)
          (sq_nonneg u)),ENNReal.ofReal_mul (D.primaryAveragingFactor_nonneg a u₀ hC hH ha),
        ENNReal.ofReal_mul (sq_nonneg u),
        ENNReal.ofReal_toReal (D.weightedKernel_lt_top hs c b hl (γ:ℂ) _).ne,mul_assoc] using hi
    _ = ENNReal.ofReal (D.primaryAveragingFactor a u₀ C H)*
        (∫⁻ x in Ioc x₀ x₁,∫⁻ u in Ioc η u₀,
          ENNReal.ofReal (u^2)*D.weightedKernel (Ω := Ω) hl (γ:ℂ) ((x:ℂ)+u*Complex.I)) := by
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := mul_le_mul_right (lintegral_mono fun x =>
      lintegral_mono_set (Ioc_subset_Ioc_left hη.le)) _

include b c in
set_option maxHeartbeats 1200000 in
/-- The original relative trace bounds the full actual inclusive
compression count. Density constants are obtained from the given
smooth compactly supported function, rather than assumed estimates. -/
theorem inclusive_relative_count_cauchyGreen_kernel_bound {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ C H : ℝ,0 ≤ C ∧ 0 ≤ H ∧ ∀ (l a γ x₀ x₁ u₀ : ℝ)
      (hl : 0 < l) (_ha : 0 < a) (_hγ : |γ| * (1+4/l) ≤ 1/2),
      x₀ ≤ x₁ → -(1/1000:ℝ) < x₀ → x₁ < (1/1000:ℝ) →
      0 < u₀ → u₀ < primaryStripHeight n → x₀ ∉ tsupport φ → x₁ ∉ tsupport φ →
      ENNReal.ofReal (|Real.pi*(∫ x in Icc x₀ x₁,φ x*
        ((compactInclusiveCount (D.correctedCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ)-
          realVolume Ω*(∫ ξ,if a ≤ (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re
            then (1:ℝ) else 0 ∂angularFrequencyMeasure d)))|) ≤
        ENNReal.ofReal (D.primaryAveragingFactor a u₀ C H)*
          D.primaryAveragingKernelMass (Ω := Ω) hl γ x₀ x₁ u₀ := by
  obtain ⟨C,hC,hb⟩ := density_derivatives_bounded hφ hc
  obtain ⟨H,hH,hHbound⟩ := densityVerticalBump_derivative_bounded
  refine ⟨C,H,hC,hH,?_⟩
  intro l a γ x₀ x₁ u₀ hl ha hγ hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁
  have ht := (D.correctedPrincipalLogTrace_inclusive_relative_count_tendsto hs b c
    hl ha γ hγ hφ hc hxx hx₀ hx₁ hu₀).2
  have ht' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht.abs
  apply le_of_tendsto ht'
  have hsmall : ∀ᶠ η : ℝ in 𝓝 (0:ℝ),η < u₀ := gt_mem_nhds hu₀
  filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := (0:ℝ))] with η hηu hη
  exact D.correctedPrincipalLogTrace_finiteHeight_kernel_bound hs b c
    hl ha γ hγ hφ hC hH hb hHbound hxx hx₀ hx₁ hu₀ huHeight hη hηu.le hφ₀ hφ₁

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## The Fourier kernel bound for the inclusive matrix count

We combine the matrix trace estimate with its integrated boundary limit.
The numerical factor from scalar averaging also works for the matrix
compression. Kernel finiteness is proved in the averaging argument.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal ContDiff
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)

def matrixAveragingKernelMass (Ω : Set (Ambient d)) (l γ x₀ x₁ u₀ : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioc x₀ x₁,∫⁻ u in Ioc (0:ℝ) u₀,
    ENNReal.ofReal (u^2)*
      D.weightedMatrixKernel Ω l (γ:ℂ) ((x:ℂ)+u*Complex.I)

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
lemma matrixGreenTrace_norm_le_kernel {l a : ℝ} (hl : 0 < l) (ha : 0 < a)
    (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {C H : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hb : ∀ k ≤ 6,∀ x,|iteratedDeriv k φ x| ≤ C)
    (hHbound : ∀ x,|deriv (densityVerticalBump : ℝ → ℝ) x| ≤ H)
    {u₀ : ℝ} (hu₀ : 0 < u₀) (hu₁ : u₀ ≤ 1)
    {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0 < z.im) (hheight : z.im ≤ u₀) :
    ‖D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a z*
      greenDerivative (averagingDensityExtension densityVerticalBump φ u₀) z‖ ≤
        D.primaryAveragingFactor a u₀ C H*z.im^2*
          (D.weightedMatrixKernel Ω l (γ:ℂ) z).toReal := by
  have hdisk : ‖(γ:ℂ)-(γ:ℂ)‖ ≤ D.gammaDiskRadius z :=
    by simpa using (D.gammaDiskRadius_pos hu).le
  have hG := D.correctedMatrixPrincipalLogTrace_weighted_bound hs b c
    hl ha γ hγ hz hu hdisk
  have hΦ := averagingDensityExtension_bound hφ hC hH hb hHbound
    hu₀ hu₁ ⟨hu.le,hheight⟩
  have hSector := D.gammaDiskSector_pos hu
  have hm := mul_le_mul hG hΦ (norm_nonneg _)
    (by positivity : 0 ≤ (4*(1+2*(8*Real.exp 8)))*(D.gammaDiskSector z)⁻¹^3*
      (a⁻¹^2/2+a⁻¹^3/3)*(D.weightedMatrixKernel Ω l (γ:ℂ) z).toReal)
  rw [norm_mul]
  refine hm.trans_eq ?_
  unfold primaryAveragingFactor gammaDiskSector sectorScale
  field_simp;
   ring

include c in
set_option maxHeartbeats 1200000 in
theorem correctedMatrixPrincipalLogTrace_finiteHeight_kernel_bound {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {C H : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hb : ∀ k ≤ 6,∀ x,|iteratedDeriv k φ x| ≤ C)
    (hHbound : ∀ x,|deriv (densityVerticalBump : ℝ → ℝ) x| ≤ H)
    {x₀ x₁ u₀ η : ℝ} (hxx : x₀ ≤ x₁)
    (hx₀ : -(1/1000:ℝ) < x₀) (hx₁ : x₁ < (1/1000:ℝ))
    (hu₀ : 0 < u₀) (huHeight : u₀ < primaryStripHeight n)
    (hη : 0 < η) (hηu : η ≤ u₀) (hφ₀ : x₀ ∉ tsupport φ) (hφ₁ : x₁ ∉ tsupport φ) :
    ENNReal.ofReal (|(∫ x in Icc x₀ x₁,
      averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+η*Complex.I)*
        D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+η*Complex.I)).im|) ≤
      ENNReal.ofReal (D.primaryAveragingFactor a u₀ C H)*
        D.matrixAveragingKernelMass Ω l γ x₀ x₁ u₀ := by
  let F (x u : ℝ) : ℂ := D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)*
    greenDerivative (averagingDensityExtension densityVerticalBump φ u₀) ((x:ℂ)+u*Complex.I)
  have hCG := D.correctedMatrixPrincipalLogTrace_cauchyGreen hs b c
    hl ha γ hγ hφ hxx hx₀ hx₁ hu₀ huHeight hη hηu hφ₀ hφ₁
  rw [intervalIntegral.integral_of_le hxx,← integral_Icc_eq_integral_Ioc] at hCG
  have he : (∫ x in Icc x₀ x₁,
      averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+η*Complex.I)*
        D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+η*Complex.I))=
      ∫ x in Ioc x₀ x₁,∫ u in Ioc η u₀,F x u := by
    rw [hCG,intervalIntegral.integral_of_le hxx]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => intervalIntegral.integral_of_le hηu
  rw [he]
  calc
    _ ≤ ‖∫ x in Ioc x₀ x₁,∫ u in Ioc η u₀,F x u‖ₑ := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (Complex.abs_im_le_norm _)
    _ ≤ ∫⁻ x in Ioc x₀ x₁,‖∫ u in Ioc η u₀,F x u‖ₑ :=
      eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ x in Ioc x₀ x₁,∫⁻ u in Ioc η u₀,‖F x u‖ₑ :=
      lintegral_mono fun x => eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ x in Ioc x₀ x₁,∫⁻ u in Ioc η u₀,
        ENNReal.ofReal (D.primaryAveragingFactor a u₀ C H)*
          (ENNReal.ofReal (u^2)*D.weightedMatrixKernel Ω l (γ:ℂ) ((x:ℂ)+u*Complex.I)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hup : 0 < u := hη.trans hu.1
      have hz : (x:ℂ)+u*Complex.I ∈ primaryStrip n :=
        ⟨by simpa using abs_lt.mpr ⟨hx₀.trans hx.1,hx.2.trans_lt hx₁⟩,
          by simpa [abs_of_pos hup] using hu.2.trans_lt huHeight⟩
      have hnorm := D.matrixGreenTrace_norm_le_kernel hs b c hl ha γ hγ hφ
        hC hH hb hHbound hu₀ (huHeight.le.trans (primaryStripHeight_le_one n)) hz
        (by simpa using hup) (by simpa using hu.2)
      change ‖F x u‖ ≤ _ at hnorm
      rw [← ofReal_norm]
      have hi := ENNReal.ofReal_le_ofReal hnorm
      simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
        Complex.I_im,Complex.I_re,mul_one,mul_zero,zero_mul,sub_zero,add_zero,zero_add,
        ENNReal.ofReal_mul (mul_nonneg (D.primaryAveragingFactor_nonneg a u₀ hC hH ha)
          (sq_nonneg u)),ENNReal.ofReal_mul (D.primaryAveragingFactor_nonneg a u₀ hC hH ha),
        ENNReal.ofReal_mul (sq_nonneg u),
        ENNReal.ofReal_toReal (D.weightedMatrixKernel_lt_top hs b c hl (γ:ℂ) _).ne,mul_assoc] using hi
    _ = ENNReal.ofReal (D.primaryAveragingFactor a u₀ C H)*
        (∫⁻ x in Ioc x₀ x₁,∫⁻ u in Ioc η u₀,
          ENNReal.ofReal (u^2)*D.weightedMatrixKernel Ω l (γ:ℂ) ((x:ℂ)+u*Complex.I)) := by
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := mul_le_mul_right (lintegral_mono fun x =>
      lintegral_mono_set (Ioc_subset_Ioc_left hη.le)) _

include b c in
set_option maxHeartbeats 1200000 in
theorem inclusive_matrix_relative_count_cauchyGreen_kernel_bound {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ C H : ℝ,0 ≤ C ∧ 0 ≤ H ∧ ∀ (l a γ x₀ x₁ u₀ : ℝ)
      (hl : 0 < l) (_ha : 0 < a) (_hγ : |γ| * (1+4/l) ≤ 1/2),
      x₀ ≤ x₁ → -(1/1000:ℝ) < x₀ → x₁ < (1/1000:ℝ) →
      0 < u₀ → u₀ < primaryStripHeight n → x₀ ∉ tsupport φ → x₁ ∉ tsupport φ →
      ENNReal.ofReal (|Real.pi*(∫ x in Icc x₀ x₁,φ x*
        ((compactInclusiveCount (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ)-
          realVolume Ω*(∫ ξ,if a ≤ (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re
            then (1:ℝ) else 0 ∂angularFrequencyMeasure d)))|) ≤
        ENNReal.ofReal (D.primaryAveragingFactor a u₀ C H)*
          D.matrixAveragingKernelMass Ω l γ x₀ x₁ u₀ := by
  obtain ⟨C,hC,hb⟩ := density_derivatives_bounded hφ hc
  obtain ⟨H,hH,hHbound⟩ := densityVerticalBump_derivative_bounded
  refine ⟨C,H,hC,hH,?_⟩
  intro l a γ x₀ x₁ u₀ hl ha hγ hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁
  have ht := (D.correctedMatrixPrincipalLogTrace_inclusive_relative_count_tendsto hs b c
    hl ha γ hγ hφ hc hxx hx₀ hx₁ hu₀).2
  have ht' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht.abs
  apply le_of_tendsto ht'
  have hsmall : ∀ᶠ η : ℝ in 𝓝 (0:ℝ),η < u₀ := gt_mem_nhds hu₀
  filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := (0:ℝ))] with η hηu hη
  exact D.correctedMatrixPrincipalLogTrace_finiteHeight_kernel_bound hs b c
    hl ha γ hγ hφ hC hH hb hHbound hxx hx₀ hx₁ hu₀ huHeight hη hηu.le hφ₀ hφ₁

end PrimaryProfileData
end HighDimPolya

end
end
