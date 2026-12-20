/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Matrix.Axis
public import HighDimPolya.Matrix.Translation
import Mathlib.Tactic

/-! # Joint cyclic control of the mask error -/

/-! ## Lift-mask error bounded by the Gaussian projection cost

The mask difference is deduced from its actual derivatives. The two-endpoint
matrix correlation supplies Gaussian decay before integration against the
Fourier-intensity probability measure. No kernel estimate is a premise.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real NNReal ENNReal InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 250000

lemma primary_frozenZ_endpoint_scale {K : ℕ} (t : ℝ)
    (hscale : 32*((24:ℝ)+96/profileRatio t+1)≤K) :
    16*primaryEndpointExponent t≤(K:ℝ) := by
  have hh : 0≤1/profileRatio t := by positivity [profileRatio_pos t]
  unfold primaryEndpointExponent
  simp only [div_eq_mul_inv] at hscale hh ⊢
  linarith only [hscale,hh]

set_option maxHeartbeats 1800000 in
/-- The actual two-endpoint mask remainder at E=d/2. The
derivative constant belongs only to the refinement error term. -/
theorem actual_primary_frozenZ_lift_mask_error_bound {n J K m : ℕ}
    (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 32*((24:ℝ)+96/profileRatio t+1)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (band : PrimaryBandWindow m e he ρ σ)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    (hwidth : ∀ i : Fin K,|r (e (Fin.natAdd (J+1) i))|≤1/(K:ℝ))
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m) (hu : 0≤z.im)
    {Ω : Set (Ambient (n+((J+1)+K)))}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    {ι : Type*} (s : Finset ι) (u : ι → Ambient K → ℝ) (C : ι → ℝ≥0)
    (hdu : ∀ i,Differentiable ℝ (u i)) (hb : ∀ i ξ,|u i ξ|≤1)
    (hC : ∀ i ξ,‖fderiv ℝ (u i) ξ‖₊≤C i) :
    let D := bandPrimaryProfileData (m := m) hK e he t
      (primaryProfile_scale_of_power (k := 24) (M := 24) (by norm_num)
        (primary_frozenZ_scale_twentyFour hscale)) hρ hρ' hσ band
    let T := D.freezeY r hj
    let Q := primarySupportFrame e he
    T.matrixMaskKernelError s (fun i ξ => u i (Q ξ).1.1) Ω l γ z≤
      ENNReal.ofReal (2^12*(∑ i ∈ s,(2*(C i:ℝ))^2)*
        primaryEndpointMidpointConstant t γ*
          weylTerm Ω (((n+((J+1)+K):ℕ):ℝ)/2))*
        (∫⁻ v,ENNReal.ofReal (‖(Q v).1.1‖^2*Real.exp (-‖v‖^2/16))
          ∂fourierIntensityMeasure Ω) := by
  dsimp only
  let D := bandPrimaryProfileData (m := m) hK e he t
    (primaryProfile_scale_of_power (k := 24) (M := 24) (by norm_num)
      (primary_frozenZ_scale_twentyFour hscale)) hρ hρ' hσ band
  let T := D.freezeY r hj
  let d := n+((J+1)+K)
  let Q := primarySupportFrame e he
  let U := fun i ξ => u i (Q ξ).1.1
  let P : ℝ := ∑ i ∈ s,(2*(C i:ℝ))^2
  let B : ℝ := 2^12*P*primaryEndpointMidpointConstant t γ*radialWeylDensity d
  let L := fun v : Ambient d => ‖(Q v).1.1‖^2*Real.exp (-‖v‖^2/16)
  have hP : 0≤P := by dsimp [P]; positivity
  have hU : ∀ i,Measurable (U i) := fun i =>
    (hdu i).continuous.measurable.comp Q.continuous.measurable.fst.fst
  have hR : T.R^2=(K:ℝ)/2 := Real.sq_sqrt (by positivity)
  have hdim' : 4*K*(K+2)≤d := by dsimp [d]; nlinarith
  have hE : T.E=(d:ℝ)/2 := rfl
  have hA : 16*primaryEndpointExponent T.t≤(K:ℝ) :=
    primary_frozenZ_endpoint_scale t hscale
  have hr : (∑ i : Fin K,⟪T.realTranslation z,coordinate (T.e i)⟫_ℝ^2)≤1/(K:ℝ) := by
    rw [actual_primary_frozenZ_realTranslation_lift_selection hK e he t
      (primaryProfile_scale_of_power (k := 24) (M := 24) (by norm_num)
        (primary_frozenZ_scale_twentyFour hscale)) hρ hρ' hσ band r hj z]
    exact primary_frozenZ_lift_norm_of_widths hK e he r hwidth
  have hinner (v : Ambient d) :
      (∫⁻ ξ,ENNReal.ofReal (T.matrixMaskTranslationError s U l γ z v ξ)
        ∂angularFrequencyMeasure d)≤ENNReal.ofReal (B*L v) := by
    let c : ℝ := 2^12*P*‖(Q v).1.1‖^2
    have hc : 0≤c := by dsimp [c]; positivity
    have hg := T.weightedMatrixEndpointProduct_gaussian hK hE hR hA hdim' hl γ hz hu hr v
    have hpoint (ξ : Ambient d) : T.matrixMaskTranslationError s U l γ z v ξ≤
        c*T.weightedMatrixEndpointProduct l γ z v ξ := by
      have hm := primary_lift_squared_masks_difference e he s u C hdu hb hC ξ v
      have hw := T.two_endpoint_weighted_matrix_product l γ z (ξ+v) ξ
      have hh := mul_le_mul hw hm
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
        (show 0≤2^12*(T.weight z (ξ+v)^12*‖T.correctedMatrix l γ z (ξ+v)‖)*
          (T.weight z ξ^12*‖T.correctedMatrix l γ z ξ‖) by positivity)
      convert hh using 1 <;>
        dsimp only [PrimaryProfileData.matrixMaskTranslationError,
          PrimaryProfileData.weightedMatrixEndpointProduct,c,P,U,Q] <;> ring
    have hi : (∫⁻ ξ,ENNReal.ofReal (T.matrixMaskTranslationError s U l γ z v ξ)
        ∂angularFrequencyMeasure d)≤
        ∫⁻ ξ,ENNReal.ofReal (c*T.weightedMatrixEndpointProduct l γ z v ξ)
          ∂angularFrequencyMeasure d :=
      lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal (hpoint ξ)
    rw [← ofReal_integral_eq_lintegral_ofReal (hg.1.const_mul c)
      (Filter.Eventually.of_forall fun ξ =>
        mul_nonneg hc (T.weightedMatrixEndpointProduct_nonneg l γ z v ξ)),
      integral_const_mul] at hi
    have hh := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hg.2 hc)
    exact hi.trans (hh.trans_eq (by
      congr 1
      dsimp only [c,B,L,T,D,PrimaryProfileData.freezeY,bandPrimaryProfileData,actualPrimaryProfileData]
      ring))
  rw [T.matrixMaskKernelError_probability s U hU hs hp hf]
  have hh := mul_le_mul_right (lintegral_mono (μ := fourierIntensityMeasure Ω) hinner)
    (volume Ω)
  have hB : 0≤B := by
    dsimp [B]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hP)
      (primaryEndpointMidpointConstant_nonneg _ _)) (radialWeylDensity_pos (by
        dsimp [d]; omega)).le
  simp_rw [ENNReal.ofReal_mul hB] at hh
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hh
  have hV : ENNReal.ofReal (realVolume Ω)=volume Ω := by
    rw [realVolume,domainVolume,ENNReal.ofReal_toReal hf.ne]
  rw [← hV,← mul_assoc,← ENNReal.ofReal_mul
    (show 0≤realVolume Ω from ENNReal.toReal_nonneg)] at hh
  have heq : realVolume Ω*B=2^12*(∑ i ∈ s,(2*(C i:ℝ))^2)*
      primaryEndpointMidpointConstant t γ*weylTerm Ω ((d:ℝ)/2) := by
    dsimp only [B,weylTerm,radialWeylDensity,P]
    ring
  rw [heq,hV] at hh
  exact hh

set_option maxHeartbeats 1600000 in
/-- Source summation-before-averaging estimate. The leading coefficient
does not involve the number or derivatives of the added lift masks. -/
theorem actual_primary_frozenZ_lift_mask_family_bound {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 32*((24:ℝ)+96/profileRatio t+1)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (band : PrimaryBandWindow m e he ρ σ)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    (hwidth : ∀ i : Fin K,|r (e (Fin.natAdd (J+1) i))|≤1/(K:ℝ))
    (hrnorm : ‖(primarySupportFrame e he r).1.2‖≤1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m) (hu : 0≤z.im)
    {Ω : Set (Ambient (n+((J+1)+K)))}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    {ι : Type*} (s : Finset ι) (u : ι → Ambient K → ℝ) (C : ι → ℝ≥0)
    (hdu : ∀ i,Differentiable ℝ (u i)) (hb : ∀ i ξ,|u i ξ|≤1)
    (hC : ∀ i ξ,‖fderiv ℝ (u i) ξ‖₊≤C i)
    {L : ℝ} (hL : 0≤L) (hsum : ∀ ξ,(∑ i ∈ s,u i ξ^4)≤L) :
    let D := bandPrimaryProfileData (m := m) hK e he t
      (primaryProfile_scale_of_power (k := 24) (M := 24) (by norm_num)
        (primary_frozenZ_scale_twentyFour hscale)) hρ hρ' hσ band
    let T := D.freezeY r hj
    let Q := primarySupportFrame e he
    (∑ i ∈ s,(T.withMask (fun ξ => u i (Q ξ).1.1)
      ((hdu i).continuous.measurable.comp Q.continuous.measurable.fst.fst)
      (fun ξ => hb i (Q ξ).1.1)).weightedMatrixKernel Ω l γ z)≤
      ENNReal.ofReal (2*L)*ENNReal.ofReal
        (5*primaryFrozenZWeightedTranslationMassConstant ρ t l γ*
          Real.exp (-(J:ℝ)/32-(m:ℝ)^2/16)*
            weylTerm Ω (((n+((J+1)+K):ℕ):ℝ)/2)*
              heatDeficit Ω (((n+((J+1)+K):ℕ):ℝ)/2))+
        2*(ENNReal.ofReal (2^12*(∑ i ∈ s,(2*(C i:ℝ))^2)*
          primaryEndpointMidpointConstant t γ*
            weylTerm Ω (((n+((J+1)+K):ℕ):ℝ)/2))*
              (∫⁻ v,ENNReal.ofReal (‖(Q v).1.1‖^2*Real.exp (-‖v‖^2/16))
                ∂fourierIntensityMeasure Ω)) := by
  dsimp only
  let Q := primarySupportFrame e he
  have hb' := actual_primary_frozenZ_mask_family_heat_bound hn hK e he t hscale
    hdim hretain hρ hρ' hσ band r hj hwidth hrnorm hl γ hz hs hp hf s
    (fun i ξ => u i (Q ξ).1.1)
    (fun i => (hdu i).continuous.measurable.comp Q.continuous.measurable.fst.fst)
    (fun i ξ => hb i (Q ξ).1.1) hL (fun ξ => hsum (Q ξ).1.1)
  have he' := actual_primary_frozenZ_lift_mask_error_bound hK e he t hscale hdim
    hρ hρ' hσ band r hj hwidth hl γ hz hu hs hp hf s u C hdu hb hC
  exact hb'.trans (add_le_add (le_refl _) (mul_le_mul_right he' 2))

end HighDimPolya

end
end

/-! ## A selected frame for every primary lift-mask kernel

The finite-frame choice precedes the primary parameters, masks, spectral
level, complex averaging parameter, and frozen shift. The Gaussian
projection remainder is proved to have an explicit `K/d` factor.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real NNReal ENNReal InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 250000

lemma exists_cyclic_primaryGaussianProjection_lintegral_le {n J K : ℕ}
    [NeZero (n+((J+1)+K))]
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    {Ω : Set (Ambient (n+((J+1)+K)))}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤) :
    ∃ s : Fin (n+((J+1)+K)),
      (∫⁻ v,ENNReal.ofReal (primaryGaussianProjection (cyclicCoordinateFrame e s)
        (cyclicCoordinateFrame_injective he s) v) ∂fourierIntensityMeasure Ω)≤
      ENNReal.ofReal (80*(K:ℝ)/(n+((J+1)+K):ℕ)*
        heatDeficit Ω (((n+((J+1)+K):ℕ):ℝ)/2)) := by
  obtain ⟨s,hh⟩ := exists_cyclic_primaryGaussianProjection_le e he hs hp hf
  refine ⟨s,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal
    (primaryGaussianProjection_integrable _ (cyclicCoordinateFrame_injective he s) hs hp hf)
    (Filter.Eventually.of_forall
      (primaryGaussianProjection_nonneg _ (cyclicCoordinateFrame_injective he s)))]
  exact ENNReal.ofReal_le_ofReal hh

set_option maxHeartbeats 1800000 in
/-- The summed primary kernels on one frame chosen independently of
every later mask, translation, and inclusive-count averaging parameter.
The refinement constant multiplies a proved `80 K alpha / d` remainder. -/
theorem exists_actual_primary_cyclic_lift_mask_family_bound {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {Ω : Set (Ambient (n+((J+1)+K)))}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤) :
    ∃ a : Fin (n+((J+1)+K)),
    ∀ (t : ℝ) (hscale : 32*((24:ℝ)+96/profileRatio t+1)≤K)
      (ρ σ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
      (r : Ambient (n+((J+1)+K)))
      (hj : r (cyclicCoordinateFrame e a (Fin.castAdd K (Fin.last J)))=0)
      (hwidth : ∀ i : Fin K,
        |r (cyclicCoordinateFrame e a (Fin.natAdd (J+1) i))|≤1/(K:ℝ))
      (hrnorm : ‖(primarySupportFrame (cyclicCoordinateFrame e a)
        (cyclicCoordinateFrame_injective he a) r).1.2‖≤1)
      (l : ℝ) (hl : 0<l) (γ z : ℂ) (hz : z∈primaryStrip m) (hu : 0≤z.im)
      (ι : Type*) (s : Finset ι) (u : ι → Ambient K → ℝ) (C : ι → ℝ≥0)
      (hdu : ∀ i,Differentiable ℝ (u i)) (hb : ∀ i ξ,|u i ξ|≤1)
      (hC : ∀ i ξ,‖fderiv ℝ (u i) ξ‖₊≤C i)
      (L : ℝ) (hL : 0≤L) (hsum : ∀ ξ,(∑ i ∈ s,u i ξ^4)≤L),
    let D := actualPrimaryProfileData (m := m) hK (cyclicCoordinateFrame e a)
      (cyclicCoordinateFrame_injective he a) t
      (primaryProfile_scale_of_power (k := 24) (M := 24) (by norm_num)
        (primary_frozenZ_scale_twentyFour hscale)) hρ hρ' hσ
    let T := D.freezeY r hj
    let Q := primarySupportFrame (cyclicCoordinateFrame e a)
      (cyclicCoordinateFrame_injective he a)
    (∑ i ∈ s,(T.withMask (fun ξ => u i (Q ξ).1.1)
      ((hdu i).continuous.measurable.comp Q.continuous.measurable.fst.fst)
      (fun ξ => hb i (Q ξ).1.1)).weightedMatrixKernel Ω l γ z)≤
      ENNReal.ofReal (2*L)*ENNReal.ofReal
        (5*primaryFrozenZWeightedTranslationMassConstant ρ t l γ*
          Real.exp (-(J:ℝ)/32-(m:ℝ)^2/16)*
            weylTerm Ω (((n+((J+1)+K):ℕ):ℝ)/2)*
              heatDeficit Ω (((n+((J+1)+K):ℕ):ℝ)/2))+
        2*(ENNReal.ofReal (2^12*(∑ i ∈ s,(2*(C i:ℝ))^2)*
          primaryEndpointMidpointConstant t γ*
            weylTerm Ω (((n+((J+1)+K):ℕ):ℝ)/2))*
              ENNReal.ofReal (80*(K:ℝ)/(n+((J+1)+K):ℕ)*
                heatDeficit Ω (((n+((J+1)+K):ℕ):ℝ)/2))) := by
  have : NeZero (n+((J+1)+K)) := ⟨by omega⟩
  obtain ⟨a,ha⟩ := exists_cyclic_primaryGaussianProjection_lintegral_le e he hs hp hf
  refine ⟨a,?_⟩
  intro t hscale ρ σ hρ hρ' hσ r hj hwidth hrnorm l hl γ z hz hu
    ι s u C hdu hb hC L hL hsum
  dsimp only
  have hh := actual_primary_frozenZ_lift_mask_family_bound hn hK
    (cyclicCoordinateFrame e a) (cyclicCoordinateFrame_injective he a) t
    hscale hdim hretain hρ hρ' hσ (standardBandWindow (cyclicCoordinateFrame e a) (cyclicCoordinateFrame_injective he a) m hρ hρ' hσ) r hj hwidth hrnorm hl γ hz hu
    hs hp hf s u C hdu hb hC hL hsum
  dsimp only at hh
  exact hh.trans (add_le_add (le_refl _) (mul_le_mul_right
    (mul_le_mul_right ha _) 2))

end HighDimPolya

end
end

/-! ## Summed kernels through height and circle averaging

These internal implications retain the finite family inside averaging.
Their kernel premise is discharged by the selected-frame estimate
in `CyclicLiftMaskCount`; it is not an assumption of a Dirichlet theorem.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal ContDiff
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)
  {ν : Type*} (s : Finset ν) (u : ν → Ambient d → ℝ)
  (hu : ∀ i,Measurable (u i)) (hb : ∀ i ξ,|u i ξ|≤1)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
  {l : ℝ} (hl : 0<l) (B : ℂ → ℝ) (hB : ∀ w,0≤B w)
  (hkernel : ∀ w z,z∈primaryStrip m → 0≤z.im →
    (∑ i ∈ s,(D.withMask (u i) (hu i) (hb i)).weightedMatrixKernel Ω l w z)≤
      ENNReal.ofReal (B w))

include hkernel in
omit [IsFiniteMeasure (volume.restrict Ω)] in
lemma withMask_averaging_mass_sum_le
    (γ x₀ x₁ u₀ : ℝ) (hx₀ : -(1/1000:ℝ)<x₀) (hx₁ : x₁<(1/1000:ℝ))
    (hu₀ : 0<u₀) (huHeight : u₀<primaryStripHeight m) :
    (∑ i ∈ s,(D.withMask (u i) (hu i) (hb i)).matrixAveragingKernelMass Ω l γ x₀ x₁ u₀)≤
        ENNReal.ofReal (u₀^2)*ENNReal.ofReal (B (γ:ℂ))*
          volume (Ioc (0:ℝ) u₀)*volume (Ioc x₀ x₁) := by
  have hh : (∑ i ∈ s,(D.withMask (u i) (hu i) (hb i)).matrixAveragingKernelMass Ω l γ x₀ x₁ u₀)≤
        ∫⁻ x in Ioc x₀ x₁,∫⁻ v in Ioc (0:ℝ) u₀,
          ENNReal.ofReal (u₀^2)*ENNReal.ofReal (B (γ:ℂ)) := by
    refine (D.withMask_matrixAveragingKernelMass_sum_le s u hu hb Ω l γ x₀ x₁ u₀).trans ?_
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hz : (x:ℂ)+v*Complex.I∈primaryStrip m :=
      ⟨by simpa using abs_lt.mpr ⟨hx₀.trans hx.1,hx.2.trans_lt hx₁⟩,
        by simpa [abs_of_pos hv.1] using hv.2.trans_lt huHeight⟩
    exact mul_le_mul
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hv.1.le hv.2 2))
      (hkernel _ _ hz (by simpa using hv.1.le)) (by positivity) (by positivity)
  simpa only [lintegral_const,Measure.restrict_apply_univ] using hh

include hl hkernel hB hs b c in
set_option maxHeartbeats 1600000 in
lemma withMask_gamma_circle_sum_le (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {z : ℂ} (hz : z∈primaryStrip m) (hzIm : 0<z.im) :
    (∑ i ∈ s,(D.withMask (u i) (hu i) (hb i)).matrixGammaCircleKernelIntegral Ω l γ z)≤
      (2*Real.pi)*8*(B 0+B 1) := by
  let T (i : ν) := D.withMask (u i) (hu i) (hb i)
  have hk (w : ℂ) : (∑ i ∈ s,(T i).weightedMatrixKernel Ω l w z).toReal≤B w := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkernel w z hz hzIm.le)
    rwa [ENNReal.toReal_ofReal (hB w)] at hh
  have hkr (w : ℂ) : (∑ i ∈ s,((T i).weightedMatrixKernel Ω l w z).toReal)≤B w := by
    rw [← ENNReal.toReal_sum (fun i _ => ((T i).weightedMatrixKernel_lt_top hs b c hl w z).ne)]
    exact hk w
  have hr : 0<D.gammaDiskRadius z/2 := div_pos (D.gammaDiskRadius_pos hzIm) (by norm_num)
  have hpoint (v θ : ℝ) (hv : v∈Icc (0:ℝ) 1) :
      (∑ i ∈ s,((T i).weightedMatrixKernel Ω l
        (circleMap ((v*γ:ℝ):ℂ) (D.gammaDiskRadius z/2) θ) z).toReal)≤8*(B 0+B 1) := by
    have hdisk : ‖circleMap ((v*γ:ℝ):ℂ) (D.gammaDiskRadius z/2) θ-((v*γ:ℝ):ℂ)‖≤
        D.gammaDiskRadius z := by
      rw [mem_sphere_iff_norm.mp (circleMap_mem_sphere _ hr.le θ)]
      linarith [D.gammaDiskRadius_pos hzIm]
    have hunit := D.gamma_norm_le_one hl (v*γ) (gamma_segment_small hl hγ hv) hz hzIm.le hdisk
    calc
      _ ≤ ∑ i ∈ s,8*(((T i).weightedMatrixKernel Ω l 0 z).toReal+
          ((T i).weightedMatrixKernel Ω l 1 z).toReal) :=
        Finset.sum_le_sum fun i _ => (T i).weightedMatrixKernel_unitGamma_toReal_le hs b c hl hunit
      _ = 8*((∑ i ∈ s,((T i).weightedMatrixKernel Ω l 0 z).toReal)+
          (∑ i ∈ s,((T i).weightedMatrixKernel Ω l 1 z).toReal)) := by
        simp only [Finset.mul_sum,Finset.sum_add_distrib,mul_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (hkr 0) (hkr 1)) (by norm_num)
  have hcircle (v : ℝ) (hv : v∈Icc (0:ℝ) 1) :
      (∑ i ∈ s,∫ θ in (0:ℝ)..2*Real.pi,((T i).weightedMatrixKernel Ω l
        (circleMap ((v*γ:ℝ):ℂ) (D.gammaDiskRadius z/2) θ) z).toReal)≤
          (2*Real.pi)*(8*(B 0+B 1)) := by
    rw [← intervalIntegral.integral_finsetSum (fun i _ =>
      (T i).weightedMatrixKernel_circle_intervalIntegrable hs b c hl z
        ((v*γ:ℝ):ℂ) (D.gammaDiskRadius z/2))]
    have hh := intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (IntervalIntegrable.sum s (fun i _ =>
        (T i).weightedMatrixKernel_circle_intervalIntegrable hs b c hl z
          ((v*γ:ℝ):ℂ) (D.gammaDiskRadius z/2)))
      (intervalIntegrable_const (c := 8*(B 0+B 1))) (fun θ _ => by
        simpa only [Finset.sum_apply] using hpoint v θ hv)
    simpa only [Finset.sum_apply,intervalIntegral.integral_const,sub_zero,smul_eq_mul] using hh
  unfold matrixGammaCircleKernelIntegral
  change (∑ i ∈ s,∫ v in (0:ℝ)..1,∫ θ in (0:ℝ)..2*Real.pi,
    ((T i).weightedMatrixKernel Ω l
      (circleMap ((v*γ:ℝ):ℂ) (D.gammaDiskRadius z/2) θ) z).toReal)≤_
  have hpath (i : ν) : IntervalIntegrable (fun v : ℝ =>
      ∫ θ in (0:ℝ)..2*Real.pi,((T i).weightedMatrixKernel Ω l
        (circleMap ((v*γ:ℝ):ℂ) (D.gammaDiskRadius z/2) θ) z).toReal) volume 0 1 :=
    ((T i).matrixGammaCircleKernel_path_continuous hs b c hl γ z).intervalIntegrable _ _
  rw [← intervalIntegral.integral_finsetSum (fun i _ => hpath i)]
  have hh := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
    (IntervalIntegrable.sum s (fun i _ => hpath i))
    (intervalIntegrable_const (c := (2*Real.pi)*(8*(B 0+B 1)))) (fun v hv => by
      simpa only [Finset.sum_apply] using hcircle v hv)
  simpa only [Finset.sum_apply,intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_mul,mul_assoc] using hh

include hl hkernel hB hs b c in
lemma withMask_gamma_averaging_mass_sum_le (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    (x₀ x₁ u₀ : ℝ) (hx₀ : -(1/1000:ℝ)<x₀) (hx₁ : x₁<(1/1000:ℝ))
    (hu₀ : 0<u₀) (huHeight : u₀<primaryStripHeight m) :
    (∑ i ∈ s,(D.withMask (u i) (hu i) (hb i)).matrixGammaAveragingKernelMass Ω l γ x₀ x₁ u₀)≤
      ENNReal.ofReal u₀*ENNReal.ofReal ((2*Real.pi)*8*(B 0+B 1))*
        volume (Ioc (0:ℝ) u₀)*volume (Ioc x₀ x₁) := by
  have hh : (∑ i ∈ s,(D.withMask (u i) (hu i) (hb i)).matrixGammaAveragingKernelMass Ω l γ x₀ x₁ u₀)≤
        ∫⁻ x in Ioc x₀ x₁,∫⁻ v in Ioc (0:ℝ) u₀,
          ENNReal.ofReal u₀*ENNReal.ofReal ((2*Real.pi)*8*(B 0+B 1)) := by
    refine (D.withMask_matrixGammaAveragingKernelMass_sum_le s u hu hb Ω l γ x₀ x₁ u₀).trans ?_
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hz : (x:ℂ)+v*Complex.I∈primaryStrip m :=
      ⟨by simpa using abs_lt.mpr ⟨hx₀.trans hx.1,hx.2.trans_lt hx₁⟩,
        by simpa [abs_of_pos hv.1] using hv.2.trans_lt huHeight⟩
    exact mul_le_mul (ENNReal.ofReal_le_ofReal hv.2)
      (ENNReal.ofReal_le_ofReal (D.withMask_gamma_circle_sum_le s u hu hb hs b c
        hl B hB hkernel γ hγ hz (by simpa using hv.1))) (by positivity) (by positivity)
  simpa only [lintegral_const,Measure.restrict_apply_univ] using hh

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Inclusive finite-family counts on one coordinate frame

Frame and density constants precede all masks, translations and thresholds.
The explicit heat error has a mask-independent leading coefficient; only
the refinement term contains the squared derivative sum and `80 K / d`.
This is a primary-family statement, not the final Dirichlet sharp count.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology Real NNReal InnerProductSpace ENNReal ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 250000

/-- The explicit, finite numerical right side of the family estimate. -/
def cyclicLiftMaskHeatBound {d : ℕ} (Ω : Set (Ambient d)) (J m K : ℕ)
    (ρ t l : ℝ) (γ : ℂ) (L S : ℝ) : ℝ :=
  2*L*(5*primaryFrozenZWeightedTranslationMassConstant ρ t l γ*
    Real.exp (-(J:ℝ)/32-(m:ℝ)^2/16)*weylTerm Ω ((d:ℝ)/2)*
      heatDeficit Ω ((d:ℝ)/2))+
  2*(2^12*S*primaryEndpointMidpointConstant t γ*weylTerm Ω ((d:ℝ)/2)*
    (80*(K:ℝ)/d*heatDeficit Ω ((d:ℝ)/2)))

lemma ofReal_mask_family_heat_bound {L A B P : ℝ}
    (hL : 0≤L) (hA : 0≤A) (hB : 0≤B) (hP : 0≤P) :
    ENNReal.ofReal (2*L*A+2*(B*P))=
      ENNReal.ofReal (2*L)*ENNReal.ofReal A+
        2*(ENNReal.ofReal B*ENNReal.ofReal P) := by
  simp only [ENNReal.ofReal_add (show 0≤2*L*A by positivity)
    (show 0≤2*(B*P) by positivity),
    ENNReal.ofReal_mul (show 0≤2*L by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
    ENNReal.ofReal_mul hB,ENNReal.ofReal_ofNat]

lemma finite_sum_abs_le_height_product {ν : Type*} (s : Finset ν) (f : ν → ℝ)
    {F B u₀ x₀ x₁ : ℝ} (p : ℕ) (hF : 0≤F) (hB : 0≤B)
    (hu₀ : 0≤u₀) (hxx : x₀≤x₁)
    (hh : (∑ i ∈ s,ENNReal.ofReal (|f i|))≤ENNReal.ofReal F*
      (ENNReal.ofReal (u₀^p)*ENNReal.ofReal B*
        volume (Ioc (0:ℝ) u₀)*volume (Ioc x₀ x₁))) :
    (∑ i ∈ s,|f i|)≤F*(u₀^p*B*u₀*(x₁-x₀)) := by
  have hfin : ENNReal.ofReal F*(ENNReal.ofReal (u₀^p)*ENNReal.ofReal B*
      volume (Ioc (0:ℝ) u₀)*volume (Ioc x₀ x₁))≠⊤ := by
    simp only [Real.volume_Ioc,sub_zero]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
  have ht := ENNReal.toReal_mono hfin hh
  simpa only [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hF,ENNReal.toReal_ofReal hB,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal (pow_nonneg hu₀ p),ENNReal.toReal_ofReal hu₀,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hxx)] using ht

set_option maxHeartbeats 2400000 in
/-- All three source primary-family comparisons, with actual inclusive counts.
There are no trace, kernel, or frame-cost estimates among its premises. -/
theorem exists_actual_primary_cyclic_lift_mask_count_bounds {n J K : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {Ω : Set (Ambient (n+((J+1)+K)))}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    {ι κ : Type*} [Countable ι] [Countable κ]
    (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure (n+((J+1)+K)))))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ a : Fin (n+((J+1)+K)),∃ C₀ H : ℝ,0≤C₀ ∧ 0≤H ∧
    ∀ (m : ℕ) (t : ℝ) (hscale : 32*((24:ℝ)+96/profileRatio t+1)≤K)
      (ρ σ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
      (r : Ambient (n+((J+1)+K)))
      (hj : r (cyclicCoordinateFrame e a (Fin.castAdd K (Fin.last J)))=0)
      (hwidth : ∀ i : Fin K,
        |r (cyclicCoordinateFrame e a (Fin.natAdd (J+1) i))|≤1/(K:ℝ))
      (hrnorm : ‖(primarySupportFrame (cyclicCoordinateFrame e a)
        (cyclicCoordinateFrame_injective he a) r).1.2‖≤1)
      (ν : Type*) (s : Finset ν) (u : ν → Ambient K → ℝ) (C : ν → ℝ≥0)
      (hdu : ∀ i,Differentiable ℝ (u i)) (hb : ∀ i ξ,|u i ξ|≤1)
      (hC : ∀ i ξ,‖fderiv ℝ (u i) ξ‖₊≤C i)
      (L : ℝ) (hL : 0≤L) (hsum : ∀ ξ,(∑ i ∈ s,u i ξ^4)≤L),
    let D := actualPrimaryProfileData (m := m) hK (cyclicCoordinateFrame e a)
      (cyclicCoordinateFrame_injective he a) t
      (primaryProfile_scale_of_power (k := 24) (M := 24) (by norm_num)
        (primary_frozenZ_scale_twentyFour hscale)) hρ hρ' hσ
    let T := D.freezeY r hj
    let Q := primarySupportFrame (cyclicCoordinateFrame e a)
      (cyclicCoordinateFrame_injective he a)
    ∀ (l δ a₀ a₁ γ x₀ x₁ u₀ : ℝ) (hl : 0<l) (hδ : 0<δ)
      (ha₀ : δ≤a₀) (ha₁ : δ≤a₁) (hγ : |γ| * (1+4/l)≤1/2),
    x₀≤x₁ → -(1/1000:ℝ)<x₀ → x₁<(1/1000:ℝ) →
    0<u₀ → u₀<primaryStripHeight m → x₀∉tsupport φ → x₁∉tsupport φ →
    let A := fun i level γ' => (T.withMask (fun ξ => u i (Q ξ).1.1)
      ((hdu i).continuous.measurable.comp Q.continuous.measurable.fst.fst)
      (fun ξ => hb i (Q ξ).1.1)).matrixRelativeCountAverage hs hl φ level γ' x₀ x₁
    let B := fun w => cyclicLiftMaskHeatBound Ω J m K ρ t l w L
      (∑ i ∈ s,(2*(C i:ℝ))^2)
    (∑ i ∈ s,|Real.pi*A i a₀ γ|)≤
      T.primaryAveragingFactor a₀ u₀ C₀ H*u₀^3*(x₁-x₀)*B (γ:ℂ) ∧
    (∑ i ∈ s,|Real.pi*(A i a₁ γ-A i a₀ γ)|)≤
      |a₁-a₀| * T.matrixLevelAveragingFactor δ u₀ C₀ H*u₀^3*(x₁-x₀)*B (γ:ℂ) ∧
    (∑ i ∈ s,|Real.pi*(A i a₀ γ-A i a₀ 0)|)≤
      |γ| * T.gammaAveragingFactor a₀ u₀ C₀ H*u₀^2*(x₁-x₀)*
        ((2*Real.pi)*8*(B 0+B 1)) := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  have : NeZero (n+((J+1)+K)) := ⟨by omega⟩
  obtain ⟨a,hframe⟩ := exists_cyclic_primaryGaussianProjection_lintegral_le e he hs hp hf
  obtain ⟨C₀,hC₀,hderiv⟩ := density_derivatives_bounded hφ hc
  obtain ⟨H,hH,hvertical⟩ := densityVerticalBump_derivative_bounded
  refine ⟨a,C₀,H,hC₀,hH,?_⟩
  intro m t hscale ρ σ hρ hρ' hσ r hj hwidth hrnorm ν s u C hdu hb hC L hL hsum
  let D := actualPrimaryProfileData (m := m) hK (cyclicCoordinateFrame e a)
    (cyclicCoordinateFrame_injective he a) t
    (primaryProfile_scale_of_power (k := 24) (M := 24) (by norm_num)
      (primary_frozenZ_scale_twentyFour hscale)) hρ hρ' hσ
  let T := D.freezeY r hj
  let Q := primarySupportFrame (cyclicCoordinateFrame e a) (cyclicCoordinateFrame_injective he a)
  let U := fun i ξ => u i (Q ξ).1.1
  have hU (i : ν) : Measurable (U i) :=
    (hdu i).continuous.measurable.comp Q.continuous.measurable.fst.fst
  have hUb (i : ν) (ξ) : |U i ξ|≤1 := hb i (Q ξ).1.1
  intro D' T' Q' l δ a₀ a₁ γ x₀ x₁ u₀ hl hδ ha₀ ha₁ hγ hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁ A' B'
  let A := fun i level γ' => (T.withMask (U i) (hU i) (hUb i)).matrixRelativeCountAverage
    hs hl φ level γ' x₀ x₁
  let B := fun w => cyclicLiftMaskHeatBound Ω J m K ρ t l w L
    (∑ i ∈ s,(2*(C i:ℝ))^2)
  have hd : 0<n+((J+1)+K) := by omega
  have hα := (heatDeficit_bounds hd hs hp hf
    (half_pos (show (0:ℝ)<n+((J+1)+K) by exact_mod_cast hd))).1.le
  have hα' : 0≤heatDeficit Ω (((n+((J+1)+K):ℕ):ℝ)/2) := by
    simpa only [Nat.cast_add,Nat.cast_one] using hα
  have hW : 0≤weylTerm Ω (((n+((J+1)+K):ℕ):ℝ)/2) := by
    convert mul_nonneg (show 0≤realVolume Ω from ENNReal.toReal_nonneg)
      (radialWeylDensity_pos hd).le using 1
    dsimp only [weylTerm,radialWeylDensity]
    ring
  have hcost : 0≤80*(K:ℝ)/(n+((J+1)+K):ℕ)*
      heatDeficit Ω (((n+((J+1)+K):ℕ):ℝ)/2) := by positivity
  have hlead (w : ℂ) : 0≤5*primaryFrozenZWeightedTranslationMassConstant ρ t l w*
      Real.exp (-(J:ℝ)/32-(m:ℝ)^2/16)*weylTerm Ω (((n+((J+1)+K):ℕ):ℝ)/2)*
        heatDeficit Ω (((n+((J+1)+K):ℕ):ℝ)/2) := by
    have hh := primaryFrozenZWeightedTranslationMassConstant_nonneg ρ t l w
    positivity
  have herr (w : ℂ) : 0≤2^12*(∑ i ∈ s,(2*(C i:ℝ))^2)*
      primaryEndpointMidpointConstant t w*weylTerm Ω (((n+((J+1)+K):ℕ):ℝ)/2) := by
    have hh := primaryEndpointMidpointConstant_nonneg t w
    positivity
  have hB (w : ℂ) : 0≤B w := by
    change 0≤2*L*(_)+2*((_)*_)
    exact add_nonneg (mul_nonneg (by positivity) (hlead w))
      (mul_nonneg (by norm_num) (mul_nonneg (herr w) hcost))
  have hkernel (w z : ℂ) (hz : z∈primaryStrip m) (hzIm : 0≤z.im) :
      (∑ i ∈ s,(T.withMask (U i) (hU i) (hUb i)).weightedMatrixKernel Ω l w z)≤
        ENNReal.ofReal (B w) := by
    have hh := actual_primary_frozenZ_lift_mask_family_bound hn hK
      (cyclicCoordinateFrame e a) (cyclicCoordinateFrame_injective he a)
      t hscale hdim hretain hρ hρ' hσ (standardBandWindow (cyclicCoordinateFrame e a) (cyclicCoordinateFrame_injective he a) m hρ hρ' hσ) r hj hwidth hrnorm hl w hz hzIm
      hs hp hf s u C hdu hb hC hL hsum
    have hk := hh.trans (add_le_add (le_refl _) (mul_le_mul_right
      (mul_le_mul_right hframe _) 2))
    exact hk.trans_eq (ofReal_mask_family_heat_bound hL (hlead w) (herr w) hcost).symm
  have hm := T.withMask_averaging_mass_sum_le s U hU hUb B hkernel
    γ x₀ x₁ u₀ hx₀ hx₁ hu₀ huHeight
  have hmg := T.withMask_gamma_averaging_mass_sum_le s U hU hUb hs b c
    hl B hB hkernel γ hγ x₀ x₁ u₀ hx₀ hx₁ hu₀ huHeight
  have hcount := T.withMask_relative_count_sum_kernel_bound hs b c hφ hc hC₀ hH hderiv hvertical
    s U hU hUb l a₀ γ x₀ x₁ u₀ hl (hδ.trans_le ha₀) hγ
      hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁
  have hlevel := T.withMask_relative_count_level_sum_kernel_bound hs b c hφ hc hC₀ hH hderiv hvertical
    s U hU hUb l δ a₀ a₁ γ x₀ x₁ u₀ hl hδ ha₀ ha₁ hγ
      hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁
  have hgamma := T.withMask_relative_count_gamma_sum_kernel_bound hs b c hφ hc hC₀ hH hderiv hvertical
    s U hU hUb l a₀ γ x₀ x₁ u₀ hl (hδ.trans_le ha₀) hγ
      hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁
  have hF := T.primaryAveragingFactor_nonneg a₀ u₀ hC₀ hH (hδ.trans_le ha₀)
  have hFL := mul_nonneg (abs_nonneg (a₁-a₀))
    (T.matrixLevelAveragingFactor_nonneg δ u₀ hC₀ hH hδ)
  have hFG := mul_nonneg (abs_nonneg γ)
    (T.gammaAveragingFactor_nonneg a₀ u₀ hC₀ hH (hδ.trans_le ha₀))
  have hBG := mul_nonneg (mul_nonneg Real.two_pi_pos.le (by norm_num : (0:ℝ)≤8))
    (add_nonneg (hB 0) (hB 1))
  refine ⟨?_,?_,?_⟩
  · have hh := finite_sum_abs_le_height_product s (fun i => Real.pi*A i a₀ γ) 2
      hF (hB (γ:ℂ)) hu₀.le hxx (hcount.trans (mul_le_mul_right hm _))
    exact hh.trans_eq (by ring)
  · have hh := finite_sum_abs_le_height_product s (fun i => Real.pi*(A i a₁ γ-A i a₀ γ)) 2
      hFL (hB (γ:ℂ)) hu₀.le hxx (hlevel.trans (mul_le_mul_right hm _))
    exact hh.trans_eq (by ring)
  · have hh := finite_sum_abs_le_height_product s (fun i => Real.pi*(A i a₀ γ-A i a₀ 0)) 1
      hFG hBG hu₀.le hxx (by
        simpa only [pow_one] using hgamma.trans (mul_le_mul_right hmg _))
    exact hh.trans_eq (by ring)

end HighDimPolya

end
end

/-! ## Inclusive counts on a common frame

We use the frame chosen for the directional first moment and the
finite-projection estimate. The vector field in this estimate can then
be taken to be the gradient of the heat-smoothed indicator.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology Real NNReal InnerProductSpace ENNReal ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 250000

def jointLiftMaskHeatBound {d : ℕ} (Ω : Set (Ambient d)) (J m : ℕ)
    (ρ t l : ℝ) (γ : ℂ) (L S R : ℝ) : ℝ :=
  2*L*(5*primaryFrozenZWeightedTranslationMassConstant ρ t l γ*
    Real.exp (-(J:ℝ)/32-(m:ℝ)^2/16)*weylTerm Ω ((d:ℝ)/2)*
      heatDeficit Ω ((d:ℝ)/2))+
  2*(2^12*S*primaryEndpointMidpointConstant t γ*weylTerm Ω ((d:ℝ)/2)*
    (R/d*heatDeficit Ω ((d:ℝ)/2)))

set_option maxHeartbeats 2400000 in
/-- A common frame for the projection, the directional cost and all three
inclusive count comparisons for the primary family. The same choice works
for all the thresholds and masks below. -/
theorem exists_actual_joint_cyclic_lift_mask_count_bounds {n J K : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {Ω : Set (Ambient (n+((J+1)+K)))}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    {rate : ℝ} (hrate : 0<rate) (hrate' : rate≤1/16)
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : X → Ambient (n+((J+1)+K))} (hF : Integrable F μ)
    {β : Fin (n+((J+1)+K)) → ℝ} (hβ : ∀ i,0≤β i)
    {ι κ : Type*} [Countable ι] [Countable κ]
    (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure (n+((J+1)+K)))))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    let loss := heatDeficit Ω (((n+((J+1)+K):ℕ):ℝ)/2)
    let H₀ := realVolume Ω*loss
    let R := gaussianRateLossConstant rate*(((J+1)+K:ℕ):ℝ)+
      (∑ i,β i)*(∫ x,‖F x‖ ∂μ)/H₀
    ∃ a : Fin (n+((J+1)+K)),∃ C₀ H : ℝ,0≤C₀ ∧ 0≤H ∧
    (∫ v,coordinateGaussianProjection rate (cyclicCoordinateFrame e a) v
      ∂fourierIntensityMeasure Ω)≤R*loss/(n+((J+1)+K):ℕ) ∧
    cyclicDirectionalCost μ F β a≤R*H₀/Real.sqrt (n+((J+1)+K):ℕ) ∧
    ∀ (m : ℕ) (t : ℝ) (hscale : 32*((24:ℝ)+96/profileRatio t+1)≤K)
      (ρ σ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
      (r : Ambient (n+((J+1)+K)))
      (hj : r (cyclicCoordinateFrame e a (Fin.castAdd K (Fin.last J)))=0)
      (hwidth : ∀ i : Fin K,
        |r (cyclicCoordinateFrame e a (Fin.natAdd (J+1) i))|≤1/(K:ℝ))
      (hrnorm : ‖(primarySupportFrame (cyclicCoordinateFrame e a)
        (cyclicCoordinateFrame_injective he a) r).1.2‖≤1)
      (ν : Type*) (s : Finset ν) (u : ν → Ambient K → ℝ) (C : ν → ℝ≥0)
      (hdu : ∀ i,Differentiable ℝ (u i)) (hb : ∀ i ξ,|u i ξ|≤1)
      (hC : ∀ i ξ,‖fderiv ℝ (u i) ξ‖₊≤C i)
      (L : ℝ) (hL : 0≤L) (hsum : ∀ ξ,(∑ i ∈ s,u i ξ^4)≤L),
    let D := actualPrimaryProfileData (m := m) hK (cyclicCoordinateFrame e a)
      (cyclicCoordinateFrame_injective he a) t
      (primaryProfile_scale_of_power (k := 24) (M := 24) (by norm_num)
        (primary_frozenZ_scale_twentyFour hscale)) hρ hρ' hσ
    let T := D.freezeY r hj
    let Q := primarySupportFrame (cyclicCoordinateFrame e a)
      (cyclicCoordinateFrame_injective he a)
    ∀ (l δ a₀ a₁ γ x₀ x₁ u₀ : ℝ) (hl : 0<l) (hδ : 0<δ)
      (ha₀ : δ≤a₀) (ha₁ : δ≤a₁) (hγ : |γ| * (1+4/l)≤1/2),
    x₀≤x₁ → -(1/1000:ℝ)<x₀ → x₁<(1/1000:ℝ) →
    0<u₀ → u₀<primaryStripHeight m → x₀∉tsupport φ → x₁∉tsupport φ →
    let A := fun i level γ' => (T.withMask (fun ξ => u i (Q ξ).1.1)
      ((hdu i).continuous.measurable.comp Q.continuous.measurable.fst.fst)
      (fun ξ => hb i (Q ξ).1.1)).matrixRelativeCountAverage hs hl φ level γ' x₀ x₁
    let B := fun w => jointLiftMaskHeatBound Ω J m ρ t l w L
      (∑ i ∈ s,(2*(C i:ℝ))^2) R
    (∑ i ∈ s,|Real.pi*A i a₀ γ|)≤
      T.primaryAveragingFactor a₀ u₀ C₀ H*u₀^3*(x₁-x₀)*B (γ:ℂ) ∧
    (∑ i ∈ s,|Real.pi*(A i a₁ γ-A i a₀ γ)|)≤
      |a₁-a₀| * T.matrixLevelAveragingFactor δ u₀ C₀ H*u₀^3*(x₁-x₀)*B (γ:ℂ) ∧
    (∑ i ∈ s,|Real.pi*(A i a₀ γ-A i a₀ 0)|)≤
      |γ| * T.gammaAveragingFactor a₀ u₀ C₀ H*u₀^2*(x₁-x₀)*
        ((2*Real.pi)*8*(B 0+B 1)) := by
  dsimp only
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  have : NeZero (n+((J+1)+K)) := ⟨by omega⟩
  let loss := heatDeficit Ω (((n+((J+1)+K):ℕ):ℝ)/2)
  let H₀ := realVolume Ω*loss
  let R := gaussianRateLossConstant rate*(((J+1)+K:ℕ):ℝ)+
    (∑ i,β i)*(∫ x,‖F x‖ ∂μ)/H₀
  obtain ⟨a,hprojection,hdirectional⟩ :=
    exists_cyclic_joint_gaussianRate_directional_cost hrate e he hs hp hf hF hβ
  change (∫ v,coordinateGaussianProjection rate (cyclicCoordinateFrame e a) v
    ∂fourierIntensityMeasure Ω)≤R*loss/(n+((J+1)+K):ℕ) at hprojection
  change cyclicDirectionalCost μ F β a≤R*H₀/Real.sqrt (n+((J+1)+K):ℕ) at hdirectional
  have hd : 0<n+((J+1)+K) := by omega
  have hα : 0≤loss := by
    simpa only [loss,Nat.cast_add,Nat.cast_one] using (heatDeficit_bounds hd hs hp hf
      (half_pos (show (0:ℝ)<n+((J+1)+K) by exact_mod_cast hd))).1.le
  have hR : 0≤R := by
    have hC := (gaussianRateLossConstant_pos hrate).le
    have hβsum : 0≤∑ i,β i := Finset.sum_nonneg (fun i _ => hβ i)
    have hFnorm : 0≤∫ x,‖F x‖ ∂μ := integral_nonneg (fun _ => norm_nonneg _)
    have hH₀ : 0≤H₀ := mul_nonneg ENNReal.toReal_nonneg hα
    exact add_nonneg (mul_nonneg hC (Nat.cast_nonneg _))
      (div_nonneg (mul_nonneg hβsum hFnorm) hH₀)
  have hframe :
      (∫⁻ v,ENNReal.ofReal (primaryGaussianProjection (cyclicCoordinateFrame e a)
        (cyclicCoordinateFrame_injective he a) v) ∂fourierIntensityMeasure Ω)≤
      ENNReal.ofReal (R/(n+((J+1)+K):ℕ)*loss) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (primaryGaussianProjection_integrable _ (cyclicCoordinateFrame_injective he a) hs hp hf)
      (Filter.Eventually.of_forall
        (primaryGaussianProjection_nonneg _ (cyclicCoordinateFrame_injective he a)))]
    apply ENNReal.ofReal_le_ofReal
    exact (integral_mono
      (primaryGaussianProjection_integrable _ (cyclicCoordinateFrame_injective he a) hs hp hf)
      (coordinateGaussianProjection_integrable hrate _
        (cyclicCoordinateFrame_injective he a) hs hp hf)
      (primaryGaussianProjection_le_coordinateGaussianProjection hrate' _
        (cyclicCoordinateFrame_injective he a))).trans
      (hprojection.trans_eq (by ring))
  obtain ⟨C₀,hC₀,hderiv⟩ := density_derivatives_bounded hφ hc
  obtain ⟨H,hH,hvertical⟩ := densityVerticalBump_derivative_bounded
  refine ⟨a,C₀,H,hC₀,hH,hprojection,hdirectional,?_⟩
  intro m t hscale ρ σ hρ hρ' hσ r hj hwidth hrnorm ν s u C hdu hb hC L hL hsum
  let D := actualPrimaryProfileData (m := m) hK (cyclicCoordinateFrame e a)
    (cyclicCoordinateFrame_injective he a) t
    (primaryProfile_scale_of_power (k := 24) (M := 24) (by norm_num)
      (primary_frozenZ_scale_twentyFour hscale)) hρ hρ' hσ
  let T := D.freezeY r hj
  let Q := primarySupportFrame (cyclicCoordinateFrame e a) (cyclicCoordinateFrame_injective he a)
  let U := fun i ξ => u i (Q ξ).1.1
  have hU (i : ν) : Measurable (U i) :=
    (hdu i).continuous.measurable.comp Q.continuous.measurable.fst.fst
  have hUb (i : ν) (ξ) : |U i ξ|≤1 := hb i (Q ξ).1.1
  intro l δ a₀ a₁ γ x₀ x₁ u₀ hl hδ ha₀ ha₁ hγ hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁
  let A := fun i level γ' => (T.withMask (U i) (hU i) (hUb i)).matrixRelativeCountAverage
    hs hl φ level γ' x₀ x₁
  let B := fun w => jointLiftMaskHeatBound Ω J m ρ t l w L
    (∑ i ∈ s,(2*(C i:ℝ))^2) R
  have hα' : 0≤heatDeficit Ω (((n+((J+1)+K):ℕ):ℝ)/2) := hα
  have hW : 0≤weylTerm Ω (((n+((J+1)+K):ℕ):ℝ)/2) := by
    convert mul_nonneg (show 0≤realVolume Ω from ENNReal.toReal_nonneg)
      (radialWeylDensity_pos hd).le using 1
    dsimp only [weylTerm,radialWeylDensity]
    ring
  have hcost : 0≤R/(n+((J+1)+K):ℕ)*
      heatDeficit Ω (((n+((J+1)+K):ℕ):ℝ)/2) := by positivity
  have hlead (w : ℂ) : 0≤5*primaryFrozenZWeightedTranslationMassConstant ρ t l w*
      Real.exp (-(J:ℝ)/32-(m:ℝ)^2/16)*weylTerm Ω (((n+((J+1)+K):ℕ):ℝ)/2)*
        heatDeficit Ω (((n+((J+1)+K):ℕ):ℝ)/2) := by
    have hh := primaryFrozenZWeightedTranslationMassConstant_nonneg ρ t l w
    positivity
  have herr (w : ℂ) : 0≤2^12*(∑ i ∈ s,(2*(C i:ℝ))^2)*
      primaryEndpointMidpointConstant t w*weylTerm Ω (((n+((J+1)+K):ℕ):ℝ)/2) := by
    have hh := primaryEndpointMidpointConstant_nonneg t w
    positivity
  have hB (w : ℂ) : 0≤B w := by
    change 0≤2*L*(_)+2*((_)*_)
    exact add_nonneg (mul_nonneg (by positivity) (hlead w))
      (mul_nonneg (by norm_num) (mul_nonneg (herr w) hcost))
  have hkernel (w z : ℂ) (hz : z∈primaryStrip m) (hzIm : 0≤z.im) :
      (∑ i ∈ s,(T.withMask (U i) (hU i) (hUb i)).weightedMatrixKernel Ω l w z)≤
        ENNReal.ofReal (B w) := by
    have hh := actual_primary_frozenZ_lift_mask_family_bound hn hK
      (cyclicCoordinateFrame e a) (cyclicCoordinateFrame_injective he a)
      t hscale hdim hretain hρ hρ' hσ (standardBandWindow (cyclicCoordinateFrame e a) (cyclicCoordinateFrame_injective he a) m hρ hρ' hσ) r hj hwidth hrnorm hl w hz hzIm
      hs hp hf s u C hdu hb hC hL hsum
    have hk := hh.trans (add_le_add (le_refl _) (mul_le_mul_right
      (mul_le_mul_right hframe _) 2))
    exact hk.trans_eq (ofReal_mask_family_heat_bound hL (hlead w) (herr w) hcost).symm
  have hm := T.withMask_averaging_mass_sum_le s U hU hUb B hkernel
    γ x₀ x₁ u₀ hx₀ hx₁ hu₀ huHeight
  have hmg := T.withMask_gamma_averaging_mass_sum_le s U hU hUb hs b c
    hl B hB hkernel γ hγ x₀ x₁ u₀ hx₀ hx₁ hu₀ huHeight
  have hcount := T.withMask_relative_count_sum_kernel_bound hs b c hφ hc hC₀ hH hderiv hvertical
    s U hU hUb l a₀ γ x₀ x₁ u₀ hl (hδ.trans_le ha₀) hγ
      hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁
  have hlevel := T.withMask_relative_count_level_sum_kernel_bound hs b c hφ hc hC₀ hH hderiv hvertical
    s U hU hUb l δ a₀ a₁ γ x₀ x₁ u₀ hl hδ ha₀ ha₁ hγ
      hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁
  have hgamma := T.withMask_relative_count_gamma_sum_kernel_bound hs b c hφ hc hC₀ hH hderiv hvertical
    s U hU hUb l a₀ γ x₀ x₁ u₀ hl (hδ.trans_le ha₀) hγ
      hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁
  have hF₀ := T.primaryAveragingFactor_nonneg a₀ u₀ hC₀ hH (hδ.trans_le ha₀)
  have hFL := mul_nonneg (abs_nonneg (a₁-a₀))
    (T.matrixLevelAveragingFactor_nonneg δ u₀ hC₀ hH hδ)
  have hFG := mul_nonneg (abs_nonneg γ)
    (T.gammaAveragingFactor_nonneg a₀ u₀ hC₀ hH (hδ.trans_le ha₀))
  have hBG := mul_nonneg (mul_nonneg Real.two_pi_pos.le (by norm_num : (0:ℝ)≤8))
    (add_nonneg (hB 0) (hB 1))
  refine ⟨?_,?_,?_⟩
  · have hh := finite_sum_abs_le_height_product s (fun i => Real.pi*A i a₀ γ) 2
      hF₀ (hB (γ:ℂ)) hu₀.le hxx (hcount.trans (mul_le_mul_right hm _))
    exact hh.trans_eq (by ring)
  · have hh := finite_sum_abs_le_height_product s (fun i => Real.pi*(A i a₁ γ-A i a₀ γ)) 2
      hFL (hB (γ:ℂ)) hu₀.le hxx (hlevel.trans (mul_le_mul_right hm _))
    exact hh.trans_eq (by ring)
  · have hh := finite_sum_abs_le_height_product s (fun i => Real.pi*(A i a₀ γ-A i a₀ 0)) 1
      hFG hBG hu₀.le hxx (by
        simpa only [pow_one] using hgamma.trans (mul_le_mul_right hmg _))
    exact hh.trans_eq (by ring)

end HighDimPolya

end
end

/-! ## Mask Heat Scale -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def quantumHeatScale {d : ℕ} (Ω : Set (Ambient d)) :=
  radialWeylDensity d*realVolume Ω*heatDeficit Ω ((d:ℝ)/2)

theorem weylTerm_normalized {d : ℕ} (Ω : Set (Ambient d)) :
    weylTerm Ω ((d:ℝ)/2)=radialWeylDensity d*realVolume Ω := by
  unfold weylTerm radialWeylDensity
  ring

theorem quantumHeatScale_eq {d : ℕ} (Ω : Set (Ambient d)) :
    quantumHeatScale Ω=weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2) := by
  rw [weylTerm_normalized]; rfl

theorem quantumHeatScale_pos {d : ℕ} (hd : 0<d) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    (hp : 0<volume Ω) (hf : volume Ω<⊤) : 0<quantumHeatScale Ω :=
  mul_pos (mul_pos (radialWeylDensity_pos hd) (realVolume_pos hp hf))
    (heatDeficit_bounds hd hs hp hf (half_pos (Nat.cast_pos.mpr hd))).1

def maskLeadingCoefficient (ρ t l : ℝ) : ℝ :=
  20*(primaryFrozenZWeightedTranslationMassConstant ρ t l 0+
    primaryFrozenZWeightedTranslationMassConstant ρ t l 1)

def maskRemainderCoefficient (t : ℝ) : ℝ :=
  2*2^12*(primaryEndpointMidpointConstant t 0+primaryEndpointMidpointConstant t 1)

theorem maskLeadingCoefficient_nonneg (ρ t l : ℝ) : 0≤ maskLeadingCoefficient ρ t l :=
  mul_nonneg (by norm_num) (add_nonneg
    (primaryFrozenZWeightedTranslationMassConstant_nonneg ρ t l 0)
    (primaryFrozenZWeightedTranslationMassConstant_nonneg ρ t l 1))

theorem maskRemainderCoefficient_nonneg (t : ℝ) : 0≤ maskRemainderCoefficient t :=
  mul_nonneg (by norm_num) (add_nonneg (primaryEndpointMidpointConstant_nonneg t 0)
    (primaryEndpointMidpointConstant_nonneg t 1))

theorem exists_maskLeadingCoefficient_bound (ρ t : ℝ) {δ : ℝ} (hδ : 0<δ) (L : ℝ) :
    ∃ C : ℝ,0≤C ∧ ∀ l,δ≤l → l≤L → maskLeadingCoefficient ρ t l≤C := by
  have hc : ContinuousOn (maskLeadingCoefficient ρ t) (Icc δ L) := by
    intro l hl
    have hl' := hδ.trans_le hl.1
    apply ContinuousAt.continuousWithinAt
    unfold maskLeadingCoefficient primaryFrozenZWeightedTranslationMassConstant
      primaryFrozenZTranslationMassConstant primaryFrozenZUniformSecondMassConstant
      primaryFrozenZUniformFourthMassConstant primaryMomentumUniformCoefficient
      primaryMomentumCorrectionCoefficient
    simp only [ite_true,show (4:ℕ)≠2 by decide,ite_false]
    fun_prop (disch := positivity)
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hc
  exact ⟨max C 0,le_max_right _ _,fun l h₀ h₁ =>
    (hC (mem_image_of_mem _ (show l∈Icc δ L from ⟨h₀,h₁⟩))).trans (le_max_left _ _)⟩

theorem jointLiftMaskHeatBound_sum {d : ℕ} (Ω : Set (Ambient d)) (j m : ℕ) (ρ t l S R : ℝ) :
    jointLiftMaskHeatBound Ω j m ρ t l 0 2 S R+jointLiftMaskHeatBound Ω j m ρ t l 1 2 S R =
      (maskLeadingCoefficient ρ t l*Real.exp (-(j:ℝ)/32-(m:ℝ)^2/16)+
        maskRemainderCoefficient t*S*R/(d:ℝ))*quantumHeatScale Ω := by
  rw [quantumHeatScale_eq]
  unfold jointLiftMaskHeatBound maskLeadingCoefficient maskRemainderCoefficient
  ring

end HighDimPolya

end
end

/-! ## Quantum Frame -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

structure QuantumWindow (d : ℕ) where
  val : Ambient d → ℝ
  meas : Measurable val
  bound : ∀ ξ,|val ξ|≤1

@[ext] theorem QuantumWindow.ext {d : ℕ} {b c : QuantumWindow d} (h : b.val=c.val) : b=c := by
  cases b; cases c; congr

/-- Common data fixed before varying the level or the sign. -/
structure QuantumFrame (d K : ℕ) where
  hd : 0<d
  hK : 1≤K
  e : Fin K → Fin d
  he : Function.Injective e
  t : ℝ
  R : ℝ
  hR : R=Real.sqrt ((K:ℝ)/2)
  hscale : 2≤R^2*profileRatio t
  M : ℕ
  hM : 2≤M
  width : Fin d → ℝ
  hw : ∀ i,0<width i
  hmem : MemLp (fun ξ => Real.sqrt (sourceShiftMajorant ((d:ℝ)/2) t R e M width ξ))
    2 (angularFrequencyMeasure d)

namespace QuantumFrame
variable {d K : ℕ} (F : QuantumFrame d K)
  (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]

theorem radius_ne : F.R≠0 := by
  rw [F.hR]
  exact (Real.sqrt_pos.mpr (half_pos (Nat.cast_pos.mpr F.hK))).ne'

def trial := trialCenterFamily ((d:ℝ)/2) F.t F.R F.hscale F.e F.he F.hM F.width F.hw F.hmem

def corrected {l : ℝ} (hl : 0<l) (hdim : 4*(1+4/l)≤(d:ℝ)) (sign : Bool) :=
  physicalCenterFamily ((d:ℝ)/2) F.t F.R F.hscale F.e F.he F.hM F.width F.hw F.hmem hl F.hd hdim sign

def law := quantumCenterLaw F.width

instance law_prob : IsProbabilityMeasure F.law := quantumCenterLaw_prob F.width F.hw

def relative (G : QuantumParameterFamily d (Ambient d × ℝ)) (b : QuantumWindow d) (a : ℝ)
    (p : Ambient d × ℝ) :=
  ((G.sym p).mask b.val b.meas b.bound).unitRelative Ω F.R F.radius_ne F.e a

def average (G : QuantumParameterFamily d (Ambient d × ℝ)) (b : QuantumWindow d) (a : ℝ) :=
  ∫ p,F.relative Ω G b a p ∂F.law

def full (a : ℝ) := ∫ p,(F.trial.sym p).unitRelative Ω F.R F.radius_ne F.e a ∂F.law

def signed (T : FlatCutTree d) (G : QuantumParameterFamily d (Ambient d × ℝ)) (a : ℝ) :=
  ∫ p,T.signedRelative Ω F.R F.radius_ne F.e (G.sym p) a ∂F.law

theorem relative_integrable (G : QuantumParameterFamily d (Ambient d × ℝ)) (b : QuantumWindow d)
    {a : ℝ} (ha : 0<a) : Integrable (F.relative Ω G b a) F.law :=
  (G.mask b.val b.meas b.bound).integrable_unitRelative F.law Ω F.R F.radius_ne F.e ha

theorem full_trial {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)] (ho : IsOpen Ω)
    (hf : volume Ω<⊤) :
    (realDirichletCount ho hf ((d:ℝ)/2):ℝ)-weylTerm Ω ((d:ℝ)/2) ≤ F.full Ω (profile F.t) :=
  quantum_actual_trial F.e F.t F.R F.radius_ne F.M F.width F.hmem hf F.hw F.hM F.hd F.hscale F.he ho

variable {m : ℕ} (D : PrimaryProfileData d K m) {b : QuantumWindow d}
  (hD : D.E=(d:ℝ)/2) (hT : D.t=F.t) (hR : D.R=F.R) (he : D.e=F.e) (hb : D.b=b.val)
  {l : ℝ} (hl : 0<l) (hdim : 4*(1+4/l)≤(d:ℝ)) (sign : Bool)

include hD hT hR he hb in
theorem relative_corrected {r : Ambient d} (hr : r∈allowedFrequencyShifts F.width) (a y : ℝ) :
    let γ := physicalCenterRealGamma d sign (boundedCenter y)
    let q := physicalQuantumSymbol D.E D.t D.R D.hscale D.e D.he r hl γ
      (boundedCenter_small F.hd hl hdim sign y)
    F.relative Ω (F.corrected hl hdim sign) b a (r,y) =
      (q.mask D.b D.hb D.hb_bound).unitRelative Ω D.R D.radius_ne_zero D.e a := by
  dsimp only [relative,corrected,physicalCenterFamily]
  rw [boundedFrequency_eq F.width hr]
  simp only [hD,hT,hR,he,hb]

include hD hT hR he hb in
theorem relative_trial {r : Ambient d} (hr : r∈allowedFrequencyShifts F.width) (a y : ℝ) :
    let q := physicalQuantumSymbol D.E D.t D.R D.hscale D.e D.he r hl 0 (by norm_num)
    F.relative Ω F.trial b a (r,y) =
      (q.mask D.b D.hb D.hb_bound).unitRelative Ω D.R D.radius_ne_zero D.e a := by
  dsimp only [relative,trial,trialCenterFamily]
  rw [boundedFrequency_eq F.width hr,physicalQuantumSymbol_zero]
  simp only [hD,hT,hR,he,hb]
end QuantumFrame
end HighDimPolya

end
end
