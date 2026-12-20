/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Matrix.Relative
import Mathlib.Tactic

/-! # Hilbert–Schmidt factors for the logarithm -/

/-! ## Principal ray logarithm of the primary matrix compression

The operator and basis are the original finite vector L² objects.
Both fixed off-diagonal factors have finite HS energy, proved from
the matrix entries before taking the trace or its integral.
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

include b c in
theorem correctedMatrixOffDiagonal_lt_top {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    hilbertSchmidtEnergy (compressionOffDiagonal (D.matrixFourierIsometry hs)
      (adjoint (D.correctedMatrixMultiplier hl γ z))) (finiteHilbertBasis b)<⊤ ∧
    hilbertSchmidtEnergy (compressionOffDiagonal (D.matrixFourierIsometry hs)
      (D.correctedMatrixMultiplier hl γ z)) (finiteHilbertBasis b)<⊤ := by
  let U := D.matrixFourierIsometry hs
  let M := D.correctedMatrixMultiplier hl γ z
  let P := U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)
  have he : P*M-M*P=finiteMatrixOperator (fun i j =>
      fourierMultiplierCommutator hs (D.correctedMatrixEntryLp hl γ z i j)) := by
    dsimp only [P,U]
    rw [D.matrixFourierIsometry_projection hs]
    change (finiteDiagonalOperator (domainFourierProjection hs)).comp
        (finiteMatrixOperator (fun i j => boundedMultiplier _
          (D.correctedMatrixEntryLp hl γ z i j)))-
      (finiteMatrixOperator (fun i j => boundedMultiplier _
        (D.correctedMatrixEntryLp hl γ z i j))).comp
          (finiteDiagonalOperator (domainFourierProjection hs))=_
    rw [finiteDiagonalOperator_comp_matrix,finiteMatrixOperator_comp_diagonal,
      ← finiteMatrixOperator_sub]
    rfl
  have hcomm : hilbertSchmidtEnergy (P*M-M*P) (finiteHilbertBasis c)<⊤ := by
    rw [he,finiteMatrixOperator_energy]
    apply ENNReal.sum_lt_top.mpr
    intro i _
    apply ENNReal.sum_lt_top.mpr
    intro j _
    apply fourierMultiplierCommutator_complex_energy_lt_top hs _ _ b c
    exact (memLp_congr_ae (D.correctedMatrixEntryLp_coeFn hl γ z i j).symm).mp
      (D.correctedMatrixEntry_memLp_two hl γ z i j)
  refine ⟨(compressionOffDiagonal_adjoint_energy_le U M
    (finiteHilbertBasis b) (finiteHilbertBasis c)).trans_lt hcomm,?_⟩
  have hY : compressionOffDiagonal U M= -((P*M-M*P).comp U.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro v
    change M (U v)-U (adjoint U.toContinuousLinearMap (M (U v)))=
      -(U (adjoint U.toContinuousLinearMap (M (U v)))-
        M (U (adjoint U.toContinuousLinearMap (U v))))
    rw [isometric_inclusion_adjoint_left_inverse]
    abel
  rw [hY]
  have hn : hilbertSchmidtEnergy (-((P*M-M*P).comp U.toContinuousLinearMap))
      (finiteHilbertBasis b)=
      hilbertSchmidtEnergy ((P*M-M*P).comp U.toContinuousLinearMap)
        (finiteHilbertBasis b) := by
    unfold hilbertSchmidtEnergy
    simp only [neg_apply,norm_neg]
  rw [hn]
  exact (hilbertSchmidtEnergy_comp_right _ _ (finiteHilbertBasis b)
    (finiteHilbertBasis c)).trans_lt
      (ENNReal.mul_lt_top hcomm ENNReal.ofReal_lt_top)

def correctedMatrixPrincipalLog {l : ℝ} (hl : 0<l) (γ : ℂ) (a : ℝ) (z : ℂ) :
    PiLp 2 (fun _ : Fin (K+1) => ComplexDomainL2 Ω) →L[ℂ]
      PiLp 2 (fun _ : Fin (K+1) => ComplexDomainL2 Ω) :=
  relativePrincipalRayLog (D.matrixFourierIsometry hs)
    (D.correctedMatrixMultiplier hl γ z) a

def correctedMatrixPrincipalLogTrace {l : ℝ} (hl : 0<l) (γ : ℂ) (a : ℝ) (z : ℂ) : ℂ :=
  ∑' i,⟪finiteHilbertBasis b i,
    D.correctedMatrixPrincipalLog hs hl γ a z (finiteHilbertBasis b i)⟫_ℂ

include b in
theorem correctedMatrixPrincipalLog_ray_regular {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    LogRayRegular ((a:ℂ)⁻¹ • D.correctedMatrixMultiplier hl γ z) ∧
    LogRayRegular ((a:ℂ)⁻¹ • D.correctedMatrixCompression hs hl γ z) := by
  constructor
  · exact logRayRegular_of_positive_resolvent _ ha (fun s hs' =>
      D.correctedMatrixMultiplier_disk_resolvent hl hs' γ₀ hγ₀ hz hu hγ)
  · exact logRayRegular_of_positive_resolvent _ ha (fun s hs' =>
      D.correctedMatrixCompression_disk_resolvent hs b hl γ₀ hγ₀ hz hu hγ
        (Complex.ofReal_ne_zero.mpr hs'.ne') (by simp))

include b in
theorem correctedMatrixPrincipalLog_eq_integral {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    D.correctedMatrixPrincipalLog hs hl γ a z=
      ∫ t in (0:ℝ)..1,relativeRayLogIntegrand (D.matrixFourierIsometry hs)
        (D.correctedMatrixMultiplier hl γ z) a t := by
  have hreg := D.correctedMatrixPrincipalLog_ray_regular hs b hl ha γ₀ hγ₀ hz hu hγ
  exact relativePrincipalRayLog_eq_integral _ _ hreg.1 hreg.2

include c in
set_option maxHeartbeats 2400000 in
/-- Absolute trace/integral interchange for the vector compression.
No trace, HS factor, inverse or range estimate is supplied by the caller. -/
theorem correctedMatrixPrincipalLogTrace_ray_identity {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2) {γ z : ℂ}
    (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    Summable (fun i => ‖⟪finiteHilbertBasis b i,
      D.correctedMatrixPrincipalLog hs hl γ a z (finiteHilbertBasis b i)⟫_ℂ‖) ∧
    D.correctedMatrixPrincipalLogTrace hs b hl γ a z=
      ∫ t in (0:ℝ)..1,
        -((a/t^2:ℝ):ℂ)*D.correctedMatrixRelativeTrace hs b hl γ ((a/t:ℝ):ℂ) z := by
  let U := D.matrixFourierIsometry hs
  let M := D.correctedMatrixMultiplier hl γ z
  let A := isometricCompression U M
  let B := finiteHilbertBasis (N := K+1) b
  let Cb := finiteHilbertBasis (N := K+1) c
  have hHS := D.correctedMatrixOffDiagonal_lt_top hs b c hl γ z
  have hX : hilbertSchmidtEnergy (adjoint (compressionOffDiagonal U (adjoint M))) Cb<⊤ := by
    rw [hilbertSchmidtEnergy_adjoint]
    exact hHS.1
  let X := hsOperatorColumns (adjoint (compressionOffDiagonal U (adjoint M))) Cb hX
  let Y := hsOperatorColumns (compressionOffDiagonal U M) B hHS.2
  have hXop : columnOperator Cb X=adjoint (compressionOffDiagonal U (adjoint M)) :=
    columnOperator_hsOperatorColumns _ _ _
  have hYop : columnOperator B Y=compressionOffDiagonal U M :=
    columnOperator_hsOperatorColumns _ _ _
  let R (t : ℝ) := logRayInverse ((a:ℂ)⁻¹ • M) t
  let C (t : ℝ) := logRayInverse ((a:ℂ)⁻¹ • A) t
  let x (t : ℝ) := ((t/a^2:ℝ):ℂ) • hsColumnsLeftAction Cb (C t) X
  let y (t : ℝ) := hsColumnsLeftAction B (R t) (hsColumnsRightAction B Y (C t))
  let F (t : ℝ) := (columnOperator Cb (x t)).comp (columnOperator B (y t))
  have hreg := D.correctedMatrixPrincipalLog_ray_regular hs b hl ha γ₀ hγ₀ hz hu hγ
  have hR : ContinuousOn R (Icc (0:ℝ) 1) := logRayInverse_continuousOn _ hreg.1
  have hC : ContinuousOn C (Icc (0:ℝ) 1) := logRayInverse_continuousOn _ hreg.2
  have hx : ContinuousOn x (Icc (0:ℝ) 1) := by
    apply (show ContinuousOn (fun t : ℝ => ((t/a^2:ℝ):ℂ)) (Icc 0 1) by fun_prop).smul
    simpa only [Function.comp_def,hsColumnsLeftMap_apply] using
      ((hsColumnsLeftMap Cb).continuous.comp_continuousOn hC).clm_apply continuousOn_const
  have hy0 : ContinuousOn (fun t => hsColumnsRightAction B Y (C t)) (Icc (0:ℝ) 1) := by
    simpa only [Function.comp_def,hsColumnsRightMap_apply] using
      ((hsColumnsRightMap B).continuous.comp_continuousOn
        (continuousOn_const (c := Y))).clm_apply hC
  have hy : ContinuousOn y (Icc (0:ℝ) 1) := by
    simpa only [Function.comp_def,hsColumnsLeftMap_apply] using
      ((hsColumnsLeftMap B).continuous.comp_continuousOn hR).clm_apply hy0
  have hF : ContinuousOn F (Icc (0:ℝ) 1) :=
    ((columnOperator Cb).continuous.comp_continuousOn hx).clm_comp
      ((columnOperator B).continuous.comp_continuousOn hy)
  have hMpos (s : ℝ) (hs' : 0<s) : (s:ℂ)∈resolventSet ℂ M :=
    D.correctedMatrixMultiplier_disk_resolvent hl hs' γ₀ hγ₀ hz hu hγ
  have hApos (s : ℝ) (hs' : 0<s) : (s:ℂ)∈resolventSet ℂ A :=
    D.correctedMatrixCompression_disk_resolvent hs b hl γ₀ hγ₀ hz hu hγ
      (Complex.ofReal_ne_zero.mpr hs'.ne') (by simp)
  have heF (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      F t=relativeRayLogIntegrand U M a t := by
    dsimp only [F,x,y]
    simp only [map_smul,columnOperator_leftAction,columnOperator_rightAction,
      hXop,hYop,smul_comp,comp_assoc]
    exact (relativeRayLogIntegrand_fixed_HS_factor U M ha hMpos hApos ht).symm
  obtain ⟨Bx,hBx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
  obtain ⟨By,hBy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  let bound := max Bx 0*max By 0
  have habs (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      Summable (fun i => ‖⟪B i,F t (B i)⟫_ℂ‖) ∧
      (∑' i,‖⟪B i,F t (B i)⟫_ℂ‖)≤bound := by
    have h := hsRectangularTrace_absolute_bound B Cb (x t) (y t)
    exact ⟨h.1,h.2.trans (mul_le_mul
      ((hBx t ht).trans (le_max_left _ _)) ((hBy t ht).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _))⟩
  have hiF : IntegrableOn F (Ioc (0:ℝ) 1) :=
    (hF.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have ht := operatorTrace_integral_absolute (volume.restrict (Ioc (0:ℝ) 1)) F hiF B
    (fun _ => bound) (integrable_const bound)
    ((ae_restrict_mem measurableSet_Ioc).mono (fun t ht => (habs t ⟨ht.1.le,ht.2⟩).1))
    ((ae_restrict_mem measurableSet_Ioc).mono (fun t ht => (habs t ⟨ht.1.le,ht.2⟩).2))
  have heInt : (∫ t in Ioc (0:ℝ) 1,F t)=D.correctedMatrixPrincipalLog hs hl γ a z := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
      D.correctedMatrixPrincipalLog_eq_integral hs b hl ha γ₀ hγ₀ hz hu hγ]
    exact intervalIntegral.integral_congr (fun t ht =>
      heF t (by simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using ht))
  rw [heInt] at ht
  refine ⟨ht.1,ht.2.1.trans ?_⟩
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp_rw [heF t ⟨ht.1.le,ht.2⟩,
    relativeRayLogIntegrand_eq_resolvent U M ha ht.1
      (hMpos (a/t) (div_pos ha ht.1)) (hApos (a/t) (div_pos ha ht.1)),
    smul_apply,inner_smul_right]
  rw [tsum_mul_left]
  rfl

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Matrix HS columns on the complex correction path

The affine correction varies only the scalar coefficient of the
fixed gradient projector. Both column families reconstruct the
actual off-diagonal matrix operators and are complex differentiable.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped Topology InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)

lemma correctedMatrixEntryLp_gamma_affine {l : ℝ} (hl : 0<l)
    (z γ : ℂ) (i j : Fin (K+1)) :
    D.correctedMatrixEntryLp hl γ z i j=D.correctedMatrixEntryLp hl 0 z i j+
      γ • (D.correctedMatrixEntryLp hl 1 z i j-D.correctedMatrixEntryLp hl 0 z i j) := by
  apply Lp.ext
  filter_upwards [D.correctedMatrixEntryLp_coeFn hl γ z i j,
    D.correctedMatrixEntryLp_coeFn hl 0 z i j,D.correctedMatrixEntryLp_coeFn hl 1 z i j,
    Lp.coeFn_add (D.correctedMatrixEntryLp hl 0 z i j)
      (γ • (D.correctedMatrixEntryLp hl 1 z i j-D.correctedMatrixEntryLp hl 0 z i j)),
    Lp.coeFn_smul γ (D.correctedMatrixEntryLp hl 1 z i j-D.correctedMatrixEntryLp hl 0 z i j),
    Lp.coeFn_sub (D.correctedMatrixEntryLp hl 1 z i j) (D.correctedMatrixEntryLp hl 0 z i j)]
      with ξ hγ h0 h1 hadd hsm hsub
  rw [hγ,hadd,Pi.add_apply,hsm,Pi.smul_apply,hsub,Pi.sub_apply,h0,h1,smul_eq_mul]
  simp only [correctedMatrix,Matrix.smul_apply,smul_eq_mul,correctedExtension,
    correctedRaw,correctedProfile]
  ring

lemma correctedMatrixMultiplier_gamma_affine {l : ℝ} (hl : 0<l) (z γ : ℂ) :
    D.correctedMatrixMultiplier hl γ z=D.correctedMatrixMultiplier hl 0 z+
      γ • (D.correctedMatrixMultiplier hl 1 z-D.correctedMatrixMultiplier hl 0 z) := by
  have he (i j : Fin (K+1)) :
      boundedMultiplier _ (D.correctedMatrixEntryLp hl γ z i j)=
        boundedMultiplier _ (D.correctedMatrixEntryLp hl 0 z i j)+
          γ • (boundedMultiplier _ (D.correctedMatrixEntryLp hl 1 z i j)-
            boundedMultiplier _ (D.correctedMatrixEntryLp hl 0 z i j)) := by
    rw [D.correctedMatrixEntryLp_gamma_affine hl z γ i j]
    exact (boundedMultiplierComplexMap (angularFrequencyMeasure d)).map_add _ _ |>.trans (by
      rw [map_smul,map_sub]
      rfl)
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  simp only [correctedMatrixMultiplier,add_apply,smul_apply,sub_apply,
    PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,finiteMatrixOperator_apply,he]
  rw [Finset.sum_add_distrib,← Finset.smul_sum,Finset.sum_sub_distrib]

lemma correctedMatrixMultiplier_gamma_differentiable {l : ℝ} (hl : 0<l) (z : ℂ) :
    Differentiable ℂ (fun γ => D.correctedMatrixMultiplier hl γ z) := by
  have he : (fun γ => D.correctedMatrixMultiplier hl γ z)=
      (fun γ => D.correctedMatrixMultiplier hl 0 z+
        γ • (D.correctedMatrixMultiplier hl 1 z-D.correctedMatrixMultiplier hl 0 z)) :=
    funext (D.correctedMatrixMultiplier_gamma_affine hl z)
  rw [he]
  simpa only [Pi.add_apply,Pi.smul_def',id_eq] using!
    (differentiable_const (D.correctedMatrixMultiplier hl 0 z)).add
    ((differentiable_id : Differentiable ℂ (fun γ : ℂ => γ)).smul
      (differentiable_const
        (D.correctedMatrixMultiplier hl 1 z-D.correctedMatrixMultiplier hl 0 z)))

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

omit [IsFiniteMeasure (volume.restrict Ω)] in
lemma correctedMatrixCompression_gamma_differentiable {l : ℝ} (hl : 0<l) (z : ℂ) :
    Differentiable ℂ (fun γ => D.correctedMatrixCompression hs hl γ z) := by
  change Differentiable ℂ (fun γ =>
    isometricCompressionMap (D.matrixFourierIsometry hs) (D.correctedMatrixMultiplier hl γ z))
  intro γ
  exact (isometricCompressionMap (D.matrixFourierIsometry hs)).differentiableAt.comp γ
    (D.correctedMatrixMultiplier_gamma_differentiable hl z γ)

def correctedMatrixOffRightColumns {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    ℓ²(Fin (K+1) × ι,PiLp 2 (fun _ : Fin (K+1) =>
      Lp ℂ 2 (angularFrequencyMeasure d))) :=
  hsOperatorColumns (compressionOffDiagonal (D.matrixFourierIsometry hs)
    (D.correctedMatrixMultiplier hl γ z)) (finiteHilbertBasis b)
      (D.correctedMatrixOffDiagonal_lt_top hs b c hl γ z).2

def correctedMatrixOffLeftColumns {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    ℓ²(Fin (K+1) × κ,PiLp 2 (fun _ : Fin (K+1) => ComplexDomainL2 Ω)) :=
  hsOperatorColumns (adjoint (compressionOffDiagonal (D.matrixFourierIsometry hs)
    (adjoint (D.correctedMatrixMultiplier hl γ z)))) (finiteHilbertBasis c) (by
      rw [hilbertSchmidtEnergy_adjoint]
      exact (D.correctedMatrixOffDiagonal_lt_top hs b c hl γ z).1)

lemma correctedMatrixOffRightColumns_operator {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    columnOperator (finiteHilbertBasis b) (D.correctedMatrixOffRightColumns hs b c hl γ z)=
      compressionOffDiagonal (D.matrixFourierIsometry hs)
        (D.correctedMatrixMultiplier hl γ z) :=
  columnOperator_hsOperatorColumns _ _ _

lemma correctedMatrixOffLeftColumns_operator {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    columnOperator (finiteHilbertBasis c) (D.correctedMatrixOffLeftColumns hs b c hl γ z)=
      adjoint (compressionOffDiagonal (D.matrixFourierIsometry hs)
        (adjoint (D.correctedMatrixMultiplier hl γ z))) :=
  columnOperator_hsOperatorColumns _ _ _

lemma correctedMatrixOffRightColumns_gamma_affine {l : ℝ} (hl : 0<l) (z γ : ℂ) :
    D.correctedMatrixOffRightColumns hs b c hl γ z=
      D.correctedMatrixOffRightColumns hs b c hl 0 z+
        γ • (D.correctedMatrixOffRightColumns hs b c hl 1 z-
          D.correctedMatrixOffRightColumns hs b c hl 0 z) := by
  apply lp.ext
  funext i
  change compressionOffDiagonal (D.matrixFourierIsometry hs)
    (D.correctedMatrixMultiplier hl γ z) (finiteHilbertBasis b i)=
      compressionOffDiagonal (D.matrixFourierIsometry hs)
        (D.correctedMatrixMultiplier hl 0 z) (finiteHilbertBasis b i)+
        γ • (compressionOffDiagonal (D.matrixFourierIsometry hs)
          (D.correctedMatrixMultiplier hl 1 z) (finiteHilbertBasis b i)-
            compressionOffDiagonal (D.matrixFourierIsometry hs)
              (D.correctedMatrixMultiplier hl 0 z) (finiteHilbertBasis b i))
  let U := D.matrixFourierIsometry hs
  let v := finiteHilbertBasis b i
  change D.correctedMatrixMultiplier hl γ z (U v)-
      U (adjoint U.toContinuousLinearMap (D.correctedMatrixMultiplier hl γ z (U v)))=
    (D.correctedMatrixMultiplier hl 0 z (U v)-
      U (adjoint U.toContinuousLinearMap (D.correctedMatrixMultiplier hl 0 z (U v))))+
    γ • ((D.correctedMatrixMultiplier hl 1 z (U v)-
      U (adjoint U.toContinuousLinearMap (D.correctedMatrixMultiplier hl 1 z (U v))))-
      (D.correctedMatrixMultiplier hl 0 z (U v)-
        U (adjoint U.toContinuousLinearMap (D.correctedMatrixMultiplier hl 0 z (U v)))))
  rw [D.correctedMatrixMultiplier_gamma_affine hl z γ]
  simp only [add_apply,smul_apply,sub_apply,map_add,map_sub,map_smul]
  module

lemma correctedMatrixOffLeftColumns_gamma_affine {l : ℝ} (hl : 0<l) (z γ : ℂ) :
    D.correctedMatrixOffLeftColumns hs b c hl γ z=
      D.correctedMatrixOffLeftColumns hs b c hl 0 z+
        γ • (D.correctedMatrixOffLeftColumns hs b c hl 1 z-
          D.correctedMatrixOffLeftColumns hs b c hl 0 z) := by
  apply lp.ext
  funext i
  change adjoint (compressionOffDiagonal (D.matrixFourierIsometry hs)
    (adjoint (D.correctedMatrixMultiplier hl γ z))) (finiteHilbertBasis c i)=
      adjoint (compressionOffDiagonal (D.matrixFourierIsometry hs)
        (adjoint (D.correctedMatrixMultiplier hl 0 z))) (finiteHilbertBasis c i)+
        γ • (adjoint (compressionOffDiagonal (D.matrixFourierIsometry hs)
          (adjoint (D.correctedMatrixMultiplier hl 1 z))) (finiteHilbertBasis c i)-
            adjoint (compressionOffDiagonal (D.matrixFourierIsometry hs)
              (adjoint (D.correctedMatrixMultiplier hl 0 z))) (finiteHilbertBasis c i))
  simp only [compressionOffDiagonal_adjoint]
  let U := D.matrixFourierIsometry hs
  let v := finiteHilbertBasis c i
  change adjoint U.toContinuousLinearMap (D.correctedMatrixMultiplier hl γ z v)-
      adjoint U.toContinuousLinearMap
        (D.correctedMatrixMultiplier hl γ z (U (adjoint U.toContinuousLinearMap v)))=
    (adjoint U.toContinuousLinearMap (D.correctedMatrixMultiplier hl 0 z v)-
      adjoint U.toContinuousLinearMap
        (D.correctedMatrixMultiplier hl 0 z (U (adjoint U.toContinuousLinearMap v))))+
    γ • ((adjoint U.toContinuousLinearMap (D.correctedMatrixMultiplier hl 1 z v)-
      adjoint U.toContinuousLinearMap
        (D.correctedMatrixMultiplier hl 1 z (U (adjoint U.toContinuousLinearMap v))))-
      (adjoint U.toContinuousLinearMap (D.correctedMatrixMultiplier hl 0 z v)-
        adjoint U.toContinuousLinearMap
          (D.correctedMatrixMultiplier hl 0 z (U (adjoint U.toContinuousLinearMap v)))))
  rw [D.correctedMatrixMultiplier_gamma_affine hl z γ]
  simp only [sub_apply,add_apply,smul_apply,map_add,map_sub,map_smul]
  module

lemma correctedMatrixOffRightColumns_gamma_differentiable {l : ℝ} (hl : 0<l) (z : ℂ) :
    Differentiable ℂ (fun γ => D.correctedMatrixOffRightColumns hs b c hl γ z) := by
  have he : (fun γ => D.correctedMatrixOffRightColumns hs b c hl γ z)=
      (fun γ => D.correctedMatrixOffRightColumns hs b c hl 0 z+
        γ • (D.correctedMatrixOffRightColumns hs b c hl 1 z-
          D.correctedMatrixOffRightColumns hs b c hl 0 z)) :=
    funext (D.correctedMatrixOffRightColumns_gamma_affine hs b c hl z)
  rw [he]
  simpa only [Pi.add_apply,Pi.smul_def',id_eq] using!
    (differentiable_const (D.correctedMatrixOffRightColumns hs b c hl 0 z)).add
    ((differentiable_id : Differentiable ℂ (fun γ : ℂ => γ)).smul
      (differentiable_const (D.correctedMatrixOffRightColumns hs b c hl 1 z-
        D.correctedMatrixOffRightColumns hs b c hl 0 z)))

lemma correctedMatrixOffLeftColumns_gamma_differentiable {l : ℝ} (hl : 0<l) (z : ℂ) :
    Differentiable ℂ (fun γ => D.correctedMatrixOffLeftColumns hs b c hl γ z) := by
  have he : (fun γ => D.correctedMatrixOffLeftColumns hs b c hl γ z)=
      (fun γ => D.correctedMatrixOffLeftColumns hs b c hl 0 z+
        γ • (D.correctedMatrixOffLeftColumns hs b c hl 1 z-
          D.correctedMatrixOffLeftColumns hs b c hl 0 z)) :=
    funext (D.correctedMatrixOffLeftColumns_gamma_affine hs b c hl z)
  rw [he]
  simpa only [Pi.add_apply,Pi.smul_def',id_eq] using!
    (differentiable_const (D.correctedMatrixOffLeftColumns hs b c hl 0 z)).add
    ((differentiable_id : Differentiable ℂ (fun γ : ℂ => γ)).smul
      (differentiable_const (D.correctedMatrixOffLeftColumns hs b c hl 1 z-
        D.correctedMatrixOffLeftColumns hs b c hl 0 z)))

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Rectangular Hilbert–Schmidt columns placed in a finite block

The block map is isometric: extra input and output coordinates are zero.
It reconstructs inclusion ∘ columnOperator ∘ projection.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false
variable {H G ι : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {N : ℕ} (b : HilbertBasis ι ℂ H) (i j : Fin N)

def hsBlockOperator (x : ℓ²(ι,G)) :
    PiLp 2 (fun _ : Fin N => H) →L[ℂ] PiLp 2 (fun _ : Fin N => G) :=
  (finiteHilbertInclusion i).comp
    ((columnOperator b x).comp (PiLp.proj 2 (fun _ : Fin N => H) j))

lemma hsBlockOperator_basis (x : ℓ²(ι,G)) (p : Fin N × ι) :
    hsBlockOperator b i j x (finiteHilbertBasis b p)=
      if p.1=j then PiLp.single 2 i (x p.2) else 0 := by
  classical
  by_cases hp : p.1=j
  · simp [hsBlockOperator,hp,columnOperator_rectangular_basis]
  · simp [hsBlockOperator,hp,Ne.symm hp]

lemma hsBlockOperator_energy (x : ℓ²(ι,G)) :
    hilbertSchmidtEnergy (hsBlockOperator b i j x) (finiteHilbertBasis b)=
      ENNReal.ofReal (‖x‖^2) := by
  classical
  have he : (∑' k,ENNReal.ofReal (‖x k‖^2))=ENNReal.ofReal (‖x‖^2) := by
    simpa only [hilbertSchmidtEnergy,columnOperator_rectangular_basis] using
      columnOperator_rectangular_energy b x
  have hp (p : Fin N × ι) :
      ENNReal.ofReal (‖hsBlockOperator b i j x (finiteHilbertBasis b p)‖^2)=
        if p.1=j then ENNReal.ofReal (‖x p.2‖^2) else 0 := by
    rw [hsBlockOperator_basis]
    split_ifs <;> simp
  unfold hilbertSchmidtEnergy
  simp_rw [hp]
  rw [tsum_prod (f := fun j' k => if j'=j then ENNReal.ofReal (‖x k‖^2) else 0)]
  simp only [tsum_fintype]
  rw [Fintype.sum_eq_single j]
  · simpa using he
  · intro k hk
    simp [hk]

def hsBlockColumns (x : ℓ²(ι,G)) :
    ℓ²(Fin N × ι,PiLp 2 (fun _ : Fin N => G)) :=
  hsOperatorColumns (hsBlockOperator b i j x) (finiteHilbertBasis b) (by
    rw [hsBlockOperator_energy]
    exact ENNReal.ofReal_lt_top)

lemma columnOperator_hsBlockColumns (x : ℓ²(ι,G)) :
    columnOperator (finiteHilbertBasis b) (hsBlockColumns b i j x)=
      hsBlockOperator b i j x :=
  columnOperator_hsOperatorColumns _ _ _

lemma hsBlockColumns_norm (x : ℓ²(ι,G)) :
    ‖hsBlockColumns b i j x‖=‖x‖ := by
  have h := hsOperatorColumns_norm_sq (hsBlockOperator b i j x)
    (finiteHilbertBasis b) (by rw [hsBlockOperator_energy]; exact ENNReal.ofReal_lt_top)
  change ‖hsBlockColumns b i j x‖^2=_ at h
  rw [hsBlockOperator_energy,ENNReal.toReal_ofReal (sq_nonneg _)] at h
  nlinarith only [h,norm_nonneg (hsBlockColumns b i j x),norm_nonneg x]

lemma hsBlockColumns_add (x y : ℓ²(ι,G)) :
    hsBlockColumns b i j (x+y)=hsBlockColumns b i j x+hsBlockColumns b i j y := by
  apply lp.ext
  funext p
  change hsBlockOperator b i j (x+y) (finiteHilbertBasis b p)=
    hsBlockOperator b i j x (finiteHilbertBasis b p)+
      hsBlockOperator b i j y (finiteHilbertBasis b p)
  simp only [hsBlockOperator,comp_apply,map_add,add_apply]

lemma hsBlockColumns_smul (x : ℓ²(ι,G)) (z : ℂ) :
    hsBlockColumns b i j (z • x)=z • hsBlockColumns b i j x := by
  apply lp.ext
  funext p
  change hsBlockOperator b i j (z • x) (finiteHilbertBasis b p)=
    z • hsBlockOperator b i j x (finiteHilbertBasis b p)
  simp only [hsBlockOperator,comp_apply,map_smul,smul_apply]

def hsBlockColumnMap :
    ℓ²(ι,G) →L[ℂ] ℓ²(Fin N × ι,PiLp 2 (fun _ : Fin N => G)) :=
  ({ toFun := hsBlockColumns b i j
     map_add' := hsBlockColumns_add b i j
     map_smul' := fun z x => hsBlockColumns_smul b i j x z } :
    ℓ²(ι,G) →ₗ[ℂ] ℓ²(Fin N × ι,PiLp 2 (fun _ : Fin N => G))).mkContinuous 1
      (fun x => by change ‖hsBlockColumns b i j x‖≤1*‖x‖; rw [one_mul,hsBlockColumns_norm])

end HighDimPolya

end
end

/-! ## Holomorphy of the matrix entries in L² and L∞

Multiplication by a fixed gradient-projector entry is a bounded
complex linear map. The parameter-independent projector is retained.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped Topology InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false

section Weight
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  {p : ℝ≥0∞} [Fact (1≤p)] (w : X → ℂ) (hw : Measurable w)
  (hb : ∀ x,‖w x‖≤1)

def fixedLpWeight (q : Lp ℂ p μ) : Lp ℂ p μ :=
  ((Lp.memLp q).of_le_mul ((Lp.aestronglyMeasurable q).mul hw.aestronglyMeasurable)
    (c := 1) (Eventually.of_forall (fun x => by
      simpa only [Pi.mul_apply,one_mul,mul_one,norm_mul] using
        mul_le_mul_of_nonneg_left (hb x) (norm_nonneg (q x))))).toLp _

omit [Fact (1 ≤ p)] in
lemma fixedLpWeight_coeFn (q : Lp ℂ p μ) :
    (fixedLpWeight μ w hw hb q : X → ℂ)=ᵐ[μ] fun x => q x*w x :=
  MemLp.coeFn_toLp _

omit [Fact (1 ≤ p)] in
lemma fixedLpWeight_add (q v : Lp ℂ p μ) :
    fixedLpWeight μ w hw hb (q+v)=fixedLpWeight μ w hw hb q+fixedLpWeight μ w hw hb v := by
  apply Lp.ext
  filter_upwards [fixedLpWeight_coeFn μ w hw hb (q+v),fixedLpWeight_coeFn μ w hw hb q,
    fixedLpWeight_coeFn μ w hw hb v,Lp.coeFn_add q v,
    Lp.coeFn_add (fixedLpWeight μ w hw hb q) (fixedLpWeight μ w hw hb v)] with x h hq hv ha ht
  rw [h,ht,Pi.add_apply,hq,hv,ha,Pi.add_apply,add_mul]

omit [Fact (1 ≤ p)] in
lemma fixedLpWeight_smul (q : Lp ℂ p μ) (z : ℂ) :
    fixedLpWeight μ w hw hb (z • q)=z • fixedLpWeight μ w hw hb q := by
  apply Lp.ext
  filter_upwards [fixedLpWeight_coeFn μ w hw hb (z • q),fixedLpWeight_coeFn μ w hw hb q,
    Lp.coeFn_smul z q,Lp.coeFn_smul z (fixedLpWeight μ w hw hb q)] with x h hq hs ht
  rw [h,ht,Pi.smul_apply,hs,Pi.smul_apply,hq,smul_eq_mul,smul_eq_mul,mul_assoc]

omit [Fact (1 ≤ p)] in
lemma fixedLpWeight_norm_le (q : Lp ℂ p μ) :
    ‖fixedLpWeight μ w hw hb q‖≤‖q‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [fixedLpWeight_coeFn μ w hw hb q] with x hx
  rw [hx,norm_mul]
  exact (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)).trans_eq (mul_one _)

def fixedLpWeightMap : Lp ℂ p μ →L[ℂ] Lp ℂ p μ :=
  ({ toFun := fixedLpWeight μ w hw hb
     map_add' := fixedLpWeight_add μ w hw hb
     map_smul' := fun z q => fixedLpWeight_smul μ w hw hb q z } :
    Lp ℂ p μ →ₗ[ℂ] Lp ℂ p μ).mkContinuous 1
      (fun q => by rw [one_mul]; exact fixedLpWeight_norm_le μ w hw hb q)
end Weight

namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)

def matrixEntryWeightMap {p : ℝ≥0∞} [Fact (1≤p)] (i j : Fin (K+1)) :
    Lp ℂ p (angularFrequencyMeasure d) →L[ℂ] Lp ℂ p (angularFrequencyMeasure d) :=
  fixedLpWeightMap (angularFrequencyMeasure d)
    (fun ξ => gradientLiftProjector D.R D.e ξ i j)
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (differentiable_gradientLiftProjector D.R D.e).continuous.measurable))
    (fun ξ => (frobenius_matrix_entry_norm_le _ i j).trans_eq
      (gradientLiftProjector_norm D.R D.radius_ne_zero D.e ξ))

lemma matrixEntryWeightMap_coeFn {p : ℝ≥0∞} [Fact (1≤p)] (i j : Fin (K+1))
    (q : Lp ℂ p (angularFrequencyMeasure d)) :
    (D.matrixEntryWeightMap i j q : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun ξ => q ξ*gradientLiftProjector D.R D.e ξ i j :=
  fixedLpWeight_coeFn (angularFrequencyMeasure d)
    (fun ξ => gradientLiftProjector D.R D.e ξ i j)
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (differentiable_gradientLiftProjector D.R D.e).continuous.measurable))
    (fun ξ => (frobenius_matrix_entry_norm_le _ i j).trans_eq
      (gradientLiftProjector_norm D.R D.radius_ne_zero D.e ξ)) q

lemma correctedMatrixEntryLp_eq_weight {l : ℝ} (hl : 0<l) (γ z : ℂ)
    (i j : Fin (K+1)) :
    D.correctedMatrixEntryLp hl γ z i j=
      D.matrixEntryWeightMap i j (D.correctedLp hl γ D.base_memLp_top z) := by
  apply Lp.ext
  filter_upwards [D.correctedMatrixEntryLp_coeFn hl γ z i j,
    D.matrixEntryWeightMap_coeFn i j (D.correctedLp hl γ D.base_memLp_top z),
    MemLp.coeFn_toLp (D.correctedExtension_memLp hl γ D.base_memLp_top z)] with ξ hM hW hq
  change D.correctedLp hl γ D.base_memLp_top z ξ=D.correctedExtension l γ z ξ at hq
  rw [hM,hW,hq]
  rfl

def correctedMatrixEntryLpTwo {l : ℝ} (hl : 0<l) (γ z : ℂ) (i j : Fin (K+1)) :
    Lp ℂ 2 (angularFrequencyMeasure d) :=
  D.matrixEntryWeightMap i j (D.correctedLp hl γ D.base_memLp_two z)

lemma correctedMatrixEntryLpTwo_coeFn {l : ℝ} (hl : 0<l) (γ z : ℂ)
    (i j : Fin (K+1)) :
    (D.correctedMatrixEntryLpTwo hl γ z i j : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      fun ξ => D.correctedMatrix l γ z ξ i j := by
  filter_upwards [D.matrixEntryWeightMap_coeFn i j (D.correctedLp hl γ D.base_memLp_two z),
    MemLp.coeFn_toLp (D.correctedExtension_memLp hl γ D.base_memLp_two z)] with ξ hW hq
  change D.correctedLp hl γ D.base_memLp_two z ξ=D.correctedExtension l γ z ξ at hq
  change D.matrixEntryWeightMap i j (D.correctedLp hl γ D.base_memLp_two z) ξ=_
  rw [hW,hq]
  rfl

lemma correctedMatrixEntryLp_representatives {l : ℝ} (hl : 0<l) (γ z : ℂ)
    (i j : Fin (K+1)) :
    (D.correctedMatrixEntryLpTwo hl γ z i j : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      D.correctedMatrixEntryLp hl γ z i j :=
  (D.correctedMatrixEntryLpTwo_coeFn hl γ z i j).trans
    (D.correctedMatrixEntryLp_coeFn hl γ z i j).symm

lemma correctedMatrixEntryLp_holomorphic {l : ℝ} (hl : 0<l) (γ : ℂ)
    (i j : Fin (K+1)) :
    DifferentiableOn ℂ (fun z => D.correctedMatrixEntryLp hl γ z i j)
      (primaryStrip m) := by
  simp_rw [D.correctedMatrixEntryLp_eq_weight hl γ]
  intro z hz
  exact (D.matrixEntryWeightMap i j).differentiableAt.comp_differentiableWithinAt z
    (D.correctedLp_holomorphic hl γ D.base_memLp_top z hz)

lemma correctedMatrixEntryLpTwo_holomorphic {l : ℝ} (hl : 0<l) (γ : ℂ)
    (i j : Fin (K+1)) :
    DifferentiableOn ℂ (fun z => D.correctedMatrixEntryLpTwo hl γ z i j)
      (primaryStrip m) := by
  intro z hz
  exact (D.matrixEntryWeightMap i j).differentiableAt.comp_differentiableWithinAt z
    (D.correctedLp_holomorphic hl γ D.base_memLp_two z hz)

lemma correctedMatrixMultiplier_holomorphic {l : ℝ} (hl : 0<l) (γ : ℂ) :
    DifferentiableOn ℂ (D.correctedMatrixMultiplier hl γ) (primaryStrip m) := by
  have he (z : ℂ) :
      D.correctedMatrixMultiplier hl γ z=
        ∑ i : Fin (K+1),∑ j : Fin (K+1),(finiteHilbertInclusion i).comp
          ((boundedMultiplier _ (D.correctedMatrixEntryLp hl γ z i j)).comp
            (PiLp.proj 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)) j)) :=
    finiteMatrixOperator_eq_sum _
  have hsum : DifferentiableOn ℂ
      (∑ i : Fin (K+1),∑ j : Fin (K+1),fun z : ℂ => (finiteHilbertInclusion i).comp
        ((boundedMultiplier _ (D.correctedMatrixEntryLp hl γ z i j)).comp
          (PiLp.proj 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)) j)))
      (primaryStrip m) := by
    apply DifferentiableOn.sum
    intro i _
    apply DifferentiableOn.sum
    intro j _
    have hij : DifferentiableOn ℂ
        (fun z => boundedMultiplier _ (D.correctedMatrixEntryLp hl γ z i j))
        (primaryStrip m) := by
      intro z hz
      exact (boundedMultiplierComplexMap (angularFrequencyMeasure d)).differentiableAt
        |>.comp_differentiableWithinAt z (D.correctedMatrixEntryLp_holomorphic hl γ i j z hz)
    exact (differentiableOn_const (finiteHilbertInclusion i)).clm_comp
      (hij.clm_comp (differentiableOn_const
        (PiLp.proj 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)) j)))
  convert! hsum using 1
  funext z
  simpa only [Finset.sum_apply] using he z

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)

lemma correctedMatrixCompression_holomorphic {l : ℝ} (hl : 0<l) (γ : ℂ) :
    DifferentiableOn ℂ (D.correctedMatrixCompression hs hl γ) (primaryStrip m) := by
  intro z hz
  exact (isometricCompressionMap (D.matrixFourierIsometry hs)).differentiableAt
    |>.comp_differentiableWithinAt z (D.correctedMatrixMultiplier_holomorphic hl γ z hz)

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Vector Fourier HS columns holomorphic in the active parameter

Each full rectangular operator is reconstructed from its actual matrix
entries. Fixed projections then give the same two off-diagonal columns
used in the principal ray log.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped Topology InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

def correctedMatrixRightColumns {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    ℓ²(Fin (K+1) × ι,PiLp 2 (fun _ : Fin (K+1) =>
      Lp ℂ 2 (angularFrequencyMeasure d))) :=
  ∑ i : Fin (K+1),∑ j : Fin (K+1),
    hsBlockColumns b i j
      (weightedDomainFourierColumns Ω b (D.correctedMatrixEntryLpTwo hl γ z i j))

def correctedMatrixLeftColumns {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    ℓ²(Fin (K+1) × κ,PiLp 2 (fun _ : Fin (K+1) => ComplexDomainL2 Ω)) :=
  ∑ i : Fin (K+1),∑ j : Fin (K+1),
    hsBlockColumns c i j
      (weightedDomainFourierLeftColumns Ω b c (D.correctedMatrixEntryLpTwo hl γ z i j))

include hs in
lemma correctedMatrixRightColumns_operator {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    columnOperator (finiteHilbertBasis b) (D.correctedMatrixRightColumns b hl γ z)=
      (D.correctedMatrixMultiplier hl γ z).comp (D.matrixFourierIsometry hs).toContinuousLinearMap := by
  have he (i j : Fin (K+1)) :
      columnOperator b
        (weightedDomainFourierColumns Ω b (D.correctedMatrixEntryLpTwo hl γ z i j))=
      (boundedMultiplier _ (D.correctedMatrixEntryLp hl γ z i j)).comp
        (domainFourierIsometry hs).toContinuousLinearMap := by
    rw [columnOperator_weightedDomainFourierColumns,
      weightedDomainFourier_eq_bounded hs _ _ (D.correctedMatrixEntryLp_representatives hl γ z i j)]
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  simp [correctedMatrixRightColumns,map_sum,columnOperator_hsBlockColumns,hsBlockOperator,he,
    finiteHilbertInclusion_apply,Pi.single_apply,correctedMatrixMultiplier,matrixFourierIsometry]

include hs in
omit [Countable κ] in
lemma correctedMatrixLeftColumns_operator {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    columnOperator (finiteHilbertBasis c) (D.correctedMatrixLeftColumns b c hl γ z)=
      (adjoint (D.matrixFourierIsometry hs).toContinuousLinearMap).comp
        (D.correctedMatrixMultiplier hl γ z) := by
  have he (i j : Fin (K+1)) :
      columnOperator c
        (weightedDomainFourierLeftColumns Ω b c (D.correctedMatrixEntryLpTwo hl γ z i j))=
      (adjoint (domainFourierIsometry hs).toContinuousLinearMap).comp
        (boundedMultiplier _ (D.correctedMatrixEntryLp hl γ z i j)) := by
    have hre : ((star (D.correctedMatrixEntryLpTwo hl γ z i j) :
        Lp ℂ 2 (angularFrequencyMeasure d)) : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
        ((star (D.correctedMatrixEntryLp hl γ z i j) :
          Lp ℂ ⊤ (angularFrequencyMeasure d)) : Ambient d → ℂ) := by
      filter_upwards [Lp.coeFn_star (D.correctedMatrixEntryLpTwo hl γ z i j),
        Lp.coeFn_star (D.correctedMatrixEntryLp hl γ z i j),
        D.correctedMatrixEntryLp_representatives hl γ z i j] with ξ hq hQ h
      rw [hq,Pi.star_apply,hQ,Pi.star_apply,h]
    rw [columnOperator_weightedDomainFourierLeftColumns,
      weightedDomainFourier_eq_bounded hs _ _ hre,adjoint_comp,boundedMultiplier_adjoint,star_star]
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  simp [correctedMatrixLeftColumns,map_sum,columnOperator_hsBlockColumns,hsBlockOperator,he,
    finiteHilbertInclusion_apply,Pi.single_apply,correctedMatrixMultiplier,matrixFourierIsometry,
    finiteDiagonalIsometry_adjoint_apply,map_sum]

lemma correctedMatrixRightColumns_holomorphic {l : ℝ} (hl : 0<l) (γ : ℂ) :
    DifferentiableOn ℂ (D.correctedMatrixRightColumns b hl γ) (primaryStrip m) := by
  have hsum : DifferentiableOn ℂ
      (∑ i : Fin (K+1),∑ j : Fin (K+1),fun z : ℂ =>
        hsBlockColumns b i j
          (weightedDomainFourierColumns Ω b (D.correctedMatrixEntryLpTwo hl γ z i j)))
      (primaryStrip m) := by
    apply DifferentiableOn.sum
    intro i _
    apply DifferentiableOn.sum
    intro j _ z hz
    simpa only [comp_apply] using!
      ((hsBlockColumnMap b i j).comp (weightedDomainFourierColumnMap Ω b)).differentiableAt
        |>.comp_differentiableWithinAt z (D.correctedMatrixEntryLpTwo_holomorphic hl γ i j z hz)
  convert! hsum using 1
  funext z
  simp only [correctedMatrixRightColumns,Finset.sum_apply]

omit [Countable κ] in
lemma correctedMatrixLeftColumns_holomorphic {l : ℝ} (hl : 0<l) (γ : ℂ) :
    DifferentiableOn ℂ (D.correctedMatrixLeftColumns b c hl γ) (primaryStrip m) := by
  have hsum : DifferentiableOn ℂ
      (∑ i : Fin (K+1),∑ j : Fin (K+1),fun z : ℂ =>
        hsBlockColumns c i j
          (weightedDomainFourierLeftColumns Ω b c (D.correctedMatrixEntryLpTwo hl γ z i j)))
      (primaryStrip m) := by
    apply DifferentiableOn.sum
    intro i _
    apply DifferentiableOn.sum
    intro j _ z hz
    simpa only [comp_apply] using!
      ((hsBlockColumnMap c i j).comp (weightedDomainFourierLeftColumnMap Ω b c)).differentiableAt
        |>.comp_differentiableWithinAt z (D.correctedMatrixEntryLpTwo_holomorphic hl γ i j z hz)
  convert! hsum using 1
  funext z
  simp only [correctedMatrixLeftColumns,Finset.sum_apply]

lemma correctedMatrixOffRightColumns_eq_projected {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    D.correctedMatrixOffRightColumns hs b c hl γ z=
      hsColumnsLeftAction (finiteHilbertBasis b)
        (1-(D.matrixFourierIsometry hs).toContinuousLinearMap.comp
          (adjoint (D.matrixFourierIsometry hs).toContinuousLinearMap))
        (D.correctedMatrixRightColumns b hl γ z) := by
  have he : columnOperator (finiteHilbertBasis b) (D.correctedMatrixOffRightColumns hs b c hl γ z)=
      columnOperator (finiteHilbertBasis b)
        (hsColumnsLeftAction (finiteHilbertBasis b)
          (1-(D.matrixFourierIsometry hs).toContinuousLinearMap.comp
            (adjoint (D.matrixFourierIsometry hs).toContinuousLinearMap))
          (D.correctedMatrixRightColumns b hl γ z)) := by
    rw [D.correctedMatrixOffRightColumns_operator hs b c,columnOperator_leftAction,
      D.correctedMatrixRightColumns_operator hs b]
    apply ContinuousLinearMap.ext
    intro v
    simp [compressionOffDiagonal]
  apply lp.ext
  funext p
  simpa only [columnOperator_rectangular_basis] using
    congrArg (fun T => T (finiteHilbertBasis b p)) he

lemma correctedMatrixOffLeftColumns_eq_projected {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    D.correctedMatrixOffLeftColumns hs b c hl γ z=
      hsColumnsRightAction (finiteHilbertBasis c)
        (D.correctedMatrixLeftColumns b c hl γ z)
        (1-(D.matrixFourierIsometry hs).toContinuousLinearMap.comp
          (adjoint (D.matrixFourierIsometry hs).toContinuousLinearMap)) := by
  have he : columnOperator (finiteHilbertBasis c) (D.correctedMatrixOffLeftColumns hs b c hl γ z)=
      columnOperator (finiteHilbertBasis c)
        (hsColumnsRightAction (finiteHilbertBasis c)
          (D.correctedMatrixLeftColumns b c hl γ z)
          (1-(D.matrixFourierIsometry hs).toContinuousLinearMap.comp
            (adjoint (D.matrixFourierIsometry hs).toContinuousLinearMap))) := by
    rw [D.correctedMatrixOffLeftColumns_operator hs b c,columnOperator_rightAction,
      D.correctedMatrixLeftColumns_operator hs b c,compressionOffDiagonal_adjoint]
    apply ContinuousLinearMap.ext
    intro v
    simp [comp_apply]
  apply lp.ext
  funext p
  simpa only [columnOperator_rectangular_basis] using
    congrArg (fun T => T (finiteHilbertBasis c p)) he

theorem correctedMatrixOffRightColumns_holomorphic {l : ℝ} (hl : 0<l) (γ : ℂ) :
    DifferentiableOn ℂ (D.correctedMatrixOffRightColumns hs b c hl γ) (primaryStrip m) := by
  intro z hz
  have hd := (D.correctedMatrixRightColumns_holomorphic b hl γ z hz).differentiableAt
    ((primaryStrip_isOpen m).mem_nhds hz)
  have hh := hsColumnsLeftAction_complex_differentiableAt (finiteHilbertBasis b)
    (differentiableAt_const
      (1-(D.matrixFourierIsometry hs).toContinuousLinearMap.comp
        (adjoint (D.matrixFourierIsometry hs).toContinuousLinearMap))) hd
  have he : D.correctedMatrixOffRightColumns hs b c hl γ=
      (fun w => hsColumnsLeftAction (finiteHilbertBasis b)
        (1-(D.matrixFourierIsometry hs).toContinuousLinearMap.comp
          (adjoint (D.matrixFourierIsometry hs).toContinuousLinearMap))
        (D.correctedMatrixRightColumns b hl γ w)) :=
    funext (D.correctedMatrixOffRightColumns_eq_projected hs b c hl γ)
  rw [he]
  exact hh.differentiableWithinAt

theorem correctedMatrixOffLeftColumns_holomorphic {l : ℝ} (hl : 0<l) (γ : ℂ) :
    DifferentiableOn ℂ (D.correctedMatrixOffLeftColumns hs b c hl γ) (primaryStrip m) := by
  intro z hz
  have hd := (D.correctedMatrixLeftColumns_holomorphic b c hl γ z hz).differentiableAt
    ((primaryStrip_isOpen m).mem_nhds hz)
  have hh := hsColumnsRightAction_complex_differentiableAt (finiteHilbertBasis c) hd
    (differentiableAt_const
      (1-(D.matrixFourierIsometry hs).toContinuousLinearMap.comp
        (adjoint (D.matrixFourierIsometry hs).toContinuousLinearMap)))
  have he : D.correctedMatrixOffLeftColumns hs b c hl γ=
      (fun w => hsColumnsRightAction (finiteHilbertBasis c)
        (D.correctedMatrixLeftColumns b c hl γ w)
        (1-(D.matrixFourierIsometry hs).toContinuousLinearMap.comp
          (adjoint (D.matrixFourierIsometry hs).toContinuousLinearMap))) :=
    funext (D.correctedMatrixOffLeftColumns_eq_projected hs b c hl γ)
  rw [he]
  exact hh.differentiableWithinAt

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## The fixed HS columns of the original vector compression

Both factors retain the original gradient projector. Their scalar
parts are the fixed positive square root and the corrected symbol
divided by that square root. All matrix coordinates are retained.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped Topology InnerProductSpace ENNReal lp ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

def gradientRightHSColumns (q : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ℓ²(Fin (K+1) × ι,PiLp 2 (fun _ : Fin (K+1) =>
      Lp ℂ 2 (angularFrequencyMeasure d))) :=
  ∑ i : Fin (K+1),∑ j : Fin (K+1),
    hsBlockColumns b i j (weightedDomainFourierColumns Ω b (D.matrixEntryWeightMap i j q))

def gradientLeftHSColumns (q : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ℓ²(Fin (K+1) × κ,PiLp 2 (fun _ : Fin (K+1) => ComplexDomainL2 Ω)) :=
  ∑ i : Fin (K+1),∑ j : Fin (K+1),
    hsBlockColumns c i j
      (weightedDomainFourierLeftColumns Ω b c (D.matrixEntryWeightMap i j q))

include hs in
theorem gradientRightHSColumns_operator
    (q : Lp ℂ 2 (angularFrequencyMeasure d))
    (Q : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hq : (q : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] Q) :
    columnOperator (finiteHilbertBasis b) (D.gradientRightHSColumns b q)=
      (gradientMatrixMultiplier D.R D.radius_ne_zero D.e Q).comp
        (D.matrixFourierIsometry hs).toContinuousLinearMap := by
  have he (i j : Fin (K+1)) :
      columnOperator b (weightedDomainFourierColumns Ω b (D.matrixEntryWeightMap i j q))=
        (boundedMultiplier _ (gradientMatrixEntryLp D.R D.radius_ne_zero D.e Q i j)).comp
          (domainFourierIsometry hs).toContinuousLinearMap := by
    rw [columnOperator_weightedDomainFourierColumns]
    apply weightedDomainFourier_eq_bounded hs
    filter_upwards [D.matrixEntryWeightMap_coeFn i j q,
      gradientMatrixEntryLp_coeFn D.R D.radius_ne_zero D.e Q i j,hq] with ξ hw hQ h
    rw [hw,hQ,h]
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  simp [gradientRightHSColumns,map_sum,columnOperator_hsBlockColumns,hsBlockOperator,he,
    gradientMatrixMultiplier,finiteHilbertInclusion_apply,
    Pi.single_apply,matrixFourierIsometry]

include hs in
omit [Countable κ] in
theorem gradientLeftHSColumns_operator
    (q : Lp ℂ 2 (angularFrequencyMeasure d))
    (Q : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hq : (q : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] Q) :
    columnOperator (finiteHilbertBasis c) (D.gradientLeftHSColumns b c q)=
      (adjoint (D.matrixFourierIsometry hs).toContinuousLinearMap).comp
        (gradientMatrixMultiplier D.R D.radius_ne_zero D.e Q) := by
  have he (i j : Fin (K+1)) :
      columnOperator c
        (weightedDomainFourierLeftColumns Ω b c (D.matrixEntryWeightMap i j q))=
        (adjoint (domainFourierIsometry hs).toContinuousLinearMap).comp
          (boundedMultiplier _ (gradientMatrixEntryLp D.R D.radius_ne_zero D.e Q i j)) := by
    have hre : ((star (D.matrixEntryWeightMap i j q) :
        Lp ℂ 2 (angularFrequencyMeasure d)) : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
        ((star (gradientMatrixEntryLp D.R D.radius_ne_zero D.e Q i j) :
          Lp ℂ ⊤ (angularFrequencyMeasure d)) : Ambient d → ℂ) := by
      filter_upwards [Lp.coeFn_star (D.matrixEntryWeightMap i j q),
        Lp.coeFn_star (gradientMatrixEntryLp D.R D.radius_ne_zero D.e Q i j),
        D.matrixEntryWeightMap_coeFn i j q,
        gradientMatrixEntryLp_coeFn D.R D.radius_ne_zero D.e Q i j,hq] with ξ hs ht hw hQ h
      rw [hs,Pi.star_apply,ht,Pi.star_apply,hw,hQ,h]
    rw [columnOperator_weightedDomainFourierLeftColumns,
      weightedDomainFourier_eq_bounded hs _ _ hre,adjoint_comp,boundedMultiplier_adjoint,
      star_star]
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  simp [gradientLeftHSColumns,map_sum,columnOperator_hsBlockColumns,hsBlockOperator,he,
    gradientMatrixMultiplier,finiteHilbertInclusion_apply,
    Pi.single_apply,matrixFourierIsometry,finiteDiagonalIsometry_adjoint_apply,
    map_sum]

def fixedMatrixTraceLeft :
    ℓ²(Fin (K+1) × κ,PiLp 2 (fun _ : Fin (K+1) => ComplexDomainL2 Ω)) :=
  D.gradientLeftHSColumns b c D.baseRootLp

def fixedMatrixTraceRight {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    ℓ²(Fin (K+1) × ι,PiLp 2 (fun _ : Fin (K+1) =>
      Lp ℂ 2 (angularFrequencyMeasure d))) :=
  D.gradientRightHSColumns b (D.fixedRemainderLp hl γ D.baseRootRaw_memLp_two z)

theorem fixedMatrixTraceRight_holomorphic {l : ℝ} (hl : 0<l) (γ : ℂ) :
    DifferentiableOn ℂ (D.fixedMatrixTraceRight b hl γ) (primaryStrip m) := by
  have hsum : DifferentiableOn ℂ
      (∑ i : Fin (K+1),∑ j : Fin (K+1),fun z : ℂ =>
        hsBlockColumns b i j (weightedDomainFourierColumns Ω b
          (D.matrixEntryWeightMap i j (D.fixedRemainderLp hl γ D.baseRootRaw_memLp_two z))))
      (primaryStrip m) := by
    apply DifferentiableOn.sum
    intro i _
    apply DifferentiableOn.sum
    intro j _ z hz
    simpa only [comp_apply] using!
      (((hsBlockColumnMap b i j).comp (weightedDomainFourierColumnMap Ω b)).comp
        (D.matrixEntryWeightMap i j)).differentiableAt.comp_differentiableWithinAt z
        (D.fixedRemainderLp_holomorphic hl γ D.baseRootRaw_memLp_two z hz)
  convert! hsum using 1
  funext z
  simp only [fixedMatrixTraceRight,gradientRightHSColumns,Finset.sum_apply]

omit [IsFiniteMeasure (volume.restrict Ω)] in
theorem correctedMatrixCompression_real_isSelfAdjoint {l : ℝ} (hl : 0<l)
    (γ : ℝ) {x : ℝ} (hx : (x:ℂ)∈primaryStrip m) :
    IsSelfAdjoint (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) := by
  apply isometric_compression_isSelfAdjoint
  rw [isSelfAdjoint_iff,ContinuousLinearMap.star_eq_adjoint,
    D.correctedMatrixMultiplier_eq_gradient,gradientMatrixMultiplier_adjoint]
  apply gradientMatrixMultiplier_eq_of_ae
  filter_upwards [Lp.coeFn_star (D.correctedLp hl (γ:ℂ) D.base_memLp_top (x:ℂ)),
    MemLp.coeFn_toLp (D.correctedExtension_memLp hl (γ:ℂ) D.base_memLp_top (x:ℂ))]
      with ξ hs hq
  change D.correctedLp hl (γ:ℂ) D.base_memLp_top (x:ℂ) ξ=
    D.correctedExtension l (γ:ℂ) (x:ℂ) ξ at hq
  rw [hs,Pi.star_apply,hq,congrFun (D.correctedExtension_eq hx l (γ:ℂ)) ξ,
    D.correctedRaw_real]
  exact Complex.conj_ofReal _

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Exact fixed HS factorization of the original vector compression -/
@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter
open scoped Topology InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

omit [Countable κ] in
/-- The exact vector operator, including its projector kernel. -/
theorem correctedMatrixCompression_fixed_HS_factor {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    D.correctedMatrixCompression hs hl γ z=
      (columnOperator (finiteHilbertBasis c) (D.fixedMatrixTraceLeft b c)).comp
        (columnOperator (finiteHilbertBasis b) (D.fixedMatrixTraceRight b hl γ z)) := by
  let R := D.baseRootRaw_memLp_top.toLp D.baseRootRaw
  let S := D.fixedRemainderLp hl γ D.baseRootRaw_memLp_top z
  have hr : (D.baseRootLp : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] R :=
    (MemLp.coeFn_toLp D.baseRootRaw_memLp_two).trans
      (MemLp.coeFn_toLp D.baseRootRaw_memLp_top).symm
  have hs' : (D.fixedRemainderLp hl γ D.baseRootRaw_memLp_two z : Ambient d → ℂ)
      =ᵐ[angularFrequencyMeasure d] S :=
    (MemLp.coeFn_toLp (D.fixedRemainderRaw_memLp hl γ D.baseRootRaw_memLp_two z)).trans
      (MemLp.coeFn_toLp (D.fixedRemainderRaw_memLp hl γ D.baseRootRaw_memLp_top z)).symm
  have hprod : ∀ᵐ ξ ∂angularFrequencyMeasure d,
      R ξ*S ξ=D.correctedLp hl γ D.base_memLp_top z ξ := by
    filter_upwards [MemLp.coeFn_toLp D.baseRootRaw_memLp_top,
      MemLp.coeFn_toLp (D.fixedRemainderRaw_memLp hl γ D.baseRootRaw_memLp_top z),
      MemLp.coeFn_toLp (D.correctedExtension_memLp hl γ D.base_memLp_top z)] with ξ hR hS hQ
    change R ξ=D.baseRootRaw ξ at hR
    change S ξ=D.fixedRemainderRaw l γ z ξ at hS
    change D.correctedLp hl γ D.base_memLp_top z ξ=D.correctedExtension l γ z ξ at hQ
    rw [hR,hS,hQ,fixedRemainderRaw,mul_div_cancel₀ _ (D.baseRootRaw_ne_zero ξ)]
  have hM : (gradientMatrixMultiplier D.R D.radius_ne_zero D.e R).comp
      (gradientMatrixMultiplier D.R D.radius_ne_zero D.e S)=
        D.correctedMatrixMultiplier hl γ z :=
    (gradientMatrixMultiplier_comp_of_ae D.R D.radius_ne_zero D.e R S
      (D.correctedLp hl γ D.base_memLp_top z) hprod).trans
        (D.correctedMatrixMultiplier_eq_gradient hl γ z).symm
  have hL := D.gradientLeftHSColumns_operator hs b c D.baseRootLp R hr
  have hR := D.gradientRightHSColumns_operator hs b
    (D.fixedRemainderLp hl γ D.baseRootRaw_memLp_two z) S hs'
  change D.correctedMatrixCompression hs hl γ z=
    (columnOperator (finiteHilbertBasis c) (D.gradientLeftHSColumns b c D.baseRootLp)).comp
      (columnOperator (finiteHilbertBasis b)
        (D.gradientRightHSColumns b (D.fixedRemainderLp hl γ D.baseRootRaw_memLp_two z)))
  conv_rhs => rw [hL,hR]
  apply ContinuousLinearMap.ext
  intro v
  change (adjoint (D.matrixFourierIsometry hs).toContinuousLinearMap)
      (D.correctedMatrixMultiplier hl γ z (D.matrixFourierIsometry hs v))=
    (adjoint (D.matrixFourierIsometry hs).toContinuousLinearMap)
      (gradientMatrixMultiplier D.R D.radius_ne_zero D.e R
        (gradientMatrixMultiplier D.R D.radius_ne_zero D.e S (D.matrixFourierIsometry hs v)))
  apply congrArg (adjoint (D.matrixFourierIsometry hs).toContinuousLinearMap)
  exact (congrArg (fun T : PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)) →L[ℂ]
      PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d)) =>
    T (D.matrixFourierIsometry hs v)) hM).symm

end PrimaryProfileData
end HighDimPolya

end
end
