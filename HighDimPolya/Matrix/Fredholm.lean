/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Matrix.Columns
import Mathlib.Tactic

/-! # Finite determinants and local Fredholm theory -/

/-! ## The bent trace equals the original upper quantum trace

Both traces are limits of the same characteristic-root sums of actual
domain orthogonal sections. The bent path fixes the principal branch
without any spectral convergence or count estimate as a premise.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology InnerProductSpace lp
set_option backward.isDefEq.respectTransparency false

lemma multiset_bentLog_integral (m : Multiset ℂ)
    (h : ∀ w ∈ m,w=0 ∨ w.im < 0) :
    IntervalIntegrable (fun s : ℝ =>
      (m.map (fun w => bentScalarLogIntegrand w s)).sum) volume 0 1 ∧
    (∫ s in (0:ℝ)..1,(m.map (fun w => bentScalarLogIntegrand w s)).sum)=
      (m.map (fun w => Complex.log (1-w))).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons w m ih =>
    have hw : IntervalIntegrable (bentScalarLogIntegrand w) volume 0 1 ∧
        (∫ s in (0:ℝ)..1,bentScalarLogIntegrand w s)=Complex.log (1-w) := by
      rcases h w (by simp) with rfl | hw
      · constructor
        · change IntervalIntegrable (fun s : ℝ => bentScalarLogIntegrand 0 s) volume 0 1
          simp only [bentScalarLogIntegrand,mul_zero,zero_mul]
          exact intervalIntegrable_const
        · simp [bentScalarLogIntegrand]
      · exact ⟨bentScalarLogIntegrand_intervalIntegrable (fun s hs =>
          Complex.slitPlane_ne_zero (bentLogDenominator_slit_of_lower hw hs)),
          bentScalarLog_integral_of_lower hw⟩
    have hm := ih (fun v hv => h v (by simp [hv]))
    simp only [Multiset.map_cons,Multiset.sum_cons]
    exact ⟨hw.1.add hm.1,by rw [intervalIntegral.integral_add hw.1 hm.1,hw.2,hm.2]⟩

theorem matrix_bentLog_roots_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (a : ℂ)
    (hu : ∀ s ∈ Icc (0:ℝ) 1,IsUnit (1-(bentLogPath s*a⁻¹) • A))
    (hr : ∀ μ ∈ A.charpoly.roots,a⁻¹*μ=0 ∨ (a⁻¹*μ).im < 0) :
    (∫ s in (0:ℝ)..1,-(bentLogPathDeriv s*a⁻¹)*
      Matrix.trace ((1-(bentLogPath s*a⁻¹) • A)⁻¹*A))=
      (A.charpoly.roots.map (fun μ => Complex.log (1-a⁻¹*μ))).sum := by
  have hm := (multiset_bentLog_integral (A.charpoly.roots.map (fun μ => a⁻¹*μ))
    (by intro w hw; obtain ⟨μ,hμ,rfl⟩ := Multiset.mem_map.mp hw; exact hr μ hμ)).2
  simp only [Multiset.map_map,Function.comp_def] at hm
  rw [← hm]
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Icc (0:ℝ) 1 := by
    simpa only [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hs
  dsimp only []
  rw [matrix_resolvent_trace_roots A _ (hu s hs'),← Multiset.sum_map_mul_left]
  congr 1
  apply Multiset.map_congr rfl
  intro μ hμ
  simp only [div_eq_mul_inv,bentScalarLogIntegrand]
  ring

section HilbertSpaces
variable {H G ι κ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
local instance bentOriginalDecidableEq : DecidableEq ι := Classical.decEq ι
local instance bentOriginalFrequencyDecidableEq : DecidableEq κ := Classical.decEq κ

set_option maxHeartbeats 1600000 in
theorem finiteHSCompression_bentLogTrace_matrix_integral
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (F : Finset κ) (a : ℝ)
    (hreg : BentLogRegular ((a:ℂ)⁻¹ • finiteHSCompression b c x y F)) :
    (∑' i,⟪b i,bentOperatorLog
      ((a:ℂ)⁻¹ • finiteHSCompression b c x y F) (b i)⟫_ℂ)=
      ∫ s in (0:ℝ)..1,-(bentLogPathDeriv s*(a:ℂ)⁻¹)*
        Matrix.trace ((1-(bentLogPath s*(a:ℂ)⁻¹) •
          finiteHSCoefficientMatrix b c x y F)⁻¹*finiteHSCoefficientMatrix b c x y F) := by
  let P := finiteHSCompression b c x y F
  rw [(bentOperatorLog_trace_HS_identity b c (finiteHSColumns x F) y P a rfl hreg).2]
  have he := (hsRectangularTraceMap b c (finiteHSColumns x F)).intervalIntegral_comp_comm
    (bentHSRightIntegrand_intervalIntegrable b y P a hreg)
  rw [bentHSRight]
  change (hsRectangularTraceMap b c (finiteHSColumns x F))
    (∫ s in (0:ℝ)..1,bentHSRightIntegrand b y P a s)=_
  rw [← he]
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Icc (0:ℝ) 1 := by
    simpa only [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hs
  have hu : IsUnit (1-(bentLogPath s*(a:ℂ)⁻¹) • P) := by
    simpa only [bentLogDenominator,smul_smul] using hreg s hs'
  dsimp only []
  rw [hsRectangularTraceMap_apply,hsRectangularTrace_eq]
  change (∑' i,⟪b i,finiteHSCompression b c x (bentHSRightIntegrand b y P a s)
    F (b i)⟫_ℂ)=_
  rw [(finiteHSCompression_trace b c x _ F).2,
    finiteHSCompression_reverse_resolvent_trace b c x y F _ hu]
  simp only [bentHSRightIntegrand,map_neg,map_smul,columnOperator_rightAction,
    neg_apply,smul_apply,comp_apply,inner_neg_right,inner_smul_right,Finset.mul_sum,
    neg_mul,bentLogInverse,bentLogDenominator,smul_smul]
  rfl

theorem basisOrthogonalCompression_bentLogTrace_roots
    (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) (F : Finset ι) (a : ℝ)
    (hreg : BentLogRegular ((a:ℂ)⁻¹ • basisOrthogonalCompression b A F))
    (hr : ∀ μ ∈ (basisOrthogonalMatrix b A F).charpoly.roots,
      (a:ℂ)⁻¹*μ=0 ∨ ((a:ℂ)⁻¹*μ).im < 0) :
    (∑' i,⟪b i,bentOperatorLog
      ((a:ℂ)⁻¹ • basisOrthogonalCompression b A F) (b i)⟫_ℂ)=
      ((basisOrthogonalMatrix b A F).charpoly.roots.map
        (fun μ => Complex.log (1-(a:ℂ)⁻¹*μ))).sum := by
  rw [basisOrthogonalCompression_eq_finiteHS] at hreg ⊢
  rw [basisOrthogonalMatrix_eq_finiteHS] at hr ⊢
  rw [finiteHSCompression_bentLogTrace_matrix_integral b b _ _ F a hreg]
  apply matrix_bentLog_roots_integral _ _ _ hr
  intro s hs
  apply finiteHSCompression_matrix_denominator_unit
  simpa only [bentLogDenominator,smul_smul] using hreg s hs

set_option maxHeartbeats 1600000 in
theorem basisOrthogonalCompression_bentLogTrace_tendsto
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (a : ℝ)
    (hreg : BentLogRegular ((a:ℂ)⁻¹ •
      (columnOperator c x).comp (columnOperator b y))) :
    Tendsto (fun F : Finset ι => ∑' i,⟪b i,bentOperatorLog
      ((a:ℂ)⁻¹ • basisOrthogonalCompression b
        ((columnOperator c x).comp (columnOperator b y)) F) (b i)⟫_ℂ)
      atTop (𝓝 (∑' i,⟪b i,bentOperatorLog ((a:ℂ)⁻¹ •
        (columnOperator c x).comp (columnOperator b y)) (b i)⟫_ℂ)) := by
  let A := (columnOperator c x).comp (columnOperator b y)
  let AF (F : Finset ι) := basisOrthogonalCompression b A F
  let XF (F : Finset ι) := hsColumnsLeftAction c (basisFiniteProjection b F) x
  let YF (F : Finset ι) := finiteHSColumns y F
  have hA : Tendsto AF atTop (𝓝 A) := basisOrthogonalCompression_HS_tendsto b c x y
  have hx : Tendsto XF atTop (𝓝 x) := hsColumnsLeftAction_basisFiniteProjection_tendsto b c x
  have hy := bentHSRight_tendsto_with_columns b a (finiteHSColumns_tendsto y) hA hreg
  have ht := (hsRectangularTraceMap b c).continuous₂.tendsto (x,bentHSRight b y A a)
    |>.comp (hx.prodMk_nhds hy)
  have he : (fun F : Finset ι => ∑' i,⟪b i,bentOperatorLog ((a:ℂ)⁻¹ • AF F) (b i)⟫_ℂ)
      =ᶠ[atTop] (fun F => hsRectangularTrace b c (XF F) (bentHSRight b (YF F) (AF F) a)) := by
    filter_upwards [bentLogRegular_eventually (hA.const_smul (a:ℂ)⁻¹) hreg] with F hF
    exact (bentOperatorLog_trace_HS_identity b c (XF F) (YF F) (AF F) a
      (basisOrthogonalCompression_HS_factor b c x y F) hF).2
  rw [(bentOperatorLog_trace_HS_identity b c x y A a rfl hreg).2]
  exact ht.congr' he.symm

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)] [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
/-- Equality of the original upper trace with the bent
trace, obtained from the same full characteristic-root sums. -/
theorem quantumPrincipalLogTrace_eq_bentTrace {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {z : ℂ} (hz : z ∈ primaryUpperStrip n) :
    D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a z=
      ∑' i,⟪b i,bentOperatorLog
        ((a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) z) (b i)⟫_ℂ := by
  have hreg := D.correctedCompression_bentLogRegular_upper hs b hl ha γ hγ hz
  have hA := basisOrthogonalCompression_HS_tendsto b c
    (D.fixedTraceLeft b c) (D.fixedTraceRight b hl (γ:ℂ) z)
  rw [← D.correctedCompression_fixed_HS_factor hs b c hl (γ:ℂ)] at hA
  have ht := basisOrthogonalCompression_bentLogTrace_tendsto b c
    (D.fixedTraceLeft b c) (D.fixedTraceRight b hl (γ:ℂ) z) a
    (by rw [← D.correctedCompression_fixed_HS_factor hs b c hl (γ:ℂ)]; exact hreg)
  rw [← D.correctedCompression_fixed_HS_factor hs b c hl (γ:ℂ)] at ht
  have he : (fun F : Finset ι => ∑' i,⟪b i,bentOperatorLog
      ((a:ℂ)⁻¹ • D.orthogonalQuantumCompression hs b hl (γ:ℂ) z F) (b i)⟫_ℂ)
      =ᶠ[atTop] (fun F =>
        ((D.orthogonalQuantumMatrix hs b hl (γ:ℂ) z F).charpoly.roots.map
          (fun μ => Complex.log (1-(a:ℂ)⁻¹*μ))).sum) := by
    filter_upwards [bentLogRegular_eventually (hA.const_smul (a:ℂ)⁻¹) hreg] with F hF
    apply basisOrthogonalCompression_bentLogTrace_roots b _ F a hF
    intro μ hμ
    by_cases hμ₀ : μ=0
    · exact Or.inl (by rw [hμ₀,mul_zero])
    · right
      have hm := D.orthogonalQuantumMatrix_root_im_neg hs b hl γ hγ hz.1 hz.2 F hμ₀ hμ
      simpa only [← Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,add_zero] using mul_neg_of_pos_of_neg (inv_pos.mpr ha) hm
  exact tendsto_nhds_unique (D.orthogonalQuantumMatrix_rootsLog_tendsto hs b c hl ha γ hγ hz)
    (ht.congr' he)

end PrimaryProfileData
end HilbertSpaces
end HighDimPolya

end
end

/-! ## Vector quantum trace and its principal branch

Both traces are limits of the same characteristic-root sums of actual
orthogonal sections. Matrix energy supplies the sign and zero case.
-/
@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology InnerProductSpace ENNReal lp
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
section Hilbert
variable {H G ι κ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem principalRayLogTrace_eq_bentTrace_of_HS
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (A : H →L[ℂ] H)
    (hfactor : A=(columnOperator c x).comp (columnOperator b y))
    {a : ℝ} (ha : 0<a)
    (hRay : LogRayRegular ((a:ℂ)⁻¹ • A))
    (hBent : BentLogRegular ((a:ℂ)⁻¹ • A))
    (hn : ∀ v : H,(⟪v,A v⟫_ℂ).im≤0)
    (hz : ∀ v : H,(⟪v,A v⟫_ℂ).im=0 → A v=0) :
    (∑' i,⟪b i,principalRayLog ((a:ℂ)⁻¹ • A) (b i)⟫_ℂ)=
      ∑' i,⟪b i,bentOperatorLog ((a:ℂ)⁻¹ • A) (b i)⟫_ℂ := by
  classical
  have hA := basisOrthogonalCompression_HS_tendsto b c x y
  rw [← hfactor] at hA
  have hr := basisOrthogonalCompression_principalLogTrace_tendsto b c x y a
    (by rw [← hfactor]; exact hRay)
  have hb := basisOrthogonalCompression_bentLogTrace_tendsto b c x y a
    (by rw [← hfactor]; exact hBent)
  rw [← hfactor] at hr hb
  let roots (F : Finset ι) :=
    ((basisOrthogonalMatrix b A F).charpoly.roots.map
      (fun μ => Complex.log (1-(a:ℂ)⁻¹*μ))).sum
  have heR : (fun F : Finset ι => ∑' i,⟪b i,principalRayLog
      ((a:ℂ)⁻¹ • basisOrthogonalCompression b A F) (b i)⟫_ℂ)=ᶠ[atTop] roots := by
    filter_upwards [logRayRegular_eventually (hA.const_smul (a:ℂ)⁻¹) hRay] with F hF
    exact basisOrthogonalCompression_principalLogTrace_roots b A F a hF
  have heB : (fun F : Finset ι => ∑' i,⟪b i,bentOperatorLog
      ((a:ℂ)⁻¹ • basisOrthogonalCompression b A F) (b i)⟫_ℂ)=ᶠ[atTop] roots := by
    filter_upwards [bentLogRegular_eventually (hA.const_smul (a:ℂ)⁻¹) hBent] with F hF
    apply basisOrthogonalCompression_bentLogTrace_roots b A F a hF
    intro μ hμ
    by_cases hμ₀ : μ=0
    · exact Or.inl (by rw [hμ₀,mul_zero])
    · right
      have hm := basisOrthogonalMatrix_root_im_neg b A F hn hz hμ₀ hμ
      simpa only [← Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,add_zero] using
          mul_neg_of_pos_of_neg (inv_pos.mpr ha) hm
  exact tendsto_nhds_unique (hr.congr' heR) (hb.congr' heB)
end Hilbert

namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

def matrixQuantumPrincipalLogTrace {l : ℝ} (hl : 0<l) (γ : ℂ) (a : ℝ) (z : ℂ) : ℂ :=
  ∑' i,⟪finiteHilbertBasis b i,
    principalRayLog ((a:ℂ)⁻¹ • D.correctedMatrixCompression hs hl γ z)
      (finiteHilbertBasis b i)⟫_ℂ

omit [IsFiniteMeasure (volume.restrict Ω)] in
theorem correctedMatrixCompression_imaginary_form {l : ℝ} (hl : 0<l)
    (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2) {z : ℂ} (hz : z∈primaryUpperStrip m) :
    (∀ v,(⟪v,D.correctedMatrixCompression hs hl (γ:ℂ) z v⟫_ℂ).im≤0) ∧
      (∀ v,(⟪v,D.correctedMatrixCompression hs hl (γ:ℂ) z v⟫_ℂ).im=0 →
        D.correctedMatrixCompression hs hl (γ:ℂ) z v=0) := by
  let U := D.matrixFourierIsometry hs
  let M := D.correctedMatrixMultiplier hl (γ:ℂ) z
  have hgd : ‖(γ:ℂ)-(γ:ℂ)‖≤D.gammaDiskRadius z := by
    simp only [sub_self,norm_zero]; exact (D.gammaDiskRadius_pos hz.2).le
  have hτ := D.matrixDiskCoercivity_pos (γ := (γ:ℂ)) hz.2
  have hsign (v) := D.correctedMatrixMultiplier_disk_imaginary_energy
    hl γ hγ hz.1 hz.2 hgd (U v)
  have he (v) : ⟪v,D.correctedMatrixCompression hs hl (γ:ℂ) z v⟫_ℂ=
      ⟪U v,M (U v)⟫_ℂ := isometricCompression_inner U M v v
  constructor
  · intro v
    rw [he]
    exact neg_nonneg.mp ((mul_nonneg hτ.le (sq_nonneg _)).trans (hsign v))
  · intro v hv
    rw [he] at hv
    have h := hsign v
    have hn : ‖M (U v)‖^2=0 := by
      change D.matrixDiskCoercivity (γ:ℂ) z*‖M (U v)‖^2≤
        -(⟪U v,M (U v)⟫_ℂ).im at h
      rw [hv,neg_zero] at h
      nlinarith only [h,hτ,sq_nonneg ‖M (U v)‖]
    have hm : M (U v)=0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
    change adjoint U.toContinuousLinearMap (M (U v))=0
    rw [hm,map_zero]

include b in
theorem correctedMatrixCompression_bentLogRegular_upper {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {z : ℂ} (hz : z∈primaryUpperStrip m) :
    BentLogRegular ((a:ℂ)⁻¹ • D.correctedMatrixCompression hs hl (γ:ℂ) z) := by
  apply bentLogRegular_of_upper_resolvent
  intro k hk hkim
  have hgd : ‖(γ:ℂ)-(γ:ℂ)‖≤D.gammaDiskRadius z := by
    simp only [sub_self,norm_zero]; exact (D.gammaDiskRadius_pos hz.2).le
  have hr := D.correctedMatrixCompression_disk_resolvent hs b hl γ hγ hz.1 hz.2 hgd
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') hk)
    (by simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      add_zero] using mul_nonneg ha.le hkim)
  change IsUnit (algebraMap ℂ _ ((a:ℂ)*k)-D.correctedMatrixCompression hs hl (γ:ℂ) z) at hr
  rw [Algebra.algebraMap_eq_smul_one] at hr
  have hu := IsUnit.smul (Units.mk0 (a:ℂ) (Complex.ofReal_ne_zero.mpr ha.ne'))⁻¹ hr
  change IsUnit ((a:ℂ)⁻¹ • (((a:ℂ)*k) •
    (1 : PiLp 2 (fun _ : Fin (K+1) => ComplexDomainL2 Ω) →L[ℂ]
      PiLp 2 (fun _ : Fin (K+1) => ComplexDomainL2 Ω))-
        D.correctedMatrixCompression hs hl (γ:ℂ) z)) at hu
  change IsUnit (algebraMap ℂ _ k-(a:ℂ)⁻¹ • D.correctedMatrixCompression hs hl (γ:ℂ) z)
  rw [Algebra.algebraMap_eq_smul_one]
  simpa only [smul_sub,smul_smul,← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne'),one_mul] using hu

include b in
theorem correctedMatrixCompression_logRayRegular_upper {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {z : ℂ} (hz : z∈primaryUpperStrip m) :
    LogRayRegular ((a:ℂ)⁻¹ • D.correctedMatrixCompression hs hl (γ:ℂ) z) :=
  logRayRegular_of_positive_resolvent _ ha (fun s hs' =>
    D.correctedMatrixCompression_disk_resolvent hs b hl γ hγ hz.1 hz.2 (by
      simp only [sub_self,norm_zero]; exact (D.gammaDiskRadius_pos hz.2).le)
      (Complex.ofReal_ne_zero.mpr hs'.ne') (by simp))

omit [Countable κ] in
theorem matrixQuantumPrincipalLogTrace_HS_identity {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {z : ℂ} (hz : z∈primaryUpperStrip m) :
    Summable (fun i => ‖⟪finiteHilbertBasis b i,
      principalRayLog ((a:ℂ)⁻¹ • D.correctedMatrixCompression hs hl (γ:ℂ) z)
        (finiteHilbertBasis b i)⟫_ℂ‖) ∧
      D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a z=
        hsRectangularTrace (finiteHilbertBasis b) (finiteHilbertBasis c)
          (D.fixedMatrixTraceLeft b c)
          (principalRayHSRight (finiteHilbertBasis b) (D.fixedMatrixTraceRight b hl (γ:ℂ) z)
            (D.correctedMatrixCompression hs hl (γ:ℂ) z) a) :=
  principalRayLog_trace_HS_identity (finiteHilbertBasis b) (finiteHilbertBasis c) _ _ _ _
    (D.correctedMatrixCompression_fixed_HS_factor hs b c hl (γ:ℂ) z)
    (D.correctedMatrixCompression_logRayRegular_upper hs b hl ha γ hγ hz)

include c in
omit [Countable κ] in
theorem matrixQuantumPrincipalLogTrace_eq_bentTrace {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {z : ℂ} (hz : z∈primaryUpperStrip m) :
    D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a z=
      ∑' i,⟪finiteHilbertBasis b i,
        bentOperatorLog ((a:ℂ)⁻¹ • D.correctedMatrixCompression hs hl (γ:ℂ) z)
          (finiteHilbertBasis b i)⟫_ℂ := by
  have hform := D.correctedMatrixCompression_imaginary_form hs hl γ hγ hz
  exact principalRayLogTrace_eq_bentTrace_of_HS (finiteHilbertBasis b) (finiteHilbertBasis c)
    _ _ _ (D.correctedMatrixCompression_fixed_HS_factor hs b c hl (γ:ℂ) z) ha
    (D.correctedMatrixCompression_logRayRegular_upper hs b hl ha γ hγ hz)
    (D.correctedMatrixCompression_bentLogRegular_upper hs b hl ha γ hγ hz) hform.1 hform.2

include c in
omit [Countable κ] in
theorem matrixQuantumPrincipalLogTrace_upper_holomorphic {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2) :
    DifferentiableOn ℂ (D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a)
      (primaryUpperStrip m) :=
  principalRayLogTrace_holomorphic_of_fixed_HS (finiteHilbertBasis b)
    (finiteHilbertBasis c) (D.fixedMatrixTraceLeft b c)
    (D.fixedMatrixTraceRight b hl (γ:ℂ)) (D.correctedMatrixCompression hs hl (γ:ℂ)) a
    (primaryUpperStrip_isOpen m)
    ((D.fixedMatrixTraceRight_holomorphic b hl (γ:ℂ)).mono inter_subset_left)
    ((D.correctedMatrixCompression_holomorphic hs hl (γ:ℂ)).mono inter_subset_left)
    (fun z _ => D.correctedMatrixCompression_fixed_HS_factor hs b c hl (γ:ℂ) z)
    (fun _ hz => D.correctedMatrixCompression_logRayRegular_upper hs b hl ha γ hγ hz)

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Finite determinants converge to the exponential quantum trace

This identifies the original finite determinants and their upper-strip
limit. It does not assert a determinant extension through real zeros.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology InnerProductSpace lp
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_rootsLog_exp (A : Matrix ι ι ℂ) (a : ℂ)
    (h : IsUnit (1-a⁻¹ • A)) :
    Complex.exp ((A.charpoly.roots.map (fun μ => Complex.log (1-a⁻¹*μ))).sum)=
      Matrix.det (1-a⁻¹ • A) := by
  rw [Complex.exp_multiset_sum,matrix_det_one_sub_smul,Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro μ hμ
  exact Complex.exp_log (matrix_root_denominator_ne_zero A a⁻¹ h hμ)

theorem matrix_rootsLog_re (A : Matrix ι ι ℂ) (a : ℂ)
    (h : IsUnit (1-a⁻¹ • A)) :
    ((A.charpoly.roots.map (fun μ => Complex.log (1-a⁻¹*μ))).sum).re=
      Real.log ‖Matrix.det (1-a⁻¹ • A)‖ := by
  rw [← matrix_rootsLog_exp A a h,Complex.norm_exp,Real.log_exp]

section ActualSections
variable {H G ι κ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
local instance : DecidableEq κ := Classical.decEq κ

theorem finiteHSCompression_principalLogTrace_exp
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (F : Finset κ) (a : ℝ)
    (hreg : LogRayRegular ((a:ℂ)⁻¹ • finiteHSCompression b c x y F)) :
    Complex.exp (∑' i,⟪b i,principalRayLog ((a:ℂ)⁻¹ •
      finiteHSCompression b c x y F) (b i)⟫_ℂ)=
        Matrix.det (1-(a:ℂ)⁻¹ • finiteHSCoefficientMatrix b c x y F) := by
  rw [finiteHSCompression_principalLogTrace_roots b c x y F a hreg]
  apply matrix_rootsLog_exp
  apply finiteHSCompression_matrix_denominator_unit
  simpa only [logRayDenominator,Complex.ofReal_one,one_smul] using
    hreg 1 (by simp)

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

theorem finiteQuantumDeterminant_tendsto {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {z : ℂ} (hz : z ∈ primaryUpperStrip n) :
    Tendsto (fun F : Finset κ => D.finiteQuantumDeterminant b c hl (γ:ℂ) a z F)
      atTop (𝓝 (Complex.exp (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a z))) := by
  have he : (fun F : Finset κ => Complex.exp (∑' i,⟪b i,
      principalRayLog ((a:ℂ)⁻¹ • D.finiteQuantumCompression b c hl (γ:ℂ) z F)
        (b i)⟫_ℂ))=ᶠ[atTop]
      (fun F => D.finiteQuantumDeterminant b c hl (γ:ℂ) a z F) := by
    filter_upwards [D.finiteQuantumCompression_logRayRegular_eventually hs b c hl ha γ hγ hz]
      with F hF
    exact finiteHSCompression_principalLogTrace_exp b c _ _ F a hF
  exact ((Complex.continuous_exp.tendsto _).comp
    (D.finiteQuantumPrincipalLogTrace_tendsto hs b c hl ha γ hγ hz)).congr' he

theorem finiteQuantumDeterminant_log_norm_tendsto {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {z : ℂ} (hz : z ∈ primaryUpperStrip n) :
    Tendsto (fun F : Finset κ => Real.log ‖D.finiteQuantumDeterminant b c hl (γ:ℂ) a z F‖)
      atTop (𝓝 (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a z).re) := by
  have he : (fun F : Finset κ =>
      (((D.finiteQuantumMatrix b c hl (γ:ℂ) z F).charpoly.roots.map
        (fun μ => Complex.log (1-(a:ℂ)⁻¹*μ))).sum).re)=ᶠ[atTop]
      (fun F => Real.log ‖D.finiteQuantumDeterminant b c hl (γ:ℂ) a z F‖) := by
    filter_upwards [D.finiteQuantumCompression_logRayRegular_eventually hs b c hl ha γ hγ hz]
      with F hF
    apply matrix_rootsLog_re
    apply finiteHSCompression_matrix_denominator_unit
    simpa only [finiteQuantumCompression,logRayDenominator,Complex.ofReal_one,one_smul] using
      hF 1 (by simp)
  exact ((Complex.continuous_re.tendsto _).comp
    (D.finiteQuantumRootsLog_tendsto hs b c hl ha γ hγ hz)).congr' he

include c in
theorem quantumTraceExp_upper_holomorphic {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2) :
    DifferentiableOn ℂ
      (fun z => Complex.exp (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a z))
      (primaryUpperStrip n) :=
  (D.quantumPrincipalLogTrace_upper_holomorphic hs b c hl ha γ hγ).cexp

end PrimaryProfileData
end ActualSections
end HighDimPolya

end
end

/-! ## Local finite reduction of the original quantum compression

A fixed actual finite section is subtracted from the full operator.
Where the remainder has norm less than one, its genuine inverse
reduces invertibility to a literal finite reverse-product matrix.
No infinite determinant or multiplicity formula is assumed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Module Set Filter Metric
open scoped Topology InnerProductSpace lp
set_option backward.isDefEq.respectTransparency false

section LinearProducts
variable {𝕜 U V : Type*} [Field 𝕜]
  [AddCommGroup U] [Module 𝕜 U] [AddCommGroup V] [Module 𝕜 V]

/-- The rectangular inverse is constructed on both sides, even when
the target space is infinite dimensional. -/
theorem product_denominator_reverse_isUnit
    (A : U →ₗ[𝕜] V) (B : V →ₗ[𝕜] U) (s : 𝕜)
    (h : IsUnit (1-s • B.comp A)) : IsUnit (1-s • A.comp B) := by
  let P : Module.End 𝕜 U := 1-s • B.comp A
  let Q : Module.End 𝕜 V := 1-s • A.comp B
  let S : Module.End 𝕜 U := Ring.inverse P
  have hPS : P.comp S=1 := Ring.mul_inverse_cancel P h
  have hSP : S.comp P=1 := Ring.inverse_mul_cancel P h
  have hQA : Q.comp A=A.comp P := product_denominator_intertwine B A s
  have hBQ : B.comp Q=P.comp B := (product_denominator_intertwine A B s).symm
  let T : Module.End 𝕜 V := 1+s • A.comp (S.comp B)
  have hQASB : Q.comp (A.comp (S.comp B))=A.comp B := by
    rw [← LinearMap.comp_assoc (S.comp B) A Q,hQA,
      LinearMap.comp_assoc (S.comp B) P A,
      ← LinearMap.comp_assoc B S P,hPS,Module.End.one_eq_id,LinearMap.id_comp]
  have hASBQ : (A.comp (S.comp B)).comp Q=A.comp B := by
    rw [LinearMap.comp_assoc Q (S.comp B) A,LinearMap.comp_assoc Q B S,
      hBQ,← LinearMap.comp_assoc B P S,hSP,
      Module.End.one_eq_id,LinearMap.id_comp]
  have hQT : Q.comp T=1 := by
    dsimp only [T]
    rw [LinearMap.comp_add,LinearMap.comp_smul,hQASB,
      Module.End.one_eq_id,LinearMap.comp_id]
    dsimp only [Q]
    abel
  have hTQ : T.comp Q=1 := by
    dsimp only [T]
    rw [LinearMap.add_comp,LinearMap.smul_comp,hASBQ,
      Module.End.one_eq_id,LinearMap.id_comp]
    dsimp only [Q]
    abel
  exact ⟨⟨Q,T,hQT,hTQ⟩,rfl⟩

theorem product_denominator_isUnit_iff
    (A : U →ₗ[𝕜] V) (B : V →ₗ[𝕜] U) (s : 𝕜) :
    IsUnit (1-s • A.comp B) ↔ IsUnit (1-s • B.comp A) :=
  ⟨product_denominator_reverse_isUnit B A s,
    product_denominator_reverse_isUnit A B s⟩

end LinearProducts

section RingFactor
variable {R : Type*} [Ring R]

lemma remainder_denominator_factor (r t : R) (h : IsUnit (1-r)) :
    (1-r)*(1-Ring.inverse (1-r)*t)=1-(r+t) := by
  rw [mul_sub,mul_one,← mul_assoc,Ring.mul_inverse_cancel _ h,one_mul]
  abel

lemma remainder_denominator_unit_iff (r t : R) (h : IsUnit (1-r)) :
    IsUnit (1-(r+t)) ↔ IsUnit (1-Ring.inverse (1-r)*t) := by
  rw [← remainder_denominator_factor r t h]
  constructor
  · intro hu
    have hi : IsUnit (Ring.inverse (1-r)) := by
      rw [Ring.inverse_of_isUnit h]
      exact Units.isUnit _
    have he : Ring.inverse (1-r)*((1-r)*(1-Ring.inverse (1-r)*t))=
        1-Ring.inverse (1-r)*t := by
      rw [← mul_assoc,Ring.inverse_mul_cancel _ h,one_mul]
    rw [← he]
    exact hi.mul hu
  · exact h.mul

end RingFactor

section ContinuousProducts
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem continuous_finite_denominator_unit_iff
    (A : (ι → ℂ) →L[ℂ] H) (B : H →L[ℂ] (ι → ℂ)) :
    IsUnit (1-A.comp B) ↔
      IsUnit (1-LinearMap.toMatrix' (B.toLinearMap.comp A.toLinearMap)) := by
  rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap,
    ← Matrix.isUnit_mulVecLin_iff,mulVecLin_sub,Matrix.mulVecLin_one,
    LinearMap.mulVecLin_toMatrix']
  change IsUnit (1-A.toLinearMap.comp B.toLinearMap) ↔
    IsUnit (1-B.toLinearMap.comp A.toLinearMap)
  simpa only [one_smul] using
    product_denominator_isUnit_iff A.toLinearMap B.toLinearMap (1:ℂ)

end ContinuousProducts

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
local instance : DecidableEq κ := Classical.decEq κ

def localQuantumRemainder {l : ℝ} (hl : 0<l) (γ : ℂ)
    (a : ℝ) (z₀ : ℂ) (F : Finset κ) (z : ℂ) :
    ComplexDomainL2 Ω →L[ℂ] ComplexDomainL2 Ω :=
  (a:ℂ)⁻¹ • (D.correctedCompression hs hl γ z-
    D.finiteQuantumCompression b c hl γ z₀ F)

/-- The matrix uses the input at the fixed center; the full operator
at the varying parameter remains inside the remainder inverse. -/
def localQuantumMatrix {l : ℝ} (hl : 0<l) (γ : ℂ)
    (a : ℝ) (z₀ : ℂ) (F : Finset κ) (z : ℂ) : Matrix F F ℂ :=
  (a:ℂ)⁻¹ • LinearMap.toMatrix'
    ((finiteHSInput b c (D.fixedTraceRight b hl γ z₀) F).comp
      ((Ring.inverse (1-D.localQuantumRemainder hs b c hl γ a z₀ F z)).toLinearMap.comp
        (finiteHSOutput (D.fixedTraceLeft b c) F)))

def localQuantumDeterminant {l : ℝ} (hl : 0<l) (γ : ℂ)
    (a : ℝ) (z₀ : ℂ) (F : Finset κ) (z : ℂ) : ℂ :=
  Matrix.det (1-D.localQuantumMatrix hs b c hl γ a z₀ F z)

set_option maxHeartbeats 1600000 in
theorem localQuantumDeterminant_ne_zero_iff {l : ℝ} (hl : 0<l) (γ : ℂ)
    (a : ℝ) (z₀ : ℂ) (F : Finset κ) (z : ℂ)
    (hr : ‖D.localQuantumRemainder hs b c hl γ a z₀ F z‖<1) :
    D.localQuantumDeterminant hs b c hl γ a z₀ F z≠0 ↔
      IsUnit (1-(a:ℂ)⁻¹ • D.correctedCompression hs hl γ z) := by
  have hd := isUnit_one_sub_of_norm_lt_one hr
  have hsum : D.localQuantumRemainder hs b c hl γ a z₀ F z+
      (a:ℂ)⁻¹ • D.finiteQuantumCompression b c hl γ z₀ F=
      (a:ℂ)⁻¹ • D.correctedCompression hs hl γ z := by
    rw [localQuantumRemainder,smul_sub]
    abel
  have he := remainder_denominator_unit_iff
    (D.localQuantumRemainder hs b c hl γ a z₀ F z)
    ((a:ℂ)⁻¹ • D.finiteQuantumCompression b c hl γ z₀ F) hd
  rw [hsum] at he
  rw [he,mul_smul_comm,ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap,
    ContinuousLinearMap.toLinearMap_sub,ContinuousLinearMap.toLinearMap_one,
    ContinuousLinearMap.toLinearMap_smul,ContinuousLinearMap.toLinearMap_mul]
  change Matrix.det (1-D.localQuantumMatrix hs b c hl γ a z₀ F z)≠0 ↔ _
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.isUnit_mulVecLin_iff,
    localQuantumMatrix,mulVecLin_sub,mulVecLin_smul,Matrix.mulVecLin_one,LinearMap.mulVecLin_toMatrix']
  change IsUnit (1-(a:ℂ)⁻¹ •
      (finiteHSInput b c (D.fixedTraceRight b hl γ z₀) F).comp
        ((Ring.inverse (1-D.localQuantumRemainder hs b c hl γ a z₀ F z)).toLinearMap.comp
          (finiteHSOutput (D.fixedTraceLeft b c) F))) ↔
    IsUnit (1-(a:ℂ)⁻¹ •
      (Ring.inverse (1-D.localQuantumRemainder hs b c hl γ a z₀ F z)).toLinearMap.comp
        (D.finiteQuantumCompression b c hl γ z₀ F).toLinearMap)
  rw [finiteQuantumCompression,finiteHSCompression_linear_factor]
  exact (product_denominator_isUnit_iff
    ((Ring.inverse (1-D.localQuantumRemainder hs b c hl γ a z₀ F z)).toLinearMap.comp
      (finiteHSOutput (D.fixedTraceLeft b c) F))
    (finiteHSInput b c (D.fixedTraceRight b hl γ z₀) F) (a:ℂ)⁻¹).symm

theorem localQuantumMatrix_entry_holomorphic {l : ℝ} (hl : 0<l) (γ : ℂ)
    (a : ℝ) (z₀ : ℂ) (F : Finset κ) {U : Set ℂ}
    (hU : U⊆primaryStrip n)
    (hr : ∀ z ∈ U,‖D.localQuantumRemainder hs b c hl γ a z₀ F z‖<1)
    (i j : F) :
    DifferentiableOn ℂ (fun z => D.localQuantumMatrix hs b c hl γ a z₀ F z i j) U := by
  have hR : DifferentiableOn ℂ (D.localQuantumRemainder hs b c hl γ a z₀ F) U :=
    (((D.correctedCompression_holomorphic hs hl γ).mono hU).sub
      (differentiableOn_const _)).const_smul (a:ℂ)⁻¹
  have hI := ((differentiableOn_const _).sub hR).inverse
    (fun z hz => isUnit_one_sub_of_norm_lt_one (hr z hz))
  have hv := hI.clm_apply (differentiableOn_const (D.fixedTraceLeft b c j))
  have hc := (columnOperator b (D.fixedTraceRight b hl γ z₀)).differentiable.comp_differentiableOn hv
  have hi := (innerSL ℂ (c i)).differentiable.comp_differentiableOn hc
  convert hi.const_mul (a:ℂ)⁻¹ using 1
  funext z
  simp only [localQuantumMatrix,Matrix.smul_apply,smul_eq_mul,
    LinearMap.toMatrix'_apply,LinearMap.comp_apply,finiteHSOutput_single]
  rfl

theorem localQuantumDeterminant_holomorphic {l : ℝ} (hl : 0<l) (γ : ℂ)
    (a : ℝ) (z₀ : ℂ) (F : Finset κ) {U : Set ℂ}
    (hU : U⊆primaryStrip n)
    (hr : ∀ z ∈ U,‖D.localQuantumRemainder hs b c hl γ a z₀ F z‖<1) :
    DifferentiableOn ℂ (D.localQuantumDeterminant hs b c hl γ a z₀ F) U := by
  classical
  unfold localQuantumDeterminant
  simp only [Matrix.det_apply',Matrix.sub_apply]
  have hsum : DifferentiableOn ℂ
      (∑ p : Equiv.Perm F,fun z => ((Equiv.Perm.sign p:ℤ):ℂ)*
        ∏ i : F,((1:Matrix F F ℂ) (p i) i-
          D.localQuantumMatrix hs b c hl γ a z₀ F z (p i) i)) U := by
    apply DifferentiableOn.sum
    intro p hp
    apply DifferentiableOn.const_mul
    apply DifferentiableOn.fun_finsetProd
    intro i hi
    exact (differentiableOn_const _).sub
      (D.localQuantumMatrix_entry_holomorphic hs b c hl γ a z₀ F hU hr _ _)
  apply hsum.congr
  intro z hz
  simp only [Finset.sum_apply]

theorem localQuantumDeterminant_zero_iff {l : ℝ} (hl : 0<l) (γ : ℂ)
    (a : ℝ) (z₀ : ℂ) (F : Finset κ) (z : ℂ)
    (hr : ‖D.localQuantumRemainder hs b c hl γ a z₀ F z‖<1) :
    D.localQuantumDeterminant hs b c hl γ a z₀ F z=0 ↔
      ¬IsUnit (1-(a:ℂ)⁻¹ • D.correctedCompression hs hl γ z) := by
  simpa only [not_not] using not_congr
    (D.localQuantumDeterminant_ne_zero_iff hs b c hl γ a z₀ F z hr)

set_option maxHeartbeats 1600000 in
/-- A suitable actual section and a two-sided disk exist at every
point of the strip; the small-remainder condition is proved here. -/
theorem exists_localQuantumDeterminant {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ : ℂ) {z₀ : ℂ} (hz₀ : z₀ ∈ primaryStrip n) :
    ∃ F : Finset κ,∃ δ : ℝ,0<δ ∧ ball z₀ δ⊆primaryStrip n ∧
      (∀ z ∈ ball z₀ δ,‖D.localQuantumRemainder hs b c hl γ a z₀ F z‖<1) ∧
      DifferentiableOn ℂ (D.localQuantumDeterminant hs b c hl γ a z₀ F) (ball z₀ δ) ∧
      (∀ z ∈ ball z₀ δ,D.localQuantumDeterminant hs b c hl γ a z₀ F z=0 ↔
        ¬IsUnit (1-(a:ℂ)⁻¹ • D.correctedCompression hs hl γ z)) := by
  obtain ⟨F,hF⟩ := D.finiteQuantumCompression_uniform_error hs b c hl γ
    (show 0<a/2 by positivity)
  have herror := (hF F (Finset.Subset.refl _) z₀).2
  have hr₀ : ‖D.localQuantumRemainder hs b c hl γ a z₀ F z₀‖<1 := by
    rw [localQuantumRemainder,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg ha.le]
    calc
      _ < a⁻¹*a := mul_lt_mul_of_pos_left (lt_trans herror (show a/2<a by linarith))
        (inv_pos.mpr ha)
      _ = 1 := inv_mul_cancel₀ ha.ne'
  have hA : ContinuousAt (D.correctedCompression hs hl γ) z₀ :=
    (D.correctedCompression_holomorphic hs hl γ).continuousOn.continuousAt
      ((primaryStrip_isOpen n).mem_nhds hz₀)
  have hR : ContinuousAt
      (fun z => ‖D.localQuantumRemainder hs b c hl γ a z₀ F z‖) z₀ :=
    ((hA.sub continuousAt_const).const_smul (a:ℂ)⁻¹).norm
  have hN : {z | ‖D.localQuantumRemainder hs b c hl γ a z₀ F z‖<1}∩
      primaryStrip n ∈ 𝓝 z₀ :=
    inter_mem (hR.eventually (gt_mem_nhds hr₀)) ((primaryStrip_isOpen n).mem_nhds hz₀)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hN
  have hstrip : ball z₀ δ⊆primaryStrip n := fun z hz => (hball hz).2
  have hr : ∀ z ∈ ball z₀ δ,‖D.localQuantumRemainder hs b c hl γ a z₀ F z‖<1 :=
    fun z hz => (hball hz).1
  exact ⟨F,δ,hδ,hstrip,hr,
    D.localQuantumDeterminant_holomorphic hs b c hl γ a z₀ F hstrip hr,
    fun z hz => D.localQuantumDeterminant_zero_iff hs b c hl γ a z₀ F z (hr z hz)⟩

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Local Fredholm determinants of holomorphic HS products

The full operator is retained in a small remainder. An actual finite
reverse product reduces invertibility to an analytic scalar determinant.
-/
@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter Metric
open scoped Topology InnerProductSpace lp
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {H G ι κ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
  (x : ℓ²(κ,H)) (y : ℂ → ℓ²(ι,G)) (A : ℂ → H →L[ℂ] H)
local instance hsAnalyticFredholmDecidableEq : DecidableEq κ := Classical.decEq κ

def hsLocalRemainder (a : ℝ) (z₀ : ℂ) (F : Finset κ) (z : ℂ) : H →L[ℂ] H :=
  (a:ℂ)⁻¹ • (A z-finiteHSCompression b c x (y z₀) F)

def hsLocalMatrix (a : ℝ) (z₀ : ℂ) (F : Finset κ) (z : ℂ) : Matrix F F ℂ :=
  (a:ℂ)⁻¹ • LinearMap.toMatrix'
    ((finiteHSInput b c (y z₀) F).comp
      ((Ring.inverse (1-hsLocalRemainder b c x y A a z₀ F z)).toLinearMap.comp
        (finiteHSOutput x F)))

def hsLocalDeterminant (a : ℝ) (z₀ : ℂ) (F : Finset κ) (z : ℂ) : ℂ :=
  Matrix.det (1-hsLocalMatrix b c x y A a z₀ F z)

theorem hsLocalDeterminant_ne_zero_iff (a : ℝ) (z₀ : ℂ) (F : Finset κ) (z : ℂ)
    (hr : ‖hsLocalRemainder b c x y A a z₀ F z‖<1) :
    hsLocalDeterminant b c x y A a z₀ F z≠0 ↔ IsUnit (1-(a:ℂ)⁻¹ • A z) := by
  have hd := isUnit_one_sub_of_norm_lt_one hr
  have hsum : hsLocalRemainder b c x y A a z₀ F z+
      (a:ℂ)⁻¹ • finiteHSCompression b c x (y z₀) F=(a:ℂ)⁻¹ • A z := by
    rw [hsLocalRemainder,smul_sub]; abel
  have he := remainder_denominator_unit_iff (hsLocalRemainder b c x y A a z₀ F z)
    ((a:ℂ)⁻¹ • finiteHSCompression b c x (y z₀) F) hd
  rw [hsum] at he
  rw [he,mul_smul_comm,ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap,
    ContinuousLinearMap.toLinearMap_sub,ContinuousLinearMap.toLinearMap_one,
    ContinuousLinearMap.toLinearMap_smul,ContinuousLinearMap.toLinearMap_mul]
  change Matrix.det (1-hsLocalMatrix b c x y A a z₀ F z)≠0 ↔ _
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.isUnit_mulVecLin_iff,
    hsLocalMatrix,mulVecLin_sub,mulVecLin_smul,Matrix.mulVecLin_one,LinearMap.mulVecLin_toMatrix']
  change IsUnit (1-(a:ℂ)⁻¹ • (finiteHSInput b c (y z₀) F).comp
      ((Ring.inverse (1-hsLocalRemainder b c x y A a z₀ F z)).toLinearMap.comp
        (finiteHSOutput x F))) ↔
    IsUnit (1-(a:ℂ)⁻¹ • (Ring.inverse (1-hsLocalRemainder b c x y A a z₀ F z)).toLinearMap.comp
      (finiteHSCompression b c x (y z₀) F).toLinearMap)
  rw [finiteHSCompression_linear_factor]
  exact (product_denominator_isUnit_iff
    ((Ring.inverse (1-hsLocalRemainder b c x y A a z₀ F z)).toLinearMap.comp
      (finiteHSOutput x F)) (finiteHSInput b c (y z₀) F) (a:ℂ)⁻¹).symm

theorem hsLocalMatrix_entry_holomorphic (a : ℝ) (z₀ : ℂ) (F : Finset κ)
    {U : Set ℂ} (hA : DifferentiableOn ℂ A U)
    (hr : ∀ z∈U,‖hsLocalRemainder b c x y A a z₀ F z‖<1) (i j : F) :
    DifferentiableOn ℂ (fun z => hsLocalMatrix b c x y A a z₀ F z i j) U := by
  have hR : DifferentiableOn ℂ (hsLocalRemainder b c x y A a z₀ F) U :=
    (hA.sub (differentiableOn_const _)).const_smul (a:ℂ)⁻¹
  have hI := ((differentiableOn_const _).sub hR).inverse
    (fun z hz => isUnit_one_sub_of_norm_lt_one (hr z hz))
  have hv := hI.clm_apply (differentiableOn_const (x j))
  have hc := (columnOperator b (y z₀)).differentiable.comp_differentiableOn hv
  have hi := (innerSL ℂ (c i)).differentiable.comp_differentiableOn hc
  convert hi.const_mul (a:ℂ)⁻¹ using 1
  funext z
  simp only [hsLocalMatrix,Matrix.smul_apply,smul_eq_mul,LinearMap.toMatrix'_apply,
    LinearMap.comp_apply,finiteHSOutput_single]
  rfl

theorem hsLocalDeterminant_holomorphic (a : ℝ) (z₀ : ℂ) (F : Finset κ)
    {U : Set ℂ} (hA : DifferentiableOn ℂ A U)
    (hr : ∀ z∈U,‖hsLocalRemainder b c x y A a z₀ F z‖<1) :
    DifferentiableOn ℂ (hsLocalDeterminant b c x y A a z₀ F) U := by
  classical
  unfold hsLocalDeterminant
  simp only [Matrix.det_apply',Matrix.sub_apply]
  have hsum : DifferentiableOn ℂ
      (∑ p : Equiv.Perm F,fun z => ((Equiv.Perm.sign p:ℤ):ℂ)*
        ∏ i : F,((1:Matrix F F ℂ) (p i) i-hsLocalMatrix b c x y A a z₀ F z (p i) i)) U := by
    apply DifferentiableOn.sum
    intro p _
    apply DifferentiableOn.const_mul
    apply DifferentiableOn.fun_finsetProd
    intro i _
    exact (differentiableOn_const _).sub
      (hsLocalMatrix_entry_holomorphic b c x y A a z₀ F hA hr _ _)
  apply hsum.congr
  intro z _
  simp only [Finset.sum_apply]

theorem exists_hsLocalDeterminant {a : ℝ} (ha : 0<a) {U : Set ℂ}
    (hU : IsOpen U) (hA : DifferentiableOn ℂ A U)
    (hfactor : ∀ z∈U,A z=(columnOperator c x).comp (columnOperator b (y z)))
    {z₀ : ℂ} (hz₀ : z₀∈U) :
    ∃ F : Finset κ,∃ δ : ℝ,0<δ ∧ ball z₀ δ⊆U ∧
      (∀ z∈ball z₀ δ,‖hsLocalRemainder b c x y A a z₀ F z‖<1) ∧
      DifferentiableOn ℂ (hsLocalDeterminant b c x y A a z₀ F) (ball z₀ δ) ∧
      (∀ z∈ball z₀ δ,hsLocalDeterminant b c x y A a z₀ F z≠0 ↔
        IsUnit (1-(a:ℂ)⁻¹ • A z)) := by
  have ht := finiteHSCompression_tendsto b c x (y z₀)
  rw [← hfactor z₀ hz₀] at ht
  have he : ∀ᶠ F : Finset κ in atTop,‖A z₀-finiteHSCompression b c x (y z₀) F‖<a/2 :=
    ((tendsto_const_nhds.sub ht).norm.eventually
      (gt_mem_nhds (show ‖A z₀-A z₀‖<a/2 by simp; positivity)))
  obtain ⟨F,hF⟩ := he.exists
  have hr₀ : ‖hsLocalRemainder b c x y A a z₀ F z₀‖<1 := by
    rw [hsLocalRemainder,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg ha.le]
    calc
      _ < a⁻¹*a := mul_lt_mul_of_pos_left (hF.trans (by linarith)) (inv_pos.mpr ha)
      _ = 1 := inv_mul_cancel₀ ha.ne'
  have hc := hA.continuousOn.continuousAt (hU.mem_nhds hz₀)
  have hR : ContinuousAt (fun z => ‖hsLocalRemainder b c x y A a z₀ F z‖) z₀ :=
    ((hc.sub continuousAt_const).const_smul (a:ℂ)⁻¹).norm
  have hN : {z | ‖hsLocalRemainder b c x y A a z₀ F z‖<1}∩U∈𝓝 z₀ :=
    inter_mem (hR.eventually (gt_mem_nhds hr₀)) (hU.mem_nhds hz₀)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hN
  have hsub : ball z₀ δ⊆U := fun z hz => (hball hz).2
  have hr : ∀ z∈ball z₀ δ,‖hsLocalRemainder b c x y A a z₀ F z‖<1 := fun z hz => (hball hz).1
  exact ⟨F,δ,hδ,hsub,hr,hsLocalDeterminant_holomorphic b c x y A a z₀ F (hA.mono hsub) hr,
    fun z hz => hsLocalDeterminant_ne_zero_iff b c x y A a z₀ F z (hr z hz)⟩

theorem hsAnalyticFamily_real_punctured_unit {a : ℝ} (ha : 0<a) {U : Set ℂ}
    (hU : IsOpen U) (hA : DifferentiableOn ℂ A U)
    (hfactor : ∀ z∈U,A z=(columnOperator c x).comp (columnOperator b (y z)))
    (hupper : ∀ z∈U,0<z.im → IsUnit (1-(a:ℂ)⁻¹ • A z))
    {s : ℝ} (hs : (s:ℂ)∈U) :
    ∀ᶠ z in 𝓝[≠] (s:ℂ),IsUnit (1-(a:ℂ)⁻¹ • A z) := by
  obtain ⟨F,δ,hδ,hsub,hr,hhol,hzero⟩ := exists_hsLocalDeterminant b c x y A ha hU hA hfactor hs
  have hnot : ¬∀ᶠ z in 𝓝 (s:ℂ),hsLocalDeterminant b c x y A a (s:ℂ) F z=0 := by
    intro hzero'
    have hN : {z | hsLocalDeterminant b c x y A a (s:ℂ) F z=0}∩ball (s:ℂ) δ∈𝓝 (s:ℂ) :=
      inter_mem hzero' (isOpen_ball.mem_nhds (mem_ball_self hδ))
    obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhds_iff.mp hN
    let w : ℂ := (s:ℂ)+((ε/2:ℝ):ℂ)*Complex.I
    have hw : w∈ball (s:ℂ) ε := by
      rw [mem_ball_iff_norm]
      dsimp only [w]
      rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
        Complex.norm_I,mul_one]
      linarith
    have hu : 0<w.im := by dsimp only [w]; simp; positivity
    have hb := (hεsub hw).2
    exact ((hzero w hb).mpr (hupper w (hsub hb) hu)) (hεsub hw).1
  have han := hhol.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
  have hne := han.eventually_eq_zero_or_eventually_ne_zero.resolve_left hnot
  have hb : ∀ᶠ z : ℂ in 𝓝 (s:ℂ),z∈ball (s:ℂ) δ :=
    isOpen_ball.mem_nhds (mem_ball_self hδ)
  filter_upwards [hne,hb.filter_mono nhdsWithin_le_nhds] with z hz hball
  exact (hzero z hball).mp hz

theorem hsAnalyticFamily_real_regular_codiscreteWithin {a : ℝ} (ha : 0<a) {U : Set ℂ}
    (hU : IsOpen U) (hA : DifferentiableOn ℂ A U)
    (hfactor : ∀ z∈U,A z=(columnOperator c x).comp (columnOperator b (y z)))
    (hupper : ∀ z∈U,0<z.im → IsUnit (1-(a:ℂ)⁻¹ • A z))
    {T : Set ℝ} (hT : ∀ s∈T,(s:ℂ)∈U) :
    {s : ℝ | IsUnit (1-(a:ℂ)⁻¹ • A (s:ℂ))}∈codiscreteWithin T := by
  change ∀ᶠ (s : ℝ) in codiscreteWithin T,IsUnit (1-(a:ℂ)⁻¹ • A (s:ℂ))
  rw [eventually_codiscreteWithin_iff_forall_eventually_nhdsNE]
  intro s hs
  have ht : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[≠] s) (𝓝[≠] (s:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa only [mem_compl_iff,mem_singleton_iff,Complex.ofReal_inj] using hr
  exact (ht.eventually (hsAnalyticFamily_real_punctured_unit b c x y A ha hU hA hfactor hupper
    (hT s hs))).mono (fun r hr _ => hr)

end HighDimPolya

end
end

/-! ## Isolated real singularities of the original quantum compression

The upper-strip resolvent excludes an identically zero local
determinant. Its isolated zeros give genuine full-operator
invertibility on punctured neighborhoods and finite exceptional
sets on compact real slices. No boundary trace count is asserted.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter Metric
open scoped Topology InnerProductSpace lp
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include b in
theorem correctedCompression_upper_denominator_isUnit {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0<z.im) :
    IsUnit (1-(a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) z) := by
  have h := logRayRegular_of_positive_resolvent
    (D.correctedCompression hs hl (γ:ℂ) z) ha
    (fun s hs' => D.correctedCompression_upper_resolvent hs b hl γ hγ hz hu
      (Complex.ofReal_ne_zero.mpr hs'.ne') (by simp))
  simpa only [logRayDenominator,Complex.ofReal_one,one_smul] using h 1 (by simp)

theorem localQuantumDeterminant_not_eventually_zero {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    (x : ℝ) (F : Finset κ) {δ : ℝ} (hδ : 0<δ)
    (hstrip : ball (x:ℂ) δ⊆primaryStrip n)
    (hr : ∀ z ∈ ball (x:ℂ) δ,
      ‖D.localQuantumRemainder hs b c hl (γ:ℂ) a (x:ℂ) F z‖<1) :
    ¬∀ᶠ z in 𝓝 (x:ℂ),D.localQuantumDeterminant hs b c hl (γ:ℂ) a (x:ℂ) F z=0 := by
  intro hzero
  have hN : {z | D.localQuantumDeterminant hs b c hl (γ:ℂ) a (x:ℂ) F z=0}∩
      ball (x:ℂ) δ ∈ 𝓝 (x:ℂ) :=
    inter_mem hzero (isOpen_ball.mem_nhds (mem_ball_self hδ))
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hN
  let w : ℂ := (x:ℂ)+((ε/2:ℝ):ℂ)*Complex.I
  have hw : w ∈ ball (x:ℂ) ε := by
    rw [mem_ball_iff_norm]
    dsimp only [w]
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (by positivity),Complex.norm_I,mul_one]
    linarith
  have hu : 0<w.im := by
    dsimp only [w]
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,
      Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add]
    positivity
  have hball := (hsub hw).2
  have hne := (D.localQuantumDeterminant_ne_zero_iff hs b c hl (γ:ℂ) a (x:ℂ) F w
    (hr w hball)).mpr
    (D.correctedCompression_upper_denominator_isUnit hs b hl ha γ hγ (hstrip hball) hu)
  exact hne (hsub hw).1

include b c in
/-- Even complex singular parameters cannot accumulate at a real
point inside the source strip. -/
theorem correctedCompression_real_punctured_unit {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {x : ℝ} (hx : (x:ℂ) ∈ primaryStrip n) :
    ∀ᶠ z in 𝓝[≠] (x:ℂ),
      IsUnit (1-(a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) z) := by
  obtain ⟨F,δ,hδ,hstrip,hr,hhol,hzero⟩ :=
    D.exists_localQuantumDeterminant hs b c hl ha (γ:ℂ) hx
  have han := hhol.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
  have hne := han.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (D.localQuantumDeterminant_not_eventually_zero hs b c hl ha γ hγ x F hδ hstrip hr)
  have hb : ∀ᶠ z : ℂ in 𝓝 (x:ℂ),z ∈ ball (x:ℂ) δ :=
    isOpen_ball.mem_nhds (mem_ball_self hδ)
  filter_upwards [hne,hb.filter_mono nhdsWithin_le_nhds] with z hz hball
  exact (D.localQuantumDeterminant_ne_zero_iff hs b c hl (γ:ℂ) a (x:ℂ) F z
    (hr z hball)).mp hz

include b c in
theorem correctedCompression_real_regular_codiscreteWithin {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {T : Set ℝ} (hT : ∀ x ∈ T,(x:ℂ) ∈ primaryStrip n) :
    {x : ℝ | IsUnit (1-(a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) (x:ℂ))}
      ∈ codiscreteWithin T := by
  change ∀ᶠ (x : ℝ) in codiscreteWithin T,
    IsUnit (1-(a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) (x:ℂ))
  rw [eventually_codiscreteWithin_iff_forall_eventually_nhdsNE]
  intro x hx
  have ht : Tendsto (fun y : ℝ => (y:ℂ)) (𝓝[≠] x) (𝓝[≠] (x:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    simpa only [mem_compl_iff,mem_singleton_iff,Complex.ofReal_inj] using hy
  exact (ht.eventually (D.correctedCompression_real_punctured_unit hs b c hl ha γ hγ
    (hT x hx))).mono (fun y hy _ => hy)

include b c in
theorem correctedCompression_real_singularities_finite {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {T : Set ℝ} (hTc : IsCompact T) (hT : ∀ x ∈ T,(x:ℂ) ∈ primaryStrip n) :
    {x ∈ T | ¬IsUnit (1-(a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) (x:ℂ))}.Finite := by
  exact hTc.finite_sdiff_of_mem_codiscreteWithin
    (D.correctedCompression_real_regular_codiscreteWithin hs b c hl ha γ hγ hT)

include b c in
theorem correctedCompression_real_ae_regular_on_compact {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {T : Set ℝ} (hTc : IsCompact T) (hT : ∀ x ∈ T,(x:ℂ) ∈ primaryStrip n) :
    ∀ᵐ x : ℝ ∂volume,x ∈ T →
      IsUnit (1-(a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) (x:ℂ)) := by
  have h := (D.correctedCompression_real_singularities_finite hs b c hl ha γ hγ
    hTc hT).countable.ae_notMem volume
  filter_upwards [h] with x hx hTx
  exact not_not.mp (fun hnu => hx ⟨hTx,hnu⟩)

/-- The local finite determinant has the precise logarithmic
singularity at a real parameter. The integer here is its analytic
vanishing order; no equality with spectral multiplicity is claimed. -/
theorem localQuantumDeterminant_log_factor {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    (x : ℝ) (F : Finset κ) {δ : ℝ} (hδ : 0<δ)
    (hstrip : ball (x:ℂ) δ⊆primaryStrip n)
    (hr : ∀ z ∈ ball (x:ℂ) δ,
      ‖D.localQuantumRemainder hs b c hl (γ:ℂ) a (x:ℂ) F z‖<1) :
    ∃ m : ℕ,∃ g : ℂ → ℂ,AnalyticAt ℂ g (x:ℂ) ∧ g (x:ℂ)≠0 ∧
      (∀ᶠ z in 𝓝 (x:ℂ),D.localQuantumDeterminant hs b c hl (γ:ℂ) a (x:ℂ) F z=
        (z-(x:ℂ))^m * g z) ∧
      (∀ᶠ z in 𝓝[≠] (x:ℂ),
        Real.log ‖D.localQuantumDeterminant hs b c hl (γ:ℂ) a (x:ℂ) F z‖=
          (m:ℝ)*Real.log ‖z-(x:ℂ)‖+Real.log ‖g z‖) ∧
      ContinuousAt (fun z => Real.log ‖g z‖) (x:ℂ) ∧
      (¬IsUnit (1-(a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) (x:ℂ)) → 0 < m) := by
  have han := (D.localQuantumDeterminant_holomorphic hs b c hl (γ:ℂ) a (x:ℂ) F
    hstrip hr).analyticAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
  obtain ⟨m,g,hg,hg₀,hfactor⟩ := han.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr
    (D.localQuantumDeterminant_not_eventually_zero hs b c hl ha γ hγ x F hδ hstrip hr)
  simp only [smul_eq_mul] at hfactor
  have hgn : ∀ᶠ z in 𝓝 (x:ℂ),g z≠0 :=
    hg.continuousAt.eventually (isOpen_compl_singleton.mem_nhds hg₀)
  have hc : ContinuousAt (fun z : ℂ => Real.log ‖g z‖) (x:ℂ) :=
    ContinuousAt.comp (f := fun z : ℂ => ‖g z‖)
      (Real.continuousAt_log (norm_ne_zero_iff.mpr hg₀)) hg.continuousAt.norm
  refine ⟨m,g,hg,hg₀,hfactor,?_,hc,?_⟩
  · filter_upwards [hfactor.filter_mono nhdsWithin_le_nhds,
      hgn.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hf hgz hz
    have hz' : z-(x:ℂ)≠0 := sub_ne_zero.mpr hz
    rw [hf,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (pow_ne_zero m hz'))
      (norm_ne_zero_iff.mpr hgz),norm_pow,Real.log_pow]
  · intro hnu
    apply Nat.pos_of_ne_zero
    intro hm
    have hzero := (D.localQuantumDeterminant_zero_iff hs b c hl (γ:ℂ) a (x:ℂ) F (x:ℂ)
      (hr _ (mem_ball_self hδ))).mpr hnu
    have he : D.localQuantumDeterminant hs b c hl (γ:ℂ) a (x:ℂ) F (x:ℂ)=
        ((x:ℂ)-(x:ℂ))^m * g (x:ℂ) :=
      Filter.EventuallyEq.eq_of_nhds hfactor
    simp only [hm,pow_zero,one_mul,hzero] at he
    exact hg₀ he.symm

theorem localQuantumDeterminant_log_singularity_bounded {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    (x : ℝ) (F : Finset κ) {δ : ℝ} (hδ : 0<δ)
    (hstrip : ball (x:ℂ) δ⊆primaryStrip n)
    (hr : ∀ z ∈ ball (x:ℂ) δ,
      ‖D.localQuantumRemainder hs b c hl (γ:ℂ) a (x:ℂ) F z‖<1) :
    ∃ m : ℕ,∃ C : ℝ,0<C ∧
      (∀ᶠ z in 𝓝[≠] (x:ℂ),
        |Real.log ‖D.localQuantumDeterminant hs b c hl (γ:ℂ) a (x:ℂ) F z‖-
          (m:ℝ)*Real.log ‖z-(x:ℂ)‖|≤C) ∧
      (¬IsUnit (1-(a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) (x:ℂ)) → 0 < m) := by
  obtain ⟨m,g,hg,hg₀,hfactor,hlog,hc,hm⟩ :=
    D.localQuantumDeterminant_log_factor hs b c hl ha γ hγ x F hδ hstrip hr
  have hb : ∀ᶠ z in 𝓝 (x:ℂ),|Real.log ‖g z‖| < |Real.log ‖g (x:ℂ)‖|+1 := by
    simpa only [Real.norm_eq_abs] using hc.norm.eventually
      (gt_mem_nhds (lt_add_one ‖Real.log ‖g (x:ℂ)‖‖))
  refine ⟨m,|Real.log ‖g (x:ℂ)‖|+1,by positivity,?_,hm⟩
  filter_upwards [hlog,hb.filter_mono nhdsWithin_le_nhds] with z he hz
  rw [he,add_sub_cancel_left]
  exact hz.le

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## The small remainder and its trace logarithm

The fixed finite section is removed in the second HS factor, using
the coordinate projection in the frequency Hilbert space.
The remainder need not be normal or dissipative: its norm bound
supplies the full regular ray and a two-sided holomorphic trace.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology InnerProductSpace lp
set_option backward.isDefEq.respectTransparency false

section Columns
variable {H G ι κ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
local instance : DecidableEq κ := Classical.decEq κ

def finiteHSProjection (c : HilbertBasis κ ℂ G) (F : Finset κ) : G →L[ℂ] G :=
  ∑ k ∈ F,(innerSL ℂ (c k)).smulRight (c k)

omit [CompleteSpace G] in
lemma finiteHSProjection_basis (c : HilbertBasis κ ℂ G) (F : Finset κ) (k : κ) :
    finiteHSProjection c F (c k)=if k ∈ F then c k else 0 := by
  classical
  simp only [finiteHSProjection,sum_apply,smulRight_apply,innerSL_apply_apply]
  by_cases hk : k ∈ F
  · rw [ite_eq_left hk,Finset.sum_eq_single k]
    · rw [inner_self_eq_norm_sq_to_K,c.orthonormal.norm_eq_one]
      simp
    · intro j hj hne
      rw [c.orthonormal.inner_eq_zero hne,zero_smul]
    · exact fun h => (h hk).elim
  · rw [ite_eq_right hk]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : j≠k := fun he => hk (he ▸ hj)
    rw [c.orthonormal.inner_eq_zero hne,zero_smul]

omit [CompleteSpace G] in
lemma columnOperator_comp_finiteHSProjection (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (F : Finset κ) :
    (columnOperator c x).comp (finiteHSProjection c F)=
      columnOperator c (finiteHSColumns x F) := by
  have he (k : κ) :
      (columnOperator c x).comp (finiteHSProjection c F) (c k)=
        columnOperator c (finiteHSColumns x F) (c k) := by
    simp only [comp_apply,finiteHSProjection_basis,columnOperator_rectangular_basis,
      finiteHSColumns_apply]
    split_ifs <;> simp only [columnOperator_rectangular_basis,map_zero]
  apply ContinuousLinearMap.ext
  intro v
  rw [← ((c.hasSum_repr v).mapL ((columnOperator c x).comp (finiteHSProjection c F))).tsum_eq,
    ← ((c.hasSum_repr v).mapL (columnOperator c (finiteHSColumns x F))).tsum_eq]
  exact tsum_congr (fun k => by rw [map_smul,map_smul,he])

def finiteHSRemainderRight (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (y y₀ : ℓ²(ι,G)) (F : Finset κ) : ℓ²(ι,G) :=
  y-hsColumnsLeftAction b (finiteHSProjection c F) y₀

lemma finiteHSRemainder_factor (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y y₀ : ℓ²(ι,G)) (F : Finset κ) :
    (columnOperator c x).comp (columnOperator b y)-finiteHSCompression b c x y₀ F=
      (columnOperator c x).comp (columnOperator b (finiteHSRemainderRight b c y y₀ F)) := by
  rw [finiteHSRemainderRight,map_sub,columnOperator_leftAction,comp_sub,
    ← comp_assoc,columnOperator_comp_finiteHSProjection]
  rfl

theorem logRayRegular_of_norm_lt_one (X : H →L[ℂ] H) (hX : ‖X‖<1) :
    LogRayRegular X := by
  intro t ht
  apply isUnit_one_sub_of_norm_lt_one
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg ht.1]
  exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg X)).trans_lt
    (by simpa only [one_mul] using hX)

theorem finiteHSDeterminant_tendsto_traceExp
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y : ℓ²(ι,G))
    (hreg : LogRayRegular ((columnOperator c x).comp (columnOperator b y))) :
    Tendsto (fun F : Finset κ => Matrix.det (1-finiteHSCoefficientMatrix b c x y F))
      atTop (𝓝 (Complex.exp (∑' i,⟪b i,principalRayLog
        ((columnOperator c x).comp (columnOperator b y)) (b i)⟫_ℂ))) := by
  have hr : LogRayRegular (((1:ℝ):ℂ)⁻¹ •
      (columnOperator c x).comp (columnOperator b y)) := by simpa using hreg
  have he : (fun F : Finset κ => Complex.exp (∑' i,⟪b i,principalRayLog
      (((1:ℝ):ℂ)⁻¹ • finiteHSCompression b c x y F) (b i)⟫_ℂ))
      =ᶠ[atTop] (fun F => Matrix.det (1-finiteHSCoefficientMatrix b c x y F)) := by
    filter_upwards [finiteHSCompression_logRayRegular_eventually b c x y 1 hr]
      with F hF
    simpa using finiteHSCompression_principalLogTrace_exp b c x y F 1 hF
  simpa using ((Complex.continuous_exp.tendsto _).comp
    (finiteHSCompression_principalLogTrace_tendsto b c x y 1 hr)).congr' he

end Columns

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

def localQuantumRight {l : ℝ} (hl : 0<l) (γ : ℂ)
    (a : ℝ) (z₀ : ℂ) (F : Finset κ) (z : ℂ) :
    ℓ²(ι,Lp ℂ 2 (angularFrequencyMeasure d)) :=
  (a:ℂ)⁻¹ • finiteHSRemainderRight b c
    (D.fixedTraceRight b hl γ z) (D.fixedTraceRight b hl γ z₀) F

set_option maxHeartbeats 1600000 in
theorem localQuantumRemainder_fixed_HS_factor {l : ℝ} (hl : 0<l) (γ : ℂ)
    (a : ℝ) (z₀ : ℂ) (F : Finset κ) (z : ℂ) :
    D.localQuantumRemainder hs b c hl γ a z₀ F z=
      (columnOperator c (D.fixedTraceLeft b c)).comp
        (columnOperator b (D.localQuantumRight b c hl γ a z₀ F z)) := by
  rw [localQuantumRemainder,D.correctedCompression_fixed_HS_factor hs b c hl γ,
    finiteQuantumCompression,finiteHSRemainder_factor,localQuantumRight,map_smul,comp_smul]

theorem localQuantumRight_holomorphic {l : ℝ} (hl : 0<l) (γ : ℂ)
    (a : ℝ) (z₀ : ℂ) (F : Finset κ) :
    DifferentiableOn ℂ (D.localQuantumRight b c hl γ a z₀ F) (primaryStrip n) := by
  unfold localQuantumRight finiteHSRemainderRight
  exact ((D.fixedTraceRight_holomorphic b hl γ).sub (differentiableOn_const _)).const_smul
    (a:ℂ)⁻¹

def localQuantumRemainderLogTrace {l : ℝ} (hl : 0<l) (γ : ℂ)
    (a : ℝ) (z₀ : ℂ) (F : Finset κ) (z : ℂ) : ℂ :=
  ∑' i,⟪b i,principalRayLog (D.localQuantumRemainder hs b c hl γ a z₀ F z) (b i)⟫_ℂ

theorem localQuantumRemainderLogTrace_fixed_HS_identity {l : ℝ} (hl : 0<l)
    (γ : ℂ) (a : ℝ) (z₀ : ℂ) (F : Finset κ) (z : ℂ)
    (hr : ‖D.localQuantumRemainder hs b c hl γ a z₀ F z‖<1) :
    Summable (fun i => ‖⟪b i,principalRayLog
      (D.localQuantumRemainder hs b c hl γ a z₀ F z) (b i)⟫_ℂ‖) ∧
    D.localQuantumRemainderLogTrace hs b c hl γ a z₀ F z=
      hsRectangularTrace b c (D.fixedTraceLeft b c)
        (principalRayHSRight b (D.localQuantumRight b c hl γ a z₀ F z)
          (D.localQuantumRemainder hs b c hl γ a z₀ F z) 1) := by
  simpa only [Complex.ofReal_one,inv_one,one_smul,localQuantumRemainderLogTrace] using
    principalRayLog_trace_HS_identity b c _ _ _ 1
      (D.localQuantumRemainder_fixed_HS_factor hs b c hl γ a z₀ F z)
      (by simpa using logRayRegular_of_norm_lt_one _ hr)

theorem localQuantumRemainderLogTrace_holomorphic {l : ℝ} (hl : 0<l) (γ : ℂ)
    (a : ℝ) (z₀ : ℂ) (F : Finset κ) {U : Set ℂ} (hU : IsOpen U)
    (hstrip : U⊆primaryStrip n)
    (hr : ∀ z ∈ U,‖D.localQuantumRemainder hs b c hl γ a z₀ F z‖<1) :
    DifferentiableOn ℂ (D.localQuantumRemainderLogTrace hs b c hl γ a z₀ F) U := by
  have hR : DifferentiableOn ℂ (D.localQuantumRemainder hs b c hl γ a z₀ F) U :=
    (((D.correctedCompression_holomorphic hs hl γ).mono hstrip).sub
      (differentiableOn_const _)).const_smul (a:ℂ)⁻¹
  change DifferentiableOn ℂ (fun z => ∑' i,⟪b i,principalRayLog
    (D.localQuantumRemainder hs b c hl γ a z₀ F z) (b i)⟫_ℂ) U
  simpa only [Complex.ofReal_one,inv_one,one_smul] using
    principalRayLogTrace_holomorphic_of_fixed_HS b c (D.fixedTraceLeft b c)
      (D.localQuantumRight b c hl γ a z₀ F) (D.localQuantumRemainder hs b c hl γ a z₀ F) 1 hU
      ((D.localQuantumRight_holomorphic b c hl γ a z₀ F).mono hstrip) hR
      (fun z hz => D.localQuantumRemainder_fixed_HS_factor hs b c hl γ a z₀ F z)
      (fun z hz => by simpa using logRayRegular_of_norm_lt_one _ (hr z hz))

local instance : DecidableEq κ := Classical.decEq κ

/-- These are the finite determinants of the remainder factor.
No equality with the original quantum determinant is assumed. -/
theorem localQuantumRemainderDeterminant_tendsto {l : ℝ} (hl : 0<l) (γ : ℂ)
    (a : ℝ) (z₀ : ℂ) (F : Finset κ) (z : ℂ)
    (hr : ‖D.localQuantumRemainder hs b c hl γ a z₀ F z‖<1) :
    Tendsto (fun G : Finset κ => Matrix.det (1-finiteHSCoefficientMatrix b c
      (D.fixedTraceLeft b c) (D.localQuantumRight b c hl γ a z₀ F z) G))
      atTop (𝓝 (Complex.exp (D.localQuantumRemainderLogTrace hs b c hl γ a z₀ F z))) := by
  rw [localQuantumRemainderLogTrace,D.localQuantumRemainder_fixed_HS_factor hs b c hl γ a z₀ F z]
  apply finiteHSDeterminant_tendsto_traceExp
  rw [← D.localQuantumRemainder_fixed_HS_factor hs b c hl γ a z₀ F z]
  exact logRayRegular_of_norm_lt_one _ hr

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Multiplication of the finite quantum determinants

The finite determinant lemma is applied to a literal fixed finite
section of the original compression. The reverse resolvent is
identified by a two-sided inverse identity, without normality.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Module Set Filter
open scoped Topology InnerProductSpace lp
set_option backward.isDefEq.respectTransparency false

section LinearProducts
variable {U V : Type*} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]

theorem product_inverse_output (A : U →ₗ[ℂ] V) (B : V →ₗ[ℂ] U)
    (hP : IsUnit (1-A.comp B)) (hQ : IsUnit (1-B.comp A)) :
    (Ring.inverse (1-A.comp B)).comp A=A.comp (Ring.inverse (1-B.comp A)) := by
  let P := 1-A.comp B
  let Q := 1-B.comp A
  have hp : (Ring.inverse P).comp P=1 := Ring.inverse_mul_cancel P hP
  have hq : Q.comp (Ring.inverse Q)=1 := Ring.mul_inverse_cancel Q hQ
  have hi : P.comp A=A.comp Q := by
    simpa only [one_smul] using product_denominator_intertwine B A (1:ℂ)
  change (Ring.inverse P).comp A=A.comp (Ring.inverse Q)
  calc
    (Ring.inverse P).comp A=
        (Ring.inverse P).comp (A.comp (Q.comp (Ring.inverse Q))) := by
          rw [hq,Module.End.one_eq_id,LinearMap.comp_id]
    _ = (Ring.inverse P).comp ((P.comp A).comp (Ring.inverse Q)) := by
      rw [← LinearMap.comp_assoc (Ring.inverse Q) Q A,← hi]
    _ = ((Ring.inverse P).comp P).comp (A.comp (Ring.inverse Q)) := by
      simp only [LinearMap.comp_assoc]
    _ = A.comp (Ring.inverse Q) := by
      rw [hp,Module.End.one_eq_id,LinearMap.id_comp]

end LinearProducts

section FiniteProducts
variable {H : Type*} [AddCommGroup H] [Module ℂ H]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem finite_product_local_det_factor
    (A : (ι → ℂ) →ₗ[ℂ] H) (B : H →ₗ[ℂ] (ι → ℂ))
    (J : (κ → ℂ) →ₗ[ℂ] (ι → ℂ)) (C : H →ₗ[ℂ] (κ → ℂ))
    (hP : IsUnit (1-A.comp B)) :
    Matrix.det (1-LinearMap.toMatrix' ((B+J.comp C).comp A))=
      Matrix.det (1-LinearMap.toMatrix' (B.comp A))*
        Matrix.det (1-LinearMap.toMatrix' (C.comp
          ((Ring.inverse (1-A.comp B)).comp (A.comp J)))) := by
  have hQ : IsUnit (1-B.comp A) :=
    by simpa only [one_smul] using
      (product_denominator_isUnit_iff A B (1:ℂ)).mp (by simpa only [one_smul] using hP)
  have hM : IsUnit (1-LinearMap.toMatrix' (B.comp A)) := by
    rw [← Matrix.isUnit_mulVecLin_iff,mulVecLin_sub,Matrix.mulVecLin_one,LinearMap.mulVecLin_toMatrix']
    exact hQ
  have hinv :
      Matrix.mulVecLin ((1-LinearMap.toMatrix' (B.comp A))⁻¹)=
        Ring.inverse (1-B.comp A) := by
    rw [Matrix.nonsing_inv_eq_ringInverse]
    have he := hM.map_ringInverse
      (Matrix.toLinAlgEquiv' : Matrix ι ι ℂ ≃ₐ[ℂ] Module.End ℂ (ι → ℂ)).toMonoidHom
    change Matrix.mulVecLin (Ring.inverse (1-LinearMap.toMatrix' (B.comp A)))=
      Ring.inverse (Matrix.mulVecLin (1-LinearMap.toMatrix' (B.comp A))) at he
    simpa only [mulVecLin_sub,Matrix.mulVecLin_one,LinearMap.mulVecLin_toMatrix',
      ← Module.End.one_eq_id] using he
  have hout := product_inverse_output A B hP hQ
  have hlocal :
      LinearMap.toMatrix' (C.comp ((Ring.inverse (1-A.comp B)).comp (A.comp J)))=
        LinearMap.toMatrix' (C.comp A)*
          (1-LinearMap.toMatrix' (B.comp A))⁻¹*LinearMap.toMatrix' J := by
    apply Matrix.mulVecLin_injective
    rw [LinearMap.mulVecLin_toMatrix',Matrix.mulVecLin_mul,Matrix.mulVecLin_mul,
      LinearMap.mulVecLin_toMatrix',LinearMap.mulVecLin_toMatrix',hinv]
    rw [← LinearMap.comp_assoc J A (Ring.inverse (1-A.comp B)),hout]
    simp only [LinearMap.comp_assoc]
  rw [hlocal,LinearMap.add_comp,map_add,LinearMap.comp_assoc A C J,
    LinearMap.toMatrix'_comp]
  have he : (1-LinearMap.toMatrix' (B.comp A))+
      (-LinearMap.toMatrix' J)*LinearMap.toMatrix' (C.comp A)=
        1-(LinearMap.toMatrix' (B.comp A)+
          LinearMap.toMatrix' J*LinearMap.toMatrix' (C.comp A)) := by
    rw [Matrix.neg_mul]
    abel
  rw [← he,Matrix.det_add_mul _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hM),
    Matrix.mul_neg,← sub_eq_add_neg]

end FiniteProducts

section Columns
variable {H G ι κ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
local instance : DecidableEq κ := Classical.decEq κ

def finiteHSInclusion (F G : Finset κ) (hFG : F⊆G) : (F → ℂ) →ₗ[ℂ] (G → ℂ) :=
  ∑ f : F,(LinearMap.proj f).smulRight (Pi.single (⟨f,hFG f.property⟩ : G) 1)

lemma finiteHSInclusion_apply (F G : Finset κ) (hFG : F⊆G) (u : F → ℂ) :
    finiteHSInclusion F G hFG u=
      ∑ f : F,u f • Pi.single (⟨f,hFG f.property⟩ : G) 1 := by
  simp only [finiteHSInclusion,LinearMap.sum_apply,LinearMap.smulRight_apply,
    LinearMap.proj_apply]

omit [CompleteSpace H] in
lemma finiteHSInput_apply (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (y : ℓ²(ι,G)) (F : Finset κ) (v : H) (k : F) :
    finiteHSInput b c y F v k=⟪c k,columnOperator b y v⟫_ℂ := rfl

omit [CompleteSpace H] in
lemma finiteHSInput_smul (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (y : ℓ²(ι,G)) (F : Finset κ) (s : ℂ) :
    finiteHSInput b c (s • y) F=s • finiteHSInput b c y F := by
  ext v k
  simp only [finiteHSInput_apply,LinearMap.smul_apply,Pi.smul_apply,
    map_smul,smul_apply,inner_smul_right,smul_eq_mul]

omit [CompleteSpace H] in
lemma finiteHSCoefficientMatrix_toMatrix (b : HilbertBasis ι ℂ H)
    (c : HilbertBasis κ ℂ G) (x : ℓ²(κ,H)) (y : ℓ²(ι,G)) (F : Finset κ) :
    LinearMap.toMatrix' ((finiteHSInput b c y F).comp (finiteHSOutput x F))=
      finiteHSCoefficientMatrix b c x y F :=
  Matrix.mulVecLin_injective (by rw [LinearMap.mulVecLin_toMatrix',finiteHSCoefficientMatrix_linear_factor])

omit [CompleteSpace H] in
lemma finiteHSOutput_inclusion (x : ℓ²(κ,H)) (F G : Finset κ) (hFG : F⊆G) :
    (finiteHSOutput x G).comp (finiteHSInclusion F G hFG)=finiteHSOutput x F := by
  classical
  apply (Pi.basisFun ℂ F).ext
  intro f
  rw [Pi.basisFun_apply]
  change finiteHSOutput x G (finiteHSInclusion F G hFG (Pi.single f 1))=
    finiteHSOutput x F (Pi.single f 1)
  simp only [finiteHSInclusion,LinearMap.sum_apply,LinearMap.smulRight_apply,
    LinearMap.proj_apply,Pi.single_apply]
  rw [Finset.sum_eq_single f]
  · simp only [ite_eq_left,one_smul,finiteHSOutput_single]
  · intro j hj hne
    simp only [ite_eq_right hne,zero_smul]
  · intro h
    exact (h (Finset.mem_univ f)).elim

omit [CompleteSpace G] in
lemma finiteHSProjection_inner (c : HilbertBasis κ ℂ G) (F : Finset κ)
    (k : κ) (v : G) :
    ⟪c k,finiteHSProjection c F v⟫_ℂ=
      if k ∈ F then ⟪c k,v⟫_ℂ else 0 := by
  classical
  simp only [finiteHSProjection,sum_apply,smulRight_apply,innerSL_apply_apply,
    inner_sum,inner_smul_right]
  by_cases hk : k ∈ F
  · rw [ite_eq_left hk,Finset.sum_eq_single k]
    · rw [inner_self_eq_norm_sq_to_K,c.orthonormal.norm_eq_one]
      simp
    · intro j hj hne
      rw [c.orthonormal.inner_eq_zero hne.symm,mul_zero]
    · exact fun h => (h hk).elim
  · rw [ite_eq_right hk]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : k≠j := fun he => hk (he.symm ▸ hj)
    rw [c.orthonormal.inner_eq_zero hne,mul_zero]

lemma finiteHSRemainder_input_add (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (y y₀ : ℓ²(ι,G)) (F G : Finset κ) (hFG : F⊆G) :
    finiteHSInput b c (finiteHSRemainderRight b c y y₀ F) G+
        (finiteHSInclusion F G hFG).comp (finiteHSInput b c y₀ F)=
      finiteHSInput b c y G := by
  classical
  ext v k
  simp only [LinearMap.add_apply,LinearMap.comp_apply,Pi.add_apply,
    finiteHSInput_apply,finiteHSInclusion_apply,finiteHSRemainderRight,map_sub,columnOperator_leftAction,
    sub_apply,comp_apply,inner_sub_right,finiteHSProjection_inner,
    Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
  by_cases hk : (k:κ) ∈ F
  · let f : F := ⟨k,hk⟩
    rw [ite_eq_left hk,Finset.sum_eq_single f]
    · simp only [f,Subtype.coe_eta,ite_eq_left, mul_one]
      abel
    · intro j hj hne
      have hkj : k≠(⟨j,hFG j.property⟩ : G) := by
        intro he
        apply hne
        apply Subtype.ext
        exact (congrArg Subtype.val he).symm
      rw [ite_eq_right hkj,mul_zero]
    · simp
  · rw [ite_eq_right hk]
    have hz : (∑ j : F,⟪c j,columnOperator b y₀ v⟫_ℂ*
        if k=(⟨j,hFG j.property⟩ : G) then 1 else 0)=0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hne : k≠(⟨j,hFG j.property⟩ : G) := by
        intro he
        exact hk ((congrArg Subtype.val he).symm ▸ j.property)
      rw [ite_eq_right hne,mul_zero]
    rw [hz]
    abel

set_option maxHeartbeats 1600000 in
theorem finiteHSDeterminant_local_factor (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (x : ℓ²(κ,H)) (y y₀ : ℓ²(ι,G)) (F G : Finset κ) (hFG : F⊆G) (s : ℂ)
    (hR : IsUnit (1-finiteHSCompression b c x (s • finiteHSRemainderRight b c y y₀ F) G)) :
    Matrix.det (1-s • finiteHSCoefficientMatrix b c x y G)=
      Matrix.det (1-finiteHSCoefficientMatrix b c x (s • finiteHSRemainderRight b c y y₀ F) G)*
        Matrix.det (1-s • LinearMap.toMatrix' ((finiteHSInput b c y₀ F).comp
          ((Ring.inverse (1-finiteHSCompression b c x
            (s • finiteHSRemainderRight b c y y₀ F) G)).toLinearMap.comp
              (finiteHSOutput x F)))) := by
  let r := s • finiteHSRemainderRight b c y y₀ F
  have hP : IsUnit (1-(finiteHSOutput x G).comp (finiteHSInput b c r G)) := by
    rw [← finiteHSCompression_linear_factor]
    exact ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mp hR
  have he := finite_product_local_det_factor (finiteHSOutput x G)
    (finiteHSInput b c r G) (finiteHSInclusion F G hFG) (s • finiteHSInput b c y₀ F) hP
  have hadd : finiteHSInput b c r G+
      (finiteHSInclusion F G hFG).comp (s • finiteHSInput b c y₀ F)=
        s • finiteHSInput b c y G := by
    dsimp only [r]
    rw [finiteHSInput_smul,LinearMap.comp_smul,← smul_add]
    change s • (finiteHSInput b c (finiteHSRemainderRight b c y y₀ F) G+
      (finiteHSInclusion F G hFG).comp (finiteHSInput b c y₀ F))=_
    rw [finiteHSRemainder_input_add]
  have hinv :
      (Ring.inverse (1-finiteHSCompression b c x r G)).toLinearMap=
        Ring.inverse (1-(finiteHSOutput x G).comp (finiteHSInput b c r G)) := by
    have hi := hR.map_ringInverse
      (ContinuousLinearMap.toLinearMapRingHom : (H →L[ℂ] H) →+* Module.End ℂ H).toMonoidHom
    change (Ring.inverse (1-finiteHSCompression b c x r G)).toLinearMap=
      Ring.inverse (1-finiteHSCompression b c x r G).toLinearMap at hi
    simpa only [ContinuousLinearMap.toLinearMap_sub,ContinuousLinearMap.toLinearMap_one,
      finiteHSCompression_linear_factor] using hi
  rw [hadd,LinearMap.smul_comp,map_smul,finiteHSCoefficientMatrix_toMatrix,
    finiteHSCoefficientMatrix_toMatrix,LinearMap.smul_comp,map_smul,
    finiteHSOutput_inclusion,← hinv] at he
  exact he

end Columns

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
local instance : DecidableEq κ := Classical.decEq κ

def finiteLocalQuantumMatrix {l : ℝ} (hl : 0<l) (γ : ℂ) (a : ℝ)
    (z₀ : ℂ) (F G : Finset κ) (z : ℂ) : Matrix F F ℂ :=
  (a:ℂ)⁻¹ • LinearMap.toMatrix' ((finiteHSInput b c (D.fixedTraceRight b hl γ z₀) F).comp
    ((Ring.inverse (1-finiteHSCompression b c (D.fixedTraceLeft b c)
      (D.localQuantumRight b c hl γ a z₀ F z) G)).toLinearMap.comp
        (finiteHSOutput (D.fixedTraceLeft b c) F)))

def finiteLocalQuantumDeterminant {l : ℝ} (hl : 0<l) (γ : ℂ) (a : ℝ)
    (z₀ : ℂ) (F G : Finset κ) (z : ℂ) : ℂ :=
  Matrix.det (1-D.finiteLocalQuantumMatrix b c hl γ a z₀ F G z)

theorem finiteQuantumDeterminant_local_factor {l : ℝ} (hl : 0<l) (γ : ℂ) (a : ℝ)
    (z₀ : ℂ) (F G : Finset κ) (hFG : F⊆G) (z : ℂ)
    (hR : IsUnit (1-finiteHSCompression b c (D.fixedTraceLeft b c)
      (D.localQuantumRight b c hl γ a z₀ F z) G)) :
    D.finiteQuantumDeterminant b c hl γ a z G=
      Matrix.det (1-finiteHSCoefficientMatrix b c (D.fixedTraceLeft b c)
        (D.localQuantumRight b c hl γ a z₀ F z) G)*
          D.finiteLocalQuantumDeterminant b c hl γ a z₀ F G z :=
  finiteHSDeterminant_local_factor b c _ _ _ F G hFG (a:ℂ)⁻¹ hR

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## The original quantum trace and the local finite determinant

The exact finite determinant multiplication is passed to the limit.
The nonvanishing factor is the exponential of the small
remainder trace. In particular its logarithm has no singularity
across the real line. No spectral multiplicity identity is assumed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology InnerProductSpace lp
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
local instance : DecidableEq κ := Classical.decEq κ

theorem finiteLocalQuantumRemainder_tendsto {l : ℝ} (hl : 0<l) (γ : ℂ)
    (a : ℝ) (z₀ : ℂ) (F : Finset κ) (z : ℂ) :
    Tendsto (finiteHSCompression b c (D.fixedTraceLeft b c)
      (D.localQuantumRight b c hl γ a z₀ F z)) atTop
        (𝓝 (D.localQuantumRemainder hs b c hl γ a z₀ F z)) := by
  rw [D.localQuantumRemainder_fixed_HS_factor hs b c hl γ a z₀ F z]
  exact finiteHSCompression_tendsto b c _ _

theorem finiteLocalQuantumMatrix_tendsto {l : ℝ} (hl : 0<l) (γ : ℂ)
    (a : ℝ) (z₀ : ℂ) (F : Finset κ) (z : ℂ)
    (hr : ‖D.localQuantumRemainder hs b c hl γ a z₀ F z‖<1) :
    Tendsto (fun G => D.finiteLocalQuantumMatrix b c hl γ a z₀ F G z) atTop
      (𝓝 (D.localQuantumMatrix hs b c hl γ a z₀ F z)) := by
  have hu := isUnit_one_sub_of_norm_lt_one hr
  have hi : ContinuousAt Ring.inverse (1-D.localQuantumRemainder hs b c hl γ a z₀ F z) := by
    rw [← hu.unit_spec]
    exact NormedRing.inverse_continuousAt _
  have ht := hi.tendsto.comp
    (tendsto_const_nhds.sub (D.finiteLocalQuantumRemainder_tendsto hs b c hl γ a z₀ F z))
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have hv := (isBoundedBilinearMap_apply (𝕜 := ℂ)
    (F := ComplexDomainL2 Ω)).continuous.tendsto
      (Ring.inverse (1-D.localQuantumRemainder hs b c hl γ a z₀ F z),D.fixedTraceLeft b c j)
        |>.comp (ht.prodMk_nhds (tendsto_const_nhds (x := D.fixedTraceLeft b c j)))
  have hc := (columnOperator b (D.fixedTraceRight b hl γ z₀)).continuous.tendsto _ |>.comp hv
  have he := (innerSL ℂ (c i)).continuous.tendsto _ |>.comp hc
  convert he.const_mul (a:ℂ)⁻¹ using 1 <;>
    simp only [finiteLocalQuantumMatrix,localQuantumMatrix,Matrix.smul_apply,smul_eq_mul,
      LinearMap.toMatrix'_apply,LinearMap.comp_apply,finiteHSOutput_single]
  <;> rfl

theorem finiteLocalQuantumDeterminant_tendsto {l : ℝ} (hl : 0<l) (γ : ℂ)
    (a : ℝ) (z₀ : ℂ) (F : Finset κ) (z : ℂ)
    (hr : ‖D.localQuantumRemainder hs b c hl γ a z₀ F z‖<1) :
    Tendsto (fun G => D.finiteLocalQuantumDeterminant b c hl γ a z₀ F G z) atTop
      (𝓝 (D.localQuantumDeterminant hs b c hl γ a z₀ F z)) := by
  exact continuous_id.matrix_det.tendsto _ |>.comp
    (tendsto_const_nhds.sub (D.finiteLocalQuantumMatrix_tendsto hs b c hl γ a z₀ F z hr))

theorem quantumPrincipalLogTrace_exp_local_factor {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    (z₀ : ℂ) (F : Finset κ) {z : ℂ} (hz : z ∈ primaryUpperStrip n)
    (hr : ‖D.localQuantumRemainder hs b c hl (γ:ℂ) a z₀ F z‖<1) :
    Complex.exp (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a z)=
      Complex.exp (D.localQuantumRemainderLogTrace hs b c hl (γ:ℂ) a z₀ F z)*
        D.localQuantumDeterminant hs b c hl (γ:ℂ) a z₀ F z := by
  have heR := (D.finiteLocalQuantumRemainder_tendsto hs b c hl (γ:ℂ) a z₀ F z).norm.eventually
    (gt_mem_nhds hr)
  have he : (fun G => D.finiteQuantumDeterminant b c hl (γ:ℂ) a z G)=ᶠ[atTop]
      (fun G => Matrix.det (1-finiteHSCoefficientMatrix b c (D.fixedTraceLeft b c)
        (D.localQuantumRight b c hl (γ:ℂ) a z₀ F z) G)*
          D.finiteLocalQuantumDeterminant b c hl (γ:ℂ) a z₀ F G z) := by
    filter_upwards [heR,eventually_ge_atTop F] with G hG hFG
    exact D.finiteQuantumDeterminant_local_factor b c hl (γ:ℂ) a z₀ F G hFG z
      (isUnit_one_sub_of_norm_lt_one hG)
  exact tendsto_nhds_unique
    ((D.finiteQuantumDeterminant_tendsto hs b c hl ha γ hγ hz).congr' he)
    ((D.localQuantumRemainderDeterminant_tendsto hs b c hl (γ:ℂ) a z₀ F z hr).mul
      (D.finiteLocalQuantumDeterminant_tendsto hs b c hl (γ:ℂ) a z₀ F z hr))

theorem quantumPrincipalLogTrace_re_local_factor {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    (z₀ : ℂ) (F : Finset κ) {z : ℂ} (hz : z ∈ primaryUpperStrip n)
    (hr : ‖D.localQuantumRemainder hs b c hl (γ:ℂ) a z₀ F z‖<1) :
    (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a z).re=
      (D.localQuantumRemainderLogTrace hs b c hl (γ:ℂ) a z₀ F z).re+
        Real.log ‖D.localQuantumDeterminant hs b c hl (γ:ℂ) a z₀ F z‖ := by
  have he := D.quantumPrincipalLogTrace_exp_local_factor hs b c hl ha γ hγ z₀ F hz hr
  have hd : D.localQuantumDeterminant hs b c hl (γ:ℂ) a z₀ F z≠0 := by
    intro hzero
    rw [hzero,mul_zero] at he
    exact Complex.exp_ne_zero _ he
  rw [← Real.log_exp (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a z).re,
    ← Complex.norm_exp,he,norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)) (norm_ne_zero_iff.mpr hd),
    Complex.norm_exp,Real.log_exp]

end PrimaryProfileData
end HighDimPolya

end
end
