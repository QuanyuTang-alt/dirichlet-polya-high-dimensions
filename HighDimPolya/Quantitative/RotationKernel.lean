/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.RotationRestriction
public import HighDimPolya.Quantitative.RotationEnergy
import Mathlib.Tactic

/-! # Fourier kernels of the restricted rotation difference -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

namespace RotationData16

variable (T : RotationData16 d ι) (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]

def matrix (s : Bool) (ξ : Ambient d) : Matrix ι ι ℝ :=
  if s then T.P.rotation ξ else 1

theorem act_eq_sum (s : Bool) (ξ : Ambient d) (v : ι → ℂ) (i : ι) :
    T.act s ξ v i = ∑ j, (T.matrix s ξ i j:ℂ) * v j := by
  cases s
  · simp [matrix,act,Matrix.one_apply,apply_ite Complex.ofReal,ite_mul]
  · rfl

def rowVector (s : Bool) (i : ι) (ξ : Ambient d) : RotationSource Ω ι :=
  WithLp.toLp 2 fun j =>
    ((Real.sqrt (T.env ξ) * T.matrix s ξ i j:ℝ):ℂ) • planeWaveVector Ω ξ

theorem rowVector_continuous
    (hO : ∀ i j, Continuous fun ξ => T.P.rotation ξ i j) (s : Bool) (i : ι) :
    Continuous (T.rowVector Ω s i) := by
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  intro j
  have hm : Continuous fun ξ => T.matrix s ξ i j := by
    cases s
    · exact continuous_const
    · exact hO i j
  exact (Complex.continuous_ofReal.comp ((Real.continuous_sqrt.comp T.ce).mul hm)).smul
    (continuous_planeWaveVector Ω)

theorem R_row (hs : MeasurableSet Ω) (s : Bool) (v : RotationSource Ω ι) (i : ι) :
    (T.R Ω s v i : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => ⟪T.rowVector Ω s i ξ, v⟫_ℂ := by
  refine (T.R_coe Ω hs s v i).trans ?_
  filter_upwards [ae_all_iff.mpr fun j => angularFourierL2_zeroExtend_coeFn hs (v j)]
    with ξ h
  rw [T.act_eq_sum,Finset.mul_sum,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ * (_ * angularFourierL2 d (zeroExtendL2 hs (v j)) ξ) =
    ⟪((Real.sqrt (T.env ξ)*T.matrix s ξ i j:ℝ):ℂ) • planeWaveVector Ω ξ,v j⟫_ℂ
  rw [h j,inner_smul_left,Complex.conj_ofReal,Complex.ofReal_mul,mul_assoc]

theorem rowVector_inner (s : Bool) (i j : ι) (ξ η : Ambient d) :
    ⟪T.rowVector Ω s i ξ,T.rowVector Ω s j η⟫_ℂ =
      (Real.sqrt (T.env ξ * T.env η):ℂ) *
        ((T.matrix s ξ * (T.matrix s η).transpose) i j:ℂ) * domainFourierIndicator Ω (ξ-η) := by
  rw [PiLp.inner_apply,Matrix.mul_apply,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul,
    Real.sqrt_mul (T.he ξ).le]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [rowVector,PiLp.toLp_apply,inner_smul_left,inner_smul_right,map_mul,Complex.conj_ofReal,
    Complex.ofReal_mul,planeWaveVector_inner,Matrix.transpose_apply]
  ring

variable (A : ι → Set (Ambient d))

def kernelVector (s : Bool) (i j : ι) (ξ : Ambient d) : PhysicalShiftBlockSpace A j :=
  rowRestriction16 A (T.R Ω s (T.rowVector Ω s i ξ)) j

theorem kernelVector_continuous
    (hO : ∀ i j, Continuous fun ξ => T.P.rotation ξ i j) (s : Bool) (i j : ι) :
    Continuous (T.kernelVector Ω A s i j) :=
  (PiLp.continuous_apply 2 _ j).comp ((rowRestriction16 A).continuous.comp
    ((T.R Ω s).continuous.comp (T.rowVector_continuous Ω hO s i)))

theorem kernelVector_coe (hs : MeasurableSet Ω) (s : Bool) (i j : ι) (ξ : Ambient d) :
    (T.kernelVector Ω A s i j ξ : Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d).restrict (A j)]
      fun η => conj ⟪T.rowVector Ω s i ξ,T.rowVector Ω s j η⟫_ℂ := by
  refine (rowRestriction16_coe A _ j).trans ?_
  filter_upwards [(T.R_row Ω hs s (T.rowVector Ω s i ξ) j).filter_mono ae_restrict_le] with η h
  rw [h,inner_conj_symm]

omit [DecidableEq ι] in
private theorem inner_inclusion (v : RestrictedRows16 A) (j : ι) (w : PhysicalShiftBlockSpace A j) :
    ⟪v,pairedFiniteBlockInclusion j w⟫_ℂ = ⟪v j,w⟫_ℂ := by
  classical
  rw [PiLp.inner_apply,Fintype.sum_eq_single j]
  · rw [pairedFiniteBlockInclusion_apply,PiLp.single_eq_same]
  · intro i hi
    rw [pairedFiniteBlockInclusion_apply,PiLp.single_eq_of_ne 2 hi,inner_zero_right]

theorem gram_entry_coe (hs : MeasurableSet Ω) (s : Bool) (i j : ι) (w : PhysicalShiftBlockSpace A j) :
    (pairedFiniteBlockEntry (rowCompression16 A (if s then T.S Ω + T.D Ω else T.S Ω)) i j w :
      Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d).restrict (A i)]
        fun ξ => ⟪T.kernelVector Ω A s i j ξ,w⟫_ℂ := by
  rw [← T.R_gram Ω s]
  let V := pairedFiniteBlockInclusion (blocks := PhysicalShiftBlockSpace A) j w
  let W := adjoint (rowRestriction16 A) V
  let X := adjoint (T.R Ω s) W
  refine (rowRestriction16_coe A (T.R Ω s X) i).trans ?_
  filter_upwards [(T.R_row Ω hs s X i).filter_mono ae_restrict_le] with ξ h
  rw [h]
  unfold X W V
  rw [adjoint_inner_right,adjoint_inner_right,inner_inclusion]
  rfl

def differenceRow (i j : ι) (ξ : Ambient d) : PhysicalShiftBlockSpace A j :=
  T.kernelVector Ω A true i j ξ - T.kernelVector Ω A false i j ξ

theorem differenceRow_continuous
    (hO : ∀ i j, Continuous fun ξ => T.P.rotation ξ i j) (i j : ι) :
    Continuous (T.differenceRow Ω A i j) :=
  (T.kernelVector_continuous Ω A hO true i j).sub (T.kernelVector_continuous Ω A hO false i j)

theorem difference_entry_coe (hs : MeasurableSet Ω) (i j : ι) (w : PhysicalShiftBlockSpace A j) :
    (pairedFiniteBlockEntry (rowCompression16 A (T.D Ω)) i j w :
      Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d).restrict (A i)]
        fun ξ => ⟪T.differenceRow Ω A i j ξ,w⟫_ℂ := by
  let B := fun s : Bool => pairedFiniteBlockEntry
    (rowCompression16 A (if s then T.S Ω + T.D Ω else T.S Ω)) i j w
  have he : pairedFiniteBlockEntry (rowCompression16 A (T.D Ω)) i j w = B true - B false := by
    simp only [B,ite_true,Bool.false_eq_true,ite_false,rowCompression16_add,
      pairedFiniteBlockEntry_apply,add_apply,PiLp.add_apply,add_sub_cancel_left]
  rw [he]
  filter_upwards [Lp.coeFn_sub (B true) (B false),T.gram_entry_coe Ω A hs true i j w,
    T.gram_entry_coe Ω A hs false i j w] with ξ heq h₁ h₂
  rw [heq,Pi.sub_apply,differenceRow,inner_sub_left]
  exact congrArg₂ (· - ·) h₁ h₂

end RotationData16

variable (hd : 0 < d) (e : Fin L → Fin d)
  {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)] (hs : MeasurableSet Ω)

theorem rotationSystem16_continuous (i j : AllRows16 d L) :
    Continuous fun ξ => (rotationSystem16 e).rotation ξ i j :=
  RotationPlan.product_continuous (rotationPlan16 e)
    (rotationPlan16_parameter e) (L+2*d) i j

local notation "T" => envelopeData16 hd e
local notation "A" => retainedRow16 e

include hs in
theorem rotationKernel16_coe (i j : AllRows16 d L) (ξ : Ambient d) :
    ((T).differenceRow Ω A i j ξ : Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d).restrict (A j)]
      fun η => conj (rotationKernel16 e Ω i j ξ η) := by
  filter_upwards [Lp.coeFn_sub ((T).kernelVector Ω A true i j ξ)
      ((T).kernelVector Ω A false i j ξ),
    (T).kernelVector_coe Ω A hs true i j ξ,(T).kernelVector_coe Ω A hs false i j ξ] with η h h₁ h₂
  rw [RotationData16.differenceRow,h,Pi.sub_apply,h₁,h₂,← map_sub]
  congr 1
  rw [RotationData16.rowVector_inner,RotationData16.rowVector_inner,rotationKernel16,
    rotationDelta16,sub_mul,(rotationSystem16 e).orthogonal η,Matrix.sub_apply,
    Complex.ofReal_sub,mul_sub,sub_mul]
  simp only [RotationData16.matrix,ite_true,Bool.false_eq_true,ite_false,
    Matrix.transpose_one,mul_one]
  rfl

include hs in
theorem rotationKernel16_entry_energy (i j : AllRows16 d L) {κ : Type*} [Countable κ]
    (b : HilbertBasis κ ℂ (PhysicalShiftBlockSpace A j)) :
    hilbertSchmidtEnergy (pairedFiniteBlockEntry (restrictedD16 hd e Ω) i j) b =
      ∫⁻ ξ in A i, ∫⁻ η in A j, ENNReal.ofReal (‖rotationKernel16 e Ω i j ξ η‖^2)
        ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d := by
  rw [restrictedD16,hilbertSchmidtEnergy_eq_lintegral_kernel _ _ b ((T).differenceRow Ω A i j)
    ((T).differenceRow_continuous Ω A (rotationSystem16_continuous e) i j).aestronglyMeasurable
    ((T).difference_entry_coe Ω A hs i j)]
  refine lintegral_congr fun ξ => ?_
  rw [ofReal_sq_norm_L2]
  apply lintegral_congr_ae
  filter_upwards [rotationKernel16_coe hd e hs i j ξ] with η h
  rw [h,RCLike.norm_conj]

omit [IsFiniteMeasure (volume.restrict Ω)] in
include hs in
theorem rotationKernel16_continuous (hf : volume Ω < ⊤) (i j : AllRows16 d L) :
    Continuous fun z : Ambient d × Ambient d => rotationKernel16 e Ω i j z.1 z.2 := by
  have hD : Continuous fun z : Ambient d × Ambient d => rotationDelta16 e z.1 z.2 i j := by
    simp only [rotationDelta16,Matrix.mul_apply,Matrix.transpose_apply,Matrix.sub_apply]
    exact continuous_finsetSum _ fun k _ =>
      (((rotationSystem16_continuous e i k).comp continuous_fst).sub
        ((rotationSystem16_continuous e i k).comp continuous_snd)).mul
          ((rotationSystem16_continuous e j k).comp continuous_snd)
  have hE := continuous_envelope16 (continuous_coordinateAverage16 e)
  exact ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    ((hE.comp continuous_fst).mul (hE.comp continuous_snd)))).mul
    (Complex.continuous_ofReal.comp hD)).mul
      ((domainFourierIndicator_continuous hs hf).comp (continuous_fst.sub continuous_snd))

include hs in
theorem rotationKernel16_entry_bound (hf : volume Ω < ⊤) (i j : AllRows16 d L)
    {κ : Type*} [Countable κ] (b : HilbertBasis κ ℂ (PhysicalShiftBlockSpace A j)) :
    hilbertSchmidtEnergy (pairedFiniteBlockEntry (restrictedD16 hd e Ω) i j) b ≤
      ∫⁻ v, ∫⁻ ξ, ENNReal.ofReal (‖rotationKernel16 e Ω i j ξ (ξ-v)‖^2)
        ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d := by
  rw [rotationKernel16_entry_energy hd e hs]
  have hm : Continuous fun z : Ambient d × Ambient d => (z.2,z.2-z.1) := by fun_prop
  have hc := (rotationKernel16_continuous e hs hf i j).comp hm
  let f (v ξ : Ambient d) := ENNReal.ofReal (‖rotationKernel16 e Ω i j ξ (ξ-v)‖^2)
  have hf' : Measurable (Function.uncurry f) := (hc.norm.pow 2).measurable.ennreal_ofReal
  refine le_trans ?_ (lintegral_lintegral_swap (μ := angularFrequencyMeasure d)
    (ν := angularFrequencyMeasure d) hf'.aemeasurable).symm.le
  apply lintegral_mono' Measure.restrict_le_self
  intro ξ
  let : (angularFrequencyMeasure d).IsNegInvariant := by
    constructor
    change Measure.map Neg.neg (angularFrequencyMeasure d) = _
    rw [angularFrequencyMeasure,Measure.map_smul _ measurable_neg.aemeasurable,
      Measure.map_neg_eq_self]
  exact (setLIntegral_le_lintegral (A j) _).trans_eq (lintegral_sub_left_eq_self
    (μ := angularFrequencyMeasure d)
    (fun η => ENNReal.ofReal (‖rotationKernel16 e Ω i j ξ η‖^2)) ξ).symm

private theorem sum_lintegral16 {α β : Type} [Fintype α] [Fintype β]
    (f : α → β → Ambient d → Ambient d → ℝ≥0∞)
    (hm : ∀ i j, Measurable (Function.uncurry (f i j))) :
    (∑ i, ∑ j, ∫⁻ v, ∫⁻ ξ, f i j v ξ ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d) =
      ∫⁻ v, ∫⁻ ξ, ∑ i, ∑ j, f i j v ξ ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d := by
  have hv (i : α) (j : β) (v : Ambient d) : Measurable (f i j v) :=
    (hm i j).comp measurable_prodMk_left
  have hi (i : α) (v : Ambient d) : Measurable fun ξ => ∑ j, f i j v ξ :=
    Finset.measurable_fun_sum _ fun j _ => hv i j v
  have hμ (i : α) (j : β) : Measurable fun v => ∫⁻ ξ, f i j v ξ ∂angularFrequencyMeasure d :=
    (hm i j).lintegral_prod_right
  have ha (i : α) : Measurable fun v => ∑ j, ∫⁻ ξ, f i j v ξ ∂angularFrequencyMeasure d :=
    Finset.measurable_fun_sum _ fun j _ => hμ i j
  simp_rw [lintegral_finsetSum _ (fun i _ => hi i _),
    lintegral_finsetSum _ (fun j _ => hv _ j _)]
  rw [lintegral_finsetSum _ (fun i _ => ha i)]
  exact Finset.sum_congr rfl fun i _ =>
    (lintegral_finsetSum _ (fun j _ => hμ i j)).symm

include hs in
theorem restrictedD16_first_energy (hd' : 16 ≤ d) (hL : 0 < L)
    (hp : 0 < volume Ω) (hf : volume Ω < ⊤) (he : Function.Injective e)
    (hframe : radialWeylDensity d *
      (∫ v, ‖domainFourierIndicator Ω v‖^2 * frameWeight e v ∂angularFrequencyMeasure d) ≤
        5 * (L:ℝ) / d * quantumHeatScale Ω)
    {κ : AllRows16 d L → Type*} [∀ j, Countable (κ j)]
    (b : ∀ j, HilbertBasis (κ j) ℂ (PhysicalShiftBlockSpace A j)) :
    (∑ i : Fin L, ∑ j, hilbertSchmidtEnergy (pairedFiniteBlockEntry
      (restrictedD16 hd e Ω) (some (firstSlot16 d i)) j) (b j)) ≤
      ENNReal.ofReal (rotationEnergyConstant16 * scale d ^ 22 * (L:ℝ)^2 / d *
        quantumHeatScale Ω) := by
  let f (i : Fin L) (j : AllRows16 d L) (v ξ : Ambient d) :=
    ENNReal.ofReal (‖rotationKernel16 e Ω (some (firstSlot16 d i)) j ξ (ξ-v)‖^2)
  have hm (i : Fin L) (j : AllRows16 d L) : Measurable (Function.uncurry (f i j)) := by
    have h : Continuous fun z : Ambient d × Ambient d => (z.2,z.2-z.1) := by fun_prop
    have hc := (rotationKernel16_continuous e hs hf (some (firstSlot16 d i)) j).comp h
    exact (hc.norm.pow 2).measurable.ennreal_ofReal
  refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    rotationKernel16_entry_bound hd e hs hf (some (firstSlot16 d i)) j (b j)) ?_
  refine (sum_lintegral16 f hm).le.trans ?_
  refine le_trans ?_ (rotationEnergy16_bound hd' hL hs hp hf he hframe)
  apply lintegral_mono
  intro v
  apply lintegral_mono
  intro ξ
  change (∑ i, ∑ j, f i j v ξ) ≤ ENNReal.ofReal (rotationEnergy16 e Ω ξ v)
  rw [← rotationKernel16_norm,ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),f,le_refl]

end HighDimPolya.Quantitative
end
end
