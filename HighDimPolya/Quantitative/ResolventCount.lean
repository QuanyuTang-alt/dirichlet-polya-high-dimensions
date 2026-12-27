/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.PoissonCount
public import HighDimPolya.Resolvent.Trace
import Mathlib.Tactic

/-! # The scalar resolvent formula for differences of regularized count errors -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology Real ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- Removing the common constant produces an integrable symbol. -/
def poissonResolvent (ε y v : ℝ) : ℂ :=
  (poissonPoint ε y - (v:ℂ))⁻¹ - (poissonPoint ε y)⁻¹

lemma poissonPoint_ne {ε : ℝ} (he : 0 < ε) (y v : ℝ) :
    poissonPoint ε y - v ≠ 0 :=
  norm_pos_iff.mp ((sq_pos_of_pos he).trans_le (poissonPoint_dist_lower ε y v))

lemma poissonPoint_ne_zero {ε : ℝ} (he : 0 < ε) (y : ℝ) : poissonPoint ε y ≠ 0 := by
  simpa using poissonPoint_ne he y 0

theorem poissonResolvent_bound {ε : ℝ} (he : 0 < ε) (y : ℝ)
    {v : ℝ} (hv : 0 ≤ v) :
    ‖poissonResolvent ε y v‖ ≤ (ε^2 * ε^2)⁻¹ * v := by
  have hz := poissonPoint_ne_zero he y
  have hw := poissonPoint_ne he y v
  have heq : poissonResolvent ε y v =
      (v:ℂ) / ((poissonPoint ε y - v) * poissonPoint ε y) := by
    unfold poissonResolvent
    field_simp
    ring
  have h0 : ε^2 ≤ ‖poissonPoint ε y‖ := by simpa using poissonPoint_dist_lower ε y 0
  rw [heq,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hv,← div_eq_inv_mul]
  exact div_le_div_of_nonneg_left hv (by positivity)
    (mul_le_mul (poissonPoint_dist_lower ε y v) h0 (sq_nonneg _) (norm_nonneg _))

theorem poissonResolvent_continuous {ε : ℝ} (he : 0 < ε) :
    Continuous (fun p : ℝ × ℝ => poissonResolvent ε p.1 p.2) := by
  have h : Continuous (poissonPoint ε) := by unfold poissonPoint; fun_prop
  exact (((h.comp continuous_fst).sub (Complex.continuous_ofReal.comp continuous_snd)).inv₀
    (fun p => poissonPoint_ne he p.1 p.2)).sub
      ((h.comp continuous_fst).inv₀ (fun p => poissonPoint_ne_zero he p.1))

theorem poissonResolvent_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ} (hg : Measurable g) (h₀ : ∀ x, 0 ≤ g x)
    (hi : Integrable g μ) {ε : ℝ} (he : 0 < ε) (y : ℝ) :
    Integrable (fun x => poissonResolvent ε y (g x)) μ :=
  (hi.const_mul ((ε^2 * ε^2)⁻¹)).mono'
    (((poissonResolvent_continuous he).measurable.comp
      ((measurable_const (a := y)).prodMk hg)).aestronglyMeasurable)
    (ae_of_all _ fun x => poissonResolvent_bound he y (h₀ x))

lemma poissonResolvent_im_bound {ε : ℝ} (he : 0 < ε) (y : ℝ)
    {v : ℝ} (hv : 0 ≤ v) :
    ‖(poissonResolvent ε y v).im‖ ≤ (ε^2 * ε^2)⁻¹ * v := by
  rw [Real.norm_eq_abs]
  exact (Complex.abs_im_le_norm _).trans (poissonResolvent_bound he y hv)

theorem poissonResolvent_sum {ι : Type*} [Countable ι] {v : ι → ℝ}
    (h₀ : ∀ i, 0 ≤ v i) (hi : Summable v) {l ε y y' : ℝ}
    (hl : 0 < l) (hy : 3*l ≤ y) (hy' : y ≤ y') (he : 0 < ε) (he' : ε ≤ l) :
    IntegrableOn (fun s => ∑' i, (poissonResolvent ε s (v i)).im) (Ioc y y') ∧
    (∑' i, poissonCount ε y' (v i)) - (∑' i, poissonCount ε y (v i)) =
      ∫ s in Ioc y y', ∑' i, (poissonResolvent ε s (v i)).im := by
  let f := fun i s => (poissonResolvent ε s (v i)).im
  let μ := volume.restrict (Ioc y y')
  have hb := hi.mul_left ((ε^2 * ε^2)⁻¹)
  have hc (i : ι) : Continuous (f i) := by
    have ht := Complex.continuous_im.comp ((poissonResolvent_continuous he).comp
      ((continuous_id (X := ℝ)).prodMk (continuous_const (y := v i))))
    exact ht
  have hfi (i : ι) : Integrable (f i) μ := (hc i).integrableOn_Ioc
  have hbi : Summable (fun i => ∫ s, ‖f i s‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _)
      (fun i => ?_) (hb.mul_left (μ.real univ))
    rw [← smul_eq_mul, ← integral_const]
    exact integral_mono (hfi i).norm (integrable_const _) (fun s =>
      poissonResolvent_im_bound he s (h₀ i))
  refine ⟨(continuous_tsum hc hb (fun i s => poissonResolvent_im_bound he s (h₀ i))).integrableOn_Ioc, ?_⟩
  have hp (a : ℝ) (ha : 3*l ≤ a) : Summable (fun i => poissonCount ε a (v i)) :=
    (hi.mul_left (π/l)).of_norm_bounded (fun i => poissonCount_bound hl ha he he' (h₀ i))
  rw [← (hp y' (hy.trans hy')).tsum_sub (hp y hy), ← integral_tsum_of_summable_integral_norm hfi hbi]
  exact tsum_congr fun i => by
    rw [poissonCount_difference he, intervalIntegral.integral_of_le hy']
    rfl


theorem poissonResolvent_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {g : X → ℝ} (hg : Measurable g) (h₀ : ∀ x, 0 ≤ g x) (hi : Integrable g μ)
    {l ε y y' : ℝ}
    (hl : 0 < l) (hy : 3*l ≤ y) (hy' : y ≤ y') (he : 0 < ε) (he' : ε ≤ l) :
    IntegrableOn (fun s => ∫ x, (poissonResolvent ε s (g x)).im ∂μ) (Ioc y y') ∧
    (∫ x, poissonCount ε y' (g x) ∂μ) - (∫ x, poissonCount ε y (g x) ∂μ) =
      ∫ s in Ioc y y', ∫ x, (poissonResolvent ε s (g x)).im ∂μ := by
  let ν := volume.restrict (Ioc y y')
  let f := fun s x => (poissonResolvent ε s (g x)).im
  have hfi : Integrable (Function.uncurry f) (ν.prod μ) :=
    ((hi.const_mul ((ε^2 * ε^2)⁻¹)).comp_snd ν).mono'
      ((Complex.continuous_im.comp (poissonResolvent_continuous he)).measurable.comp
        (measurable_fst.prodMk (hg.comp measurable_snd))).aestronglyMeasurable
      (ae_of_all _ fun p => poissonResolvent_im_bound he p.1 (h₀ p.2))
  have hp (a : ℝ) (ha : 3*l ≤ a) : Integrable (fun x => poissonCount ε a (g x)) μ :=
    (hi.const_mul (π/l)).mono'
      ((poissonCount_continuous ε).measurable.comp
        ((measurable_const (a := a)).prodMk hg)).aestronglyMeasurable
      (ae_of_all _ fun x => poissonCount_bound hl ha he he' (h₀ x))
  refine ⟨hfi.integral_prod_left, ?_⟩
  rw [← integral_sub (hp y' (hy.trans hy')) (hp y hy), integral_integral_swap hfi]
  apply integral_congr_ae
  filter_upwards with x
  rw [poissonCount_difference he,intervalIntegral.integral_of_le hy']
  rfl


theorem relative_trace_basis_independent {H G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] {ι ι' κ : Type*} (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G) {z : ℂ}
    (hM : z ∈ resolventSet ℂ M) (hC : z ∈ resolventSet ℂ (isometricCompression U M))
    (b : HilbertBasis ι ℂ H) (b' : HilbertBasis ι' ℂ H) (c : HilbertBasis κ ℂ G)
    (hD : hilbertSchmidtEnergy
      ((U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap))*M -
        M*(U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap))) c < ⊤) :
    relativeCompressionResolventTrace U M b z = relativeCompressionResolventTrace U M b' z := by
  let C := resolvent (isometricCompression U M) z
  let S := (compressionOffDiagonal U (adjoint M)).comp (adjoint C)
  let T := compressionOffDiagonal U (resolvent M z)
  have hT : hilbertSchmidtEnergy T b < ⊤ :=
    (compressionOffDiagonal_resolvent_energy_le U M hM b c).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD)
  have hS : hilbertSchmidtEnergy S b < ⊤ :=
    (hilbertSchmidtEnergy_comp_right _ _ b b).trans_lt
      (ENNReal.mul_lt_top ((compressionOffDiagonal_adjoint_energy_le U M b c).trans_lt hD)
        ENNReal.ofReal_lt_top)
  have hh := hsProductTrace_basis_independent S T b b' hS hT
  unfold relativeCompressionResolventTrace
  rw [relativeCompressionResolvent_factorization U M hM hC]
  simp only [neg_apply, inner_neg_right, tsum_neg, comp_apply]
  simp only [← adjoint_inner_left (resolvent (isometricCompression U M) z), adjoint_inner_right]
  exact congrArg Neg.neg hh

lemma poissonResolvent_eigen {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) {ε : ℝ} (he : 0 < ε) (y : ℝ) :
    poissonPoint ε y ∈ resolventSet ℂ A ∧
    ∀ (v : H) (a : ℝ), A v = (a:ℂ) • v →
      resolvent A (poissonPoint ε y) v = (poissonPoint ε y - a)⁻¹ • v := by
  have hz : poissonPoint ε y ∈ resolventSet ℂ A := by
    by_contra hn
    have hi := hA.im_eq_zero_of_mem_spectrum (show poissonPoint ε y ∈ spectrum ℂ A from hn)
    rw [poissonPoint_im] at hi
    exact (sq_pos_of_pos he).ne' hi
  refine ⟨hz, ?_⟩
  intro v a hv
  have hi := congrArg (fun T : H →L[ℂ] H => T v) (operator_resolvent_left_inverse A hz)
  change resolvent A (poissonPoint ε y) (poissonPoint ε y • v - A v) = v at hi
  rw [hv, ← sub_smul, map_smul] at hi
  have hh := congrArg (fun w : H => (poissonPoint ε y - a)⁻¹ • w) hi
  simpa only [smul_smul, inv_mul_cancel₀ (poissonPoint_ne he y a), one_smul] using hh


section
variable {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (g : Ambient d → ℝ)
    (Q : Lp ℂ ⊤ (angularFrequencyMeasure d))

lemma poissonResolvent_separation
    (hQ : (Q : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (g ξ : ℂ))
    (ε y : ℝ) :
    ∀ᵐ ξ ∂angularFrequencyMeasure d, ε^2 ≤ ‖poissonPoint ε y - Q ξ‖ := by
  filter_upwards [hQ] with ξ hξ
  rw [hξ]
  exact poissonPoint_dist_lower ε y (g ξ)

theorem compressed_poissonResolvent
    (hQ : (Q : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (g ξ : ℂ))
    {ε : ℝ} (he : 0 < ε) (y : ℝ) :
    ∃ R : Lp ℂ ⊤ (angularFrequencyMeasure d),
      ((R : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => poissonResolvent ε y (g ξ)) ∧
      ∀ v, domainMultiplierCompression hs R v =
        adjoint (domainFourierIsometry hs).toContinuousLinearMap
          (resolvent (boundedMultiplier _ Q) (poissonPoint ε y) (domainFourierIsometry hs v)) -
            (poissonPoint ε y)⁻¹ • v := by
  let μ := angularFrequencyMeasure d
  let U := domainFourierIsometry hs
  let z := poissonPoint ε y
  have hsep := poissonResolvent_separation g Q hQ ε y
  let S := reciprocalMultiplierSymbol μ Q z (sq_pos_of_pos he) hsep
  let C := (memLp_top_const (μ := μ) z⁻¹).toLp _
  let R := S - C
  have hS : (S : Ambient d → ℂ) =ᵐ[μ] (fun ξ => (z - Q ξ)⁻¹) :=
    reciprocalMultiplierSymbol_coeFn μ Q z (sq_pos_of_pos he) hsep
  have hC : (C : Ambient d → ℂ) =ᵐ[μ] (fun _ => z⁻¹) := MemLp.coeFn_toLp _
  have hR : (R : Ambient d → ℂ) =ᵐ[μ] fun ξ => poissonResolvent ε y (g ξ) := by
    filter_upwards [Lp.coeFn_sub S C,hS,hC,hQ] with ξ hsub hs' hc hq
    change (S-C) ξ = _
    rw [hsub,Pi.sub_apply,hs',hc,hq]
    rfl
  refine ⟨R,hR,?_⟩
  intro v
  have hv : boundedMultiplier μ R (U v) =
      boundedMultiplier μ S (U v) - z⁻¹ • U v := by
    apply Lp.ext
    filter_upwards [boundedMultiplier_coeFn μ R (U v), boundedMultiplier_coeFn μ S (U v),
      Lp.coeFn_sub (boundedMultiplier μ S (U v)) (z⁻¹ • U v), Lp.coeFn_smul z⁻¹ (U v),
      Lp.coeFn_sub S C,hC] with ξ hr hs' hu hsm hsub hc
    rw [hr,hu,Pi.sub_apply,hsm,Pi.smul_apply,hs']
    change (S-C) ξ * _ = _
    rw [hsub,Pi.sub_apply,hc,sub_mul,smul_eq_mul]
  rw [boundedMultiplier_resolvent_eq μ Q z (sq_pos_of_pos he) hsep]
  change adjoint U.toContinuousLinearMap (boundedMultiplier μ R (U v)) = _
  rw [hv,map_sub,map_smul,isometric_inclusion_adjoint_left_inverse]
end


section
variable {d : ℕ} {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)]
    (hs : MeasurableSet Ω) (g : Ambient d → ℝ)
    (hg : Continuous g) (h₀ : ∀ ξ, 0 ≤ g ξ)
    (h₁ : Integrable g (angularFrequencyMeasure d))
    (Q : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hQ : (Q : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (g ξ : ℂ))
    (h₂ : MemLp (Q : Ambient d → ℂ) 2 (angularFrequencyMeasure d))
    {ι κ : Type*} [Countable ι] [Countable κ]
    (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include hQ h₂ c in
theorem poissonResolvent_relative_trace {ε : ℝ} (he : 0 < ε) (y : ℝ) :
    (relativeCompressionResolventTrace (domainFourierIsometry hs) (boundedMultiplier _ Q)
        b (poissonPoint ε y)).im =
      (∑' i : CompactEigenIndex (positiveMultiplierCompression Ω g hg h₀ h₁),
        (poissonResolvent ε y i.1.re).im) -
        realVolume Ω * ∫ ξ, (poissonResolvent ε y (g ξ)).im ∂angularFrequencyMeasure d := by
  let A := positiveMultiplierCompression Ω g hg h₀ h₁
  let U := domainFourierIsometry hs
  let M := boundedMultiplier (angularFrequencyMeasure d) Q
  let z := poissonPoint ε y
  have hk := compact_positive_compression Ω g hg h₀ h₁
  have hp := positiveMultiplierCompression_isPositive Ω g hg h₀ h₁
  let a := compactEigenbasis A hk hp.isSelfAdjoint
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : Countable (CompactEigenIndex A) := hilbertBasis_countable_of_separable a
  have hA : A = isometricCompression U M :=
    positiveMultiplierCompression_eq_domainMultiplierCompression hs g hg h₀ h₁ Q hQ
  have hM : z ∈ resolventSet ℂ M := boundedMultiplier_mem_resolventSet _ Q z
    (sq_pos_of_pos he) (poissonResolvent_separation g Q hQ ε y)
  obtain ⟨hC, hE⟩ := poissonResolvent_eigen A hp.isSelfAdjoint he y
  have hB := relative_trace_basis_independent U M hM (hA ▸ hC) b a c
    (fourierMultiplierCommutator_complex_energy_lt_top hs Q h₂ b c)
  obtain ⟨R,hR,hRv⟩ := compressed_poissonResolvent hs g Q hQ he y
  have hgi := poissonResolvent_integrable hg.measurable h₀ h₁ he y
  obtain ⟨hfs,hf⟩ := measurable_complex_compression_trace hs _ hgi R hR a
  have hd (i : CompactEigenIndex A) :
      ⟪a i, relativeCompressionResolvent U M z (a i)⟫_ℂ =
        poissonResolvent ε y i.1.re - ⟪a i, domainMultiplierCompression hs R (a i)⟫_ℂ := by
    have hei : A (a i) = (i.1.re:ℂ) • a i := by
      rw [Complex.conj_eq_iff_re.mp (compactEigenbasis_conj A hk hp.isSelfAdjoint i)]
      exact compactEigenbasis_eigen A hk hp.isSelfAdjoint i
    rw [relativeCompressionResolvent,← hA,sub_apply,comp_apply,comp_apply,hRv,
      hE _ _ hei, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, a.orthonormal.norm_eq_one]
    simp only [poissonResolvent,RCLike.ofReal_one,one_pow,mul_one,U,M,z,
      LinearIsometry.coe_toContinuousLinearMap]
    abel
  have hqi : Summable (fun i : CompactEigenIndex A => poissonResolvent ε y i.1.re) :=
    ((positive_compression_spectral_sum Ω g hg h₀ h₁).summable.mul_left ((ε^2 * ε^2)⁻¹)).of_norm_bounded
      (fun i => poissonResolvent_bound he y (positive_compactEigenIndex_nonneg A hk hp i))
  rw [hB,relativeCompressionResolventTrace, tsum_congr hd, hqi.tsum_sub hfs.of_norm,
    hf,Complex.sub_im,Complex.im_tsum hqi,Complex.im_ofReal_mul]
  have hi : (∫ ξ, (poissonResolvent ε y (g ξ)).im ∂angularFrequencyMeasure d) =
      (∫ ξ, poissonResolvent ε y (g ξ) ∂angularFrequencyMeasure d).im :=
    integral_im hgi
  rw [hi]

include hQ h₂ c in
theorem poissonError_difference {l ε y y' : ℝ}
    (hl : 0 < l) (hy : 3*l ≤ y) (hy' : y ≤ y') (he : 0 < ε) (he' : ε ≤ l) :
    poissonError Ω g hg h₀ h₁ ε y' - poissonError Ω g hg h₀ h₁ ε y =
      ∫ s in Ioc y y', (relativeCompressionResolventTrace
        (domainFourierIsometry hs) (boundedMultiplier _ Q) b (poissonPoint ε s)).im := by
  let A := positiveMultiplierCompression Ω g hg h₀ h₁
  have hk := compact_positive_compression Ω g hg h₀ h₁
  have hp := positiveMultiplierCompression_isPositive Ω g hg h₀ h₁
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : Countable (CompactEigenIndex A) :=
    hilbertBasis_countable_of_separable (compactEigenbasis A hk hp.isSelfAdjoint)
  obtain ⟨hqi,hq⟩ := poissonResolvent_sum (positive_compactEigenIndex_nonneg A hk hp)
    (positive_compression_spectral_sum Ω g hg h₀ h₁).summable hl hy hy' he he'
  obtain ⟨hfi,hf⟩ := poissonResolvent_integral hg.measurable h₀ h₁ hl hy hy' he he'
  simp_rw [poissonResolvent_relative_trace hs g hg h₀ h₁ Q hQ h₂ b c he]
  rw [integral_sub hqi (hfi.const_mul _), integral_const_mul, ← hq, ← hf]
  unfold poissonError
  ring
end

end HighDimPolya.Quantitative
