/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Matrix.CauchyGreen
import Mathlib.Tactic

/-! # Integrated count changes for the matrix family -/

/-! ## Finiteness of the Cauchy–Green kernel mass

A common L² profile envelope and Plancherel for the domain indicator
give one integrable double-kernel majorant on every compact slice.
This fixed-data envelope is used for finiteness only; it is not a
dimension-uniform heat-deficit estimate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal ContDiff
set_option backward.isDefEq.respectTransparency false

lemma squareProfile_indicator_kernel_integrable {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {q : Ambient d → ℝ} (hq : Continuous q)
    (hi : Integrable (fun ξ => q ξ^2) (angularFrequencyMeasure d)) :
    Integrable (fun p : Ambient d × Ambient d =>
      (q p.1^2+q p.2^2)*‖domainFourierIndicator Ω (p.1-p.2)‖^2)
        ((angularFrequencyMeasure d).prod (angularFrequencyMeasure d)) := by
  let : (angularFrequencyMeasure d).IsNegInvariant := by
    constructor
    change Measure.map (fun ξ : Ambient d => -ξ)
      (ENNReal.ofReal (((2*Real.pi:ℝ)^d)⁻¹) • volume)=_
    rw [Measure.map_smul _ measurable_neg.aemeasurable]
    have he : Measure.map (fun ξ : Ambient d => -ξ) volume=volume := by
      simp
    rw [he]
    rfl
  have hf : volume Ω < ⊤ := by simpa using measure_lt_top (volume.restrict Ω) univ
  have hχ := integrable_domainFourierIndicator_sq hs hf
  have hc := domainFourierIndicator_continuous hs hf
  let f (p : Ambient d × Ambient d) : ℝ :=
    q p.1^2*‖domainFourierIndicator Ω (p.1-p.2)‖^2
  have hm : AEStronglyMeasurable f
      ((angularFrequencyMeasure d).prod (angularFrequencyMeasure d)) := by
    exact ((hq.comp continuous_fst).pow 2 |>.mul
      ((hc.comp (continuous_fst.sub continuous_snd)).norm.pow 2)).aestronglyMeasurable
  have hfi : Integrable f ((angularFrequencyMeasure d).prod (angularFrequencyMeasure d)) := by
    apply (integrable_prod_iff hm).mpr
    refine ⟨Eventually.of_forall (fun ξ =>
      ((integrable_comp_sub_left _ ξ).mpr hχ).const_mul (q ξ^2)),?_⟩
    have he (ξ : Ambient d) : (∫ ν,‖f (ξ,ν)‖ ∂angularFrequencyMeasure d)=
        q ξ^2*realVolume Ω := by
      dsimp only [f]
      simp_rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      rw [integral_const_mul,integral_sub_left_eq_self
        (fun ν : Ambient d => ‖domainFourierIndicator Ω ν‖^2) (angularFrequencyMeasure d) ξ,
        integral_domainFourierIndicator_sq hs hf]
    change Integrable (fun ξ => ∫ ν,‖f (ξ,ν)‖ ∂angularFrequencyMeasure d) _
    simpa only [he] using hi.mul_const (realVolume Ω)
  have hsi := hfi.swap
  have hes : (fun p : Ambient d × Ambient d => f p+f p.swap)=
      (fun p : Ambient d × Ambient d =>
        (q p.1^2+q p.2^2)*‖domainFourierIndicator Ω (p.1-p.2)‖^2) := by
    funext p
    dsimp only [f,Prod.swap]
    rw [show p.2-p.1= -(p.1-p.2) by abel,domainFourierIndicator_norm_neg]
    ring
  have ha : Integrable (fun p => f p+f p.swap)
      ((angularFrequencyMeasure d).prod (angularFrequencyMeasure d)) := by
    simpa only [Pi.add_apply,Function.comp_def] using! hfi.add hsi
  rwa [hes] at ha

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include hs in
set_option maxHeartbeats 1600000 in
omit [Countable ι] [Countable κ] in
lemma weightedKernel_compact_slice_uniform_finite {l : ℝ} (hl : 0 < l)
    (γ x₀ x₁ u₀ : ℝ)
    (hx₀ : -(1/1000:ℝ) < x₀) (hx₁ : x₁ < (1/1000:ℝ))
    (_hu₀ : 0 < u₀) (huHeight : u₀ < primaryStripHeight n) :
    ∃ M : ℝ≥0∞,M < ⊤ ∧ ∀ x ∈ Icc x₀ x₁,∀ u ∈ Ioc (0:ℝ) u₀,
      D.weightedKernel (Ω := Ω) hl (γ:ℂ) ((x:ℂ)+u*Complex.I) ≤ M := by
  have hcB : Continuous (fun x : ℝ => D.weightBound (x:ℂ)) := by
    unfold weightBound realTranslation
    fun_prop
  obtain ⟨B₀,hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcB.continuousOn
  let B : ℝ := max B₀ 1
  have hB : 0 ≤ B := le_trans (by norm_num) (le_max_right _ _)
  have hw (x u : ℝ) (hx : x ∈ Icc x₀ x₁) (ξ : Ambient d) :
      D.weight ((x:ℂ)+u*Complex.I) ξ ≤ B := by
    have he : D.weightBound ((x:ℂ)+u*Complex.I)=D.weightBound (x:ℂ) := by
      simp [weightBound,realTranslation]
    calc
      _ ≤ D.weightBound ((x:ℂ)+u*Complex.I) := D.weight_le_bound _ _
      _ = D.weightBound (x:ℂ) := he
      _ ≤ B := (le_abs_self _).trans ((hB₀ x hx).trans (le_max_left _ _))
  let q := liftedTrialSymbol D.E D.t D.R D.e D.r
  let A : ℝ := (1+‖(γ:ℂ)‖)*D.boundConstant
  have hA : 0 ≤ A := by dsimp only [A,boundConstant]; positivity
  have hiq : Integrable (fun ξ => q ξ^2) (angularFrequencyMeasure d) := by
    have hi := D.base_memLp_two.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
    simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using hi
  have hcq : Continuous q := continuous_liftedTrialSymbol D.E D.t D.R D.e D.r
  let f (p : Ambient d × Ambient d) : ℝ :=
    (2*B)^12*(2*A^2)*((q p.1^2+q p.2^2)*‖domainFourierIndicator Ω (p.1-p.2)‖^2)
  have hf : Integrable f ((angularFrequencyMeasure d).prod (angularFrequencyMeasure d)) :=
    (squareProfile_indicator_kernel_integrable hs hcq hiq).const_mul _
  have hfn (p : Ambient d × Ambient d) : 0 ≤ f p := by dsimp only [f]; positivity
  let M : ℝ≥0∞ := ∫⁻ p,ENNReal.ofReal (f p)
    ∂(angularFrequencyMeasure d).prod (angularFrequencyMeasure d)
  have hMf : M < ⊤ := by
    change (∫⁻ p,ENNReal.ofReal (f p) ∂_) < ⊤
    rw [← ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall hfn)]
    exact ENNReal.ofReal_lt_top
  refine ⟨M,hMf,?_⟩
  intro x hx u hu
  have hz : (x:ℂ)+u*Complex.I ∈ primaryStrip n :=
    ⟨by simpa using abs_lt.mpr ⟨hx₀.trans_le hx.1,hx.2.trans_lt hx₁⟩,
      by simpa [abs_of_pos hu.1] using hu.2.trans_lt huHeight⟩
  rw [D.weightedKernel_eq_product hs hl (γ:ℂ) hz]
  apply lintegral_mono
  intro p
  apply ENNReal.ofReal_le_ofReal
  rw [D.weightedKernelFunction_norm_sq]
  have hqr (ξ : Ambient d) :
      ‖D.correctedRaw l (γ:ℂ) ((x:ℂ)+u*Complex.I) ξ‖ ≤ A*q ξ := by
    have hr := D.correctedExtension_norm_bound hl (γ:ℂ) ((x:ℂ)+u*Complex.I) ξ
    rw [congrFun (D.correctedExtension_eq hz l (γ:ℂ)) ξ] at hr
    exact hr
  have hdiff := (norm_sub_le _ _).trans (add_le_add (hqr p.2) (hqr p.1))
  have hsquare : ‖D.correctedRaw l (γ:ℂ) ((x:ℂ)+u*Complex.I) p.2-
      D.correctedRaw l (γ:ℂ) ((x:ℂ)+u*Complex.I) p.1‖^2 ≤
        2*A^2*(q p.1^2+q p.2^2) := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) hdiff 2
    nlinarith only [hh,mul_nonneg (sq_nonneg A) (sq_nonneg (q p.1-q p.2))]
  have hweights : (D.weight ((x:ℂ)+u*Complex.I) p.1+
      D.weight ((x:ℂ)+u*Complex.I) p.2)^12 ≤ (2*B)^12 := by
    apply pow_le_pow_left₀
    · linarith [D.weight_one_le ((x:ℂ)+u*Complex.I) p.1,
        D.weight_one_le ((x:ℂ)+u*Complex.I) p.2]
    · linarith [hw x u hx p.1,hw x u hx p.2]
  rw [norm_mul,mul_pow]
  exact (mul_le_mul hweights
    (mul_le_mul_of_nonneg_right hsquare (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)).trans_eq (by dsimp only [f]; ring)

include hs in
set_option maxHeartbeats 1200000 in
omit [Countable ι] [Countable κ] in
/-- The count-bound right side is finite for the kernel.
No uniform majorant or kernel estimate is supplied as a premise. -/
theorem primaryAveragingKernelMass_lt_top {l : ℝ} (hl : 0 < l)
    (γ x₀ x₁ u₀ : ℝ)
    (hx₀ : -(1/1000:ℝ) < x₀) (hx₁ : x₁ < (1/1000:ℝ))
    (hu₀ : 0 < u₀) (huHeight : u₀ < primaryStripHeight n) :
    D.primaryAveragingKernelMass (Ω := Ω) hl γ x₀ x₁ u₀ < ⊤ := by
  obtain ⟨M,hM,hb⟩ := D.weightedKernel_compact_slice_uniform_finite hs
    hl γ x₀ x₁ u₀ hx₀ hx₁ hu₀ huHeight
  have he : D.primaryAveragingKernelMass (Ω := Ω) hl γ x₀ x₁ u₀ ≤
      ∫⁻ x in Ioc x₀ x₁,∫⁻ u in Ioc (0:ℝ) u₀,ENNReal.ofReal (u₀^2)*M := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact mul_le_mul (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hu.1.le hu.2 2))
      (hb x ⟨hx.1.le,hx.2⟩ u hu) (by positivity) (by positivity)
  refine he.trans_lt ?_
  simp only [lintegral_const]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM)
    (measure_lt_top (volume.restrict (Ioc (0:ℝ) u₀)) univ))
    (measure_lt_top (volume.restrict (Ioc x₀ x₁)) univ)

include hs b c in
set_option maxHeartbeats 1200000 in
/-- A finite real bound on the density-averaged inclusive
relative count, obtained from the original trace and its kernel.
The right side has no default-zero integral or infinite value. -/
theorem inclusive_relative_count_cauchyGreen_real_kernel_bound {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ C H : ℝ,0 ≤ C ∧ 0 ≤ H ∧ ∀ (l a γ x₀ x₁ u₀ : ℝ)
      (hl : 0 < l) (_ha : 0 < a) (_hγ : |γ| * (1+4/l) ≤ 1/2),
      x₀ ≤ x₁ → -(1/1000:ℝ) < x₀ → x₁ < (1/1000:ℝ) →
      0 < u₀ → u₀ < primaryStripHeight n → x₀ ∉ tsupport φ → x₁ ∉ tsupport φ →
      |Real.pi*(∫ x in Icc x₀ x₁,φ x*
        ((compactInclusiveCount (D.correctedCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ)-
          realVolume Ω*(∫ ξ,if a ≤ (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re
            then (1:ℝ) else 0 ∂angularFrequencyMeasure d)))| ≤
        D.primaryAveragingFactor a u₀ C H*
          (D.primaryAveragingKernelMass (Ω := Ω) hl γ x₀ x₁ u₀).toReal := by
  obtain ⟨C,H,hC,hH,hbound⟩ :=
    D.inclusive_relative_count_cauchyGreen_kernel_bound hs b c hφ hc
  refine ⟨C,H,hC,hH,?_⟩
  intro l a γ x₀ x₁ u₀ hl ha hγ hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁
  have hi := hbound l a γ x₀ x₁ u₀ hl ha hγ hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁
  have hm := D.primaryAveragingKernelMass_lt_top hs hl γ x₀ x₁ u₀ hx₀ hx₁ hu₀ huHeight
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm).ne hi
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (D.primaryAveragingFactor_nonneg a u₀ hC hH ha)] using ht

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## The original matrix averaging kernel is genuinely finite

The Frobenius norm of the rank-one projector is exactly one.
Together with the L² profile envelope and Plancherel for the domain
indicator this proves a common finite bound, retaining every matrix entry.
The bound here concerns fixed data; uniform heat-loss estimates are separate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal ContDiff Matrix.Norms.Frobenius
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include hs in
set_option maxHeartbeats 1600000 in
omit [Countable ι] [Countable κ] in
lemma weightedMatrixKernel_compact_slice_uniform_finite {l : ℝ} (hl : 0 < l)
    (γ x₀ x₁ u₀ : ℝ)
    (_hx₀ : -(1/1000:ℝ) < x₀) (_hx₁ : x₁ < (1/1000:ℝ))
    (_hu₀ : 0 < u₀) (_huHeight : u₀ < primaryStripHeight n) :
    ∃ M : ℝ≥0∞,M < ⊤ ∧ ∀ x ∈ Icc x₀ x₁,∀ u ∈ Ioc (0:ℝ) u₀,
      D.weightedMatrixKernel Ω l (γ:ℂ) ((x:ℂ)+u*Complex.I) ≤ M := by
  have hcB : Continuous (fun x : ℝ => D.weightBound (x:ℂ)) := by
    unfold weightBound realTranslation
    fun_prop
  obtain ⟨B₀,hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcB.continuousOn
  let B : ℝ := max B₀ 1
  have hB : 0 ≤ B := le_trans (by norm_num) (le_max_right _ _)
  have hw (x u : ℝ) (hx : x ∈ Icc x₀ x₁) (ξ : Ambient d) :
      D.weight ((x:ℂ)+u*Complex.I) ξ ≤ B := by
    have he : D.weightBound ((x:ℂ)+u*Complex.I)=D.weightBound (x:ℂ) := by
      simp [weightBound,realTranslation]
    calc
      _ ≤ D.weightBound ((x:ℂ)+u*Complex.I) := D.weight_le_bound _ _
      _ = D.weightBound (x:ℂ) := he
      _ ≤ B := (le_abs_self _).trans ((hB₀ x hx).trans (le_max_left _ _))
  let q := liftedTrialSymbol D.E D.t D.R D.e D.r
  let A : ℝ := (1+‖(γ:ℂ)‖)*D.boundConstant
  have hA : 0 ≤ A := by dsimp only [A,boundConstant]; positivity
  have hiq : Integrable (fun ξ => q ξ^2) (angularFrequencyMeasure d) := by
    have hi := D.base_memLp_two.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
    simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using hi
  have hcq : Continuous q := continuous_liftedTrialSymbol D.E D.t D.R D.e D.r
  let f (p : Ambient d × Ambient d) : ℝ :=
    (2*B)^12*(2*A^2)*((q p.1^2+q p.2^2)*‖domainFourierIndicator Ω (p.1-p.2)‖^2)
  have hf : Integrable f ((angularFrequencyMeasure d).prod (angularFrequencyMeasure d)) :=
    (squareProfile_indicator_kernel_integrable hs hcq hiq).const_mul _
  have hfn (p : Ambient d × Ambient d) : 0 ≤ f p := by dsimp only [f]; positivity
  let M : ℝ≥0∞ := ∫⁻ p,ENNReal.ofReal (f p)
    ∂(angularFrequencyMeasure d).prod (angularFrequencyMeasure d)
  have hMf : M < ⊤ := by
    change (∫⁻ p,ENNReal.ofReal (f p) ∂_) < ⊤
    rw [← ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall hfn)]
    exact ENNReal.ofReal_lt_top
  refine ⟨M,hMf,?_⟩
  intro x hx u hu
  rw [D.weightedMatrixKernel_eq_product hs l (γ:ℂ)]
  apply lintegral_mono
  intro p
  apply ENNReal.ofReal_le_ofReal
  rw [D.weightedMatrixKernelFunction_norm_sq]
  have hqr (ξ : Ambient d) :
      ‖D.correctedMatrix l (γ:ℂ) ((x:ℂ)+u*Complex.I) ξ‖ ≤ A*q ξ := by
    rw [D.correctedMatrix_norm D.radius_ne_zero]
    exact D.correctedExtension_norm_bound hl (γ:ℂ) ((x:ℂ)+u*Complex.I) ξ
  have hdiff := (norm_sub_le _ _).trans (add_le_add (hqr p.2) (hqr p.1))
  have hsquare : ‖D.correctedMatrix l (γ:ℂ) ((x:ℂ)+u*Complex.I) p.2-
      D.correctedMatrix l (γ:ℂ) ((x:ℂ)+u*Complex.I) p.1‖^2 ≤
        2*A^2*(q p.1^2+q p.2^2) := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) hdiff 2
    nlinarith only [hh,mul_nonneg (sq_nonneg A) (sq_nonneg (q p.1-q p.2))]
  have hweights : (D.weight ((x:ℂ)+u*Complex.I) p.1+
      D.weight ((x:ℂ)+u*Complex.I) p.2)^12 ≤ (2*B)^12 := by
    apply pow_le_pow_left₀
    · linarith [D.weight_one_le ((x:ℂ)+u*Complex.I) p.1,
        D.weight_one_le ((x:ℂ)+u*Complex.I) p.2]
    · linarith [hw x u hx p.1,hw x u hx p.2]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul hweights hsquare (sq_nonneg _) (by positivity)) (sq_nonneg _)).trans_eq
      (by dsimp only [f]; ring)

include hs in
set_option maxHeartbeats 1200000 in
omit [Countable ι] [Countable κ] in
theorem matrixAveragingKernelMass_lt_top {l : ℝ} (hl : 0 < l)
    (γ x₀ x₁ u₀ : ℝ)
    (hx₀ : -(1/1000:ℝ) < x₀) (hx₁ : x₁ < (1/1000:ℝ))
    (hu₀ : 0 < u₀) (huHeight : u₀ < primaryStripHeight n) :
    D.matrixAveragingKernelMass Ω l γ x₀ x₁ u₀ < ⊤ := by
  obtain ⟨M,hM,hb⟩ := D.weightedMatrixKernel_compact_slice_uniform_finite hs
    hl γ x₀ x₁ u₀ hx₀ hx₁ hu₀ huHeight
  have he : D.matrixAveragingKernelMass Ω l γ x₀ x₁ u₀ ≤
      ∫⁻ x in Ioc x₀ x₁,∫⁻ u in Ioc (0:ℝ) u₀,ENNReal.ofReal (u₀^2)*M := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact mul_le_mul (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hu.1.le hu.2 2))
      (hb x ⟨hx.1.le,hx.2⟩ u hu) (by positivity) (by positivity)
  refine he.trans_lt ?_
  simp only [lintegral_const]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM)
    (measure_lt_top (volume.restrict (Ioc (0:ℝ) u₀)) univ))
    (measure_lt_top (volume.restrict (Ioc x₀ x₁)) univ)

include hs b c in
set_option maxHeartbeats 1200000 in
theorem inclusive_matrix_relative_count_cauchyGreen_real_kernel_bound {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ C H : ℝ,0 ≤ C ∧ 0 ≤ H ∧ ∀ (l a γ x₀ x₁ u₀ : ℝ)
      (hl : 0 < l) (_ha : 0 < a) (_hγ : |γ| * (1+4/l) ≤ 1/2),
      x₀ ≤ x₁ → -(1/1000:ℝ) < x₀ → x₁ < (1/1000:ℝ) →
      0 < u₀ → u₀ < primaryStripHeight n → x₀ ∉ tsupport φ → x₁ ∉ tsupport φ →
      |Real.pi*(∫ x in Icc x₀ x₁,φ x*
        ((compactInclusiveCount (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ)-
          realVolume Ω*(∫ ξ,if a ≤ (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re
            then (1:ℝ) else 0 ∂angularFrequencyMeasure d)))| ≤
        D.primaryAveragingFactor a u₀ C H*
          (D.matrixAveragingKernelMass Ω l γ x₀ x₁ u₀).toReal := by
  obtain ⟨C,H,hC,hH,hbound⟩ :=
    D.inclusive_matrix_relative_count_cauchyGreen_kernel_bound hs b c hφ hc
  refine ⟨C,H,hC,hH,?_⟩
  intro l a γ x₀ x₁ u₀ hl ha hγ hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁
  have hi := hbound l a γ x₀ x₁ u₀ hl ha hγ hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁
  have hm := D.matrixAveragingKernelMass_lt_top hs hl γ x₀ x₁ u₀ hx₀ hx₁ hu₀ huHeight
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm).ne hi
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (D.primaryAveragingFactor_nonneg a u₀ hC hH ha)] using ht

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## A gamma change retains the Cauchy circle average

The segment runs from zero to the given real gamma. Every segment
point satisfies the original correction smallness condition. The
speed bound is the proved Cauchy formula for the original log trace.
The spectral level and the correction level remain independent.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal ContDiff
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)

def gammaCircleKernelIntegral {Ω : Set (Ambient d)} {l : ℝ} (hl : 0 < l)
    (γ : ℝ) (z : ℂ) : ℝ :=
  ∫ s in (0:ℝ)..1,∫ θ in (0:ℝ)..2*Real.pi,
    (D.weightedKernel (Ω := Ω) hl
      (circleMap ((s*γ:ℝ):ℂ) (D.gammaDiskRadius z/2) θ) z).toReal

def gammaAveragingFactor (a u₀ C H : ℝ) : ℝ :=
  D.primaryAveragingFactor a u₀ C H*
    (800*Real.exp 8*(4*Real.exp 8+1)/(2*Real.pi*profileSlope D.t))

lemma gammaAveragingFactor_nonneg (a u₀ : ℝ) {C H : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H) (ha : 0 < a) :
    0 ≤ D.gammaAveragingFactor a u₀ C H := by
  unfold gammaAveragingFactor
  exact mul_nonneg (D.primaryAveragingFactor_nonneg a u₀ hC hH ha) (by
    have := profileSlope_pos D.t
    positivity)

lemma gamma_segment_small {l γ s : ℝ} (hl : 0 < l)
    (hγ : |γ| * (1+4/l) ≤ 1/2) (hs : s ∈ Icc (0:ℝ) 1) :
    |s*γ| * (1+4/l) ≤ 1/2 := by
  rw [abs_mul,abs_of_nonneg hs.1]
  have hc : 0 ≤ |γ| * (1+4/l) := by positivity
  calc
    _ = s*(|γ| * (1+4/l)) := by ring
    _ ≤ 1*(|γ| * (1+4/l)) := mul_le_mul_of_nonneg_right hs.2 hc
    _ ≤ _ := by simpa using hγ

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

omit [IsFiniteMeasure (volume.restrict Ω)] [Countable ι] [Countable κ] in
lemma gammaCircleKernelIntegral_nonneg {l : ℝ} (hl : 0 < l)
    (γ : ℝ) {z : ℂ} (_hz : z ∈ primaryStrip n) :
    0 ≤ D.gammaCircleKernelIntegral (Ω := Ω) hl γ z := by
  unfold gammaCircleKernelIntegral
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro s _
  exact intervalIntegral.integral_nonneg Real.two_pi_pos.le
    (fun _ _ => ENNReal.toReal_nonneg)

include c in
set_option maxHeartbeats 800000 in
/-- The trace displacement is bounded by an integral of actual
weighted kernels on circles, with its exact Cauchy coefficient. -/
theorem correctedPrincipalLogTrace_gamma_change_circle_bound {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0 < z.im) :
    ‖D.correctedPrincipalLogTrace hs b hl (γ:ℂ) a z-
      D.correctedPrincipalLogTrace hs b hl 0 a z‖ ≤
      |γ| * ((4*(1+2*(8*Real.exp 8)))*(D.gammaDiskSector z)⁻¹^3*
        (a⁻¹^2/2+a⁻¹^3/3))/(2*Real.pi*(D.gammaDiskRadius z/2))*
          D.gammaCircleKernelIntegral (Ω := Ω) hl γ z := by
  let G (w : ℂ) := D.correctedPrincipalLogTrace hs b hl w a z
  let f (s : ℝ) := G ((s*γ:ℝ):ℂ)
  let J (s : ℝ) := ∫ θ in (0:ℝ)..2*Real.pi,
    (D.weightedKernel (Ω := Ω) hl
      (circleMap ((s*γ:ℝ):ℂ) (D.gammaDiskRadius z/2) θ) z).toReal
  let B : ℝ := ((4*(1+2*(8*Real.exp 8)))*(D.gammaDiskSector z)⁻¹^3*
    (a⁻¹^2/2+a⁻¹^3/3))/(2*Real.pi*(D.gammaDiskRadius z/2))
  have hd (s : ℝ) (hs' : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt f (γ • deriv G ((s*γ:ℝ):ℂ)) s := by
    have hc := (D.correctedPrincipalLogTrace_gamma_differentiableAt hs b c
      hl ha (s*γ) (gamma_segment_small hl hγ hs') (γ := ((s*γ:ℝ):ℂ)) hz hu
      (by simpa using D.gammaDiskRadius_pos hu)).hasDerivAt
    have hc' : HasDerivAt (fun y : ℝ => G (y:ℂ))
        (deriv G ((s*γ:ℝ):ℂ)) (s*γ) := by
      exact hc.comp_ofReal
    simpa only [one_mul] using! hc'.scomp s ((hasDerivAt_id s).mul_const γ)
  have hfc : ContinuousOn f (Icc (0:ℝ) 1) :=
    fun s hs' => (hd s hs').continuousAt.continuousWithinAt
  have hfd : DifferentiableOn ℝ f (Ioo (0:ℝ) 1) :=
    fun s hs' => (hd s ⟨hs'.1.le,hs'.2.le⟩).differentiableAt.differentiableWithinAt
  have hJc : Continuous J := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact (D.weightedKernel_toReal_gamma_continuous hs b c hl hz).comp (by
      change Continuous (fun p : ℝ × ℝ =>
        circleMap ((p.1*γ:ℝ):ℂ) (D.gammaDiskRadius z/2) p.2)
      unfold circleMap
      fun_prop)
  have hb (s : ℝ) (hs' : s ∈ Ioo (0:ℝ) 1) :
      ‖deriv f s‖ ≤ (|γ| * B)*J s := by
    rw [(hd s ⟨hs'.1.le,hs'.2.le⟩).deriv,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left
      (D.correctedPrincipalLogTrace_gamma_circle_average_bound hs b c
        hl ha (s*γ) (gamma_segment_small hl hγ ⟨hs'.1.le,hs'.2.le⟩) hz hu)
      (abs_nonneg γ)).trans_eq (by dsimp only [B,J,G]; ring)
  have hi := norm_sub_le_integral_of_norm_deriv_le_of_le
    (by norm_num : (0:ℝ) ≤ 1) hfc hfd
    (Eventually.of_forall hb) ((hJc.const_mul (|γ| * B)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hi
  simpa only [f,G,one_mul,zero_mul,Complex.ofReal_zero,
    gammaCircleKernelIntegral,B,J,mul_div_assoc] using hi

include c in
set_option maxHeartbeats 800000 in
lemma gammaGreenTrace_norm_le_circle_kernel {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {C H : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hb : ∀ k ≤ 6,∀ x,|iteratedDeriv k φ x| ≤ C)
    (hHbound : ∀ x,|deriv (densityVerticalBump : ℝ → ℝ) x| ≤ H)
    {u₀ : ℝ} (hu₀ : 0 < u₀) (hu₁ : u₀ ≤ 1)
    {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0 < z.im) (hheight : z.im ≤ u₀) :
    ‖(D.correctedPrincipalLogTrace hs b hl (γ:ℂ) a z-
      D.correctedPrincipalLogTrace hs b hl 0 a z)*
        greenDerivative (averagingDensityExtension densityVerticalBump φ u₀) z‖ ≤
      |γ| * D.gammaAveragingFactor a u₀ C H*z.im*
        D.gammaCircleKernelIntegral (Ω := Ω) hl γ z := by
  have hg := D.correctedPrincipalLogTrace_gamma_change_circle_bound hs b c hl ha γ hγ hz hu
  have hΦ := averagingDensityExtension_bound hφ hC hH hb hHbound hu₀ hu₁ ⟨hu.le,hheight⟩
  have hB : 0 ≤ |γ| * ((4*(1+2*(8*Real.exp 8)))*(D.gammaDiskSector z)⁻¹^3*
      (a⁻¹^2/2+a⁻¹^3/3))/(2*Real.pi*(D.gammaDiskRadius z/2))*
        D.gammaCircleKernelIntegral (Ω := Ω) hl γ z := by
    have := D.gammaCircleKernelIntegral_nonneg (Ω := Ω) hl γ hz
    have := D.gammaDiskSector_pos hu
    have := D.gammaDiskRadius_pos hu
    positivity
  rw [norm_mul]
  refine (mul_le_mul hg hΦ (norm_nonneg _) hB).trans_eq ?_
  unfold gammaAveragingFactor primaryAveragingFactor gammaDiskSector sectorScale gammaDiskRadius
  field_simp;
   ring

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## The original matrix gamma change keeps its Cauchy circle average

The full vector trace varies along the segment from zero to gamma.
Every segment point satisfies the proved disk hypotheses. The actual
matrix kernel on the Cauchy circles is integrated, without a scalar
domain spectrum or a supremum supplied as a premise.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal ContDiff
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)

def matrixGammaCircleKernelIntegral (Ω : Set (Ambient d)) (l γ : ℝ) (z : ℂ) : ℝ :=
  ∫ s in (0:ℝ)..1,∫ θ in (0:ℝ)..2*Real.pi,
    (D.weightedMatrixKernel Ω l
      (circleMap ((s*γ:ℝ):ℂ) (D.gammaDiskRadius z/2) θ) z).toReal

lemma matrixGammaCircleKernelIntegral_nonneg (Ω : Set (Ambient d)) (l γ : ℝ) (z : ℂ) :
    0 ≤ D.matrixGammaCircleKernelIntegral Ω l γ z := by
  unfold matrixGammaCircleKernelIntegral
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro s _
  exact intervalIntegral.integral_nonneg Real.two_pi_pos.le
    (fun _ _ => ENNReal.toReal_nonneg)

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
set_option maxHeartbeats 800000 in
theorem correctedMatrixPrincipalLogTrace_gamma_change_circle_bound {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0 < z.im) :
    ‖D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a z-
      D.correctedMatrixPrincipalLogTrace hs b hl 0 a z‖ ≤
      |γ| * ((4*(1+2*(8*Real.exp 8)))*(D.gammaDiskSector z)⁻¹^3*
        (a⁻¹^2/2+a⁻¹^3/3))/(2*Real.pi*(D.gammaDiskRadius z/2))*
          D.matrixGammaCircleKernelIntegral Ω l γ z := by
  let G (w : ℂ) := D.correctedMatrixPrincipalLogTrace hs b hl w a z
  let f (s : ℝ) := G ((s*γ:ℝ):ℂ)
  let J (s : ℝ) := ∫ θ in (0:ℝ)..2*Real.pi,
    (D.weightedMatrixKernel Ω l
      (circleMap ((s*γ:ℝ):ℂ) (D.gammaDiskRadius z/2) θ) z).toReal
  let B : ℝ := ((4*(1+2*(8*Real.exp 8)))*(D.gammaDiskSector z)⁻¹^3*
    (a⁻¹^2/2+a⁻¹^3/3))/(2*Real.pi*(D.gammaDiskRadius z/2))
  have hd (s : ℝ) (hs' : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt f (γ • deriv G ((s*γ:ℝ):ℂ)) s := by
    have hc := (D.correctedMatrixPrincipalLogTrace_gamma_differentiableAt hs b c
      hl ha (s*γ) (gamma_segment_small hl hγ hs') (γ := ((s*γ:ℝ):ℂ)) hz hu
      (by simpa using D.gammaDiskRadius_pos hu)).hasDerivAt
    have hc' : HasDerivAt (fun y : ℝ => G (y:ℂ))
        (deriv G ((s*γ:ℝ):ℂ)) (s*γ) := hc.comp_ofReal
    simpa only [one_mul] using! hc'.scomp s ((hasDerivAt_id s).mul_const γ)
  have hfc : ContinuousOn f (Icc (0:ℝ) 1) :=
    fun s hs' => (hd s hs').continuousAt.continuousWithinAt
  have hfd : DifferentiableOn ℝ f (Ioo (0:ℝ) 1) :=
    fun s hs' => (hd s ⟨hs'.1.le,hs'.2.le⟩).differentiableAt.differentiableWithinAt
  have hJc : Continuous J := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact (D.weightedMatrixKernel_toReal_gamma_continuous hs b c hl z).comp (by
      change Continuous (fun p : ℝ × ℝ =>
        circleMap ((p.1*γ:ℝ):ℂ) (D.gammaDiskRadius z/2) p.2)
      unfold circleMap
      fun_prop)
  have hb (s : ℝ) (hs' : s ∈ Ioo (0:ℝ) 1) :
      ‖deriv f s‖ ≤ (|γ| * B)*J s := by
    rw [(hd s ⟨hs'.1.le,hs'.2.le⟩).deriv,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left
      (D.correctedMatrixPrincipalLogTrace_gamma_circle_average_bound hs b c
        hl ha (s*γ) (gamma_segment_small hl hγ ⟨hs'.1.le,hs'.2.le⟩) hz hu)
      (abs_nonneg γ)).trans_eq (by dsimp only [B,J,G]; ring)
  have hi := norm_sub_le_integral_of_norm_deriv_le_of_le
    (by norm_num : (0:ℝ) ≤ 1) hfc hfd
    (Eventually.of_forall hb) ((hJc.const_mul (|γ| * B)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hi
  simpa only [f,G,one_mul,zero_mul,Complex.ofReal_zero,
    matrixGammaCircleKernelIntegral,B,J,mul_div_assoc] using hi

include c in
set_option maxHeartbeats 800000 in
lemma matrixGammaGreenTrace_norm_le_circle_kernel {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {C H : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hb : ∀ k ≤ 6,∀ x,|iteratedDeriv k φ x| ≤ C)
    (hHbound : ∀ x,|deriv (densityVerticalBump : ℝ → ℝ) x| ≤ H)
    {u₀ : ℝ} (hu₀ : 0 < u₀) (hu₁ : u₀ ≤ 1)
    {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0 < z.im) (hheight : z.im ≤ u₀) :
    ‖(D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a z-
      D.correctedMatrixPrincipalLogTrace hs b hl 0 a z)*
        greenDerivative (averagingDensityExtension densityVerticalBump φ u₀) z‖ ≤
      |γ| * D.gammaAveragingFactor a u₀ C H*z.im*
        D.matrixGammaCircleKernelIntegral Ω l γ z := by
  have hg := D.correctedMatrixPrincipalLogTrace_gamma_change_circle_bound hs b c hl ha γ hγ hz hu
  have hΦ := averagingDensityExtension_bound hφ hC hH hb hHbound hu₀ hu₁ ⟨hu.le,hheight⟩
  have hB : 0 ≤ |γ| * ((4*(1+2*(8*Real.exp 8)))*(D.gammaDiskSector z)⁻¹^3*
      (a⁻¹^2/2+a⁻¹^3/3))/(2*Real.pi*(D.gammaDiskRadius z/2))*
        D.matrixGammaCircleKernelIntegral Ω l γ z := by
    have := D.matrixGammaCircleKernelIntegral_nonneg Ω l γ z
    have := D.gammaDiskSector_pos hu
    have := D.gammaDiskRadius_pos hu
    positivity
  rw [norm_mul]
  refine (mul_le_mul hg hΦ (norm_nonneg _) hB).trans_eq ?_
  unfold gammaAveragingFactor primaryAveragingFactor gammaDiskSector sectorScale gammaDiskRadius
  field_simp;
   ring

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Change in the inclusive matrix count from γ to zero

We apply the Cauchy–Green formula to the difference of the two traces.
Keeping their lower edges separate gives the inclusive spectral limits
for both. The circle and segment averages retain the factor |γ|.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter Complex
open scoped Topology InnerProductSpace ENNReal ContDiff
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)

def matrixGammaAveragingKernelMass (Ω : Set (Ambient d)) (l γ x₀ x₁ u₀ : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioc x₀ x₁,∫⁻ u in Ioc (0:ℝ) u₀,
    ENNReal.ofReal u*
      ENNReal.ofReal (D.matrixGammaCircleKernelIntegral Ω l γ ((x:ℂ)+u*Complex.I))

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
theorem correctedMatrixPrincipalLogTrace_gamma_cauchyGreen {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {x₀ x₁ u₀ η : ℝ} (hxx : x₀ ≤ x₁)
    (hx₀ : -(1/1000:ℝ) < x₀) (hx₁ : x₁ < (1/1000:ℝ))
    (hu₀ : 0 < u₀) (huHeight : u₀ < primaryStripHeight n)
    (hη : 0 < η) (hηu : η ≤ u₀) (hφ₀ : x₀ ∉ tsupport φ) (hφ₁ : x₁ ∉ tsupport φ) :
    (∫ x in x₀..x₁,averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+η*Complex.I)*
        D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+η*Complex.I))-
      (∫ x in x₀..x₁,averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+η*Complex.I)*
        D.correctedMatrixPrincipalLogTrace hs b hl 0 a ((x:ℂ)+η*Complex.I))=
      ∫ x in x₀..x₁,∫ u in η..u₀,
        (D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)-
          D.correctedMatrixPrincipalLogTrace hs b hl 0 a ((x:ℂ)+u*Complex.I))*
            greenDerivative (averagingDensityExtension densityVerticalBump φ u₀)
              ((x:ℂ)+u*Complex.I) := by
  have hrect : Icc x₀ x₁ ×ℂ Icc η u₀ ⊆ primaryUpperStrip n := by
    intro z hz
    rcases mem_reProdIm.mp hz with ⟨hx,hy⟩
    have him : 0 < z.im := hη.trans_le hy.1
    exact ⟨⟨abs_lt.mpr ⟨hx₀.trans_le hx.1,hx.2.trans_lt hx₁⟩,
      by rw [abs_of_pos him]; exact hy.2.trans_lt huHeight⟩,him⟩
  have hGγ := D.correctedMatrixPrincipalLogTrace_upper_holomorphic hs b c hl ha γ hγ
  have hG₀ := D.correctedMatrixPrincipalLogTrace_upper_holomorphic hs b c hl ha 0 (by norm_num)
  have hbottom (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2) :
      IntervalIntegrable (fun x : ℝ =>
        averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+η*Complex.I)*
          D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+η*Complex.I))
        volume x₀ x₁ := by
    have hcoord : Continuous (fun x : ℝ => (x:ℂ)+η*Complex.I) := by fun_prop
    have hmaps : MapsTo (fun x : ℝ => (x:ℂ)+η*Complex.I) (Icc x₀ x₁)
        (primaryUpperStrip n) := fun x hx => hrect (mem_reProdIm.mpr
          ⟨by simpa using hx,by simpa using (show η ∈ Icc η u₀ from ⟨le_rfl,hηu⟩)⟩)
    have hc := ((averagingDensityExtension_contDiff densityVerticalBump.contDiff hφ u₀).continuous.comp
      hcoord).continuousOn.mul
        ((D.correctedMatrixPrincipalLogTrace_upper_holomorphic hs b c hl ha γ hγ).continuousOn.comp
          hcoord.continuousOn hmaps)
    exact hc.intervalIntegrable_of_Icc hxx
  have he := averagingDensity_cauchyGreen hφ hxx hu₀ hη hηu hφ₀ hφ₁
    (fun z => D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a z-
      D.correctedMatrixPrincipalLogTrace hs b hl 0 a z)
    ((hGγ.continuousOn.sub hG₀.continuousOn).mono hrect)
    (fun z hz => (D.correctedMatrixPrincipalLogTrace_upper_differentiableAt hs b c hl ha γ hγ
      (hrect (mem_reProdIm.mpr
        ⟨⟨hz.1.1.le,hz.1.2.le⟩,⟨hz.2.1.le,hz.2.2.le⟩⟩))).sub
      (D.correctedMatrixPrincipalLogTrace_upper_differentiableAt hs b c hl ha 0 (by norm_num)
        (hrect (mem_reProdIm.mpr
          ⟨⟨hz.1.1.le,hz.1.2.le⟩,⟨hz.2.1.le,hz.2.2.le⟩⟩))))
  simp_rw [mul_sub] at he
  have hb₀ := hbottom 0 (by norm_num)
  simp only [Complex.ofReal_zero] at hb₀
  rw [intervalIntegral.integral_sub (hbottom γ hγ) hb₀] at he
  simpa only [Complex.ofReal_zero] using he

include c in
set_option maxHeartbeats 1400000 in
theorem correctedMatrixPrincipalLogTrace_gamma_finiteHeight_kernel_bound {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {C H : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hb : ∀ k ≤ 6,∀ x,|iteratedDeriv k φ x| ≤ C)
    (hHbound : ∀ x,|deriv (densityVerticalBump : ℝ → ℝ) x| ≤ H)
    {x₀ x₁ u₀ η : ℝ} (hxx : x₀ ≤ x₁)
    (hx₀ : -(1/1000:ℝ) < x₀) (hx₁ : x₁ < (1/1000:ℝ))
    (hu₀ : 0 < u₀) (huHeight : u₀ < primaryStripHeight n)
    (hη : 0 < η) (hηu : η ≤ u₀) (hφ₀ : x₀ ∉ tsupport φ) (hφ₁ : x₁ ∉ tsupport φ) :
    ENNReal.ofReal (|(
      (∫ x in Icc x₀ x₁,averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+η*Complex.I)*
        D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+η*Complex.I))-
      (∫ x in Icc x₀ x₁,averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+η*Complex.I)*
        D.correctedMatrixPrincipalLogTrace hs b hl 0 a ((x:ℂ)+η*Complex.I))).im|) ≤
      ENNReal.ofReal (|γ| * D.gammaAveragingFactor a u₀ C H)*
        D.matrixGammaAveragingKernelMass Ω l γ x₀ x₁ u₀ := by
  let F (x u : ℝ) : ℂ :=
    (D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)-
      D.correctedMatrixPrincipalLogTrace hs b hl 0 a ((x:ℂ)+u*Complex.I))*
        greenDerivative (averagingDensityExtension densityVerticalBump φ u₀) ((x:ℂ)+u*Complex.I)
  have hCG := D.correctedMatrixPrincipalLogTrace_gamma_cauchyGreen hs b c hl ha γ hγ hφ
    hxx hx₀ hx₁ hu₀ huHeight hη hηu hφ₀ hφ₁
  simp_rw [intervalIntegral.integral_of_le hxx,← integral_Icc_eq_integral_Ioc] at hCG
  have he : (
      (∫ x in Icc x₀ x₁,averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+η*Complex.I)*
        D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+η*Complex.I))-
      (∫ x in Icc x₀ x₁,averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+η*Complex.I)*
        D.correctedMatrixPrincipalLogTrace hs b hl 0 a ((x:ℂ)+η*Complex.I)))=
      ∫ x in Ioc x₀ x₁,∫ u in Ioc η u₀,F x u := by
    rw [hCG,integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => intervalIntegral.integral_of_le hηu
  rw [he]
  calc
    _ ≤ ‖∫ x in Ioc x₀ x₁,∫ u in Ioc η u₀,F x u‖ₑ := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (Complex.abs_im_le_norm _)
    _ ≤ ∫⁻ x in Ioc x₀ x₁,‖∫ u in Ioc η u₀,F x u‖ₑ :=
      eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ x in Ioc x₀ x₁,∫⁻ u in Ioc η u₀,‖F x u‖ₑ :=
      lintegral_mono fun _ => eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ x in Ioc x₀ x₁,∫⁻ u in Ioc η u₀,
        ENNReal.ofReal (|γ| * D.gammaAveragingFactor a u₀ C H)*
          (ENNReal.ofReal u*ENNReal.ofReal
            (D.matrixGammaCircleKernelIntegral Ω l γ ((x:ℂ)+u*Complex.I))) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hup : 0 < u := hη.trans hu.1
      have hz : (x:ℂ)+u*Complex.I ∈ primaryStrip n :=
        ⟨by simpa using abs_lt.mpr ⟨hx₀.trans hx.1,hx.2.trans_lt hx₁⟩,
          by simpa [abs_of_pos hup] using hu.2.trans_lt huHeight⟩
      have hnorm := D.matrixGammaGreenTrace_norm_le_circle_kernel hs b c hl ha γ hγ hφ
        hC hH hb hHbound hu₀ (huHeight.le.trans (primaryStripHeight_le_one n)) hz
        (by simpa using hup) (by simpa using hu.2)
      change ‖F x u‖ ≤ _ at hnorm
      rw [← ofReal_norm]
      have hi := ENNReal.ofReal_le_ofReal hnorm
      have hfac : 0 ≤ |γ| * D.gammaAveragingFactor a u₀ C H :=
        mul_nonneg (abs_nonneg γ) (D.gammaAveragingFactor_nonneg a u₀ hC hH ha)
      simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
        Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add] at hi
      rw [ENNReal.ofReal_mul (mul_nonneg hfac hup.le),ENNReal.ofReal_mul hfac] at hi
      simpa only [mul_assoc] using hi
    _ = ENNReal.ofReal (|γ| * D.gammaAveragingFactor a u₀ C H)*
        (∫⁻ x in Ioc x₀ x₁,∫⁻ u in Ioc η u₀,
          ENNReal.ofReal u*ENNReal.ofReal
            (D.matrixGammaCircleKernelIntegral Ω l γ ((x:ℂ)+u*Complex.I))) := by
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := mul_le_mul_right (lintegral_mono fun _ =>
      lintegral_mono_set (Ioc_subset_Ioc_left hη.le)) _

include b c in
set_option maxHeartbeats 1400000 in
theorem inclusive_matrix_relative_count_gamma_change_kernel_bound {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ C H : ℝ,0 ≤ C ∧ 0 ≤ H ∧ ∀ (l a γ x₀ x₁ u₀ : ℝ)
      (hl : 0 < l) (_ha : 0 < a) (_hγ : |γ| * (1+4/l) ≤ 1/2),
      x₀ ≤ x₁ → -(1/1000:ℝ) < x₀ → x₁ < (1/1000:ℝ) →
      0 < u₀ → u₀ < primaryStripHeight n → x₀ ∉ tsupport φ → x₁ ∉ tsupport φ →
      ENNReal.ofReal (|Real.pi*(
        (∫ x in Icc x₀ x₁,φ x*
          ((compactInclusiveCount (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ)-
            realVolume Ω*(∫ ξ,if a ≤ (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re
              then (1:ℝ) else 0 ∂angularFrequencyMeasure d)))-
        (∫ x in Icc x₀ x₁,φ x*
          ((compactInclusiveCount (D.correctedMatrixCompression hs hl 0 (x:ℂ)) a:ℝ)-
            realVolume Ω*(∫ ξ,if a ≤ (D.correctedRaw l 0 (x:ℂ) ξ).re
              then (1:ℝ) else 0 ∂angularFrequencyMeasure d))))|) ≤
        ENNReal.ofReal (|γ| * D.gammaAveragingFactor a u₀ C H)*
          D.matrixGammaAveragingKernelMass Ω l γ x₀ x₁ u₀ := by
  obtain ⟨C,hC,hb⟩ := density_derivatives_bounded hφ hc
  obtain ⟨H,hH,hHbound⟩ := densityVerticalBump_derivative_bounded
  refine ⟨C,H,hC,hH,?_⟩
  intro l a γ x₀ x₁ u₀ hl ha hγ hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁
  have htγ := (D.correctedMatrixPrincipalLogTrace_inclusive_relative_count_tendsto hs b c
    hl ha γ hγ hφ hc hxx hx₀ hx₁ hu₀).2
  have ht₀ := (D.correctedMatrixPrincipalLogTrace_inclusive_relative_count_tendsto hs b c
    hl ha 0 (by norm_num) hφ hc hxx hx₀ hx₁ hu₀).2
  have ht := htγ.sub ht₀
  simp_rw [← Complex.sub_im,← mul_sub] at ht
  apply le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht.abs)
  have hsmall : ∀ᶠ η : ℝ in 𝓝 (0:ℝ),η < u₀ := gt_mem_nhds hu₀
  filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := (0:ℝ))] with η hηu hη
  exact D.correctedMatrixPrincipalLogTrace_gamma_finiteHeight_kernel_bound hs b c
    hl ha γ hγ hφ hC hH hb hHbound hxx hx₀ hx₁ hu₀ huHeight hη hηu.le hφ₀ hφ₁

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## The original matrix gamma-change bound has a finite right side

The two Frobenius L² kernel envelopes at gamma zero and one
bound the affine kernel on every allowed Cauchy circle.
They prove finiteness without replacing the displayed kernel mass.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal ContDiff Matrix.Norms.Frobenius
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include hs b c in
lemma weightedMatrixKernel_unitGamma_toReal_le {l : ℝ} (hl : 0 < l)
    {γ z : ℂ} (hγ : ‖γ‖ ≤ 1) :
    (D.weightedMatrixKernel Ω l γ z).toReal ≤
      8*((D.weightedMatrixKernel Ω l 0 z).toReal+
        (D.weightedMatrixKernel Ω l 1 z).toReal) := by
  let v := D.weightedMatrixKernelL2 hs b c hl 0 z
  let w := D.weightedMatrixKernelL2 hs b c hl 1 z
  have he : D.weightedMatrixKernelL2 hs b c hl γ z=v+γ • (w-v) :=
    D.weightedMatrixKernelL2_affine hs b c hl γ z
  have hn : ‖D.weightedMatrixKernelL2 hs b c hl γ z‖ ≤ 2*‖v‖+‖w‖ := by
    rw [he]
    calc
      _ ≤ ‖v‖+‖γ • (w-v)‖ := norm_add_le _ _
      _ = ‖v‖+‖γ‖*‖w-v‖ := by rw [norm_smul]
      _ ≤ ‖v‖+1*(‖w‖+‖v‖) :=
        add_le_add_right (mul_le_mul hγ (norm_sub_le w v) (norm_nonneg _) (by norm_num)) _
      _ = _ := by ring
  have hn2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [← D.weightedMatrixKernelL2_sq_norm hs b c hl γ z,
    ← D.weightedMatrixKernelL2_sq_norm hs b c hl 0 z,
    ← D.weightedMatrixKernelL2_sq_norm hs b c hl 1 z]
  change ‖D.weightedMatrixKernelL2 hs b c hl γ z‖^2 ≤ 8*(‖v‖^2+‖w‖^2)
  nlinarith only [hn2,sq_nonneg (2*‖v‖-‖w‖),sq_nonneg ‖w‖]

include hs b c in
lemma matrixGammaCircleKernel_path_continuous {l : ℝ} (hl : 0 < l)
    (γ : ℝ) (z : ℂ) :
    Continuous (fun s : ℝ => ∫ θ in (0:ℝ)..2*Real.pi,
      (D.weightedMatrixKernel Ω l
        (circleMap ((s*γ:ℝ):ℂ) (D.gammaDiskRadius z/2) θ) z).toReal) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (D.weightedMatrixKernel_toReal_gamma_continuous hs b c hl z).comp (by
    change Continuous (fun p : ℝ × ℝ =>
      circleMap ((p.1*γ:ℝ):ℂ) (D.gammaDiskRadius z/2) p.2)
    unfold circleMap
    fun_prop)

include hs b c in
set_option maxHeartbeats 1200000 in
lemma matrixGammaCircleKernel_compact_slice_uniform_bound {l : ℝ} (hl : 0 < l)
    (γ x₀ x₁ u₀ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    (hx₀ : -(1/1000:ℝ) < x₀) (hx₁ : x₁ < (1/1000:ℝ))
    (hu₀ : 0 < u₀) (huHeight : u₀ < primaryStripHeight n) :
    ∃ B : ℝ,0 ≤ B ∧ ∀ x ∈ Icc x₀ x₁,∀ u ∈ Ioc (0:ℝ) u₀,
      D.matrixGammaCircleKernelIntegral Ω l γ ((x:ℂ)+u*Complex.I) ≤ B := by
  obtain ⟨M₀,hM₀,hb₀⟩ := D.weightedMatrixKernel_compact_slice_uniform_finite hs
    hl 0 x₀ x₁ u₀ hx₀ hx₁ hu₀ huHeight
  obtain ⟨M₁,hM₁,hb₁⟩ := D.weightedMatrixKernel_compact_slice_uniform_finite hs
    hl 1 x₀ x₁ u₀ hx₀ hx₁ hu₀ huHeight
  let A : ℝ := 8*(M₀.toReal+M₁.toReal)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨2*Real.pi*A,mul_nonneg Real.two_pi_pos.le hA,?_⟩
  intro x hx u hu
  let z : ℂ := (x:ℂ)+u*Complex.I
  have hz : z ∈ primaryStrip n :=
    ⟨by simpa [z] using abs_lt.mpr ⟨hx₀.trans_le hx.1,hx.2.trans_lt hx₁⟩,
      by simpa [z,abs_of_pos hu.1] using hu.2.trans_lt huHeight⟩
  have him : 0 < z.im := by simpa [z] using hu.1
  have hr : 0 < D.gammaDiskRadius z/2 := div_pos (D.gammaDiskRadius_pos him) (by norm_num)
  have hkernel (s θ : ℝ) (hs' : s ∈ Icc (0:ℝ) 1) :
      (D.weightedMatrixKernel Ω l
        (circleMap ((s*γ:ℝ):ℂ) (D.gammaDiskRadius z/2) θ) z).toReal ≤ A := by
    have hdisk : ‖circleMap ((s*γ:ℝ):ℂ) (D.gammaDiskRadius z/2) θ-((s*γ:ℝ):ℂ)‖ ≤
        D.gammaDiskRadius z := by
      rw [mem_sphere_iff_norm.mp (circleMap_mem_sphere _ hr.le θ)]
      linarith [D.gammaDiskRadius_pos him]
    have hunit := D.gamma_norm_le_one hl (s*γ) (gamma_segment_small hl hγ hs') hz him.le hdisk
    exact (D.weightedMatrixKernel_unitGamma_toReal_le hs b c hl hunit).trans
      (mul_le_mul_of_nonneg_left
        (add_le_add (ENNReal.toReal_mono hM₀.ne (hb₀ x hx u hu))
          (ENNReal.toReal_mono hM₁.ne (hb₁ x hx u hu))) (by norm_num))
  have hcircle (s : ℝ) (hs' : s ∈ Icc (0:ℝ) 1) :
      (∫ θ in (0:ℝ)..2*Real.pi,(D.weightedMatrixKernel Ω l
        (circleMap ((s*γ:ℝ):ℂ) (D.gammaDiskRadius z/2) θ) z).toReal) ≤ 2*Real.pi*A := by
    have hi := intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (D.weightedMatrixKernel_circle_intervalIntegrable hs b c hl z _ _) intervalIntegrable_const
        (fun θ _ => hkernel s θ hs')
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using hi
  have hi := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
    ((D.matrixGammaCircleKernel_path_continuous hs b c hl γ z).intervalIntegrable (μ := volume) _ _)
    (intervalIntegrable_const (μ := volume)) (fun s hs' => hcircle s hs')
  simpa only [matrixGammaCircleKernelIntegral,z,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,one_mul] using hi

include hs b c in
theorem matrixGammaAveragingKernelMass_lt_top {l : ℝ} (hl : 0 < l)
    (γ x₀ x₁ u₀ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    (hx₀ : -(1/1000:ℝ) < x₀) (hx₁ : x₁ < (1/1000:ℝ))
    (hu₀ : 0 < u₀) (huHeight : u₀ < primaryStripHeight n) :
    D.matrixGammaAveragingKernelMass Ω l γ x₀ x₁ u₀ < ⊤ := by
  obtain ⟨B,hB,hb⟩ := D.matrixGammaCircleKernel_compact_slice_uniform_bound hs b c
    hl γ x₀ x₁ u₀ hγ hx₀ hx₁ hu₀ huHeight
  have he : D.matrixGammaAveragingKernelMass Ω l γ x₀ x₁ u₀ ≤
      ∫⁻ x in Ioc x₀ x₁,∫⁻ u in Ioc (0:ℝ) u₀,ENNReal.ofReal u₀*ENNReal.ofReal B := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact mul_le_mul (ENNReal.ofReal_le_ofReal hu.2)
      (ENNReal.ofReal_le_ofReal (hb x ⟨hx.1.le,hx.2⟩ u hu)) (by positivity) (by positivity)
  refine he.trans_lt ?_
  simp only [lintegral_const]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    (measure_lt_top (volume.restrict (Ioc (0:ℝ) u₀)) univ))
    (measure_lt_top (volume.restrict (Ioc x₀ x₁)) univ)

include hs b c in
set_option maxHeartbeats 1400000 in
theorem inclusive_matrix_relative_count_gamma_change_real_kernel_bound {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ C H : ℝ,0 ≤ C ∧ 0 ≤ H ∧ ∀ (l a γ x₀ x₁ u₀ : ℝ)
      (hl : 0 < l) (_ha : 0 < a) (_hγ : |γ| * (1+4/l) ≤ 1/2),
      x₀ ≤ x₁ → -(1/1000:ℝ) < x₀ → x₁ < (1/1000:ℝ) →
      0 < u₀ → u₀ < primaryStripHeight n → x₀ ∉ tsupport φ → x₁ ∉ tsupport φ →
      |Real.pi*(
        (∫ x in Icc x₀ x₁,φ x*
          ((compactInclusiveCount (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ)-
            realVolume Ω*(∫ ξ,if a ≤ (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re
              then (1:ℝ) else 0 ∂angularFrequencyMeasure d)))-
        (∫ x in Icc x₀ x₁,φ x*
          ((compactInclusiveCount (D.correctedMatrixCompression hs hl 0 (x:ℂ)) a:ℝ)-
            realVolume Ω*(∫ ξ,if a ≤ (D.correctedRaw l 0 (x:ℂ) ξ).re
              then (1:ℝ) else 0 ∂angularFrequencyMeasure d))))| ≤
        |γ| * D.gammaAveragingFactor a u₀ C H*
          (D.matrixGammaAveragingKernelMass Ω l γ x₀ x₁ u₀).toReal := by
  obtain ⟨C,H,hC,hH,hbound⟩ :=
    D.inclusive_matrix_relative_count_gamma_change_kernel_bound hs b c hφ hc
  refine ⟨C,H,hC,hH,?_⟩
  intro l a γ x₀ x₁ u₀ hl ha hγ hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁
  have hi := hbound l a γ x₀ x₁ u₀ hl ha hγ hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁
  have hm := D.matrixGammaAveragingKernelMass_lt_top hs b c hl γ x₀ x₁ u₀
    hγ hx₀ hx₁ hu₀ huHeight
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm.ne) hi
  rw [ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg γ)
      (D.gammaAveragingFactor_nonneg a u₀ hC hH ha))] at ht
  exact ht

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Spectral-level displacement of the original matrix log

The correction level and multiplier stay fixed. The proved actual
relative resolvent derivative is bounded on a positive spectral half-line.
The mean value inequality retains the distance between the two levels.
No count estimate or scalar domain compression is assumed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal ContDiff
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)

def matrixLevelAveragingFactor (δ u₀ C H : ℝ) : ℝ :=
  (4*(1+2*(8*Real.exp 8)))*
    (4800*(Real.exp 8)^2/profileSlope D.t)^3*
    (δ⁻¹^3+δ⁻¹^4)*(C+192*C*H/u₀^6)

lemma matrixLevelAveragingFactor_nonneg (δ u₀ : ℝ) {C H : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hδ : 0 < δ) :
    0 ≤ D.matrixLevelAveragingFactor δ u₀ C H := by
  unfold matrixLevelAveragingFactor
  have := profileSlope_pos D.t
  positivity

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
set_option maxHeartbeats 800000 in
theorem correctedMatrixPrincipalLogTrace_level_change_bound {l δ a a' : ℝ}
    (hl : 0 < l) (hδ : 0 < δ) (ha : δ ≤ a) (ha' : δ ≤ a')
    (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l) ≤ 1/2) {γ z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0 < z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖ ≤ D.gammaDiskRadius z) :
    ‖D.correctedMatrixPrincipalLogTrace hs b hl γ a' z-
      D.correctedMatrixPrincipalLogTrace hs b hl γ a z‖ ≤
      |a'-a| * ((4*(1+2*(8*Real.exp 8)))*(D.gammaDiskSector z)⁻¹^3*
        (δ⁻¹^3+δ⁻¹^4)*(D.weightedMatrixKernel Ω l γ z).toReal) := by
  let G (s : ℝ) := D.correctedMatrixPrincipalLogTrace hs b hl γ s z
  let B := (4*(1+2*(8*Real.exp 8)))*(D.gammaDiskSector z)⁻¹^3*
    (δ⁻¹^3+δ⁻¹^4)*(D.weightedMatrixKernel Ω l γ z).toReal
  have hd (s : ℝ) (hs' : s ∈ Ici δ) : DifferentiableAt ℝ G s :=
    (D.correctedMatrixPrincipalLogTrace_level_hasDerivAt hs b c hl
      (hδ.trans_le hs') γ₀ hγ₀ hz hu hγ).differentiableAt
  have hb (s : ℝ) (hs' : s ∈ Ici δ) : ‖deriv G s‖ ≤ B := by
    have hinv : s⁻¹ ≤ δ⁻¹ := (inv_le_inv₀ (hδ.trans_le hs') hδ).mpr hs'
    have hpow := add_le_add (pow_le_pow_left₀ (inv_nonneg.mpr (hδ.trans_le hs').le) hinv 3)
      (pow_le_pow_left₀ (inv_nonneg.mpr (hδ.trans_le hs').le) hinv 4)
    have hh := D.correctedMatrixPrincipalLogTrace_level_derivative_bound hs b c hl
      (hδ.trans_le hs') γ₀ hγ₀ hz hu hγ
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by
        have := D.gammaDiskSector_pos hu
        positivity)) ENNReal.toReal_nonneg)
  have hi := (convex_Ici δ).norm_image_sub_le_of_norm_deriv_le hd hb ha ha'
  simpa only [G,B,Real.norm_eq_abs,mul_comm] using hi

include c in
set_option maxHeartbeats 800000 in
lemma matrixLevelGreenTrace_norm_le_kernel {l δ a a' : ℝ}
    (hl : 0 < l) (hδ : 0 < δ) (ha : δ ≤ a) (ha' : δ ≤ a')
    (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {C H : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hb : ∀ k ≤ 6,∀ x,|iteratedDeriv k φ x| ≤ C)
    (hHbound : ∀ x,|deriv (densityVerticalBump : ℝ → ℝ) x| ≤ H)
    {u₀ : ℝ} (hu₀ : 0 < u₀) (hu₁ : u₀ ≤ 1)
    {z : ℂ} (hz : z ∈ primaryStrip n) (hu : 0 < z.im) (hheight : z.im ≤ u₀) :
    ‖(D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a' z-
      D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a z)*
        greenDerivative (averagingDensityExtension densityVerticalBump φ u₀) z‖ ≤
      |a'-a| * D.matrixLevelAveragingFactor δ u₀ C H*z.im^2*
        (D.weightedMatrixKernel Ω l (γ:ℂ) z).toReal := by
  have hdisk : ‖(γ:ℂ)-(γ:ℂ)‖ ≤ D.gammaDiskRadius z :=
    by simpa using (D.gammaDiskRadius_pos hu).le
  have hg := D.correctedMatrixPrincipalLogTrace_level_change_bound hs b c
    hl hδ ha ha' γ hγ hz hu hdisk
  have hΦ := averagingDensityExtension_bound hφ hC hH hb hHbound hu₀ hu₁ ⟨hu.le,hheight⟩
  have hB : 0 ≤ |a'-a| * ((4*(1+2*(8*Real.exp 8)))*(D.gammaDiskSector z)⁻¹^3*
      (δ⁻¹^3+δ⁻¹^4)*(D.weightedMatrixKernel Ω l (γ:ℂ) z).toReal) := by
    have := D.gammaDiskSector_pos hu
    positivity
  rw [norm_mul]
  refine (mul_le_mul hg hΦ (norm_nonneg _) hB).trans_eq ?_
  unfold matrixLevelAveragingFactor gammaDiskSector sectorScale
  field_simp;
   ring

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Inclusive matrix counts at two levels of the same operator

The two matrix log boundary limits are consumed separately.
Cauchy--Green and the spectral derivative give a linear level displacement.
The Fourier kernel mass is proved finite before taking its real value.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter Complex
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
theorem correctedMatrixPrincipalLogTrace_level_cauchyGreen {l a a' : ℝ}
    (hl : 0 < l) (ha : 0 < a) (ha' : 0 < a')
    (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {x₀ x₁ u₀ η : ℝ} (hxx : x₀ ≤ x₁)
    (hx₀ : -(1/1000:ℝ) < x₀) (hx₁ : x₁ < (1/1000:ℝ))
    (hu₀ : 0 < u₀) (huHeight : u₀ < primaryStripHeight n)
    (hη : 0 < η) (hηu : η ≤ u₀) (hφ₀ : x₀ ∉ tsupport φ) (hφ₁ : x₁ ∉ tsupport φ) :
    (∫ x in x₀..x₁,averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+η*Complex.I)*
        D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a' ((x:ℂ)+η*Complex.I))-
      (∫ x in x₀..x₁,averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+η*Complex.I)*
        D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+η*Complex.I))=
      ∫ x in x₀..x₁,∫ u in η..u₀,
        (D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a' ((x:ℂ)+u*Complex.I)-
          D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I))*
            greenDerivative (averagingDensityExtension densityVerticalBump φ u₀)
              ((x:ℂ)+u*Complex.I) := by
  have hrect : Icc x₀ x₁ ×ℂ Icc η u₀ ⊆ primaryUpperStrip n := by
    intro z hz
    rcases mem_reProdIm.mp hz with ⟨hx,hy⟩
    have him : 0 < z.im := hη.trans_le hy.1
    exact ⟨⟨abs_lt.mpr ⟨hx₀.trans_le hx.1,hx.2.trans_lt hx₁⟩,
      by rw [abs_of_pos him]; exact hy.2.trans_lt huHeight⟩,him⟩
  have hGa' := D.correctedMatrixPrincipalLogTrace_upper_holomorphic hs b c hl ha' γ hγ
  have hGa := D.correctedMatrixPrincipalLogTrace_upper_holomorphic hs b c hl ha γ hγ
  have hbottom (s : ℝ) (hs' : 0 < s) :
      IntervalIntegrable (fun x : ℝ =>
        averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+η*Complex.I)*
          D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) s ((x:ℂ)+η*Complex.I))
        volume x₀ x₁ := by
    have hcoord : Continuous (fun x : ℝ => (x:ℂ)+η*Complex.I) := by fun_prop
    have hmaps : MapsTo (fun x : ℝ => (x:ℂ)+η*Complex.I) (Icc x₀ x₁)
        (primaryUpperStrip n) := fun x hx => hrect (mem_reProdIm.mpr
          ⟨by simpa using hx,by simpa using (show η ∈ Icc η u₀ from ⟨le_rfl,hηu⟩)⟩)
    have hc := ((averagingDensityExtension_contDiff densityVerticalBump.contDiff hφ u₀).continuous.comp
      hcoord).continuousOn.mul
        ((D.correctedMatrixPrincipalLogTrace_upper_holomorphic hs b c hl hs' γ hγ).continuousOn.comp
          hcoord.continuousOn hmaps)
    exact hc.intervalIntegrable_of_Icc hxx
  have he := averagingDensity_cauchyGreen hφ hxx hu₀ hη hηu hφ₀ hφ₁
    (fun z => D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a' z-
      D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a z)
    ((hGa'.continuousOn.sub hGa.continuousOn).mono hrect)
    (fun z hz => (D.correctedMatrixPrincipalLogTrace_upper_differentiableAt hs b c hl ha' γ hγ
      (hrect (mem_reProdIm.mpr
        ⟨⟨hz.1.1.le,hz.1.2.le⟩,⟨hz.2.1.le,hz.2.2.le⟩⟩))).sub
      (D.correctedMatrixPrincipalLogTrace_upper_differentiableAt hs b c hl ha γ hγ
        (hrect (mem_reProdIm.mpr
          ⟨⟨hz.1.1.le,hz.1.2.le⟩,⟨hz.2.1.le,hz.2.2.le⟩⟩))))
  simp_rw [mul_sub] at he
  rwa [intervalIntegral.integral_sub (hbottom a' ha') (hbottom a ha)] at he

include c in
set_option maxHeartbeats 1400000 in
theorem correctedMatrixPrincipalLogTrace_level_finiteHeight_kernel_bound {l δ a a' : ℝ}
    (hl : 0 < l) (hδ : 0 < δ) (ha : δ ≤ a) (ha' : δ ≤ a')
    (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {C H : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hb : ∀ k ≤ 6,∀ x,|iteratedDeriv k φ x| ≤ C)
    (hHbound : ∀ x,|deriv (densityVerticalBump : ℝ → ℝ) x| ≤ H)
    {x₀ x₁ u₀ η : ℝ} (hxx : x₀ ≤ x₁)
    (hx₀ : -(1/1000:ℝ) < x₀) (hx₁ : x₁ < (1/1000:ℝ))
    (hu₀ : 0 < u₀) (huHeight : u₀ < primaryStripHeight n)
    (hη : 0 < η) (hηu : η ≤ u₀) (hφ₀ : x₀ ∉ tsupport φ) (hφ₁ : x₁ ∉ tsupport φ) :
    ENNReal.ofReal (|(
      (∫ x in Icc x₀ x₁,averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+η*Complex.I)*
        D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a' ((x:ℂ)+η*Complex.I))-
      (∫ x in Icc x₀ x₁,averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+η*Complex.I)*
        D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+η*Complex.I))).im|) ≤
      ENNReal.ofReal (|a'-a| * D.matrixLevelAveragingFactor δ u₀ C H)*
        D.matrixAveragingKernelMass Ω l γ x₀ x₁ u₀ := by
  let F (x u : ℝ) : ℂ :=
    (D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a' ((x:ℂ)+u*Complex.I)-
      D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I))*
        greenDerivative (averagingDensityExtension densityVerticalBump φ u₀) ((x:ℂ)+u*Complex.I)
  have hCG := D.correctedMatrixPrincipalLogTrace_level_cauchyGreen hs b c
    hl (hδ.trans_le ha) (hδ.trans_le ha') γ hγ hφ
    hxx hx₀ hx₁ hu₀ huHeight hη hηu hφ₀ hφ₁
  simp_rw [intervalIntegral.integral_of_le hxx,← integral_Icc_eq_integral_Ioc] at hCG
  have he : (
      (∫ x in Icc x₀ x₁,averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+η*Complex.I)*
        D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a' ((x:ℂ)+η*Complex.I))-
      (∫ x in Icc x₀ x₁,averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+η*Complex.I)*
        D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+η*Complex.I)))=
      ∫ x in Ioc x₀ x₁,∫ u in Ioc η u₀,F x u := by
    rw [hCG,integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => intervalIntegral.integral_of_le hηu
  rw [he]
  calc
    _ ≤ ‖∫ x in Ioc x₀ x₁,∫ u in Ioc η u₀,F x u‖ₑ := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (Complex.abs_im_le_norm _)
    _ ≤ ∫⁻ x in Ioc x₀ x₁,‖∫ u in Ioc η u₀,F x u‖ₑ :=
      eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ x in Ioc x₀ x₁,∫⁻ u in Ioc η u₀,‖F x u‖ₑ :=
      lintegral_mono fun _ => eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ x in Ioc x₀ x₁,∫⁻ u in Ioc η u₀,
        ENNReal.ofReal (|a'-a| * D.matrixLevelAveragingFactor δ u₀ C H)*
          (ENNReal.ofReal (u^2)*D.weightedMatrixKernel Ω l (γ:ℂ) ((x:ℂ)+u*Complex.I)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hup : 0 < u := hη.trans hu.1
      have hz : (x:ℂ)+u*Complex.I ∈ primaryStrip n :=
        ⟨by simpa using abs_lt.mpr ⟨hx₀.trans hx.1,hx.2.trans_lt hx₁⟩,
          by simpa [abs_of_pos hup] using hu.2.trans_lt huHeight⟩
      have hnorm := D.matrixLevelGreenTrace_norm_le_kernel hs b c
        hl hδ ha ha' γ hγ hφ hC hH hb hHbound
        hu₀ (huHeight.le.trans (primaryStripHeight_le_one n)) hz
        (by simpa using hup) (by simpa using hu.2)
      change ‖F x u‖ ≤ _ at hnorm
      rw [← ofReal_norm]
      have hi := ENNReal.ofReal_le_ofReal hnorm
      have hfac : 0 ≤ |a'-a| * D.matrixLevelAveragingFactor δ u₀ C H :=
        mul_nonneg (abs_nonneg _) (D.matrixLevelAveragingFactor_nonneg δ u₀ hC hH hδ)
      simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
        Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add,
        ] at hi
      rw [ENNReal.ofReal_mul (mul_nonneg hfac (sq_nonneg u)),ENNReal.ofReal_mul hfac,
        ENNReal.ofReal_toReal (D.weightedMatrixKernel_lt_top hs b c hl (γ:ℂ) _).ne] at hi
      simpa only [mul_assoc] using hi
    _ = ENNReal.ofReal (|a'-a| * D.matrixLevelAveragingFactor δ u₀ C H)*
        (∫⁻ x in Ioc x₀ x₁,∫⁻ u in Ioc η u₀,
          ENNReal.ofReal (u^2)*D.weightedMatrixKernel Ω l (γ:ℂ) ((x:ℂ)+u*Complex.I)) := by
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := mul_le_mul_right (lintegral_mono fun _ =>
      lintegral_mono_set (Ioc_subset_Ioc_left hη.le)) _

include b c in
set_option maxHeartbeats 1400000 in
theorem inclusive_matrix_relative_count_level_change_kernel_bound {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ C H : ℝ,0 ≤ C ∧ 0 ≤ H ∧ ∀ (l δ a a' γ x₀ x₁ u₀ : ℝ)
      (hl : 0 < l) (_hδ : 0 < δ) (_ha : δ ≤ a) (_ha' : δ ≤ a')
      (_hγ : |γ| * (1+4/l) ≤ 1/2),
      x₀ ≤ x₁ → -(1/1000:ℝ) < x₀ → x₁ < (1/1000:ℝ) →
      0 < u₀ → u₀ < primaryStripHeight n → x₀ ∉ tsupport φ → x₁ ∉ tsupport φ →
      ENNReal.ofReal (|Real.pi*(
        (∫ x in Icc x₀ x₁,φ x*
          ((compactInclusiveCount (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) a':ℝ)-
            realVolume Ω*(∫ ξ,if a' ≤ (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re
              then (1:ℝ) else 0 ∂angularFrequencyMeasure d)))-
        (∫ x in Icc x₀ x₁,φ x*
          ((compactInclusiveCount (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ)-
            realVolume Ω*(∫ ξ,if a ≤ (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re
              then (1:ℝ) else 0 ∂angularFrequencyMeasure d))))|) ≤
        ENNReal.ofReal (|a'-a| * D.matrixLevelAveragingFactor δ u₀ C H)*
          D.matrixAveragingKernelMass Ω l γ x₀ x₁ u₀ := by
  obtain ⟨C,hC,hb⟩ := density_derivatives_bounded hφ hc
  obtain ⟨H,hH,hHbound⟩ := densityVerticalBump_derivative_bounded
  refine ⟨C,H,hC,hH,?_⟩
  intro l δ a a' γ x₀ x₁ u₀ hl hδ ha ha' hγ hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁
  have hta' := (D.correctedMatrixPrincipalLogTrace_inclusive_relative_count_tendsto hs b c
    hl (hδ.trans_le ha') γ hγ hφ hc hxx hx₀ hx₁ hu₀).2
  have hta := (D.correctedMatrixPrincipalLogTrace_inclusive_relative_count_tendsto hs b c
    hl (hδ.trans_le ha) γ hγ hφ hc hxx hx₀ hx₁ hu₀).2
  have ht := hta'.sub hta
  simp_rw [← Complex.sub_im,← mul_sub] at ht
  apply le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht.abs)
  have hsmall : ∀ᶠ η : ℝ in 𝓝 (0:ℝ),η < u₀ := gt_mem_nhds hu₀
  filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := (0:ℝ))] with η hηu hη
  exact D.correctedMatrixPrincipalLogTrace_level_finiteHeight_kernel_bound hs b c
    hl hδ ha ha' γ hγ hφ hC hH hb hHbound
    hxx hx₀ hx₁ hu₀ huHeight hη hηu.le hφ₀ hφ₁

include hs b c in
set_option maxHeartbeats 1200000 in
theorem inclusive_matrix_relative_count_level_change_real_kernel_bound {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ C H : ℝ,0 ≤ C ∧ 0 ≤ H ∧ ∀ (l δ a a' γ x₀ x₁ u₀ : ℝ)
      (hl : 0 < l) (_hδ : 0 < δ) (_ha : δ ≤ a) (_ha' : δ ≤ a')
      (_hγ : |γ| * (1+4/l) ≤ 1/2),
      x₀ ≤ x₁ → -(1/1000:ℝ) < x₀ → x₁ < (1/1000:ℝ) →
      0 < u₀ → u₀ < primaryStripHeight n → x₀ ∉ tsupport φ → x₁ ∉ tsupport φ →
      |Real.pi*(
        (∫ x in Icc x₀ x₁,φ x*
          ((compactInclusiveCount (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) a':ℝ)-
            realVolume Ω*(∫ ξ,if a' ≤ (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re
              then (1:ℝ) else 0 ∂angularFrequencyMeasure d)))-
        (∫ x in Icc x₀ x₁,φ x*
          ((compactInclusiveCount (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ)-
            realVolume Ω*(∫ ξ,if a ≤ (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re
              then (1:ℝ) else 0 ∂angularFrequencyMeasure d))))| ≤
        |a'-a| * D.matrixLevelAveragingFactor δ u₀ C H*
          (D.matrixAveragingKernelMass Ω l γ x₀ x₁ u₀).toReal := by
  obtain ⟨C,H,hC,hH,hbound⟩ :=
    D.inclusive_matrix_relative_count_level_change_kernel_bound hs b c hφ hc
  refine ⟨C,H,hC,hH,?_⟩
  intro l δ a a' γ x₀ x₁ u₀ hl hδ ha ha' hγ hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁
  have hi := hbound l δ a a' γ x₀ x₁ u₀ hl hδ ha ha' hγ hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁
  have hm := D.matrixAveragingKernelMass_lt_top hs hl γ x₀ x₁ u₀ hx₀ hx₁ hu₀ huHeight
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm).ne hi
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _)
      (D.matrixLevelAveragingFactor_nonneg δ u₀ hC hH hδ))] using ht

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Matrix inclusive bounds with explicit density constants

The complete matrix inclusive boundary and the finite kernel
are retained. Density derivative constants are chosen before all
frozen y translations, correction, level and slice parameters.
These are main-band estimates; no final Dirichlet count is asserted.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal ContDiff
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include hs b c in
set_option maxHeartbeats 1600000 in
theorem inclusive_matrix_relative_count_cauchyGreen_kernel_bound_of_density {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {C H : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hb : ∀ k ≤ 6,∀ x,|iteratedDeriv k φ x| ≤ C)
    (hHbound : ∀ x,|deriv (densityVerticalBump : ℝ → ℝ) x| ≤ H) :
    ∀ (l a γ x₀ x₁ u₀ : ℝ)
      (hl : 0 < l) (_ha : 0 < a) (_hγ : |γ| * (1+4/l) ≤ 1/2),
      x₀ ≤ x₁ → -(1/1000:ℝ) < x₀ → x₁ < (1/1000:ℝ) →
      0 < u₀ → u₀ < primaryStripHeight n → x₀ ∉ tsupport φ → x₁ ∉ tsupport φ →
      ENNReal.ofReal (|Real.pi*(∫ x in Icc x₀ x₁,φ x*
        ((compactInclusiveCount (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ)-
          realVolume Ω*(∫ ξ,if a ≤ (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re
            then (1:ℝ) else 0 ∂angularFrequencyMeasure d)))|) ≤
        ENNReal.ofReal (D.primaryAveragingFactor a u₀ C H)*
          D.matrixAveragingKernelMass Ω l γ x₀ x₁ u₀ := by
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

include hs b c in
set_option maxHeartbeats 1600000 in
theorem inclusive_matrix_relative_count_cauchyGreen_real_kernel_bound_of_density {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {C H : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hb : ∀ k ≤ 6,∀ x,|iteratedDeriv k φ x| ≤ C)
    (hHbound : ∀ x,|deriv (densityVerticalBump : ℝ → ℝ) x| ≤ H) :
    ∀ (l a γ x₀ x₁ u₀ : ℝ)
      (hl : 0 < l) (_ha : 0 < a) (_hγ : |γ| * (1+4/l) ≤ 1/2),
      x₀ ≤ x₁ → -(1/1000:ℝ) < x₀ → x₁ < (1/1000:ℝ) →
      0 < u₀ → u₀ < primaryStripHeight n → x₀ ∉ tsupport φ → x₁ ∉ tsupport φ →
      |Real.pi*(∫ x in Icc x₀ x₁,φ x*
        ((compactInclusiveCount (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ)-
          realVolume Ω*(∫ ξ,if a ≤ (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re
            then (1:ℝ) else 0 ∂angularFrequencyMeasure d)))| ≤
        D.primaryAveragingFactor a u₀ C H*
          (D.matrixAveragingKernelMass Ω l γ x₀ x₁ u₀).toReal := by
  have hbound :=
    D.inclusive_matrix_relative_count_cauchyGreen_kernel_bound_of_density hs b c hφ hc hC hH hb hHbound
  intro l a γ x₀ x₁ u₀ hl ha hγ hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁
  have hi := hbound l a γ x₀ x₁ u₀ hl ha hγ hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁
  have hm := D.matrixAveragingKernelMass_lt_top hs hl γ x₀ x₁ u₀ hx₀ hx₁ hu₀ huHeight
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm).ne hi
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (D.primaryAveragingFactor_nonneg a u₀ hC hH ha)] using ht

include hs b c in
set_option maxHeartbeats 1600000 in
theorem inclusive_matrix_relative_count_gamma_change_kernel_bound_of_density {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {C H : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hb : ∀ k ≤ 6,∀ x,|iteratedDeriv k φ x| ≤ C)
    (hHbound : ∀ x,|deriv (densityVerticalBump : ℝ → ℝ) x| ≤ H) :
    ∀ (l a γ x₀ x₁ u₀ : ℝ)
      (hl : 0 < l) (_ha : 0 < a) (_hγ : |γ| * (1+4/l) ≤ 1/2),
      x₀ ≤ x₁ → -(1/1000:ℝ) < x₀ → x₁ < (1/1000:ℝ) →
      0 < u₀ → u₀ < primaryStripHeight n → x₀ ∉ tsupport φ → x₁ ∉ tsupport φ →
      ENNReal.ofReal (|Real.pi*(
        (∫ x in Icc x₀ x₁,φ x*
          ((compactInclusiveCount (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ)-
            realVolume Ω*(∫ ξ,if a ≤ (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re
              then (1:ℝ) else 0 ∂angularFrequencyMeasure d)))-
        (∫ x in Icc x₀ x₁,φ x*
          ((compactInclusiveCount (D.correctedMatrixCompression hs hl 0 (x:ℂ)) a:ℝ)-
            realVolume Ω*(∫ ξ,if a ≤ (D.correctedRaw l 0 (x:ℂ) ξ).re
              then (1:ℝ) else 0 ∂angularFrequencyMeasure d))))|) ≤
        ENNReal.ofReal (|γ| * D.gammaAveragingFactor a u₀ C H)*
          D.matrixGammaAveragingKernelMass Ω l γ x₀ x₁ u₀ := by
  intro l a γ x₀ x₁ u₀ hl ha hγ hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁
  have htγ := (D.correctedMatrixPrincipalLogTrace_inclusive_relative_count_tendsto hs b c
    hl ha γ hγ hφ hc hxx hx₀ hx₁ hu₀).2
  have ht₀ := (D.correctedMatrixPrincipalLogTrace_inclusive_relative_count_tendsto hs b c
    hl ha 0 (by norm_num) hφ hc hxx hx₀ hx₁ hu₀).2
  have ht := htγ.sub ht₀
  simp_rw [← Complex.sub_im,← mul_sub] at ht
  apply le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht.abs)
  have hsmall : ∀ᶠ η : ℝ in 𝓝 (0:ℝ),η < u₀ := gt_mem_nhds hu₀
  filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := (0:ℝ))] with η hηu hη
  exact D.correctedMatrixPrincipalLogTrace_gamma_finiteHeight_kernel_bound hs b c
    hl ha γ hγ hφ hC hH hb hHbound hxx hx₀ hx₁ hu₀ huHeight hη hηu.le hφ₀ hφ₁

include hs b c in
set_option maxHeartbeats 1600000 in
theorem inclusive_matrix_relative_count_gamma_change_real_kernel_bound_of_density {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {C H : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hb : ∀ k ≤ 6,∀ x,|iteratedDeriv k φ x| ≤ C)
    (hHbound : ∀ x,|deriv (densityVerticalBump : ℝ → ℝ) x| ≤ H) :
    ∀ (l a γ x₀ x₁ u₀ : ℝ)
      (hl : 0 < l) (_ha : 0 < a) (_hγ : |γ| * (1+4/l) ≤ 1/2),
      x₀ ≤ x₁ → -(1/1000:ℝ) < x₀ → x₁ < (1/1000:ℝ) →
      0 < u₀ → u₀ < primaryStripHeight n → x₀ ∉ tsupport φ → x₁ ∉ tsupport φ →
      |Real.pi*(
        (∫ x in Icc x₀ x₁,φ x*
          ((compactInclusiveCount (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ)-
            realVolume Ω*(∫ ξ,if a ≤ (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re
              then (1:ℝ) else 0 ∂angularFrequencyMeasure d)))-
        (∫ x in Icc x₀ x₁,φ x*
          ((compactInclusiveCount (D.correctedMatrixCompression hs hl 0 (x:ℂ)) a:ℝ)-
            realVolume Ω*(∫ ξ,if a ≤ (D.correctedRaw l 0 (x:ℂ) ξ).re
              then (1:ℝ) else 0 ∂angularFrequencyMeasure d))))| ≤
        |γ| * D.gammaAveragingFactor a u₀ C H*
          (D.matrixGammaAveragingKernelMass Ω l γ x₀ x₁ u₀).toReal := by
  have hbound :=
    D.inclusive_matrix_relative_count_gamma_change_kernel_bound_of_density hs b c hφ hc hC hH hb hHbound
  intro l a γ x₀ x₁ u₀ hl ha hγ hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁
  have hi := hbound l a γ x₀ x₁ u₀ hl ha hγ hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁
  have hm := D.matrixGammaAveragingKernelMass_lt_top hs b c hl γ x₀ x₁ u₀
    hγ hx₀ hx₁ hu₀ huHeight
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm.ne) hi
  rw [ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg γ)
      (D.gammaAveragingFactor_nonneg a u₀ hC hH ha))] at ht
  exact ht

include hs b c in
set_option maxHeartbeats 1600000 in
theorem inclusive_matrix_relative_count_level_change_kernel_bound_of_density {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {C H : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hb : ∀ k ≤ 6,∀ x,|iteratedDeriv k φ x| ≤ C)
    (hHbound : ∀ x,|deriv (densityVerticalBump : ℝ → ℝ) x| ≤ H) :
    ∀ (l δ a a' γ x₀ x₁ u₀ : ℝ)
      (hl : 0 < l) (_hδ : 0 < δ) (_ha : δ ≤ a) (_ha' : δ ≤ a')
      (_hγ : |γ| * (1+4/l) ≤ 1/2),
      x₀ ≤ x₁ → -(1/1000:ℝ) < x₀ → x₁ < (1/1000:ℝ) →
      0 < u₀ → u₀ < primaryStripHeight n → x₀ ∉ tsupport φ → x₁ ∉ tsupport φ →
      ENNReal.ofReal (|Real.pi*(
        (∫ x in Icc x₀ x₁,φ x*
          ((compactInclusiveCount (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) a':ℝ)-
            realVolume Ω*(∫ ξ,if a' ≤ (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re
              then (1:ℝ) else 0 ∂angularFrequencyMeasure d)))-
        (∫ x in Icc x₀ x₁,φ x*
          ((compactInclusiveCount (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ)-
            realVolume Ω*(∫ ξ,if a ≤ (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re
              then (1:ℝ) else 0 ∂angularFrequencyMeasure d))))|) ≤
        ENNReal.ofReal (|a'-a| * D.matrixLevelAveragingFactor δ u₀ C H)*
          D.matrixAveragingKernelMass Ω l γ x₀ x₁ u₀ := by
  intro l δ a a' γ x₀ x₁ u₀ hl hδ ha ha' hγ hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁
  have hta' := (D.correctedMatrixPrincipalLogTrace_inclusive_relative_count_tendsto hs b c
    hl (hδ.trans_le ha') γ hγ hφ hc hxx hx₀ hx₁ hu₀).2
  have hta := (D.correctedMatrixPrincipalLogTrace_inclusive_relative_count_tendsto hs b c
    hl (hδ.trans_le ha) γ hγ hφ hc hxx hx₀ hx₁ hu₀).2
  have ht := hta'.sub hta
  simp_rw [← Complex.sub_im,← mul_sub] at ht
  apply le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht.abs)
  have hsmall : ∀ᶠ η : ℝ in 𝓝 (0:ℝ),η < u₀ := gt_mem_nhds hu₀
  filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := (0:ℝ))] with η hηu hη
  exact D.correctedMatrixPrincipalLogTrace_level_finiteHeight_kernel_bound hs b c
    hl hδ ha ha' γ hγ hφ hC hH hb hHbound
    hxx hx₀ hx₁ hu₀ huHeight hη hηu.le hφ₀ hφ₁

include hs b c in
set_option maxHeartbeats 1600000 in
theorem inclusive_matrix_relative_count_level_change_real_kernel_bound_of_density {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {C H : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hb : ∀ k ≤ 6,∀ x,|iteratedDeriv k φ x| ≤ C)
    (hHbound : ∀ x,|deriv (densityVerticalBump : ℝ → ℝ) x| ≤ H) :
    ∀ (l δ a a' γ x₀ x₁ u₀ : ℝ)
      (hl : 0 < l) (_hδ : 0 < δ) (_ha : δ ≤ a) (_ha' : δ ≤ a')
      (_hγ : |γ| * (1+4/l) ≤ 1/2),
      x₀ ≤ x₁ → -(1/1000:ℝ) < x₀ → x₁ < (1/1000:ℝ) →
      0 < u₀ → u₀ < primaryStripHeight n → x₀ ∉ tsupport φ → x₁ ∉ tsupport φ →
      |Real.pi*(
        (∫ x in Icc x₀ x₁,φ x*
          ((compactInclusiveCount (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) a':ℝ)-
            realVolume Ω*(∫ ξ,if a' ≤ (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re
              then (1:ℝ) else 0 ∂angularFrequencyMeasure d)))-
        (∫ x in Icc x₀ x₁,φ x*
          ((compactInclusiveCount (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ)-
            realVolume Ω*(∫ ξ,if a ≤ (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re
              then (1:ℝ) else 0 ∂angularFrequencyMeasure d))))| ≤
        |a'-a| * D.matrixLevelAveragingFactor δ u₀ C H*
          (D.matrixAveragingKernelMass Ω l γ x₀ x₁ u₀).toReal := by
  have hbound :=
    D.inclusive_matrix_relative_count_level_change_kernel_bound_of_density hs b c hφ hc hC hH hb hHbound
  intro l δ a a' γ x₀ x₁ u₀ hl hδ ha ha' hγ hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁
  have hi := hbound l δ a a' γ x₀ x₁ u₀ hl hδ ha ha' hγ hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁
  have hm := D.matrixAveragingKernelMass_lt_top hs hl γ x₀ x₁ u₀ hx₀ hx₁ hu₀ huHeight
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm).ne hi
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _)
      (D.matrixLevelAveragingFactor_nonneg δ u₀ hC hH hδ))] using ht

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Finite mask counts before Cauchy–Green averaging

The average below is the inclusive matrix count minus its classical
count. All masks use the same density constants and spectral parameters.
The finite kernel sum stays inside the two height integrals.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal ContDiff
set_option backward.isDefEq.respectTransparency false

/-- Superadditivity suffices here; no parameter measurability is assumed. -/
lemma finite_sum_lintegral_le {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (s : Finset ι) (f : ι → X → ℝ≥0∞) :
    (∑ i ∈ s,∫⁻ x,f i x ∂μ)≤∫⁻ x,∑ i ∈ s,f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add (le_refl _) ih).trans (le_lintegral_add _ _)

namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)

/-- The inclusive relative count, integrated against the real density. -/
def matrixRelativeCountAverage {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    {l : ℝ} (hl : 0<l) (φ : ℝ → ℝ) (a γ x₀ x₁ : ℝ) : ℝ :=
  ∫ x in Icc x₀ x₁,φ x*
    ((compactInclusiveCount (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ)-
      realVolume Ω*(∫ ξ,if a≤(D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re
        then (1:ℝ) else 0 ∂angularFrequencyMeasure d))

lemma withMask_primaryAveragingFactor (u : Ambient d → ℝ) (hu : Measurable u)
    (hb : ∀ ξ,|u ξ|≤1) (a u₀ C H : ℝ) :
    (D.withMask u hu hb).primaryAveragingFactor a u₀ C H=
      D.primaryAveragingFactor a u₀ C H := rfl

lemma withMask_gammaAveragingFactor (u : Ambient d → ℝ) (hu : Measurable u)
    (hb : ∀ ξ,|u ξ|≤1) (a u₀ C H : ℝ) :
    (D.withMask u hu hb).gammaAveragingFactor a u₀ C H=
      D.gammaAveragingFactor a u₀ C H := rfl

lemma withMask_matrixLevelAveragingFactor (u : Ambient d → ℝ) (hu : Measurable u)
    (hb : ∀ ξ,|u ξ|≤1) (δ u₀ C H : ℝ) :
    (D.withMask u hu hb).matrixLevelAveragingFactor δ u₀ C H=
      D.matrixLevelAveragingFactor δ u₀ C H := rfl

lemma withMask_matrixAveragingKernelMass_sum_le {ι : Type*} (s : Finset ι)
    (u : ι → Ambient d → ℝ) (hu : ∀ i,Measurable (u i))
    (hb : ∀ i ξ,|u i ξ|≤1) (Ω : Set (Ambient d)) (l γ x₀ x₁ u₀ : ℝ) :
    (∑ i ∈ s,(D.withMask (u i) (hu i) (hb i)).matrixAveragingKernelMass
      Ω l γ x₀ x₁ u₀)≤
      ∫⁻ x in Ioc x₀ x₁,∫⁻ v in Ioc (0:ℝ) u₀,ENNReal.ofReal (v^2)*
        (∑ i ∈ s,(D.withMask (u i) (hu i) (hb i)).weightedMatrixKernel
          Ω l (γ:ℂ) ((x:ℂ)+v*Complex.I)) := by
  unfold matrixAveragingKernelMass
  refine (finite_sum_lintegral_le _ s _).trans (lintegral_mono fun x => ?_)
  exact (finite_sum_lintegral_le _ s _).trans_eq (by
    simp only [Finset.mul_sum])

lemma withMask_matrixGammaAveragingKernelMass_sum_le {ι : Type*} (s : Finset ι)
    (u : ι → Ambient d → ℝ) (hu : ∀ i,Measurable (u i))
    (hb : ∀ i ξ,|u i ξ|≤1) (Ω : Set (Ambient d)) (l γ x₀ x₁ u₀ : ℝ) :
    (∑ i ∈ s,(D.withMask (u i) (hu i) (hb i)).matrixGammaAveragingKernelMass
      Ω l γ x₀ x₁ u₀)≤
      ∫⁻ x in Ioc x₀ x₁,∫⁻ v in Ioc (0:ℝ) u₀,ENNReal.ofReal v*
        ENNReal.ofReal (∑ i ∈ s,(D.withMask (u i) (hu i) (hb i)).matrixGammaCircleKernelIntegral
          Ω l γ ((x:ℂ)+v*Complex.I)) := by
  unfold matrixGammaAveragingKernelMass
  refine (finite_sum_lintegral_le _ s _).trans (lintegral_mono fun x => ?_)
  refine (finite_sum_lintegral_le _ s _).trans_eq ?_
  apply lintegral_congr
  intro v
  rw [← Finset.mul_sum,← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    (D.withMask (u i) (hu i) (hb i)).matrixGammaCircleKernelIntegral_nonneg _ _ _ _)]

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
  {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
  {C H : ℝ} (hC : 0≤C) (hH : 0≤H)
  (hderiv : ∀ k≤6,∀ x,|iteratedDeriv k φ x|≤C)
  (hvertical : ∀ x,|deriv (densityVerticalBump : ℝ → ℝ) x|≤H)
  {ν : Type*} (s : Finset ν) (u : ν → Ambient d → ℝ)
  (hu : ∀ i,Measurable (u i)) (hb : ∀ i ξ,|u i ξ|≤1)

include b c hφ hc hC hH hderiv hvertical in
set_option maxHeartbeats 1200000 in
theorem withMask_relative_count_sum_kernel_bound
    (l a γ x₀ x₁ u₀ : ℝ) (hl : 0<l) (ha : 0<a)
    (hγ : |γ| * (1+4/l)≤1/2) (hxx : x₀≤x₁)
    (hx₀ : -(1/1000:ℝ)<x₀) (hx₁ : x₁<(1/1000:ℝ))
    (hu₀ : 0<u₀) (huHeight : u₀<primaryStripHeight m)
    (hφ₀ : x₀∉tsupport φ) (hφ₁ : x₁∉tsupport φ) :
    (∑ i ∈ s,ENNReal.ofReal (|Real.pi*
      (D.withMask (u i) (hu i) (hb i)).matrixRelativeCountAverage hs hl φ a γ x₀ x₁|))≤
      ENNReal.ofReal (D.primaryAveragingFactor a u₀ C H)*
        (∑ i ∈ s,(D.withMask (u i) (hu i) (hb i)).matrixAveragingKernelMass
          Ω l γ x₀ x₁ u₀) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact (D.withMask (u i) (hu i) (hb i)).inclusive_matrix_relative_count_cauchyGreen_kernel_bound_of_density hs b c
      hφ hc hC hH hderiv hvertical l a γ x₀ x₁ u₀ hl ha hγ
        hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁

include b c hφ hc hC hH hderiv hvertical in
set_option maxHeartbeats 1200000 in
theorem withMask_relative_count_level_sum_kernel_bound
    (l δ a a' γ x₀ x₁ u₀ : ℝ) (hl : 0<l) (hδ : 0<δ)
    (ha : δ≤a) (ha' : δ≤a') (hγ : |γ| * (1+4/l)≤1/2) (hxx : x₀≤x₁)
    (hx₀ : -(1/1000:ℝ)<x₀) (hx₁ : x₁<(1/1000:ℝ))
    (hu₀ : 0<u₀) (huHeight : u₀<primaryStripHeight m)
    (hφ₀ : x₀∉tsupport φ) (hφ₁ : x₁∉tsupport φ) :
    (∑ i ∈ s,ENNReal.ofReal (|Real.pi*(
      (D.withMask (u i) (hu i) (hb i)).matrixRelativeCountAverage hs hl φ a' γ x₀ x₁-
      (D.withMask (u i) (hu i) (hb i)).matrixRelativeCountAverage hs hl φ a γ x₀ x₁)|))≤
      ENNReal.ofReal (|a'-a| * D.matrixLevelAveragingFactor δ u₀ C H)*
        (∑ i ∈ s,(D.withMask (u i) (hu i) (hb i)).matrixAveragingKernelMass
          Ω l γ x₀ x₁ u₀) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact (D.withMask (u i) (hu i) (hb i)).inclusive_matrix_relative_count_level_change_kernel_bound_of_density hs b c
      hφ hc hC hH hderiv hvertical l δ a a' γ x₀ x₁ u₀ hl hδ ha ha' hγ
        hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁

include b c hφ hc hC hH hderiv hvertical in
set_option maxHeartbeats 1200000 in
theorem withMask_relative_count_gamma_sum_kernel_bound
    (l a γ x₀ x₁ u₀ : ℝ) (hl : 0<l) (ha : 0<a)
    (hγ : |γ| * (1+4/l)≤1/2) (hxx : x₀≤x₁)
    (hx₀ : -(1/1000:ℝ)<x₀) (hx₁ : x₁<(1/1000:ℝ))
    (hu₀ : 0<u₀) (huHeight : u₀<primaryStripHeight m)
    (hφ₀ : x₀∉tsupport φ) (hφ₁ : x₁∉tsupport φ) :
    (∑ i ∈ s,ENNReal.ofReal (|Real.pi*(
      (D.withMask (u i) (hu i) (hb i)).matrixRelativeCountAverage hs hl φ a γ x₀ x₁-
      (D.withMask (u i) (hu i) (hb i)).matrixRelativeCountAverage hs hl φ a 0 x₀ x₁)|))≤
      ENNReal.ofReal (|γ| * D.gammaAveragingFactor a u₀ C H)*
        (∑ i ∈ s,(D.withMask (u i) (hu i) (hb i)).matrixGammaAveragingKernelMass
          Ω l γ x₀ x₁ u₀) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact (D.withMask (u i) (hu i) (hb i)).inclusive_matrix_relative_count_gamma_change_kernel_bound_of_density hs b c
      hφ hc hC hH hderiv hvertical l a γ x₀ x₁ u₀ hl ha hγ
        hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁

end PrimaryProfileData
end HighDimPolya

end
end
