/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.Layers
public import HighDimPolya.Quantitative.Radial
public import HighDimPolya.Endpoint.TestTrace
import Mathlib.Tactic

/-! # Inclusion of the threshold for the dilated multipliers -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory

open Set Filter Metric
open scoped Classical ENNReal
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/-- Write c for the positive dilation factor 1 - t/p. -/
def scaledSymbol16 (d : ℕ) (c : ℝ) (ξ : Ambient d) :=
  profile16 ((d:ℝ)/2 - c * ‖ξ‖ ^ 2)

variable {d : ℕ} {c : ℝ}

theorem scaledSymbol16_pos (c : ℝ) (ξ : Ambient d) : 0 < scaledSymbol16 d c ξ :=
  profile16_pos _

theorem scaledSymbol16_continuous (d : ℕ) (c : ℝ) : Continuous (scaledSymbol16 d c) :=
  continuous_profile16.comp (continuous_const.sub (continuous_const.mul (continuous_norm.pow 2)))

theorem scaledSymbol16_le (hc : 0 < c) (ξ : Ambient d) :
    scaledSymbol16 d c ξ ≤ profile16 ((d:ℝ)/2) :=
  strictMono_profile16.monotone (sub_le_self _ (by positivity))

theorem scaledSymbol16_integrable (d : ℕ) (hc : 0 < c) :
    Integrable (scaledSymbol16 d c) (angularFrequencyMeasure d) := by
  refine ((integrable_gaussian_norm d (show 0 < c/4 by positivity)).const_mul
    (Real.exp (((d:ℝ)/2)/4))).mono' (scaledSymbol16_continuous d c).aestronglyMeasurable ?_
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (scaledSymbol16_pos c ξ).le]
  apply (profile16_le_exp _).trans_eq
  rw [← Real.exp_add]
  congr 1
  ring

theorem scaledSymbol16_top (d : ℕ) (hc : 0 < c) :
    MemLp (fun ξ => (scaledSymbol16 d c ξ : ℂ)) ⊤ (angularFrequencyMeasure d) := by
  apply memLp_top_of_bound
    (Complex.continuous_ofReal.comp (scaledSymbol16_continuous d c)).aestronglyMeasurable
    (profile16 ((d:ℝ)/2))
  filter_upwards with ξ
  rw [Function.comp_apply,Complex.norm_real, Real.norm_of_nonneg (scaledSymbol16_pos c ξ).le]
  exact scaledSymbol16_le hc ξ

def scaledTop (d : ℕ) (hc : 0 < c) : Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  (scaledSymbol16_top d hc).toLp _

theorem scaledTop_coeFn (d : ℕ) (hc : 0 < c) :
    (scaledTop d hc : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (scaledSymbol16 d c ξ : ℂ) :=
  (scaledSymbol16_top d hc).coeFn_toLp

theorem scaledTop_one (d : ℕ) : scaledTop d (zero_lt_one' ℝ) = radialSymbol16Top d := by
  apply Lp.ext
  filter_upwards [scaledTop_coeFn d (zero_lt_one' ℝ),radialSymbol16Top_coeFn d] with ξ hx hy
  rw [hx,hy,scaledSymbol16,one_mul,radialSymbol16]

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)

def scaledCompression (hc : 0 < c) : ComplexDomainL2 Ω →L[ℂ] ComplexDomainL2 Ω :=
  domainMultiplierCompression hs (scaledTop d hc)

theorem scaledCompression_eq [IsFiniteMeasure (volume.restrict Ω)] (hc : 0 < c) :
    scaledCompression hs hc = positiveMultiplierCompression Ω (scaledSymbol16 d c)
      (scaledSymbol16_continuous d c) (fun ξ => (scaledSymbol16_pos c ξ).le)
      (scaledSymbol16_integrable d hc) :=
  (positiveMultiplierCompression_eq_domainMultiplierCompression hs _ _ _ _ _
    (scaledTop_coeFn d hc)).symm

theorem scaledCompression_positive [IsFiniteMeasure (volume.restrict Ω)] (hc : 0 < c) :
    (scaledCompression hs hc).IsPositive := by
  rw [scaledCompression_eq]
  exact positiveMultiplierCompression_isPositive _ _ _ _ _

theorem compact_positive_compression (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (g : Ambient d → ℝ)
    (hg : Continuous g) (h₀ : ∀ ξ, 0 ≤ g ξ) (h₁ : Integrable g (angularFrequencyMeasure d)) :
    IsCompactOperator (positiveMultiplierCompression Ω g hg h₀ h₁) := by
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ (ComplexDomainL2 Ω)
  let : Countable ι := hilbertBasis_countable_of_separable b
  let A := positiveMultiplierFactor Ω g hg h₀ h₁
  suffices h : hilbertSchmidtEnergy A b < ⊤ from
    (isCompactOperator_of_hilbertSchmidtEnergy_lt_top A b h).clm_comp (ContinuousLinearMap.adjoint A)
  have h := positiveMultiplierCompression_trace Ω g hg h₀ h₁ b
  have he : hilbertSchmidtEnergy A b = positiveDiagonalTrace
      ((ContinuousLinearMap.adjoint A).comp A) b := by
    unfold positiveDiagonalTrace hilbertSchmidtEnergy
    apply tsum_congr
    intro i
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_left]
    change _ = ENNReal.ofReal (RCLike.re (inner ℂ (A (b i)) (A (b i))))
    rw [inner_self_eq_norm_sq]
  rw [he]
  unfold positiveMultiplierCompression at h
  rw [h]
  exact ENNReal.mul_lt_top (by simpa using measure_lt_top (volume.restrict Ω) univ)
    ENNReal.ofReal_lt_top

theorem scaledCompression_compact [IsFiniteMeasure (volume.restrict Ω)] (hc : 0 < c) :
    IsCompactOperator (scaledCompression hs hc) := by
  rw [scaledCompression_eq]
  exact compact_positive_compression _ _ _ _ _

/-- Inclusive superlevels at any positive y, including when the free radius vanishes. -/
theorem scaledSymbol16_superlevel (hc : 0 < c) {y : ℝ} (hy : 0 < y) (ξ : Ambient d) :
    y ≤ scaledSymbol16 d c ξ ↔ ‖ξ‖ ^ 2 ≤ ((d:ℝ)/2 - profileInverse16 y) / c := by
  conv_lhs => lhs; rw [← profile16_inverse hy]
  rw [scaledSymbol16,strictMono_profile16.le_iff_le,le_div_iff₀ hc]
  constructor <;> intro h <;> linarith

/-- At the matching time, all levels use the same closed ball. -/
theorem scaledSymbol16_center (hd : 0 < d) {t : ℝ} (ht : t < (d:ℝ)/2) (ξ : Ambient d) :
    profile16 t ≤ scaledSymbol16 d (timeFactor d t) ξ ↔ ‖ξ‖ ^ 2 ≤ (d:ℝ)/2 :=
  profile16_level (by positivity) ht

theorem scaledSymbol16_threshold (hd : 0 < d) (hc : 0 < c) {y : ℝ} (hy : 0 < y) :
    (∫ ξ, {η | y ≤ scaledSymbol16 d c η}.indicator (fun _ => (1:ℝ)) ξ
      ∂angularFrequencyMeasure d) =
      radialWeylDensity d * (c ^ ((d:ℝ)/2))⁻¹ * layerMass ((d:ℝ)/2) y := by
  have hp : 0 < (d:ℝ)/2 := by positivity
  by_cases hl : (d:ℝ)/2 < profileInverse16 y
  · have he : {η | y ≤ scaledSymbol16 d c η} = ∅ := by
      ext ξ
      rw [mem_ofPred_eq,scaledSymbol16_superlevel hc hy]
      exact iff_of_false (not_le.mpr
        ((div_neg_of_neg_of_pos (sub_neg.mpr hl) hc).trans_le (sq_nonneg _))) (notMem_empty _)
    have hz : 1-profileInverse16 y / ((d:ℝ)/2) ≤ 0 :=
      sub_nonpos.mpr ((one_le_div hp).mpr hl.le)
    simp [he,layerMass,max_eq_right hz,Real.zero_rpow hp.ne']
  let p := (d:ℝ)/2
  let u := 1-profileInverse16 y / p
  have hu : 0 ≤ u := sub_nonneg.mpr ((div_le_one hp).mpr (le_of_not_gt hl))
  have hpu : p*u = p - profileInverse16 y := by
    unfold u
    have hp' : 0 < p := hp
    field_simp
  have hz : 0 ≤ p*u/c := div_nonneg (mul_nonneg hp.le hu) hc.le
  have he : {η | y ≤ scaledSymbol16 d c η} =
      closedBall (0 : Ambient d) (Real.sqrt (p*u/c)) := by
    ext ξ
    rw [mem_ofPred_eq,scaledSymbol16_superlevel hc hy,mem_closedBall_zero_iff,
      Real.le_sqrt (norm_nonneg _) hz,hpu]
  rw [he,angularFrequencyMeasure,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    integral_indicator_const 1 measurableSet_closedBall]
  simp only [smul_eq_mul, mul_one]
  rw [Measure.addHaar_real_closedBall volume (0 : Ambient d) (Real.sqrt_nonneg _),
    finrank_euclideanSpace_fin,sqrt_pow_eq_half_rpow hz d,Real.div_rpow (mul_nonneg hp.le hu) hc.le,
    Real.mul_rpow hp.le hu,radialWeylDensity,unitBallVolume,layerMass,max_eq_left hu,measureReal_def]
  ring

end HighDimPolya.Quantitative
end
end
