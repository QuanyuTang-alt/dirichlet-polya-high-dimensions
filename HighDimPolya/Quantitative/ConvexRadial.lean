/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.ConvexTrace
public import HighDimPolya.Quantitative.ConvexProfile
public import HighDimPolya.Quantitative.SquareTrace
public import HighDimPolya.Quantitative.RadialUpper
public import HighDimPolya.Scalar.LayerTrace
import Mathlib.Tactic

/-! # Convex trace and the radial spectrum

The triangular test loses at most the geometric mean of the two
commutator energies relative to the full square test.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory ContinuousLinearMap Set
open scoped InnerProductSpace ENNReal ComplexConjugate
set_option maxHeartbeats 1200000

variable {d : ℕ} {Ω : Set (Ambient d)}
variable {ρ Λ : ℝ} {k : ℝ → ℝ}

theorem SmoothingKernel.loss_left (hΛ : 0 < Λ) (hρ : 2*ρ < 1/Λ) : ρ ≤ 2/Λ := by
  rw [show (2:ℝ)/Λ = 2*(1/Λ) by ring]
  linarith [show 0 < 1/Λ by positivity]

theorem SmoothingKernel.profileLoss_bounds (hk : SmoothingKernel ρ k)
    (hΛ : 0 < Λ) (hρ : 2*ρ < 1/Λ) {y : ℝ} (hy : 0 ≤ y) :
    profileLoss Λ k y ∈ Icc 0 (y^2) := by
  let L := profileLoss Λ k
  have hzero : L 0 = 0 := by simp [L,profileLoss,truncationLoss]
  have hd : 0 ≤ deriv L 0 := (hk.loss_deriv_bounds (loss_left hΛ hρ) _ le_rfl).1
  have hs : deriv L 0 * (y - 0) ≤ L y - L 0 := (hk.loss_support _ _ 0 y).1
  rw [hzero,sub_zero,sub_zero] at hs
  exact ⟨(mul_nonneg hd hy).trans hs,sub_le_self _
    (intervalIntegral.integral_nonneg hy fun z _ => hk.smoothed_nonneg _ _ z)⟩

theorem SmoothingKernel.deriv_memLp (hk : SmoothingKernel ρ k)
    (hΛ : 0 < Λ) (hρ : 2*ρ < 1/Λ) (d : ℕ) :
    MemLp (fun ξ => ((deriv (profileLoss Λ k) (radialSymbol16 d ξ) : ℝ) : ℂ))
      ⊤ (angularFrequencyMeasure d) := by
  have hc : Continuous (deriv (profileLoss Λ k)) :=
    (hk.loss_deriv_differentiable _ _).continuous
  apply memLp_top_of_bound
    (Complex.continuous_ofReal.comp (hc.comp (radialSymbol16_continuous d))).aestronglyMeasurable
    (2 * profile16 ((d:ℝ)/2))
  apply Filter.Eventually.of_forall
  intro ξ
  have h := hk.loss_deriv_bounds (loss_left hΛ hρ) (Λ-1/Λ) (radialSymbol16_pos d ξ).le
  change ‖((deriv (profileLoss Λ k) (radialSymbol16 d ξ) : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real,profileLoss,Real.norm_of_nonneg h.1]
  exact h.2.trans (mul_le_mul_of_nonneg_left (radialSymbol16_le _ _) (by norm_num))

def lossMultiplierTop (hk : SmoothingKernel ρ k)
    (hΛ : 0 < Λ) (hρ : 2*ρ < 1/Λ) (d : ℕ) : Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  (hk.deriv_memLp hΛ hρ d).toLp _

theorem lossMultiplierTop_coeFn (hk : SmoothingKernel ρ k)
    (hΛ : 0 < Λ) (hρ : 2*ρ < 1/Λ) (d : ℕ) :
    (lossMultiplierTop hk hΛ hρ d : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => ((deriv (profileLoss Λ k) (radialSymbol16 d ξ) : ℝ) : ℂ) :=
  (hk.deriv_memLp hΛ hρ d).coeFn_toLp

variable [IsFiniteMeasure (volume.restrict Ω)]

theorem spectralMeasure_trace (hs : MeasurableSet Ω) {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω)) {f : Ambient d → ℝ}
    (hc : Continuous f) (hn : ∀ ξ, 0 ≤ f ξ) (hi : Integrable f (angularFrequencyMeasure d)) :
    Summable (fun i => ∫ ξ, f ξ ∂spectralMeasure hs (b i)) ∧
    (∑' i, ∫ ξ, f ξ ∂spectralMeasure hs (b i)) =
      realVolume Ω * ∫ ξ, f ξ ∂angularFrequencyMeasure d := by
  have hT := positiveMultiplierCompression_trace Ω f hc hn hi b
  have hq (i : ι) :
      (⟪positiveMultiplierCompression Ω f hc hn hi (b i),b i⟫_ℂ).re =
        ∫ ξ, f ξ ∂spectralMeasure hs (b i) := by
    rw [integral_spectralMeasure]
    exact positiveMultiplierCompression_quadratic hs f hc hn hi (b i)
  unfold positiveDiagonalTrace at hT
  simp_rw [hq] at hT
  have hf : volume Ω < ⊤ := by simpa using measure_lt_top (volume.restrict Ω) univ
  have hp (i : ι) : 0 ≤ ∫ ξ, f ξ ∂spectralMeasure hs (b i) := integral_nonneg hn
  have ht := ENNReal.summable_toReal (hT.trans_ne (ENNReal.mul_lt_top hf ENNReal.ofReal_lt_top).ne)
  simp only [ENNReal.toReal_ofReal (hp _)] at ht
  refine ⟨ht,?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hp ht] at hT
  have h := congrArg ENNReal.toReal hT
  rw [ENNReal.toReal_ofReal (tsum_nonneg hp),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (integral_nonneg hn)] at h
  exact h


theorem radial_loss_bound (hd : 16 ≤ d) (hs : MeasurableSet Ω) (hp : 0 < volume Ω)
    (hf : volume Ω < ⊤) (hk : SmoothingKernel ρ k) (hΛ : 0 < Λ) (hρ : 2*ρ < 1/Λ) :
    let L := profileLoss Λ k
    let z := fun i : RadialEigenIndex16 hs =>
      (∫ ξ, L (radialSymbol16 d ξ) ∂spectralMeasure hs (radialEigenbasis16 hs i)) - L i.1.re
    Summable z ∧ (∑' i, z i) ≤ 68 * radial16Constant * Λ ^ (-(1:ℝ)/2) * quantumHeatScale Ω := by
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨κ,c,_⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (angularFrequencyMeasure d))
  let : Countable κ := hilbertBasis_countable_of_separable c
  have hC := radial16Constant_nonneg
  have hH := (quantumHeatScale_pos (by omega : 0 < d) hs hp hf).le
  have hG := radialSymbol16_commutator_upper hd hs hp hf c
  have hD := radial16_commutator_upper hd hs hp hf (lossMultiplierTop hk hΛ hρ d)
    (lossMultiplier Λ k) (lossMultiplierTop_coeFn hk hΛ hρ d)
    (by positivity : 0 ≤ 1152 * Λ⁻¹) (fun x => (hk.lossMultiplier_sq hΛ hρ x).1)
    (hk.lossMultiplier_diff_sq hΛ hρ) c
  have h := convex_trace_bound (l := 2 / Λ) (r := Λ - 1 / Λ) hs hk
    (radialSymbol16_continuous d)
    (fun ξ => ⟨(radialSymbol16_pos d ξ).le,radialSymbol16_le d ξ⟩)
    (radialSymbol16Top_coeFn d) (lossMultiplierTop_coeFn hk hΛ hρ d)
    (radialEigenbasis16 hs) c (fun i => i.1.re)
    (fun i => by rw [radialEigenbasis16_eigen,Complex.conj_eq_iff_re.mp (radialEigenbasis16_real hs i)])
    (by positivity) (by positivity) hG hD
  refine ⟨h.1,h.2.2.trans ?_⟩
  rw [neg_div,Real.rpow_neg hΛ.le,← Real.sqrt_eq_rpow]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,mul_pow,inv_pow,Real.sq_sqrt hΛ.le]
  linarith only [show 0 ≤ radial16Constant ^ 2 * Λ⁻¹ * quantumHeatScale Ω ^ 2 by positivity]


/-- The smoothed test recovers the normalized square trace, up to a uniform
multiple of Λ^(-1/2) times the heat scale. -/
theorem radial_smoothed_trace_lower (hd : 16 ≤ d) (hs : MeasurableSet Ω)
    (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    (hk : SmoothingKernel ρ k) (hΛ : 0 < Λ) (hρ : 2*ρ < 1/Λ) :
    let h := smoothedTent (2/Λ) (Λ-1/Λ) k
    (squareMoment ((d:ℝ)/2) - 68 * radial16Constant * Λ ^ (-(1:ℝ)/2)) * quantumHeatScale Ω ≤
      realVolume Ω * (∫ ξ, testPrimitive h (radialSymbol16 d ξ) ∂angularFrequencyMeasure d) -
        ∑' i : RadialEigenIndex16 hs, testPrimitive h i.1.re := by
  let h := smoothedTent (2/Λ) (Λ-1/Λ) k
  let L := profileLoss Λ k
  let f := fun ξ => L (radialSymbol16 d ξ)
  have hL : Continuous L := (hk.loss_differentiable _ _).continuous
  have hc : Continuous f := hL.comp (radialSymbol16_continuous d)
  have hb (ξ : Ambient d) : f ξ ∈ Icc 0 (radialSymbol16 d ξ ^ 2) :=
    hk.profileLoss_bounds hΛ hρ (radialSymbol16_pos d ξ).le
  have hi : Integrable f (angularFrequencyMeasure d) := by
    refine (integrable_radialSymbol16_sq d).mono' hc.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (hb ξ).1]
      exact (hb ξ).2
  have he (i : RadialEigenIndex16 hs) : L i.1.re ∈ Icc 0 (i.1.re ^ 2) :=
    hk.profileLoss_bounds hΛ hρ (radialEigenbasis16_nonneg hs i)
  have hsL : Summable (fun i : RadialEigenIndex16 hs => L i.1.re) :=
    Summable.of_nonneg_of_le (fun i => (he i).1) (fun i => (he i).2)
      (radialEigenbasis16_square_summable_real hs)
  obtain ⟨hsf,hf'⟩ := spectralMeasure_trace hs (radialEigenbasis16 hs) hc
    (fun ξ => (hb ξ).1) hi
  have hlt := (radial_loss_bound hd hs hp hf hk hΛ hρ).2
  change (∑' i : RadialEigenIndex16 hs,
      ((∫ ξ, f ξ ∂spectralMeasure hs (radialEigenbasis16 hs i)) - L i.1.re)) ≤ _ at hlt
  rw [hsf.tsum_sub hsL,hf'] at hlt
  have ht (y : ℝ) : testPrimitive h y = y^2 - L y := by
    change testPrimitive h y = y^2 - (y^2 - testPrimitive h y)
    ring
  dsimp only
  change _ ≤ realVolume Ω * (∫ ξ, testPrimitive h (radialSymbol16 d ξ) ∂angularFrequencyMeasure d) -
    ∑' i : RadialEigenIndex16 hs, testPrimitive h i.1.re
  simp_rw [ht]
  rw [integral_sub (integrable_radialSymbol16_sq d) hi,
    (radialEigenbasis16_square_summable_real hs).tsum_sub hsL]
  have hq := radialEigenbasis16_second_loss_lower (by omega : 4 ≤ d) hs hp hf
  unfold f at hlt
  linarith only [hlt,hq]

end HighDimPolya.Quantitative
end
end
