/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.Average
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Smoothing the triangular test

A compactly supported probability density averages translates of the
triangular test. Its slope is bounded uniformly, and is exactly two
on the interior of the rising edge away from the corners.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped ContDiff Topology

theorem tent_zero_of_not_mem {l r y : ℝ} (hy : y ∉ Icc l r) : tent l r y = 0 := by
  unfold tent
  rcases not_and_or.mp (show ¬ (l ≤ y ∧ y ≤ r) from hy) with h | h
  · rw [max_eq_right (sub_nonpos.mpr (lt_of_not_ge h).le),
      min_eq_left (le_max_right _ _),mul_zero]
  · rw [max_eq_right (sub_nonpos.mpr (lt_of_not_ge h).le),
      min_eq_right (le_max_right _ _),mul_zero]

theorem tent_rising {l r y : ℝ} (hl : l ≤ y) (hr : 2*y ≤ l+r) :
    tent l r y = 2 * (y - l) := by
  unfold tent
  rw [max_eq_left (sub_nonneg.mpr hl)]
  exact congrArg (2 * ·) (min_eq_left (le_trans (by linarith : y-l ≤ r-y) (le_max_left _ _)))

theorem tent_lipschitz (l r x y : ℝ) : |tent l r x - tent l r y| ≤ 2 * |x-y| := by
  unfold tent
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine mul_le_mul_of_nonneg_left ((abs_min_sub_min_le_max _ _ _ _).trans
    (max_le ?_ ?_)) (by norm_num)
  · refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
  · refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show r-x-(r-y) = y-x by ring,abs_sub_comm]

/-- Compact probability density of radius ρ used to smooth a test. -/
structure SmoothingKernel (ρ : ℝ) (k : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ k
  nonneg : ∀ z, 0 ≤ k z
  vanish : ∀ z, z ∉ Icc (-ρ) ρ → k z = 0
  mass : (∫ z, k z) = 1

/-- The test h used to integrate the one-level comparison. -/
def smoothedTent (l r : ℝ) (k : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x in Icc l r, tent l r x * k (y - x)

variable {l r ρ : ℝ} {k : ℝ → ℝ}

theorem smoothedTent_univ (l r : ℝ) (k : ℝ → ℝ) (y : ℝ) :
    smoothedTent l r k y = ∫ x, tent l r x * k (y - x) := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [tent_zero_of_not_mem hx,zero_mul]

namespace SmoothingKernel

theorem compact (hk : SmoothingKernel ρ k) : HasCompactSupport k :=
  exists_compact_iff_hasCompactSupport.mp ⟨Icc (-ρ) ρ,isCompact_Icc,hk.vanish⟩

theorem mass_on (hk : SmoothingKernel ρ k) : (∫ z in Icc (-ρ) ρ, k z) = 1 :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero hk.vanish).trans hk.mass

theorem integrable (hk : SmoothingKernel ρ k) : IntegrableOn k (Icc (-ρ) ρ) :=
  hk.smooth.continuous.continuousOn.integrableOn_compact isCompact_Icc

theorem smoothed_smooth (hk : SmoothingKernel ρ k) (l r : ℝ) :
    ContDiff ℝ ∞ (smoothedTent l r k) := by
  rw [show smoothedTent l r k = convolution (tent l r) k (ContinuousLinearMap.mul ℝ ℝ)
      volume from funext (smoothedTent_univ l r k)]
  exact hk.compact.contDiff_convolution_right _ (tent_continuous l r).locallyIntegrable hk.smooth

theorem smoothed_translate (hk : SmoothingKernel ρ k) (l r y : ℝ) :
    smoothedTent l r k y = ∫ z in Icc (-ρ) ρ, tent l r (y-z) * k z := by
  rw [smoothedTent_univ,← integral_sub_left_eq_self _ volume y]
  simp_rw [sub_sub_self]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  rw [hk.vanish z hz,mul_zero]

theorem translated_integrable (hk : SmoothingKernel ρ k) (l r y : ℝ) :
    IntegrableOn (fun z => tent l r (y-z) * k z) (Icc (-ρ) ρ) :=
  IntegrableOn.continuousOn_mul
    ((tent_continuous l r).comp (continuous_const.sub continuous_id)).continuousOn
    hk.integrable isCompact_Icc

theorem smoothed_difference (hk : SmoothingKernel ρ k) (l r x y : ℝ) :
    smoothedTent l r k x - smoothedTent l r k y =
      ∫ z in Icc (-ρ) ρ, (tent l r (x-z) - tent l r (y-z)) * k z := by
  simp_rw [sub_mul]
  rw [smoothed_translate hk,smoothed_translate hk,integral_sub
    (hk.translated_integrable l r x) (hk.translated_integrable l r y)]

theorem smoothed_lipschitz (hk : SmoothingKernel ρ k) (l r x y : ℝ) :
    |smoothedTent l r k x - smoothedTent l r k y| ≤ 2 * |x-y| := by
  rw [hk.smoothed_difference]
  have hi : IntegrableOn (fun z => (tent l r (x-z) - tent l r (y-z)) * k z)
      (Icc (-ρ) ρ) := by
    simp_rw [sub_mul]
    exact (hk.translated_integrable l r x).sub (hk.translated_integrable l r y)
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ z in Icc (-ρ) ρ, (2 * |x-y|) * k z := by
      refine setIntegral_mono_on (Integrable.abs hi)
        (Integrable.const_mul hk.integrable _) measurableSet_Icc ?_
      intro z _
      rw [abs_mul,abs_of_nonneg (hk.nonneg z)]
      have h := tent_lipschitz l r (x-z) (y-z)
      rw [sub_sub_sub_cancel_right] at h
      exact mul_le_mul_of_nonneg_right h (hk.nonneg z)
    _ = _ := by rw [integral_const_mul,hk.mass_on,mul_one]

theorem smoothed_deriv_le (hk : SmoothingKernel ρ k) (l r y : ℝ) :
    |deriv (smoothedTent l r k) y| ≤ 2 := by
  rw [← Real.norm_eq_abs]
  apply norm_deriv_le_of_lip' (by norm_num)
  exact Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using hk.smoothed_lipschitz l r x y

theorem smoothed_rising {y : ℝ} (hk : SmoothingKernel ρ k)
    (hyl : l+ρ ≤ y) (hyr : 2*(y+ρ) ≤ l+r) :
    smoothedTent l r k y = 2 * (y-l) - ∫ z in Icc (-ρ) ρ, (2*z) * k z := by
  rw [hk.smoothed_translate]
  have hi : IntegrableOn (fun z => (2*z) * k z) (Icc (-ρ) ρ) :=
    IntegrableOn.continuousOn_mul (continuous_const.mul continuous_id).continuousOn
      hk.integrable isCompact_Icc
  calc
    _ = ∫ z in Icc (-ρ) ρ, (2 * (y-l) * k z - (2*z)*k z) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro z hz
      dsimp only
      rw [tent_rising (by linarith [hz.2] : l ≤ y-z) (by linarith [hz.1] : 2*(y-z) ≤ l+r)]
      ring
    _ = _ := by
      rw [integral_sub (Integrable.const_mul hk.integrable _) hi,
        integral_const_mul,hk.mass_on,mul_one]

theorem smoothed_deriv_eq {y : ℝ} (hk : SmoothingKernel ρ k)
    (hyl : l+ρ < y) (hyr : 2*(y+ρ) < l+r) :
    deriv (smoothedTent l r k) y = 2 := by
  let c := ∫ z in Icc (-ρ) ρ, (2*z)*k z
  have hd : HasDerivAt (fun x => 2 * (x-l) - c) 2 y := by
    simpa using (((hasDerivAt_id' y).sub_const l).const_mul 2).sub_const c
  apply (hd.congr_of_eventuallyEq _).deriv
  filter_upwards [Ioo_mem_nhds hyl (by linarith : y < (l+r)/2-ρ)] with x hx
  exact hk.smoothed_rising hx.1.le (by linarith [hx.2])


theorem exists_of_pos (hρ : 0 < ρ) : ∃ k : ℝ → ℝ, SmoothingKernel ρ k := by
  let φ : ContDiffBump (0:ℝ) := ⟨ρ/2,ρ,by linarith,by linarith⟩
  refine ⟨φ.normed volume,φ.contDiff_normed,φ.nonneg_normed,?_,φ.integral_normed⟩
  intro z hz
  by_contra h
  have hmem : z ∈ Function.support (φ.normed volume) := h
  rw [φ.support_normed_eq,Metric.mem_ball,Real.dist_eq,sub_zero] at hmem
  exact hz (abs_le.mp hmem.le)

theorem smoothed_nonneg (hk : SmoothingKernel ρ k) (l r y : ℝ) :
    0 ≤ smoothedTent l r k y := by
  rw [hk.smoothed_translate]
  exact integral_nonneg fun z => mul_nonneg (tent_nonneg _ _ _) (hk.nonneg z)

theorem smoothed_le_double (hk : SmoothingKernel ρ k) (hl : ρ ≤ l) (r : ℝ)
    {y : ℝ} (hy : 0 ≤ y) : smoothedTent l r k y ≤ 2*y := by
  rw [hk.smoothed_translate]
  calc
    _ ≤ ∫ z in Icc (-ρ) ρ, (2*y) * k z := by
      refine setIntegral_mono_on (hk.translated_integrable l r y)
        (Integrable.const_mul hk.integrable _) measurableSet_Icc ?_
      intro z hz
      refine mul_le_mul_of_nonneg_right ?_ (hk.nonneg z)
      exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans
        (max_le (by linarith [hz.1]) hy)) (by norm_num)
    _ = _ := by rw [integral_const_mul,hk.mass_on,mul_one]

theorem moment_le (hk : SmoothingKernel ρ k) :
    (∫ z in Icc (-ρ) ρ, (2*z) * k z) ≤ 2*ρ := by
  have hi : IntegrableOn (fun z => (2*z) * k z) (Icc (-ρ) ρ) :=
    IntegrableOn.continuousOn_mul (continuous_const.mul continuous_id).continuousOn
      hk.integrable isCompact_Icc
  calc
    _ ≤ ∫ z in Icc (-ρ) ρ, (2*ρ) * k z := by
      refine setIntegral_mono_on hi (Integrable.const_mul hk.integrable _)
        measurableSet_Icc ?_
      intro z hz
      exact mul_le_mul_of_nonneg_right (by linarith [hz.2]) (hk.nonneg z)
    _ = _ := by rw [integral_const_mul,hk.mass_on,mul_one]


end SmoothingKernel

/-- Convex remainder associated with replacing the weight 2y by h. -/
def truncationLoss (h : ℝ → ℝ) (y : ℝ) : ℝ :=
  y^2 - ∫ x in (0:ℝ)..y, h x

theorem truncationLoss_hasDeriv {h : ℝ → ℝ} (hh : Continuous h) (y : ℝ) :
    HasDerivAt (truncationLoss h) (2*y - h y) y := by
  have hi := intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable 0 y)
    hh.aestronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt
  simpa using! ((hasDerivAt_id' y).pow 2).sub hi

theorem truncationLoss_deriv {h : ℝ → ℝ} (hh : Continuous h) :
    deriv (truncationLoss h) = fun y => 2*y - h y :=
  funext fun y => (truncationLoss_hasDeriv hh y).deriv

theorem truncationLoss_deriv₂ {h : ℝ → ℝ} (hh : Differentiable ℝ h) :
    deriv (deriv (truncationLoss h)) = fun y => 2 - deriv h y := by
  rw [truncationLoss_deriv hh.continuous]
  funext y
  simpa using! (((hasDerivAt_id' y).const_mul 2).sub (hh y).hasDerivAt).deriv

namespace SmoothingKernel

theorem smoothed_differentiable (hk : SmoothingKernel ρ k) (l r : ℝ) :
    Differentiable ℝ (smoothedTent l r k) :=
  (hk.smoothed_smooth l r).differentiable (by simp)

theorem loss_deriv_bounds (hk : SmoothingKernel ρ k) (hl : ρ ≤ l) (r : ℝ)
    {y : ℝ} (hy : 0 ≤ y) :
    deriv (truncationLoss (smoothedTent l r k)) y ∈ Icc 0 (2*y) := by
  rw [truncationLoss_deriv (hk.smoothed_smooth _ _).continuous]
  exact ⟨sub_nonneg.mpr (hk.smoothed_le_double hl r hy),
    sub_le_self _ (hk.smoothed_nonneg _ _ _)⟩

theorem loss_deriv₂_bounds (hk : SmoothingKernel ρ k) (l r y : ℝ) :
    deriv (deriv (truncationLoss (smoothedTent l r k))) y ∈ Icc 0 4 := by
  rw [truncationLoss_deriv₂ (hk.smoothed_differentiable _ _)]
  have hd := abs_le.mp (hk.smoothed_deriv_le l r y)
  exact ⟨sub_nonneg.mpr hd.2,by linarith [hd.1]⟩

theorem loss_sum_bounds (hk : SmoothingKernel ρ k) (hl : ρ ≤ l) (r : ℝ)
    {y : ℝ} (hy : 0 ≤ y) :
    let L := truncationLoss (smoothedTent l r k)
    deriv L y + y * deriv (deriv L) y ∈ Icc 0 (6*y) := by
  have h₁ := hk.loss_deriv_bounds hl r hy
  have h₂ := hk.loss_deriv₂_bounds l r y
  refine ⟨add_nonneg h₁.1 (mul_nonneg hy h₂.1),?_⟩
  exact (add_le_add h₁.2 (mul_le_mul_of_nonneg_left h₂.2 hy)).trans (by linarith)


variable {Λ y : ℝ}

theorem rising_region (hΛ : 0 < Λ) (hρ : 2*ρ < 1/Λ)
    (hy : y ∈ Icc (4/Λ) (Λ/2)) :
    2/Λ + ρ < y ∧ 2*(y+ρ) < 2/Λ + (Λ - 1/Λ) := by
  rcases hy with ⟨h₁,h₂⟩
  have hp : 0 < 1 / Λ := by positivity
  simp only [div_eq_mul_inv] at *
  constructor <;> linarith

theorem smoothed_deriv_two (hk : SmoothingKernel ρ k)
    (hΛ : 0 < Λ) (hρ : 2*ρ < 1/Λ) (hy : y ∈ Icc (4/Λ) (Λ/2)) :
    deriv (smoothedTent (2/Λ) (Λ - 1/Λ) k) y = 2 :=
  hk.smoothed_deriv_eq (rising_region hΛ hρ hy).1 (rising_region hΛ hρ hy).2

theorem loss_deriv₂_zero (hk : SmoothingKernel ρ k)
    (hΛ : 0 < Λ) (hρ : 2*ρ < 1/Λ) (hy : y ∈ Icc (4/Λ) (Λ/2)) :
    deriv (deriv (truncationLoss (smoothedTent (2/Λ) (Λ - 1/Λ) k))) y = 0 := by
  rw [truncationLoss_deriv₂ (hk.smoothed_differentiable _ _)]
  simp only [hk.smoothed_deriv_two hΛ hρ hy,sub_self]

theorem loss_sum_small (hk : SmoothingKernel ρ k)
    (hΛ : 0 < Λ) (hρ : 2*ρ < 1/Λ) (hy : 0 ≤ y) (hy' : y ≤ Λ/2) :
    let L := truncationLoss (smoothedTent (2/Λ) (Λ-1/Λ) k)
    deriv L y + y * deriv (deriv L) y ≤ 24/Λ := by
  have hp : 0 < 1/Λ := by positivity
  rcases le_total y (4/Λ) with h | h
  · have hl : ρ ≤ 2/Λ := by
      rw [show (2:ℝ)/Λ = 2*(1/Λ) by ring]
      linarith
    refine (hk.loss_sum_bounds hl _ hy).2.trans ?_
    linarith [show (24:ℝ)/Λ = 6*(4/Λ) by ring]
  have hm : y ∈ Icc (4/Λ) (Λ/2) := ⟨h,hy'⟩
  have hi := rising_region hΛ hρ hm
  dsimp only
  rw [hk.loss_deriv₂_zero hΛ hρ hm,truncationLoss_deriv (hk.smoothed_smooth _ _).continuous]
  dsimp only
  rw [hk.smoothed_rising hi.1.le hi.2.le,mul_zero,add_zero]
  have hi' := hk.moment_le
  simp only [div_eq_mul_inv] at hρ hp ⊢
  linarith


/-- Interpolation between a linear bound and a uniform bound up to Λ/2. -/
theorem tail_interpolation {F : ℝ} (hΛ : 0 < Λ) (hy : 0 ≤ y)
    (hF : 0 ≤ F) (hlin : F ≤ 6*y) (hsmall : y ≤ Λ/2 → F ≤ 24/Λ) :
    F ≤ 12 * Λ ^ (-(1:ℝ)/2) * (Real.sqrt y + y ^ ((3:ℝ)/2)) := by
  rw [neg_div,Real.rpow_neg hΛ.le,← Real.sqrt_eq_rpow,
    show (3:ℝ)/2 = 1 + 1/2 by norm_num,Real.rpow_one_add' hy (by norm_num),
    ← Real.sqrt_eq_rpow,show 12 * (Real.sqrt Λ)⁻¹ * (Real.sqrt y + y * Real.sqrt y) =
      12 * (Real.sqrt y + y * Real.sqrt y) / Real.sqrt Λ by rw [div_eq_mul_inv]; ring]
  apply (le_div_iff₀ (Real.sqrt_pos.2 hΛ)).2
  rcases le_total y (Λ/2) with h | h
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity : 0 ≤ y * Real.sqrt y)) (by norm_num : (0:ℝ) ≤ 12))
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt hΛ.le,Real.sq_sqrt hy]
    have he := (le_div_iff₀ hΛ).mp (hsmall h)
    linarith only [mul_le_mul_of_nonneg_left he hF,hlin]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Real.sqrt_nonneg y)) (by norm_num : (0:ℝ) ≤ 12))
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hΛ.le,Real.sq_sqrt hy]
    have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hF hlin 2) hΛ.le
    have hs := mul_le_mul_of_nonneg_right (show Λ ≤ 2*y by linarith) (sq_nonneg y)
    linarith only [ht,hs,mul_nonneg hy (sq_nonneg y)]

/-- The loss in the smoothed test and its derivative satisfy the small-tail bound. -/
theorem loss_tail (hk : SmoothingKernel ρ k)
    (hΛ : 0 < Λ) (hρ : 2*ρ < 1/Λ) (hy : 0 ≤ y) :
    let L := truncationLoss (smoothedTent (2/Λ) (Λ-1/Λ) k)
    deriv L y + y * deriv (deriv L) y ≤
      12 * Λ ^ (-(1:ℝ)/2) * (Real.sqrt y + y ^ ((3:ℝ)/2)) := by
  have hl : ρ ≤ 2/Λ := by
    rw [show (2:ℝ)/Λ = 2*(1/Λ) by ring]
    linarith [show 0 < 1/Λ by positivity]
  have hb := hk.loss_sum_bounds hl (Λ-1/Λ) hy
  exact tail_interpolation hΛ hy hb.1 hb.2 (hk.loss_sum_small hΛ hρ hy)


theorem loss_differentiable (hk : SmoothingKernel ρ k) (l r : ℝ) :
    Differentiable ℝ (truncationLoss (smoothedTent l r k)) :=
  fun y => (truncationLoss_hasDeriv (hk.smoothed_smooth _ _).continuous y).differentiableAt

theorem loss_deriv_differentiable (hk : SmoothingKernel ρ k) (l r : ℝ) :
    Differentiable ℝ (deriv (truncationLoss (smoothedTent l r k))) := by
  rw [truncationLoss_deriv (hk.smoothed_smooth _ _).continuous]
  exact (differentiable_const _ |>.mul differentiable_id).sub (hk.smoothed_differentiable _ _)

theorem loss_convex (hk : SmoothingKernel ρ k) (l r : ℝ) :
    ConvexOn ℝ univ (truncationLoss (smoothedTent l r k)) :=
  convexOn_univ_of_deriv2_nonneg (hk.loss_differentiable l r)
    (hk.loss_deriv_differentiable l r) fun y => (hk.loss_deriv₂_bounds l r y).1

/-- Both supporting lines for the convex remainder, including y < x. -/
theorem loss_support (hk : SmoothingKernel ρ k) (l r x y : ℝ) :
    let L := truncationLoss (smoothedTent l r k)
    L y - L x ∈ Icc (deriv L x * (y-x)) (deriv L y * (y-x)) := by
  let L := truncationLoss (smoothedTent l r k)
  have hh (a b : ℝ) (hab : a < b) :
      L b - L a ∈ Icc (deriv L a * (b-a)) (deriv L b * (b-a)) := by
    have hc := hk.loss_convex l r
    have hl := hc.deriv_le_slope (mem_univ a) (mem_univ b) hab (hk.loss_differentiable _ _ _)
    have hr := hc.slope_le_deriv (mem_univ a) (mem_univ b) hab (hk.loss_differentiable _ _ _)
    rw [slope_def_field] at hl hr
    exact ⟨(le_div_iff₀ (sub_pos.mpr hab)).mp hl,(div_le_iff₀ (sub_pos.mpr hab)).mp hr⟩
  rcases lt_trichotomy x y with h | h | h
  · exact hh x y h
  · simp [h]
  · change L y - L x ∈ Icc (deriv L x * (y-x)) (deriv L y * (y-x))
    constructor <;> linarith only [(hh y x h).1,(hh y x h).2]

/-- Integrate the two supporting lines in one normalized spectral measure.
The upper bound keeps the derivative inside the expectation, so that its
component in the compressed subspace can subsequently be subtracted. -/
theorem loss_jensen {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {g : X → ℝ} {M x : ℝ} (hk : SmoothingKernel ρ k) (l r : ℝ)
    (hg : Integrable g μ) (hb : ∀ᵐ t ∂μ, g t ∈ Icc 0 M) (hm : (∫ t, g t ∂μ) = x) :
    let L := truncationLoss (smoothedTent l r k)
    (∫ t, L (g t) ∂μ) - L x ∈ Icc 0 (∫ t, deriv L (g t) * (g t - x) ∂μ) := by
  let L := truncationLoss (smoothedTent l r k)
  have hi (f : ℝ → ℝ) (hf : Continuous f) : Integrable (fun t => f (g t)) μ := by
    obtain ⟨C,hC⟩ := isCompact_Icc (a := (0:ℝ)) (b := M) |>.exists_bound_of_continuousOn
      hf.continuousOn
    exact Integrable.of_bound (hf.comp_aestronglyMeasurable hg.aestronglyMeasurable) C
      (hb.mono fun t ht => hC (g t) ht)
  have hiL := hi L (hk.loss_differentiable l r).continuous
  have hiR := hi (fun z => deriv L z * (z-x))
    ((hk.loss_deriv_differentiable l r).continuous.mul (continuous_id.sub continuous_const))
  have hiD := hiL.sub (integrable_const (μ := μ) (L x))
  have hiA := (hg.sub (integrable_const x)).const_mul (deriv L x)
  have hlo : (∫ t, deriv L x * (g t-x) ∂μ) ≤ ∫ t, L (g t) - L x ∂μ :=
    integral_mono hiA hiD (fun t => (hk.loss_support l r x (g t)).1)
  have hup : (∫ t, L (g t) - L x ∂μ) ≤ ∫ t, deriv L (g t) * (g t-x) ∂μ :=
    integral_mono hiD hiR (fun t => (hk.loss_support l r x (g t)).2)
  rw [integral_const_mul,integral_sub hg (integrable_const x),hm,
    integral_const,probReal_univ,smul_eq_mul,one_mul,sub_self,mul_zero] at hlo
  rw [integral_sub hiL (integrable_const _),integral_const,
    probReal_univ,smul_eq_mul,one_mul] at hlo hup
  exact ⟨hlo,hup⟩


/-- Scaling a single fixed profile makes all derivative constants uniform in ρ. -/
def scaledKernel (φ : ℝ → ℝ) (ρ y : ℝ) := ρ⁻¹ * φ (y / ρ)

theorem scale_kernel {φ : ℝ → ℝ} (hφ : SmoothingKernel 1 φ) (hρ : 0 < ρ) :
    SmoothingKernel ρ (scaledKernel φ ρ) := by
  refine ⟨contDiff_const.mul (hφ.smooth.comp (contDiff_id.div_const ρ)),
    fun y => mul_nonneg (inv_nonneg.mpr hρ.le) (hφ.nonneg _),?_,?_⟩
  · intro z hz
    have h : z/ρ ∉ Icc (-1:ℝ) 1 := by
      intro hm
      apply hz
      have hl := (le_div_iff₀ hρ).mp hm.1
      have hr := (div_le_iff₀ hρ).mp hm.2
      exact ⟨by linarith,by linarith⟩
    rw [scaledKernel,hφ.vanish _ h,mul_zero]
  · unfold scaledKernel
    rw [integral_const_mul,Measure.integral_comp_div,abs_of_pos hρ,hφ.mass,smul_eq_mul,
      mul_one,inv_mul_cancel₀ hρ.ne']

theorem translated_scaled_deriv {φ : ℝ → ℝ} (hd : Differentiable ℝ φ) (c ρ a : ℝ) :
    deriv (fun t => c * φ ((t-a)/ρ)) = fun t => (c*ρ⁻¹) * deriv φ ((t-a)/ρ) := by
  funext t
  have h := ((hasDerivAt_id' t).sub_const a).div_const ρ
  have h' := (((hd ((t-a)/ρ)).hasDerivAt.comp t h).const_mul c).deriv
  rw [show (c*ρ⁻¹) * deriv φ ((t-a)/ρ) = c * (deriv φ ((t-a)/ρ) * (1/ρ)) by ring]
  exact h'

theorem scaled_deriv {φ : ℝ → ℝ} (hφ : SmoothingKernel 1 φ) (ρ a : ℝ) :
    deriv (fun t => scaledKernel φ ρ (t-a)) =
      fun t => ρ⁻¹ ^ 2 * deriv φ ((t-a)/ρ) := by
  unfold scaledKernel
  rw [translated_scaled_deriv (contDiff_infty_iff_deriv.mp hφ.smooth).1,pow_two]

theorem scaled_deriv₂ {φ : ℝ → ℝ} (hφ : SmoothingKernel 1 φ) (ρ a : ℝ) :
    deriv (deriv (fun t => scaledKernel φ ρ (t-a))) =
      fun t => ρ⁻¹ ^ 3 * deriv (deriv φ) ((t-a)/ρ) := by
  rw [hφ.scaled_deriv,
    translated_scaled_deriv (contDiff_infty_iff_deriv.mp
      (contDiff_infty_iff_deriv.mp hφ.smooth).2).1,
    show ρ⁻¹ ^ 2 * ρ⁻¹ = ρ⁻¹ ^ 3 by ring]

theorem scaled_uniform_bound {φ : ℝ → ℝ} (hφ : SmoothingKernel 1 φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ a y : ℝ,
      let f := fun t => scaledKernel φ ρ (t-a)
      |f y| ≤ C * ρ⁻¹ ^ 3 ∧ |deriv f y| ≤ C * ρ⁻¹ ^ 3 ∧
      |deriv (deriv f) y| ≤ C * ρ⁻¹ ^ 3 := by
  have hd := (contDiff_infty_iff_deriv.mp hφ.smooth).2
  have hdd := (contDiff_infty_iff_deriv.mp hd).2
  obtain ⟨A,hA⟩ := hφ.compact.exists_bound_of_continuous hφ.smooth.continuous
  obtain ⟨B,hB⟩ := hφ.compact.deriv.exists_bound_of_continuous hd.continuous
  obtain ⟨D,hD⟩ := hφ.compact.deriv.deriv.exists_bound_of_continuous hdd.continuous
  simp only [Real.norm_eq_abs] at hA hB hD
  let C := 1 + |A| + |B| + |D|
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro ρ hρ hρ' a y
  have h1 : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ).mpr hρ'
  have hb (n : ℕ) (hn : n ≤ 3) (z : ℝ) (hz : |z| ≤ C) :
      |ρ⁻¹ ^ n * z| ≤ C * ρ⁻¹ ^ 3 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ρ⁻¹ ^ n),mul_comm C]
    exact mul_le_mul (pow_le_pow_right₀ h1 hn) hz (abs_nonneg _) (by positivity)
  dsimp only
  rw [hφ.scaled_deriv₂,hφ.scaled_deriv]
  refine ⟨?_,?_,?_⟩
  · simpa only [pow_one,scaledKernel] using hb 1 (by decide) (φ ((y-a)/ρ))
      (by unfold C; linarith [hA ((y-a)/ρ),le_abs_self A,abs_nonneg B,abs_nonneg D])
  · apply hb 2 (by decide)
    unfold C
    linarith [hB ((y-a)/ρ),le_abs_self B,abs_nonneg A,abs_nonneg D]
  · apply hb 3 (by decide)
    unfold C
    linarith [hD ((y-a)/ρ),le_abs_self D,abs_nonneg A,abs_nonneg B]


theorem translated_zero (hk : SmoothingKernel ρ k) {x y : ℝ}
    (hxy : ρ < |y-x|) : k (y-x) = 0 :=
  hk.vanish _ fun h => hxy.not_ge (abs_le.mpr h)

theorem translated_mass (hk : SmoothingKernel ρ k) (a : ℝ) :
    (∫ y, k (y-a)) = 1 := by
  rw [integral_sub_right_eq_self,hk.mass]

theorem smoothed_zero (hk : SmoothingKernel ρ k) {y : ℝ}
    (hy : y ∉ Icc (l-ρ) (r+ρ)) : smoothedTent l r k y = 0 := by
  rw [hk.smoothed_translate]
  refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
  have h : y-z ∉ Icc l r := by
    intro h'
    exact hy ⟨by linarith [h'.1,hz.1],by linarith [h'.2,hz.2]⟩
  simp only [tent_zero_of_not_mem h,zero_mul]

theorem smoothed_compact (hk : SmoothingKernel ρ k) (l r : ℝ) :
    HasCompactSupport (smoothedTent l r k) :=
  exists_compact_iff_hasCompactSupport.mp
    ⟨Icc (l-ρ) (r+ρ),isCompact_Icc,fun _ hy => hk.smoothed_zero hy⟩

end SmoothingKernel
end HighDimPolya.Quantitative
end
end
