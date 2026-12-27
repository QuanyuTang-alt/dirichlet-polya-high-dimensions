/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.RandomShift
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic

/-! # The compactly supported C⁴ density for the mean of six uniforms -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal

/-- Density for the sum of n + 1 uniforms on the unit interval. -/
def uniformSumDensity : ℕ → ℝ → ℝ
  | 0 => (Icc 0 1).indicator (fun _ => 1)
  | n + 1 => fun x => ∫ y in (x - 1)..x, uniformSumDensity n y

lemma uniformSumDensity_nonneg (n : ℕ) (x : ℝ) : 0 ≤ uniformSumDensity n x := by
  induction n generalizing x with
  | zero => exact indicator_nonneg (fun _ _ => zero_le_one) _
  | succ n ih =>
    rw [uniformSumDensity]
    exact intervalIntegral.integral_nonneg (by linarith) (fun y _ => ih y)

lemma uniformSumDensity_support (n : ℕ) :
    Function.support (uniformSumDensity n) ⊆ Icc 0 ((n : ℝ) + 1) := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero, zero_add, uniformSumDensity] using
      support_indicator_subset (s := Icc (0 : ℝ) 1) (f := fun _ => (1 : ℝ))
  | succ n ih =>
    intro x hx
    by_contra h
    apply hx
    rw [uniformSumDensity]
    have he : EqOn (uniformSumDensity n) (fun _ => 0) (uIcc (x - 1) x) := by
      rw [uIcc_of_le (by linarith : x - 1 ≤ x)]
      intro y hy
      by_contra hn
      have h' := ih (show y ∈ Function.support (uniformSumDensity n) from hn)
      apply h
      rw [Nat.cast_succ]
      exact ⟨h'.1.trans hy.2, by linarith [h'.2, hy.1]⟩
    dsimp only
    rw [intervalIntegral.integral_congr he, intervalIntegral.integral_zero]

lemma uniformSumDensity_compact (n : ℕ) : HasCompactSupport (uniformSumDensity n) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (uniformSumDensity_support n) isClosed_Icc)

lemma uniformSumDensity_integrable (n : ℕ) : Integrable (uniformSumDensity n) := by
  induction n with
  | zero =>
    rw [uniformSumDensity]
    exact (integrable_indicator_iff measurableSet_Icc).mpr
      (continuous_const.integrableOn_Icc)
  | succ n ih =>
    have hp := intervalIntegral.continuous_primitive (fun a b => ih.intervalIntegrable (a := a) (b := b)) 0
    have hc : Continuous (uniformSumDensity (n + 1)) := by
      rw [uniformSumDensity]
      have he (x : ℝ) := intervalIntegral.integral_interval_sub_left
        (ih.intervalIntegrable (a := 0) (b := x)) (ih.intervalIntegrable (a := 0) (b := x - 1))
      simp_rw [← he]
      exact hp.sub (hp.comp (continuous_id.sub continuous_const))
    exact hc.integrable_of_hasCompactSupport (uniformSumDensity_compact _)

lemma uniformSumDensity_succ (n : ℕ) (x : ℝ) :
    uniformSumDensity (n + 1) x =
      (∫ y in (0 : ℝ)..x, uniformSumDensity n y) -
        ∫ y in (0 : ℝ)..(x - 1), uniformSumDensity n y :=
  (intervalIntegral.integral_interval_sub_left (uniformSumDensity_integrable n).intervalIntegrable
    (uniformSumDensity_integrable n).intervalIntegrable).symm

lemma uniformSumDensity_continuous (n : ℕ) : Continuous (uniformSumDensity (n + 1)) := by
  have hp := intervalIntegral.continuous_primitive
    (fun a b => (uniformSumDensity_integrable n).intervalIntegrable (a := a) (b := b)) 0
  rw [show uniformSumDensity (n + 1) = _ from funext (uniformSumDensity_succ n)]
  exact hp.sub (hp.comp (continuous_id.sub continuous_const))

lemma uniformSumDensity_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (uniformSumDensity (n + 2))
      (uniformSumDensity (n + 1) x - uniformSumDensity (n + 1) (x - 1)) x := by
  let f := uniformSumDensity (n + 1)
  have hc : Continuous f := uniformSumDensity_continuous n
  have hd (z : ℝ) : HasDerivAt (fun u => ∫ y in (0 : ℝ)..u, f y) (f z) z :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 z)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  rw [show uniformSumDensity (n + 2) = _ from funext (uniformSumDensity_succ (n + 1))]
  have he := (hd x).sub ((hd (x - 1)).comp x ((hasDerivAt_id' x).sub_const 1))
  rw [mul_one] at he
  exact he

theorem uniformSumDensity_smooth (n : ℕ) :
    ContDiff ℝ n (uniformSumDensity (n + 1)) := by
  induction n with
  | zero => simpa using uniformSumDensity_continuous 0
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x => (uniformSumDensity_deriv n x).differentiableAt, by simp, ?_⟩
    rw [show deriv (uniformSumDensity (n + 2)) =
        fun x => uniformSumDensity (n + 1) x - uniformSumDensity (n + 1) (x - 1)
      from funext fun x => (uniformSumDensity_deriv n x).deriv]
    exact ih.sub (ih.comp (contDiff_id.sub contDiff_const))

/-- Probability density of the actual driving variable, extended by zero. -/
def meanSixDensity (x : ℝ) := 6 * uniformSumDensity 5 (6 * x)

theorem meanSixDensity_nonneg (x : ℝ) : 0 ≤ meanSixDensity x :=
  mul_nonneg (by norm_num) (uniformSumDensity_nonneg _ _)

theorem meanSixDensity_smooth : ContDiff ℝ 4 meanSixDensity :=
  contDiff_const.mul ((uniformSumDensity_smooth 4).comp (contDiff_const.mul contDiff_id))

theorem meanSixDensity_support : tsupport meanSixDensity ⊆ Icc 0 1 := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have h : 6 * x ∈ Function.support (uniformSumDensity 5) :=
    fun he => hx (by rw [meanSixDensity, he, mul_zero])
  have hh := uniformSumDensity_support 5 h
  norm_num at hh
  exact ⟨by linarith [hh.1], by linarith [hh.2]⟩


private def sumEN (n : ℕ) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (uniformSumDensity n x)

private lemma sumEN_measurable (n : ℕ) : Measurable (sumEN n) := by
  unfold sumEN
  apply Measurable.ennreal_ofReal
  cases n with
  | zero => exact measurable_const.indicator measurableSet_Icc
  | succ n => exact (uniformSumDensity_continuous n).measurable

private lemma sumEN_zero : volume.withDensity (sumEN 0) = uniform16 := by
  have he : sumEN 0 = (Icc (0 : ℝ) 1).indicator 1 := by
    funext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [sumEN, uniformSumDensity, hx]
  rw [he, withDensity_indicator_one measurableSet_Icc]
  rfl

private lemma sumEN_conv (n : ℕ) : sumEN n ⋆ₗ sumEN 0 = sumEN (n + 1) := by
  funext x
  have he : (fun y => sumEN n y * sumEN 0 (-y + x)) =
      (Icc (x - 1) x).indicator (sumEN n) := by
    funext y
    have hm : -y + x ∈ Icc (0 : ℝ) 1 ↔ y ∈ Icc (x - 1) x := by
      simp only [mem_Icc]
      constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
    by_cases hx : y ∈ Icc (x - 1) x
    · simp [sumEN, uniformSumDensity, hx, hm.mpr hx]
    · simp [sumEN, uniformSumDensity, hx, mt hm.mp hx]
  rw [lconvolution_def, he, lintegral_indicator measurableSet_Icc]
  change _ = ENNReal.ofReal (∫ y in (x - 1)..x, uniformSumDensity n y)
  rw [intervalIntegral.integral_of_le (by linarith : x - 1 ≤ x),
    ← integral_Icc_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal
      (uniformSumDensity_integrable n).integrableOn (ae_of_all _ (uniformSumDensity_nonneg n))]
  rfl

private lemma sum_map (n : ℕ) :
    (Measure.pi fun _ : Fin (n + 1) => uniform16).map (fun u => ∑ i, u i) =
      volume.withDensity (sumEN n) := by
  induction n with
  | zero =>
    rw [sumEN_zero]
    rw [show (fun u : Fin 1 → ℝ => ∑ i, u i) = fun u => u default from
      funext fun _ => Fintype.sum_unique _]
    exact (measurePreserving_funUnique uniform16 (Fin 1)).map_eq
  | succ n ih =>
    let μ := Measure.pi fun _ : Fin (n + 1) => uniform16
    let S : (Fin (n + 1) → ℝ) → ℝ := fun u => ∑ i, u i
    have hS : Measurable S := by unfold S; fun_prop
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) => ℝ) 0
    have hE : (Measure.pi fun _ : Fin (n+2) => uniform16).map E = uniform16.prod μ :=
      (measurePreserving_piFinSuccAbove (α := fun _ : Fin (n+2) => ℝ) (fun _ => uniform16) 0).map_eq
    have he : (fun u : Fin (n+2) → ℝ => ∑ i, u i) =
        (fun p : ℝ × ℝ => p.1 + p.2) ∘ (Prod.map id S) ∘ E := by
      funext u
      rw [Fin.sum_univ_succ]
      change _ = u 0 + ∑ i : Fin (n+1), u ((0 : Fin (n+2)).succAbove i)
      simp
    have hp : Measurable (Prod.map (id : ℝ → ℝ) S) := measurable_id.prodMap hS
    rw [he, ← Measure.map_map (by fun_prop) (hp.comp E.measurable),
      ← Measure.map_map hp E.measurable, hE, ← Measure.map_prod_map _ _ measurable_id hS,
      Measure.map_id]
    change uniform16 ∗ μ.map S = _
    rw [Measure.conv_comm]
    change μ.map S = _ at ih
    rw [ih, ← sumEN_zero, conv_withDensity_eq_lconvolution
      (sumEN_measurable _) (sumEN_measurable _), sumEN_conv]

/-- The six-fold average occurring in every coordinate has this exact law. -/
theorem meanSix_map : blockLaw.map meanSix =
    volume.withDensity (fun x => ENNReal.ofReal (meanSixDensity x)) := by
  let S : UniformBlock → ℝ := fun u => ∑ i, u i
  let T : ℝ → ℝ := fun x => (6 : ℝ)⁻¹ * x
  let B : ℝ → ℝ≥0∞ := fun x => sumEN 5 (6 * x)
  have hT : Measurable T := by unfold T; fun_prop
  have hB : Measurable B := (sumEN_measurable 5).comp (by fun_prop)
  have he : meanSix = T ∘ S := by
    ext u
    simp only [meanSix, Function.comp_apply, S, T, div_eq_mul_inv, mul_comm]
  have he' : (fun x => ENNReal.ofReal (meanSixDensity x)) = ENNReal.ofReal 6 • B := by
    ext x
    simp only [meanSixDensity, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6),
      Pi.smul_apply, smul_eq_mul, B, sumEN]
  have hv : volume.map T = ENNReal.ofReal 6 • (volume : Measure ℝ) := by
    rw [show volume.map T = _ from Real.map_volume_mul_left (by norm_num : (6:ℝ)⁻¹ ≠ 0)]
    norm_num
  have hS : blockLaw.map S = volume.withDensity (sumEN 5) := sum_map 5
  rw [he, ← Measure.map_map hT (by unfold S; fun_prop), hS, he',
    withDensity_smul _ hB, ← withDensity_smul_measure, ← hv]
  ext1 s hs
  rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs),
    withDensity_apply _ hs, setLIntegral_map hs hB hT]
  apply lintegral_congr
  intro x
  simp [B, T]


/-- Change variables from the original probability space to the smooth density. -/
theorem integral_meanSix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : AEStronglyMeasurable g (blockLaw.map meanSix)) :
    (∫ u, g (meanSix u) ∂blockLaw) = ∫ x : ℝ, meanSixDensity x • g x := by
  rw [← integral_map meanSix_continuous.measurable.aemeasurable hg, meanSix_map,
    integral_withDensity_eq_integral_toReal_smul
      meanSixDensity_smooth.continuous.measurable.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (meanSixDensity_nonneg _)]

end HighDimPolya.Quantitative
