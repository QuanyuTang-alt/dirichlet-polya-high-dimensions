/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.RotationRestriction
public import HighDimPolya.Quantitative.ErrorIntegral
import Mathlib.Tactic

/-! # Averaging the split of the trial count error -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate
set_option maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {e : Fin L → Fin d} {t y : ℝ}
  {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)]

def rowSymbol16 (e : Fin L → Fin d) (s : Bool) (i : AllRows16 d L)
    (t : ℝ) (r : Ambient d) (x : ℝ) (ξ : Ambient d) :=
  rotationRow16 e s i ξ * trialSymbol d t r x ξ

section Symbol

variable (e : Fin L → Fin d) (s : Bool) (i : AllRows16 d L)
  (t : ℝ) (r : Ambient d) (x : ℝ)

theorem rowSymbol16_continuous : Continuous (rowSymbol16 e s i t r x) :=
  (rotationRow16_continuous e s i).mul (trialSymbol_continuous d t r x)

theorem rowSymbol16_nonneg (ξ : Ambient d) : 0 ≤ rowSymbol16 e s i t r x ξ :=
  mul_nonneg (rotationRow16_mem e s i ξ).1 (trialSymbol_nonneg _ _ _ _ _)

theorem rowSymbol16_le (ξ : Ambient d) :
    rowSymbol16 e s i t r x ξ ≤ trialSymbol d t r x ξ :=
  mul_le_of_le_one_left (trialSymbol_nonneg _ _ _ _ _) (rotationRow16_mem e s i ξ).2

theorem rowSymbol16_integrable (hd : 0 < d) :
    Integrable (rowSymbol16 e s i t r x) (angularFrequencyMeasure d) := by
  refine (trialSymbol_integrable hd t r x).mono'
    (rowSymbol16_continuous _ _ _ _ _ _).aestronglyMeasurable ?_
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (rowSymbol16_nonneg _ _ _ _ _ _ _)]
  exact rowSymbol16_le e s i t r x ξ

def rowFactor16 (hd : 0 < d) (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)] :=
  positiveMultiplierFactor Ω _ (rowSymbol16_continuous e s i t r x)
    (rowSymbol16_nonneg e s i t r x) (rowSymbol16_integrable e s i t r x hd)

theorem rowFactor16_eq (hd : 0 < d) (hs : MeasurableSet Ω) :
    rowFactor16 e s i t r x hd Ω =
    (unitMultiplier16 _ ((rotationSystem16 e).sideWeight_measurable s i)
      ((rotationSystem16 e).sideWeight_bound s i)).comp
      (positiveMultiplierFactor Ω _ (trialSymbol_continuous d t r x)
        (trialSymbol_nonneg d t r x) (trialSymbol_integrable hd t r x)) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  unfold rowFactor16
  let F := positiveMultiplierFactor Ω _ (trialSymbol_continuous d t r x)
    (trialSymbol_nonneg d t r x) (trialSymbol_integrable hd t r x)
  rw [comp_apply]
  filter_upwards [positiveMultiplierFactor_fourier hs _ (rowSymbol16_continuous e s i t r x)
    (rowSymbol16_nonneg e s i t r x) (rowSymbol16_integrable e s i t r x hd) v,
    unitMultiplier16_coe _ ((rotationSystem16 e).sideWeight_measurable s i)
      ((rotationSystem16 e).sideWeight_bound s i) (F v),
    positiveMultiplierFactor_fourier hs _ (trialSymbol_continuous d t r x)
      (trialSymbol_nonneg d t r x) (trialSymbol_integrable hd t r x) v] with ξ h h₁ h₂
  unfold F at h₁
  rw [h,h₁,h₂,rotationRow16_sqrt,rowSymbol16,Real.sqrt_mul (rotationRow16_mem e s i ξ).1,
    Complex.ofReal_mul,mul_assoc]

end Symbol

theorem boundedReference16_integrable (hd : 0 < d) (hy : 0 < y)
    (Ω : Set (Ambient d)) (f : Draw d → Ambient d → ℝ)
    (hc : Continuous (Function.uncurry f)) (hz : ∀ z ξ, (2:ℝ)*d ≤ ‖ξ‖^2 → f z ξ = 0) :
    Integrable (fun z => referenceMass Ω (f z) y) (drawLaw d) := by
  let B := Metric.closedBall (0 : Ambient d) (Real.sqrt (2*d))
  let μ := angularFrequencyMeasure d
  have hi : Integrable (B.indicator (fun _ => (1:ℝ))) μ := by
    refine (show Integrable (B.indicator (fun _ => (1:ℝ))) volume from ?_).smul_measure ENNReal.ofReal_ne_top
    exact (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  let g := fun (z : Draw d) => {ξ | y ≤ f z ξ}.indicator (fun _ => (1:ℝ))
  have hm : StronglyMeasurable (Function.uncurry g) :=
    (stronglyMeasurable_const (b := (1:ℝ))).indicator
      (measurableSet_le (measurable_const (a := y)) hc.measurable)
  have hle (z : Draw d) (ξ : Ambient d) :
      ‖g z ξ‖ ≤ B.indicator (fun _ => (1:ℝ)) ξ := by
    by_cases h : ξ ∈ B
    · rw [Set.indicator_of_mem h]
      simp only [g,Set.indicator]
      split <;> norm_num
    have hξ : Real.sqrt (2*d) < ‖ξ‖ := by simpa [B] using h
    have hr := (Real.sqrt_lt (by positivity : (0:ℝ) ≤ 2*d) (norm_nonneg ξ)).mp hξ
    have hf := hz z ξ hr.le
    rw [Set.indicator_of_notMem h]
    unfold g
    rw [Set.indicator_of_notMem (show ξ ∉ {η | y ≤ f z η} by simpa [hf] using hy),norm_zero]
  have h (z : Draw d) : ‖∫ ξ, g z ξ ∂μ‖ ≤ ∫ ξ, B.indicator (fun _ => (1:ℝ)) ξ ∂μ :=
    norm_integral_le_of_norm_le hi (ae_of_all _ (hle z))
  have hg := (integrable_const (μ := drawLaw d)
    (∫ ξ, B.indicator (fun _ => (1:ℝ)) ξ ∂μ)).mono'
      (hm.integral_prod_right (ν := μ)).aestronglyMeasurable (ae_of_all _ h)
  exact hg.const_mul (realVolume Ω)

theorem rowReference16_integrable (hd : 0 < d) (t : ℝ) (hy : 0 < y)
    (Ω : Set (Ambient d)) (e : Fin L → Fin d) (s : Bool) (i : AllRows16 d L) :
    Integrable (fun z => referenceMass Ω
      (rowSymbol16 e s i t (randomShift e z) (innerParameter z)) y) (drawLaw d) := by
  let f := fun (z : Draw d) (ξ : Ambient d) =>
    rowSymbol16 e s i t (randomShift e z) (innerParameter z) ξ
  have he : Continuous fun z : Draw d × Ambient d =>
      (innerParameter z.1, randomShift e z.1,z.2) :=
    ((innerParameter_continuous d).comp continuous_fst).prodMk
      (((randomShift_continuous e).comp continuous_fst).prodMk continuous_snd)
  have hp : Continuous fun z : Draw d × Ambient d => rotationRow16 e s i z.2 :=
    (rotationRow16_continuous e s i).comp continuous_snd
  have hq := (trialSymbol_joint_smooth d t).continuous.comp he
  have hc := hp.mul hq
  change Continuous (Function.uncurry f) at hc
  apply boundedReference16_integrable hd hy Ω f hc
  intro z ξ hξ
  unfold f rowSymbol16 trialSymbol
  rw [trialZeta_zero ((le_div_iff₀ (by positivity : (0:ℝ) < d)).mpr hξ),zero_mul,mul_zero]

variable (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
  (hy : y ∈ levelRange d) (he : Function.Injective e)

def rowCount16 (hd : trialStart ≤ d) (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]
    (t y : ℝ) (e : Fin L → Fin d) (s : Bool) (i : AllRows16 d L) (z : Draw d) : ℝ :=
  compactInclusiveCount (positiveMultiplierCompression Ω _
    (rowSymbol16_continuous e s i t (randomShift e z) (innerParameter z))
    (rowSymbol16_nonneg e s i t (randomShift e z) (innerParameter z))
    (rowSymbol16_integrable e s i t (randomShift e z) (innerParameter z) (trialLarge_pos hd))) y

def rowError16 (hd : trialStart ≤ d) (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]
    (t y : ℝ) (e : Fin L → Fin d) (s : Bool) (i : AllRows16 d L) (z : Draw d) : ℝ :=
  rowCount16 hd Ω t y e s i z -
    referenceMass Ω (rowSymbol16 e s i t (randomShift e z) (innerParameter z)) y

include ht hy he in
theorem rowCount16_integrable (hs : MeasurableSet Ω) (s : Bool) (i : AllRows16 d L) :
    Integrable (rowCount16 hd Ω t y e s i) (drawLaw d) := by
  let x := fun z : Draw d => max 0 (min 1 (innerParameter z))
  have hx : Continuous x := continuous_const.max (continuous_const.min (innerParameter_continuous d))
  have hb (z) : x z ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  let F := fun z => rowFactor16 e s i t (randomShift e z) (x z) (trialLarge_pos hd) Ω
  have hF : Continuous F := by
    have h := trialFactor_continuous hd ht (randomShift_continuous e) hx hb Ω
    have hM := continuous_const (X := Draw d)
      (y := unitMultiplier16 _ ((rotationSystem16 e).sideWeight_measurable s i)
        ((rotationSystem16 e).sideWeight_bound s i))
    exact (hM.clm_comp h).congr (fun z => (rowFactor16_eq _ _ _ _ _ _ _ hs).symm)
  let B := fun z => (adjoint (F z)).comp (F z)
  have hL : 0 < scale d := by have := trialLarge_pos hd; unfold scale; positivity
  have hy' : 0 < y := (by positivity : 0 < 1 / scale d).trans_le hy.1
  have hm := measurable_pairedCompactCountAbove_of_continuous true B (fun _ => y)
    ((adjoint.continuous.comp hF).clm_comp hF) continuous_const
    (fun z => (show IsCompactOperator (F z) from compact_positive_factor16 _ _ _ _ _).clm_comp
      (adjoint (F z)))
    (fun _ => (positiveMultiplierCompression_isPositive _ _ _ _ _).isSelfAdjoint) (fun _ => hy')
  have hi : Integrable (fun z => (compactInclusiveCount (B z) y : ℝ)) (drawLaw d) := by
    refine (integrable_const
      (compactInclusiveCount (scaledCompression hs (trialFactor_pos hd ht)) y : ℝ)).mono' ?_ ?_
    · exact ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hm).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (trial_count_le _ _ _ _ _ hy' hs (randomShift e z) fun ξ =>
      (rowSymbol16_le e s i t (randomShift e z) (x z) ξ).trans
        (trialSymbol_upper hd ht _ (hb z) ξ))
  refine hi.congr ?_
  filter_upwards [ae_randomShift he] with z hz
  have heq : x z = innerParameter z := by
    unfold x
    rw [min_eq_right hz.2.2,max_eq_right hz.2.1]
  dsimp only [B,F]
  rw [heq]
  rfl

include ht hy he in
theorem rowError16_integrable (hs : MeasurableSet Ω) (s : Bool) (i : AllRows16 d L) :
    Integrable (rowError16 hd Ω t y e s i) (drawLaw d) := by
  have hL : 0 < scale d := by have := trialLarge_pos hd; unfold scale; positivity
  have hy' : 0 < y := (by positivity : 0 < 1 / scale d).trans_le hy.1
  exact (rowCount16_integrable hd ht hy he hs s i).sub
    (rowReference16_integrable (trialLarge_pos hd) t hy' Ω e s i)

/-- The actual signed cost of rotating the operator. Off the unit cube
its value is immaterial, since that set has zero probability. -/
def indexChange16 (hd : trialStart ≤ d) (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]
    (ht : |t| ≤ 8 * Real.log (scale d)) (hy : y ∈ levelRange d)
    (he : Function.Injective e) (z : Draw d) : ℝ := by
  classical
  exact if hz : ∀ j, ∀ k, z j k ∈ Icc 0 1 then
    let T := rotationData16 hd ht (meanSix_mem (hz none)).1 he
      (fun j => meanSix_mem (hz (some j))) hy
    T.restrictedIndex (retainedRow16 e)
      (restrictedS16 (trialLarge_pos hd) e Ω + restrictedD16 (trialLarge_pos hd) e Ω) -
    T.restrictedIndex (retainedRow16 e) (restrictedS16 (trialLarge_pos hd) e Ω)
  else 0

theorem rotationData16_rowError (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]
    {z : Draw d} (hz : ∀ j, ∀ k, z j k ∈ Icc 0 1) (s : Bool) (i : AllRows16 d L) :
    let T := rotationData16 hd ht (meanSix_mem (hz none)).1 he
      (fun j => meanSix_mem (hz (some j))) hy
    T.error Ω s i = rowError16 hd Ω t y e s i z := by
  intro T
  change T.error Ω s i = countError Ω _
    (rowSymbol16_continuous e s i t (randomShift e z) (innerParameter z))
    (rowSymbol16_nonneg e s i t (randomShift e z) (innerParameter z))
    (rowSymbol16_integrable e s i t (randomShift e z) (innerParameter z) (trialLarge_pos hd)) y
  exact rotationData16_error hd ht (meanSix_mem (hz none)).1 he
    (fun j => meanSix_mem (hz (some j))) hy Ω s i _ _ _

theorem trialError_split16 (hs : MeasurableSet Ω) {z : Draw d}
    (hz : ∀ j, ∀ k, z j k ∈ Icc 0 1) :
    trialError hd Ω t (randomShift e z) (innerParameter z) y = rowError16 hd Ω t y e false none z +
      (∑ i, (rowError16 hd Ω t y e false (some i) z - rowError16 hd Ω t y e true (some i) z)) +
      indexChange16 hd Ω ht hy he z := by
  have h := rotationData16_restricted_split hd ht (meanSix_mem (hz none)).1 he
    (fun j => meanSix_mem (hz (some j))) hy Ω hs
  have herr (s : Bool) (i : AllRows16 d L) := rotationData16_rowError hd ht hy he Ω hz s i
  dsimp only at herr
  simp_rw [herr] at h
  rw [indexChange16,dite_eq_left hz,← add_sub_assoc]
  exact h

theorem indexChange16_integrable (hs : MeasurableSet Ω) :
    Integrable (indexChange16 hd Ω ht hy he) (drawLaw d) := by
  have h := rowError16_integrable hd ht hy he hs
  refine ((trialError_integrable hd hs ht hy he).sub ((h false none).add
    (integrable_finsetSum Finset.univ (fun i _ => (h false (some i)).sub (h true (some i)))))).congr ?_
  filter_upwards [ae_draw_mem d] with z hz
  simp only [Pi.sub_apply,Pi.add_apply,trialError_split16 hd ht hy he hs hz,
    add_sub_cancel_left]

theorem trialError_mean_split16 (hs : MeasurableSet Ω) :
    (∫ z, trialError hd Ω t (randomShift e z) (innerParameter z) y ∂drawLaw d) =
      (∫ z, rowError16 hd Ω t y e false none z ∂drawLaw d) +
      (∑ i, ((∫ z, rowError16 hd Ω t y e false (some i) z ∂drawLaw d) -
        ∫ z, rowError16 hd Ω t y e true (some i) z ∂drawLaw d)) +
      ∫ z, indexChange16 hd Ω ht hy he z ∂drawLaw d := by
  have h := rowError16_integrable hd ht hy he hs
  have hi (i : RotationIndex16 d L) (_ : i ∈ Finset.univ) :=
    (h false (some i)).sub (h true (some i))
  have eq := integral_congr_ae ((ae_draw_mem d).mono (fun z hz =>
    trialError_split16 hd ht hy he hs hz))
  refine eq.trans ?_
  refine (integral_add ((h false none).add (integrable_finsetSum Finset.univ hi))
    (indexChange16_integrable hd ht hy he hs)).trans (congrArg₂ (· + ·) ?_ rfl)
  refine (integral_add (h false none) (integrable_finsetSum Finset.univ hi)).trans
    (congrArg₂ (· + ·) rfl ?_)
  refine (integral_finsetSum Finset.univ hi).trans ?_
  exact Finset.sum_congr rfl fun i _ =>
    integral_sub (h false (some i)) (h true (some i))

end HighDimPolya.Quantitative
end
end
