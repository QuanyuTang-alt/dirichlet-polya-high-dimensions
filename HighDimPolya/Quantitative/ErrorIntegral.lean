/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.RandomShift
public import HighDimPolya.Matrix.Parameters
import Mathlib.Tactic

/-! # Integrability of the randomized count errors -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory

open Set Filter Metric
open scoped Classical ENNReal
set_option maxHeartbeats 310000


open ContinuousLinearMap

variable {d L : ℕ} {t y : ℝ} {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)]

theorem randomShift_continuous (e : Fin L → Fin d) : Continuous (randomShift e) := by
  let f : Draw d → Fin d → ℝ := fun z j =>
    (if j ∈ Finset.univ.image e then meanSix (z (some j)) / L else meanSix (z (some j)) / d) / 10000
  have hf : Continuous f := by
    apply continuous_pi
    intro j
    have hj : Continuous (fun z : Draw d => meanSix (z (some j))) :=
      meanSix_continuous.comp (continuous_apply (some j))
    by_cases h : j ∈ Finset.univ.image e
    · simp only [f,h,ite_true]
      exact (hj.div_const _).div_const _
    · simp only [f,h,ite_false]
      exact (hj.div_const _).div_const _
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp hf

theorem innerParameter_continuous (d : ℕ) : Continuous (innerParameter (d := d)) :=
  meanSix_continuous.comp (continuous_apply none)

theorem trialFactor_continuous {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    {r : P → Ambient d} {x : P → ℝ} (hr : Continuous r) (hx : Continuous x)
    (hb : ∀ z, x z ∈ Icc 0 1) (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)] :
    Continuous (fun z => positiveMultiplierFactor Ω (trialSymbol d t (r z) (x z))
      (trialSymbol_continuous d t (r z) (x z)) (trialSymbol_nonneg d t (r z) (x z))
      (trialSymbol_integrable (trialLarge_pos hd) t (r z) (x z))) := by
  let S := closedBall (0 : Ambient d) (Real.sqrt (2*d))
  let b := S.indicator (fun _ => profile16 ((d:ℝ)/2))
  have hi : Integrable b (angularFrequencyMeasure d) := by
    refine (show Integrable b volume from ?_).smul_measure ENNReal.ofReal_ne_top
    exact (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  let g := fun z => trialSymbol d t (r z) (x z)
  let k := fun z => positiveMultiplierKernel Ω (g z)
  have hk (z) : MemLp (k z) 2 (angularFrequencyMeasure d) :=
    positiveMultiplierKernel_memLp Ω _ (trialSymbol_continuous _ _ _ _)
      (trialSymbol_nonneg _ _ _ _) (trialSymbol_integrable (trialLarge_pos hd) _ _ _)
  refine continuous_l2KernelEvaluation_of_dominated _ k hk ?_ _ (hi.const_mul (realVolume Ω)) ?_
  · intro ξ
    have hv := (trialSymbol_joint_smooth d t).continuous.comp
      (hx.prodMk (hr.prodMk (continuous_const (y := ξ))))
    change Continuous (fun z => g z ξ) at hv
    exact (Complex.continuous_ofReal.comp hv.sqrt).smul (continuous_const (y := planeWaveVector Ω ξ))
  · intro z ξ
    unfold k g
    rw [positiveMultiplierKernel_sq_norm Ω _ (trialSymbol_nonneg _ _ _ _)]
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ realVolume Ω from ENNReal.toReal_nonneg)
    by_cases h : ξ ∈ S
    · unfold b
      rw [indicator_of_mem h]
      exact (trialSymbol_upper hd ht _ (hb z) _).trans (scaledSymbol16_le (trialFactor_pos hd ht) _)
    have ht' : Real.sqrt (2*d) < ‖ξ‖ := by simpa [S] using h
    have hp := trialLarge_pos hd
    have hu := (Real.sqrt_lt (by positivity : (0:ℝ) ≤ 2*d) (norm_nonneg ξ)).mp ht'
    unfold b
    rw [indicator_of_notMem h,trialSymbol,
      trialZeta_zero ((le_div_iff₀ (by positivity : (0:ℝ) < d)).mpr hu.le),zero_mul]

theorem trialError_integrable (hd : trialStart ≤ d) (hs : MeasurableSet Ω)
    (ht : |t| ≤ 8 * Real.log (scale d)) (hy : y ∈ levelRange d)
    {e : Fin L → Fin d} (he : Function.Injective e) :
    Integrable (fun z => trialError hd Ω t (randomShift e z) (innerParameter z) y) (drawLaw d) := by
  let x := fun z : Draw d => max 0 (min 1 (innerParameter z))
  have hx : Continuous x := continuous_const.max (continuous_const.min (innerParameter_continuous d))
  have hb (z) : x z ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have hA := trialFactor_continuous hd ht (randomShift_continuous e) hx hb Ω
  let g := fun z => trialSymbol d t (randomShift e z) (x z)
  let A := fun z => positiveMultiplierCompression Ω (g z)
    (trialSymbol_continuous d t (randomShift e z) (x z))
    (trialSymbol_nonneg d t (randomShift e z) (x z))
    (trialSymbol_integrable (trialLarge_pos hd) t (randomShift e z) (x z))
  have hL : 0 < scale d := by have := trialLarge_pos hd; unfold scale; positivity
  have hy' : 0 < y := (by positivity : 0 < 1 / scale d).trans_le hy.1
  have hm := measurable_pairedCompactCountAbove_of_continuous true A (fun _ => y)
    ((adjoint.continuous.comp hA).clm_comp hA) continuous_const
    (fun _ => compact_positive_compression _ _ _ _ _)
    (fun _ => (positiveMultiplierCompression_isPositive _ _ _ _ _).isSelfAdjoint) (fun _ => hy')
  have hi : Integrable (fun z => (compactInclusiveCount (A z) y : ℝ)) (drawLaw d) := by
    refine (integrable_const
      (compactInclusiveCount (scaledCompression hs (trialFactor_pos hd ht)) y : ℝ)).mono' ?_ ?_
    · exact ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hm).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (trial_count_le _ _ _ _ _ hy' hs (randomShift e z)
      (trialSymbol_upper hd ht _ (hb z)))
  refine (hi.sub (integrable_const
    (referenceMass Ω (scaledSymbol16 d (timeFactor d t)) y))).congr ?_
  filter_upwards [ae_randomShift he] with z hz
  have heq : x z = innerParameter z := by
    unfold x
    rw [min_eq_right hz.2.2,max_eq_right hz.2.1]
  simp only [Pi.sub_apply,A,g,heq,trialError,countError,
    referenceMass_eq _ (randomShift e z) (trialSymbol_superlevel hd ht hz.1 hz.2 hy)]

theorem errorChange_integrable (hd : trialStart ≤ d) (hs : MeasurableSet Ω)
    (ht : |t| ≤ 8 * Real.log (scale d)) (hw : profile16 t ∈ levelRange d)
    (hy : y ∈ levelRange d) {e : Fin L → Fin d} (he : Function.Injective e) :
    Integrable (errorChange hd Ω t y e) (drawLaw d) :=
  (trialError_integrable hd hs ht hw he).sub (trialError_integrable hd hs ht hy he)

theorem layerDeficit_of_average (hd : trialStart ≤ d) (ho : IsOpen Ω) (hp : 0 < volume Ω)
    (hf : volume Ω < ⊤) {C : ℝ} (ht : |t| ≤ 8 * Real.log (scale d))
    (hw : profile16 t ∈ levelRange d) (hy : y ∈ levelRange d)
    {e : Fin L → Fin d} (he : Function.Injective e)
    (hb : |∫ z, errorChange hd Ω t y e z ∂drawLaw d| ≤ C) :
    layerDeficit ho.measurableSet (trialFactor_pos hd ht) y ≤ gap Ω + C :=
  layerDeficit_of_errorChange hd ho hp hf ht hw hy he
    (errorChange_integrable hd ho.measurableSet ht hw hy he) hb

end HighDimPolya.Quantitative
end
end
