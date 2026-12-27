/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.TraceLayers
public import HighDimPolya.Quantitative.Closing
public import HighDimPolya.Quantitative.SquareTrace
public import HighDimPolya.Endpoint.TestTrace
import Mathlib.Tactic

/-! # Averaging the actual relative counts -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory

open Set Filter Metric
open scoped Classical ENNReal
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {Ω : Set (Ambient d)} {c ρ l r : ℝ} {k : ℝ → ℝ}
  (hs : MeasurableSet Ω) (hc : 0 < c)

theorem SmoothingKernel.outside (hk : SmoothingKernel ρ k) {x y : ℝ}
    (hx : x ∈ Icc l r) (hy : y ∉ Icc (l-ρ) (r+ρ)) : k (y-x) = 0 := by
  apply hk.vanish
  rintro ⟨h₁,h₂⟩
  exact hy ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem traceDeficit_average [IsFiniteMeasure (volume.restrict Ω)]
    (hd : 0 < d) (hk : SmoothingKernel ρ k) (hl : ρ < l) (r : ℝ) :
    IntegrableOn (fun x => traceDeficit hs hc (fun y => k (y-x))) (Icc l r) ∧
      (∫ x in Icc l r, tent l r x * traceDeficit hs hc (fun y => k (y-x))) =
        traceDeficit hs hc (smoothedTent l r k) := by
  let D := layerDeficit hs hc
  let S := Icc l r
  let Y := Icc (l-ρ) (r+ρ)
  have hD : IntegrableOn D Y := layerDeficit_integrableOn hs hc hd (sub_pos.mpr hl)
  obtain ⟨C,hC⟩ := hk.compact.exists_bound_of_continuous hk.smooth.continuous
  have hK : Continuous (fun z : ℝ × ℝ => k (z.2 - z.1)) :=
    hk.smooth.continuous.comp (continuous_snd.sub continuous_fst)
  have hi (w : ℝ → ℝ) (hw : IntegrableOn w S) :
      Integrable (fun z : ℝ × ℝ => w z.1 * (k (z.2-z.1) * D z.2))
        ((volume.restrict S).prod (volume.restrict Y)) := by
    have h := (Integrable.mul_prod hw hD).bdd_mul hK.aestronglyMeasurable
      (c := C) (Eventually.of_forall fun z => hC _)
    simp_rw [mul_left_comm (k _) (w _)] at h
    exact h
  have hx (x : ℝ) (hx : x ∈ S) : traceDeficit hs hc (fun y => k (y-x)) =
      ∫ y in Y, k (y-x) * D y :=
    traceDeficit_restrict hs hc (sub_pos.mpr hl) (fun _ hy => hk.outside hx hy)
  constructor
  · have h := hi (fun _ => 1) (integrableOn_const (by unfold S; finiteness))
    simp only [one_mul] at h
    refine h.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet S from measurableSet_Icc)] with x hxs
    exact (hx x hxs).symm
  · rw [traceDeficit_restrict hs hc (sub_pos.mpr hl) (b := r+ρ) (fun _ hy => hk.smoothed_zero hy)]
    apply Eq.trans _ (average_layers (w := tent l r) (k := fun x y => k (y-x))
      (f := D) (hi _ (tent_integrable l r)))
    apply setIntegral_congr_fun measurableSet_Icc
    exact fun x hxs => congrArg (tent l r x * ·) (hx x hxs)

theorem traceDeficit_smoothed [IsFiniteMeasure (volume.restrict Ω)]
    (hd : 0 < d) (hk : SmoothingKernel ρ k) (hl : ρ < l) (r : ℝ) :
    let φ := testPrimitive (smoothedTent l r k)
    traceDeficit hs (zero_lt_one' ℝ) (smoothedTent l r k) =
      realVolume Ω * (∫ ξ, φ (radialSymbol16 d ξ) ∂angularFrequencyMeasure d) -
        ∑' i : RadialEigenIndex16 hs, φ i.1.re := by
  have hh := (hk.smoothed_smooth l r).continuous
  have h := (traceDeficit_primitive hs (zero_lt_one' ℝ) hd hh.measurable
    (hh.integrable_of_hasCompactSupport (hk.smoothed_compact l r)) (sub_pos.mpr hl)
    (fun y hy => hk.smoothed_zero (fun h => hy.not_ge h.1))).2
  have he : scaledSymbol16 d 1 = radialSymbol16 d := by
    ext ξ
    simp [scaledSymbol16,radialSymbol16]
  rw [he,scaledCompression,scaledTop_one] at h
  exact h

/-- Averaging over the support loses no constant. The pointwise
hypothesis is only needed within one kernel radius of the center. -/
theorem traceDeficit_le [IsFiniteMeasure (volume.restrict Ω)]
    (hd : 0 < d) (hk : SmoothingKernel ρ k) {x B : ℝ} (hx : ρ < x)
    (h : ∀ y : ℝ, |y-x| ≤ ρ → layerDeficit hs hc y ≤ B) :
    traceDeficit hs hc (fun y => k (y-x)) ≤ B := by
  have hz (y : ℝ) (hy : y < x-ρ) : k (y-x) = 0 :=
    hk.translated_zero (by rw [abs_sub_comm]; exact lt_of_lt_of_le (by linarith) (le_abs_self _))
  have hi := (hk.smooth.continuous.integrable_of_hasCompactSupport
    (μ := volume) hk.compact).comp_sub_right x
  have hi' := (traceDeficit_primitive hs hc hd (hk.smooth.continuous.comp
    (continuous_id.sub continuous_const)).measurable hi (sub_pos.mpr hx) hz).1
  rw [traceDeficit,setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
    rw [hz y ((le_of_not_gt hy).trans_lt (sub_pos.mpr hx)),zero_mul])]
  calc
    _ ≤ ∫ y, k (y-x) * B := by
      apply integral_mono hi' (hi.mul_const B)
      intro y
      by_cases hy : |y-x| ≤ ρ
      · exact mul_le_mul_of_nonneg_left (h y hy) (hk.nonneg _)
      · simp [hk.translated_zero (lt_of_not_ge hy)]
    _ = B := by rw [integral_mul_const,hk.translated_mass,one_mul]

end HighDimPolya.Quantitative
end
end
