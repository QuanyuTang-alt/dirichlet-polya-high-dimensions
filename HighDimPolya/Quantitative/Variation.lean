/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.ErrorIntegral
public import HighDimPolya.Quantitative.Reduction
import Mathlib.Tactic

/-! # From the average change of the randomized trial count to the spectral bound -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory

open Set Filter Metric
open scoped Classical ENNReal
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

theorem retainedDim_bounds : ∀ᶠ d : ℕ in atTop, 17 ≤ retainedDim d ∧ retainedDim d ≤ d := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ),
    tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 5),
    scale_tendsto.eventually_ge_atTop 1, log_pow_le_scale 2] with d hd hlog hs hL
  change 5 ≤ Real.log (d:ℝ) at hlog
  constructor
  · have h : (17:ℝ) ≤ retainedDim d :=
      (show (17:ℝ) ≤ Real.log d ^ 2 by nlinarith).trans (Nat.le_ceil _)
    exact_mod_cast h
  · have h : (retainedDim d:ℝ) ≤ d := calc
      _ ≤ scale d := (retainedDim_le hd).trans hL
      _ ≤ scale d ^ 512 := le_self_pow₀ hs (by decide)
      _ = _ := scale_pow d
    exact_mod_cast h

/-- The average in the localization argument uses the actual product
probability law, a chosen frame of L coordinates, and the original
frequency multiplier with both cutoffs. -/
def VariationEstimate (B : ℝ) (k : ℕ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ hd : trialStart ≤ d, ∀ Ω : Set (Ambient d), IsOpen Ω →
    0 < volume Ω → ∀ hf : volume Ω < ⊤,
    letI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
    ∀ e : Fin (retainedDim d) → Fin d, Function.Injective e →
      radialWeylDensity d * (∫ v, ‖domainFourierIndicator Ω v‖^2 * frameWeight e v
        ∂angularFrequencyMeasure d) ≤ 5 * (retainedDim d:ℝ) / d * quantumHeatScale Ω →
      ∀ t y : ℝ, profile16 t ∈ levelInterval d → |y-profile16 t| ≤ width d →
        |∫ z, errorChange hd Ω t y e z ∂drawLaw d| ≤ levelCost B k d * quantumHeatScale Ω

theorem localization_of_variation {A B : ℝ} {k : ℕ} (hAB : A ≤ B)
    (h : VariationEstimate A k) :
    ∀ᶠ d : ℕ in atTop, ∀ Ω : Set (Ambient d), ∀ ho : IsOpen Ω,
      0 < volume Ω → volume Ω < ⊤ → ∀ x ∈ levelInterval d, ∀ hc : 0 < centerFactor d x,
        ∀ y : ℝ, |y-x| ≤ width d →
          layerDeficit ho.measurableSet hc y ≤ gap Ω + levelCost B k d * quantumHeatScale Ω := by
  filter_upwards [h,window_bounds,width_small,scale_tendsto.eventually_ge_atTop 17,
    retainedDim_bounds,eventually_ge_atTop trialStart] with d hh hw hr hL hR hd
  intro Ω ho hp hf x hx hc y hy
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  have hdim := trialLarge_pos hd
  obtain ⟨e,he,hf₀⟩ := exists_frame hdim hR.2 ho.measurableSet hp hf
  have hx' := hw.2.2.2 x hx x (by rw [sub_self,abs_zero]; exact hr.1.le)
  have heq := profile16_inverse (hw.1.trans_le hx.1)
  have ht := profileInverse16_bound hL hx'.1 hx'.2
  have ha := hh hd Ω ho hp hf e he hf₀ (profileInverse16 x) y (by rwa [heq]) (by rwa [heq])
  have hl := layerDeficit_of_average hd ho hp hf ht (by rwa [heq]) (hw.2.2.2 x hx y hy) he ha
  refine hl.trans (add_le_add_right ?_ _)
  refine mul_le_mul_of_nonneg_right ?_ (quantumHeatScale_pos hdim ho.measurableSet hp hf).le
  apply mul_le_mul_of_nonneg_right hAB
  have hw' := hr.1
  have hl' := Real.log_nonneg (show 1 ≤ (d:ℝ) by exact_mod_cast hdim)
  have hs : 0 < scale d := by linarith
  positivity

end HighDimPolya.Quantitative
end
end
