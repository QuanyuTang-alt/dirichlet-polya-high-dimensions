/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.TraceAverage
public import HighDimPolya.Quantitative.ConvexRadial
import Mathlib.Tactic

/-! # Reduction of the power saving to spectral estimates -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory

open Set Filter Metric
open scoped Classical ENNReal
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

def centerFactor (d : ℕ) (y : ℝ) := timeFactor d (profileInverse16 y)

theorem centerFactor_pos :
    ∀ᶠ d : ℕ in atTop, ∀ y ∈ levelInterval d, 0 < centerFactor d y := by
  filter_upwards [scale_tendsto.eventually_ge_atTop 17, window_bounds, time_bounds,
    scale_estimates 0] with d hL hw ht hs
  intro y hy
  have h := hw.2.2.2 y hy y (by rw [sub_self,abs_zero]; exact hs.1.le)
  exact (by norm_num : (0:ℝ) < 9/10).trans_le (ht _ (profileInverse16_bound hL h.1 h.2)).1

theorem width_small :
    ∀ᶠ d : ℕ in atTop, 0 < width d ∧ 2 * width d < 1 / scale d ∧ width d < leftLevel d := by
  filter_upwards [scale_tendsto.eventually_ge_atTop 3,scale_estimates 0] with d hs hw
  have hp : 0 < scale d := by linarith
  have hu : 2 * scale d < (width d)⁻¹ := by
    rw [width_inv_eq]
    exact (show 2 * scale d < scale d ^ 2 by nlinarith).trans_le
      ((pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 32)).trans (Nat.le_ceil _))
  rw [← one_div,lt_div_iff₀ hw.1] at hu
  exact ⟨hw.1, (lt_div_iff₀ hp).mpr (by linarith),
    (lt_div_iff₀ hp).mpr (by linarith)⟩

/-- A fixed mollifier, rescaled to the mesh size for each dimension. -/
def levelKernel (φ : ℝ → ℝ) (d : ℕ) := SmoothingKernel.scaledKernel φ (width d)

/-- This implication uses the actual compact operators for both time
parameters, with the same mollifier and the same positive level. -/
theorem deficit_of_localization_and_dilation (B : ℝ) (hB : 578 ≤ B)
    (hC : 68 * radial16Constant ≤ B) (k : ℕ)
    {φ : ℝ → ℝ} (hφ : SmoothingKernel 1 φ)
    (hloc : ∀ᶠ d : ℕ in atTop, ∀ Ω : Set (Ambient d), ∀ ho : IsOpen Ω,
      0 < volume Ω → volume Ω < ⊤ → ∀ x ∈ levelInterval d, ∀ hc : 0 < centerFactor d x,
        ∀ y : ℝ, |y-x| ≤ width d →
          layerDeficit ho.measurableSet hc y ≤ gap Ω + levelCost B k d * quantumHeatScale Ω)
    (hdilate : ∀ᶠ d : ℕ in atTop, ∀ Ω : Set (Ambient d), ∀ ho : IsOpen Ω,
      0 < volume Ω → volume Ω < ⊤ → ∀ x ∈ levelInterval d, ∀ hc : 0 < centerFactor d x,
        let h := fun y => levelKernel φ d (y-x)
        |centerFactor d x ^ ((d:ℝ)/2) * traceDeficit ho.measurableSet hc h -
          traceDeficit ho.measurableSet zero_lt_one h| ≤ dilationCost B d * quantumHeatScale Ω) :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ Ω : Set (Ambient d),
      IsOpen Ω → 0 < volume Ω → volume Ω < ⊤ → ∀ E : ℝ, 0 < E →
      DirichletPolya.weyl Ω E - (DirichletPolya.countingFunction Ω E : ℝ) ≥
        (1 - C * (d : ℝ) ^ (-(1:ℝ)/1024)) * DirichletPolya.alpha Ω E *
          DirichletPolya.weyl Ω E := by
  let D : {d : ℕ} → Set (Ambient d) → ℝ → ℝ := fun {d} Ω x =>
    if hs : MeasurableSet Ω then
      if hc : 0 < centerFactor d x then
        traceDeficit hs hc (fun y => levelKernel φ d (y-x))
      else 0
    else 0
  let D₀ : {d : ℕ} → Set (Ambient d) → ℝ → ℝ := fun {d} Ω x =>
    if hs : MeasurableSet Ω then
      traceDeficit hs zero_lt_one (fun y => levelKernel φ d (y-x))
    else 0
  refine deficit_of_trace_estimates B hB k D D₀ ?_ ?_ ?_
  · filter_upwards [hloc,centerFactor_pos,width_small,eventually_gt_atTop 0] with d hl hc hw hd
    intro Ω ho hv hf x hx
    have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
    dsimp only [D]
    rw [dite_eq_left ho.measurableSet,dite_eq_left (hc x hx)]
    exact traceDeficit_le _ _ hd (hφ.scale_kernel hw.1) (hw.2.2.trans_le hx.1)
      (hl Ω ho hv hf x hx (hc x hx))
  · filter_upwards [hdilate,centerFactor_pos,layerMass_at_level] with d hl hc hm
    intro Ω ho hv hf x hx
    dsimp only [D,D₀]
    rw [dite_eq_left ho.measurableSet,dite_eq_left (hc x hx),dite_eq_left ho.measurableSet,(hm x hx).2]
    exact hl Ω ho hv hf x hx (hc x hx)
  · filter_upwards [width_small,eventually_ge_atTop 16] with d hw hd₁₆
    have hd : 0 < d := by omega
    intro Ω ho hv hf
    have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
    have hk : SmoothingKernel (width d) (levelKernel φ d) := hφ.scale_kernel hw.1
    obtain ⟨hi,he⟩ := traceDeficit_average ho.measurableSet zero_lt_one hd hk hw.2.2 (rightLevel d)
    simp only [D₀,levelInterval,dite_eq_left ho.measurableSet]
    refine ⟨hi,?_⟩
    rw [he,traceDeficit_smoothed _ hd hk hw.2.2]
    have hΛ : 0 < scale d := by unfold scale; positivity
    have hl := radial_smoothed_trace_lower hd₁₆ ho.measurableSet hv hf hk hΛ hw.2.1
    rw [scale_rate] at hl
    apply le_trans _ hl
    apply mul_le_mul_of_nonneg_right _ (quantumHeatScale_pos hd ho.measurableSet hv hf).le
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right hC (by unfold rate; positivity)) _

end HighDimPolya.Quantitative
end
end
