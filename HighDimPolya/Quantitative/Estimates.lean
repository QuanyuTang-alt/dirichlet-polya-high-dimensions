/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.Variation
public import HighDimPolya.Quantitative.DilationBridge
import Mathlib.Tactic

/-! # The two quantitative estimates for the counting theorem -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory

open Set Filter Metric
open scoped Classical ENNReal
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open Polynomial

/-- It suffices to control the variation of the trial count and the
derivative of the polynomial trace. The constants of these bounds
are independent. The test polynomial can be required to vanish to
second order because the smoothed test vanishes near zero. -/
theorem deficit_of_variation_and_trace_derivative
    {A C : ℝ} {k : ℕ} (ha : VariationEstimate A k) (hC : 0 ≤ C)
    (hpoly : ∀ᶠ d : ℕ in atTop, ∀ Ω : Set (Ambient d), ∀ ho : IsOpen Ω,
      0 < volume Ω → volume Ω < ⊤ → ∀ (p : ℝ[X]) (L : ℝ), p.eval 0 = 0 → p.derivative.eval 0 = 0 →
      (∀ x ∈ Icc 0 (profile16 ((d : ℝ) / 2)),
        |(X * p).derivative.derivative.derivative.eval x| ≤ L) →
      ∀ s : ℝ, |s| ≤ 8 * Real.log (scale d) → ∃ T' : ℝ,
        HasDerivAt (movingTrace ho.measurableSet p) T' s ∧
        |(d : ℝ) / 2 * movingTrace ho.measurableSet p s - (d : ℝ) / 2 * timeFactor d s * T'| ≤
          C * scale d ^ 20 * Real.sqrt d * L * quantumHeatScale Ω) :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ Ω : Set (Ambient d),
      IsOpen Ω → 0 < volume Ω → volume Ω < ⊤ → ∀ E : ℝ, 0 < E →
      DirichletPolya.weyl Ω E - (DirichletPolya.countingFunction Ω E : ℝ) ≥
        (1 - C * (d : ℝ) ^ (-(1:ℝ)/1024)) * DirichletPolya.alpha Ω E *
          DirichletPolya.weyl Ω E := by
  obtain ⟨φ,hφ⟩ := SmoothingKernel.exists_of_pos (by norm_num : (0:ℝ) < 1)
  obtain ⟨B₀,_,hb⟩ := dilation_of_polynomial_estimate C hC hφ hpoly
  let B := max (max A B₀) (max 578 (68 * radial16Constant))
  have haB : A ≤ B := le_sup_of_le_left le_sup_left
  have hbB : B₀ ≤ B := le_sup_of_le_left le_sup_right
  have hB : 578 ≤ B := le_sup_of_le_right le_sup_left
  have hJ : 68 * radial16Constant ≤ B := le_sup_of_le_right le_sup_right
  exact deficit_of_localization_and_dilation B hB hJ k hφ
    (localization_of_variation haB ha) (hb B hbB)

end HighDimPolya.Quantitative
end
end
