/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Quantitative scales for the high-dimensional counting estimate. -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Filter
open scoped Topology

/-- The growing parameter Λ. -/
def scale (d : ℕ) : ℝ := (d : ℝ) ^ (1 / (512 : ℝ))

/-- The mesh size ρ, including the integer rounding in its denominator. -/
def width (d : ℕ) : ℝ := ((⌈(d : ℝ) ^ (1 / (16 : ℝ))⌉₊ : ℝ))⁻¹

/-- The relative error rate in the counting theorem. -/
def rate (d : ℕ) : ℝ := (d : ℝ) ^ (-(1 : ℝ) / 1024)

theorem rate_tendsto : Tendsto rate atTop (𝓝 0) := by
  unfold rate
  rw [neg_div]
  exact (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 : ℝ) / 1024)).comp
    tendsto_natCast_atTop_atTop

theorem scale_tendsto : Tendsto scale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : 0 < (1 : ℝ) / 512)).comp tendsto_natCast_atTop_atTop

theorem scale_pow (d : ℕ) : scale d ^ 512 = (d : ℝ) := by
  unfold scale
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem scale_rate (d : ℕ) : (scale d) ^ (-(1 : ℝ) / 2) = rate d := by
  unfold scale rate
  rw [← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

/-- Any fixed power of the shifted logarithm is eventually at most Λ. -/
theorem log_pow_le_scale (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, (1 + Real.log d) ^ k ≤ scale d := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ)
    (by norm_num : 0 < (1 : ℝ) / 512)).def
    (by positivity : 0 < ((2 : ℝ) ^ k)⁻¹)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
      tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1)]
    with d hd hlog
  change 1 ≤ Real.log (d : ℝ) at hlog
  change ‖Real.log (d : ℝ) ^ (k : ℝ)‖ ≤ ((2 : ℝ) ^ k)⁻¹ * ‖scale d‖ at hd
  have hs : 0 ≤ scale d := by unfold scale; positivity
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hs,
    ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at hd
  calc
    _ ≤ (Real.log (d : ℝ) * 2) ^ k := by gcongr; linarith
    _ ≤ _ := by rw [mul_pow]; exact hd

/-- The mesh size lies between two explicit powers, with one extra factor Λ
absorbing the ceiling in its denominator. -/
theorem width_bounds (d : ℕ) (hd : 1 ≤ (d : ℝ)) (hs : 2 ≤ scale d) :
    0 < width d ∧ (d : ℝ) ^ (-(33 : ℝ) / 512) ≤ width d ∧
    width d ≤ (d : ℝ) ^ (-(1 : ℝ) / 16) ∧ (width d)⁻¹ ≤ (d : ℝ) ^ (33 / (512 : ℝ)) := by
  have hp : 0 < (d : ℝ) := by linarith
  let r := (d : ℝ) ^ (1 / (16 : ℝ))
  have hr : 1 ≤ r := Real.one_le_rpow hd (by norm_num)
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hl : r ≤ (⌈r⌉₊ : ℝ) := Nat.le_ceil _
  have hu : (⌈r⌉₊ : ℝ) ≤ (d : ℝ) ^ (33 / (512 : ℝ)) := by
    calc
      _ ≤ r + 1 := (Nat.ceil_lt_add_one hr'.le).le
      _ ≤ r * 2 := by linarith
      _ ≤ r * scale d := mul_le_mul_of_nonneg_left hs hr'.le
      _ = _ := by unfold r scale; rw [← Real.rpow_add hp]; norm_num
  change 0 < (⌈r⌉₊ : ℝ)⁻¹ ∧ _ ≤ (⌈r⌉₊ : ℝ)⁻¹ ∧ (⌈r⌉₊ : ℝ)⁻¹ ≤ _ ∧
    (⌈r⌉₊ : ℝ)⁻¹⁻¹ ≤ _
  rw [neg_div,neg_div,Real.rpow_neg hp.le,Real.rpow_neg hp.le,inv_inv]
  exact ⟨inv_pos.mpr (hr'.trans_le hl), inv_anti₀ (hr'.trans_le hl) hu,
    inv_anti₀ hr' hl, hu⟩

theorem scale_estimates (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, 0 < width d ∧ 1 ≤ scale d ∧ 1 ≤ (d : ℝ) * width d ^ 15 ∧
      (1 + Real.log d) ^ k * scale d ^ 25 * width d ≤ rate d ∧
      scale d ^ 32 * (d : ℝ) ^ (-(1 : ℝ) / 2) * (width d)⁻¹ ^ 3 ≤ rate d ∧
      (scale d) ^ (-(1 : ℝ) / 2) = rate d := by
  filter_upwards [scale_tendsto.eventually_ge_atTop 2, log_pow_le_scale k,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ)] with d hs hlog hd
  have hp : 0 < (d : ℝ) := zero_lt_one.trans_le hd
  obtain ⟨hw,hl,hu,hi⟩ := width_bounds d hd hs
  have hs' : 1 ≤ scale d := by linarith
  refine ⟨hw, hs', ?_, ?_, ?_, scale_rate d⟩
  · calc
      1 ≤ (d : ℝ) ^ (1 + (-(33 : ℝ) / 512) * (15 : ℕ)) :=
        Real.one_le_rpow hd (by norm_num)
      _ = (d : ℝ) * ((d : ℝ) ^ (-(33 : ℝ) / 512)) ^ 15 := by
        rw [Real.rpow_add hp, Real.rpow_one, Real.rpow_mul_natCast hp.le]
      _ ≤ _ := by gcongr
  · calc
      _ ≤ scale d * scale d ^ 25 * width d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlog (by positivity)) hw.le
      _ ≤ scale d * scale d ^ 25 * (d : ℝ) ^ (-(1 : ℝ) / 16) := by gcongr
      _ ≤ rate d := by
        unfold scale rate
        rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp, ← Real.rpow_add hp]
        exact Real.rpow_le_rpow_of_exponent_le hd (by norm_num)
  · calc
      _ ≤ scale d ^ 32 * (d : ℝ) ^ (-(1 : ℝ) / 2) *
          ((d : ℝ) ^ (33 / (512 : ℝ))) ^ 3 := by gcongr
      _ ≤ rate d := by
        unfold scale rate
        rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_mul_natCast hp.le,
          ← Real.rpow_add hp, ← Real.rpow_add hp]
        exact Real.rpow_le_rpow_of_exponent_le hd (by norm_num)

end HighDimPolya.Quantitative
end
end
