/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.SmoothTent
public import HighDimPolya.Quantitative.Profile
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # Bounds on the scalar derivative multiplier in the commutator estimate -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Set
set_option maxHeartbeats 800000

def profileLoss (Λ : ℝ) (k : ℝ → ℝ) :=
  truncationLoss (smoothedTent (2 / Λ) (Λ - 1 / Λ) k)

/-- Profile of the derivative multiplier in the convex trace estimate. -/
def lossMultiplier (Λ : ℝ) (k : ℝ → ℝ) (x : ℝ) :=
  deriv (profileLoss Λ k) (profile16 x)

variable {ρ Λ : ℝ} {k : ℝ → ℝ}

theorem SmoothingKernel.lossMultiplier_hasDeriv (hk : SmoothingKernel ρ k) (Λ x : ℝ) :
    HasDerivAt (lossMultiplier Λ k)
      (deriv (deriv (profileLoss Λ k)) (profile16 x) * (q16 x * profile16 x)) x :=
  ((hk.loss_deriv_differentiable (2/Λ) (Λ-1/Λ) (profile16 x)).hasDerivAt.comp x
    (hasDerivAt_profile16 x))

theorem SmoothingKernel.lossMultiplier_sq (hk : SmoothingKernel ρ k)
    (hΛ : 0 < Λ) (hρ : 2*ρ < 1/Λ) (x : ℝ) :
    let K := 1152 * Λ⁻¹
    lossMultiplier Λ k x ^ 2 ≤ K * (profile16 x + profile16 x ^ 3) ∧
      deriv (lossMultiplier Λ k) x ^ 2 ≤ K * (profile16 x + profile16 x ^ 3) := by
  let y := profile16 x
  let L := profileLoss Λ k
  have hy : 0 < y := profile16_pos x
  have hl : ρ ≤ 2/Λ := by
    rw [show (2:ℝ)/Λ = 2*(1/Λ) by ring]
    linarith [show 0 < 1/Λ by positivity]
  have ha : 0 ≤ deriv L y := (hk.loss_deriv_bounds hl (Λ-1/Λ) hy.le).1
  have hb : 0 ≤ deriv (deriv L) y := (hk.loss_deriv₂_bounds _ _ _).1
  have hf : deriv L y + y * deriv (deriv L) y ≤
      12 * Λ ^ (-(1:ℝ)/2) * (Real.sqrt y + y ^ ((3:ℝ)/2)) :=
    hk.loss_tail hΛ hρ hy.le
  rw [neg_div,Real.rpow_neg hΛ.le,← Real.sqrt_eq_rpow,
    show (3:ℝ)/2 = 1 + 1/2 by norm_num,Real.rpow_one_add' hy.le (by norm_num),
    ← Real.sqrt_eq_rpow] at hf
  have hs : (Real.sqrt y + y * Real.sqrt y)^2 ≤ 2 * (y + y^3) := by
    have ht := sq_nonneg (Real.sqrt y - y * Real.sqrt y)
    nlinarith only [ht, Real.sq_sqrt hy.le,
      congrArg (fun z => y^2 * z) (Real.sq_sqrt hy.le)]
  have hbnd (z : ℝ) (hz : 0 ≤ z)
      (hz' : z ≤ 2*(deriv L y + y * deriv (deriv L) y)) :
      z^2 ≤ 1152 * Λ⁻¹ * (y + y^3) := by
    calc
      z^2 ≤ (2 * (12 * (Real.sqrt Λ)⁻¹ * (Real.sqrt y + y * Real.sqrt y)))^2 :=
        pow_le_pow_left₀ hz (hz'.trans (mul_le_mul_of_nonneg_left hf (by norm_num))) _
      _ = (576 * Λ⁻¹) * (Real.sqrt y + y * Real.sqrt y)^2 := by
        rw [mul_pow,mul_pow,mul_pow,inv_pow,Real.sq_sqrt hΛ.le]
        ring
      _ ≤ (576 * Λ⁻¹) * (2 * (y + y^3)) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring
  constructor
  · exact hbnd (deriv L y) ha (by linarith [mul_nonneg hy.le hb])
  · rw [(hk.lossMultiplier_hasDeriv Λ x).deriv]
    have hq : q16 x ≤ 2 := by linarith [(q16_bounds x).2]
    exact hbnd (deriv (deriv L) y * (q16 x * y))
      (mul_nonneg hb (mul_nonneg (q16_pos x).le hy.le))
      (by linarith only [ha,mul_le_mul_of_nonneg_right hq (mul_nonneg hy.le hb)])


theorem SmoothingKernel.lossMultiplier_diff_sq (hk : SmoothingKernel ρ k)
    (hΛ : 0 < Λ) (hρ : 2*ρ < 1/Λ) (x y : ℝ) :
    (lossMultiplier Λ k x - lossMultiplier Λ k y)^2 ≤
      1152 * Λ⁻¹ * (x-y)^2 * (profile16 x + profile16 x^3 + (profile16 y + profile16 y^3)) := by
  let m := lossMultiplier Λ k
  let w := fun t => profile16 t + profile16 t ^ 3
  let K := 1152 * Λ⁻¹
  have hK : 0 ≤ K := by unfold K; positivity
  have hw (t : ℝ) : 0 ≤ w t := add_nonneg (profile16_pos _).le (pow_nonneg (profile16_pos _).le _)
  have hd : Differentiable ℝ m := fun t => (hk.lossMultiplier_hasDeriv Λ t).differentiableAt
  have aux (a b : ℝ) (hab : a < b) :
      (m b - m a)^2 ≤ K * (b-a)^2 * (w b + w a) := by
    obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope m hab hd.continuous.continuousOn hd.differentiableOn
    have hze : w z ≤ w b := add_le_add (strictMono_profile16.monotone hz.2.le)
      (pow_le_pow_left₀ (profile16_pos z).le (strictMono_profile16.monotone hz.2.le) _)
    have ht : deriv m z ^ 2 ≤ K * (w b + w a) :=
      (hk.lossMultiplier_sq hΛ hρ z).2.trans
        (mul_le_mul_of_nonneg_left (hze.trans (le_add_of_nonneg_right (hw a))) hK)
    rw [← (eq_div_iff (sub_pos.mpr hab).ne').mp he,mul_pow]
    exact (mul_le_mul_of_nonneg_right ht (sq_nonneg (b-a))).trans_eq (by ring)
  change (m x - m y)^2 ≤ K * (x-y)^2 * (w x + w y)
  rcases lt_trichotomy x y with h | h | h
  · rw [← neg_sub y x,neg_sq,← neg_sub (m y) (m x),neg_sq,add_comm (w x)]
    exact aux x y h
  · simp [h]
  · exact aux y x h

end HighDimPolya.Quantitative
end
end
