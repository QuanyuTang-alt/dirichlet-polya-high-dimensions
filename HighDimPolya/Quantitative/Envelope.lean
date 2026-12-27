/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.TrialSymbol
public import HighDimPolya.Quantitative.RadialWeight
import Mathlib.Tactic

/-! # A common envelope and uniform directional exponential moments

The envelope is chosen independently of the translation parameters.
The exponential moment estimate follows by translating the radial weight
in either direction along the coordinate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Real
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

variable {d : ℕ} {Z : Ambient d → ℝ} {x t a : ℝ} {r v : Ambient d}

/-- Radial exponent of the common envelope. -/
def envelopeExponent16 (s : ℝ) := max (-s) 0 / 3 - 9 * max s 0 / 8

/-- A single envelope for all real translations and inner cutoff parameters.
The numerical choice C₀ = 1 suffices with the prescribed translation size. -/
def envelope16 (Z : Ambient d → ℝ) (ξ : Ambient d) :=
  scale d ^ 11 * exp (envelopeExponent16 (‖ξ‖^2 - (d:ℝ)/2) + Z ξ)

theorem continuous_envelope16 (hZ : Continuous Z) : Continuous (envelope16 Z) := by
  unfold envelope16 envelopeExponent16
  fun_prop

theorem envelope16_pos (hd : 0 < d) (Z : Ambient d → ℝ) (ξ : Ambient d) :
    0 < envelope16 Z ξ := by
  unfold envelope16 scale
  positivity

private theorem envelope_exponent_le {Λ s u t c z : ℝ}
    (hΛ : 1 ≤ Λ) (ht : t ≤ 8 * log Λ) (hc : c ∈ Icc (9/10) (11/10))
    (hz : 0 ≤ z) (hu : s - z/5000 ≤ u) :
    profile16 (t - c*u) ≤ Λ^10 * exp (envelopeExponent16 s + z) := by
  have hp : 0 < c := by linarith [hc.1]
  have h₁ := mul_le_mul_of_nonneg_left hu hp.le
  have h₂ := mul_le_mul_of_nonneg_right hc.2 hz
  rw [show Λ^10 = exp (10 * log Λ) by
    rw [mul_comm,exp_mul,exp_log (by linarith : 0 < Λ)]; norm_cast,
    ← exp_add]
  unfold envelopeExponent16
  rcases le_total s 0 with hs | hs
  · apply (profile16_le_exp _).trans
    rw [max_eq_left (neg_nonneg.mpr hs),max_eq_right hs,exp_le_exp]
    linarith only [ht,h₁,h₂,hz,hs,mul_le_mul_of_nonpos_right hc.2 hs,log_nonneg hΛ]
  · apply (profile16_le_exp_five _).trans
    apply (div_le_self (exp_pos _).le (by norm_num : (1:ℝ) ≤ 16)).trans
    rw [max_eq_right (neg_nonpos.mpr hs),max_eq_left hs,exp_le_exp]
    linarith only [ht,h₁,h₂,hz,mul_le_mul_of_nonneg_right hc.1 hs]

theorem envelope16_profile (hd : trialStart ≤ d) (ht : |t| ≤ 8 * log (scale d))
    (hx : 0 ≤ x) (ξ : Ambient d) (hr : |⟪ξ,r⟫_ℝ| ≤ Z ξ / 10000) :
    scale d * profile16 (t - timeFactor d t *
      (‖ξ+r‖^2 - (d:ℝ)/2 + x * trialTheta (‖ξ‖^2/d))) ≤ envelope16 Z ξ := by
  have hΛ : 1 ≤ scale d := by linarith [(trialLarge hd).2.1]
  have hz : 0 ≤ Z ξ := by linarith [abs_nonneg ⟪ξ,r⟫_ℝ]
  rw [envelope16,show scale d ^ 11 = scale d * scale d ^ 10 by ring,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  apply envelope_exponent_le hΛ (le_trans (le_abs_self _) ht)
    ((trialLarge hd).2.2.2 t ht) hz
  rw [norm_add_sq_real]
  linarith only [sq_nonneg ‖r‖,(abs_le.mp hr).1,
    mul_nonneg hx (trialTheta_bounds (‖ξ‖^2/d)).1]

theorem envelope16_trial (hd : trialStart ≤ d) (ht : |t| ≤ 8 * log (scale d))
    (hx : 0 ≤ x) (ξ : Ambient d) (hr : |⟪ξ,r⟫_ℝ| ≤ Z ξ / 10000) :
    scale d * trialSymbol d t r x ξ ≤ envelope16 Z ξ := by
  refine le_trans ?_ (envelope16_profile hd ht hx ξ hr)
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (profile16_pos _).le (trialZeta_bounds _).2)
    (by linarith [(trialLarge hd).2.1])

theorem envelope16_power (Z : Ambient d → ℝ) (hZ : ∀ ξ, 0 ≤ Z ξ) {j : ℕ}
    (hj : j = 1 ∨ j = 2) (ξ : Ambient d) :
    envelope16 Z ξ ^ j ≤ scale d ^ (11*j) * (frequencyWeight16 d ξ * exp (2 * Z ξ)) := by
  unfold envelope16 frequencyWeight16 radialWeight16 envelopeExponent16
  rw [mul_pow,← pow_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold scale; positivity)
  rw [← exp_natCast_mul,← exp_add,exp_le_exp]
  rcases hj with rfl | rfl <;> norm_num <;>
    linarith only [hZ ξ,le_max_right ((d:ℝ)/2 - ‖ξ‖^2) (0:ℝ),
      le_max_right (‖ξ‖^2 - (d:ℝ)/2) (0:ℝ)]


private theorem translated_radialWeight16 (s u z a : ℝ)
    (hz : 0 ≤ z) (hu : u ≤ s - 2*z + a^2) :
    radialWeight16 s * exp z ≤ exp (2*a^2) * radialWeight16 u := by
  unfold radialWeight16
  rw [← exp_add,← exp_add,exp_le_exp]
  rcases le_total s 0 with hs | hs
  · rw [max_eq_left (neg_nonneg.mpr hs),max_eq_right hs]
    rcases le_total u 0 with hv | hv
    · rw [max_eq_left (neg_nonneg.mpr hv),max_eq_right hv]
      linarith [sq_nonneg a]
    · rw [max_eq_right (neg_nonpos.mpr hv),max_eq_left hv]
      linarith [sq_nonneg a]
  · rw [max_eq_right (neg_nonpos.mpr hs),max_eq_left hs]
    rcases le_total u 0 with hv | hv
    · rw [max_eq_left (neg_nonneg.mpr hv),max_eq_right hv]
      linarith [sq_nonneg a]
    · rw [max_eq_right (neg_nonpos.mpr hv),max_eq_left hv]
      linarith [sq_nonneg a]

/-- The two translates are a dimension-free majorant of a tilted radial weight. -/
theorem directed_weight16_le (ha : 0 ≤ a) (hv : ‖v‖ = 1) (ξ : Ambient d) :
    frequencyWeight16 d ξ * exp (a*|⟪ξ,v⟫_ℝ|) ≤ exp (2*a^2) *
      (frequencyWeight16 d (ξ + a • v) + frequencyWeight16 d (ξ + -(a • v))) := by
  have hz := mul_nonneg ha (abs_nonneg ⟪ξ,v⟫_ℝ)
  rcases le_total ⟪ξ,v⟫_ℝ 0 with h | h
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (frequencyWeight16_pos _ _).le) (exp_pos _).le)
    apply translated_radialWeight16 _ _ _ _ hz
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,hv,
      Real.norm_of_nonneg ha,abs_of_nonpos h]
    linarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (frequencyWeight16_pos _ _).le) (exp_pos _).le)
    apply translated_radialWeight16 _ _ _ _ hz
    rw [norm_add_sq_real,inner_neg_right,real_inner_smul_right,norm_neg,norm_smul,hv,
      Real.norm_of_nonneg ha,abs_of_nonneg h]
    linarith

def directionMoment16 (a : ℝ) := 2 * exp (2*a^2) * weight16Mass

theorem directionMoment16_nonneg (a : ℝ) : 0 ≤ directionMoment16 a :=
  mul_nonneg (by positivity) weight16Mass_nonneg

theorem directed_weight16_moment (hd : 16 ≤ d) (ha : 0 ≤ a) (hv : ‖v‖ = 1) :
    Integrable (fun ξ => frequencyWeight16 d ξ * exp (a*|⟪ξ,v⟫_ℝ|)) (angularFrequencyMeasure d) ∧
    (∫ ξ, frequencyWeight16 d ξ * exp (a*|⟪ξ,v⟫_ℝ|) ∂angularFrequencyMeasure d) ≤
      directionMoment16 a * radialWeylDensity d := by
  let f := fun ξ => frequencyWeight16 d ξ * exp (a*|⟪ξ,v⟫_ℝ|)
  let g := fun ξ => exp (2*a^2) *
    (frequencyWeight16 d (ξ + a • v) + frequencyWeight16 d (ξ + -(a • v)))
  have hi := integrable_frequencyWeight16 d
  have hg : Integrable g (angularFrequencyMeasure d) :=
    ((hi.comp_add_right (a • v)).add (hi.comp_add_right (-(a • v)))).const_mul _
  have hc : Continuous f :=
    (continuous_frequencyWeight16 d).mul
      (continuous_const.mul (continuous_id.inner continuous_const).abs).rexp
  have hf : Integrable f (angularFrequencyMeasure d) := by
    apply hg.mono' hc.aestronglyMeasurable
    filter_upwards with ξ
    rw [Real.norm_of_nonneg (mul_nonneg (frequencyWeight16_pos d ξ).le (exp_pos _).le)]
    exact directed_weight16_le ha hv ξ
  refine ⟨hf,(integral_mono hf hg (directed_weight16_le ha hv)).trans ?_⟩
  unfold g directionMoment16
  rw [integral_const_mul,integral_add (hi.comp_add_right _) (hi.comp_add_right _),
    integral_add_right_eq_self,integral_add_right_eq_self]
  linarith only [mul_le_mul_of_nonneg_left (integral_frequencyWeight16_le hd)
    (exp_pos (2*a^2)).le]

end HighDimPolya.Quantitative
end
end
