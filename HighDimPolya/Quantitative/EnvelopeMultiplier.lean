/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.EnvelopeOverlap
import Mathlib.Tactic

/-! # Bounded frequency multipliers of the envelope -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Real Set
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 700000

variable {d L : ℕ} {e : Fin L → Fin d}

theorem envelope16_nonneg (Z : Ambient d → ℝ) (ξ : Ambient d) : 0 ≤ envelope16 Z ξ := by
  unfold envelope16 scale
  positivity

def envelopeBound16 (d : ℕ) := scale d ^ 11 * exp ((d:ℝ)/6 + 6)

theorem envelopeBound16_nonneg (d : ℕ) : 0 ≤ envelopeBound16 d := by
  unfold envelopeBound16 scale
  positivity

theorem envelope16_gaussian (e : Fin L → Fin d) (ξ : Ambient d) :
    envelope16 (coordinateAverage16 e) ξ ≤ envelopeBound16 d * exp (-(1/6) * ‖ξ‖^2) := by
  have he (s : ℝ) : envelopeExponent16 s ≤ -s/3 := by
    unfold envelopeExponent16
    rcases le_total s 0 with hs | hs
    · rw [max_eq_left (neg_nonneg.mpr hs),max_eq_right hs]
      linarith
    · rw [max_eq_right (neg_nonpos.mpr hs),max_eq_left hs]
      linarith
  rw [envelope16,envelopeBound16,mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by unfold scale; positivity)
  apply exp_le_exp.mpr
  linarith only [he (‖ξ‖^2 - (d:ℝ)/2),coordinateAverage16_le e ξ,sq_nonneg (‖ξ‖-6)]

theorem envelope16_le (e : Fin L → Fin d) (ξ : Ambient d) :
    envelope16 (coordinateAverage16 e) ξ ≤ envelopeBound16 d :=
  (envelope16_gaussian e ξ).trans <| mul_le_of_le_one_right (envelopeBound16_nonneg d)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)))

theorem integrable_envelope16 (e : Fin L → Fin d) :
    Integrable (envelope16 (coordinateAverage16 e)) (angularFrequencyMeasure d) := by
  apply ((integrable_gaussian_norm d (by norm_num : (0:ℝ) < 1/6)).const_mul
    (envelopeBound16 d)).mono'
    (continuous_envelope16 (continuous_coordinateAverage16 e)).aestronglyMeasurable
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (envelope16_nonneg _ _)]
  exact envelope16_gaussian e ξ

theorem envelope16_memLp_top (e : Fin L → Fin d) :
    MemLp (fun ξ => (envelope16 (coordinateAverage16 e) ξ : ℂ)) ⊤
      (angularFrequencyMeasure d) := by
  apply memLp_top_of_bound (Complex.continuous_ofReal.comp
    (continuous_envelope16 (continuous_coordinateAverage16 e))).aestronglyMeasurable
    (envelopeBound16 d)
  filter_upwards with ξ
  rw [Function.comp_apply,Complex.norm_real,Real.norm_of_nonneg (envelope16_nonneg _ _)]
  exact envelope16_le e ξ

theorem sqrtEnvelope16_memLp_top (e : Fin L → Fin d) :
    MemLp (fun ξ => (√(envelope16 (coordinateAverage16 e) ξ) : ℂ)) ⊤
      (angularFrequencyMeasure d) := by
  apply memLp_top_of_bound (Complex.continuous_ofReal.comp
    (continuous_envelope16 (continuous_coordinateAverage16 e)).sqrt).aestronglyMeasurable
    (√(envelopeBound16 d))
  filter_upwards with ξ
  rw [Function.comp_apply,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (envelope16_le e ξ)

theorem sqrtEnvelope16_memLp_two (e : Fin L → Fin d) :
    MemLp (fun ξ => (√(envelope16 (coordinateAverage16 e) ξ) : ℂ)) 2
      (angularFrequencyMeasure d) := by
  apply (memLp_two_iff_integrable_sq_norm (Complex.continuous_ofReal.comp
    (continuous_envelope16 (continuous_coordinateAverage16 e)).sqrt).aestronglyMeasurable).mpr
  simpa only [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (envelope16_nonneg _ _)] using integrable_envelope16 e

def sqrtEnvelope16Top (e : Fin L → Fin d) : Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  (sqrtEnvelope16_memLp_top e).toLp _

theorem sqrtEnvelope16Top_coeFn (e : Fin L → Fin d) :
    (sqrtEnvelope16Top e : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ =>
      (√(envelope16 (coordinateAverage16 e) ξ) : ℂ) :=
  (sqrtEnvelope16_memLp_top e).coeFn_toLp

def sqrtEnvelope16Two (e : Fin L → Fin d) : Lp ℂ 2 (angularFrequencyMeasure d) :=
  (sqrtEnvelope16_memLp_two e).toLp _

theorem sqrtEnvelope16Two_coeFn (e : Fin L → Fin d) :
    (sqrtEnvelope16Two e : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ =>
      (√(envelope16 (coordinateAverage16 e) ξ) : ℂ) :=
  (sqrtEnvelope16_memLp_two e).coeFn_toLp


/-- Each diagonal coefficient used in the threshold transform is in [0,1]. -/
theorem trial_envelope_quotient {t x y : ℝ} (hd : trialStart ≤ d)
    (ht : |t| ≤ 8 * log (scale d)) (hx : 0 ≤ x) (he : Function.Injective e)
    {u : Fin d → ℝ} (hu : ∀ j, u j ∈ Icc 0 1) (hy : y ∈ levelRange d)
    {b : ℝ} (hb : b ∈ Icc 0 1) (ξ : Ambient d) :
    b * trialSymbol d t (frameShift16 e u) x ξ / (y * envelope16 (coordinateAverage16 e) ξ) ∈
      Icc 0 1 := by
  have hΛ : 0 < scale d := by linarith [(trialLarge hd).2.1]
  have hE := envelope16_pos (trialLarge_pos hd) (coordinateAverage16 e) ξ
  have hQ := trialSymbol_nonneg d t (frameShift16 e u) x ξ
  have hp := mul_pos (lt_of_lt_of_le (by positivity : 0 < 1/scale d) hy.1) hE
  refine ⟨div_nonneg (mul_nonneg hb.1 hQ) hp.le,(div_le_one hp).mpr ?_⟩
  apply (mul_le_of_le_one_left hQ hb.2).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hy.1 hE.le)
  rw [one_div,le_inv_mul_iff₀ hΛ]
  exact envelope16_trial hd ht hx ξ (frameShift16_inner_abs he hu ξ)

end HighDimPolya.Quantitative
end
end
