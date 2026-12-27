/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.DilationMoments

/-! # Bounds on the two coordinate translation integrals -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Real Set
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 800000

variable {d : ℕ} {t : ℝ}

lemma q16_lipschitz (x y : ℝ) : |q16 x - q16 y| ≤ |x-y| := by
  have h (z : ℝ) : ‖deriv q16 z‖ ≤ 1 := by
    rw [(hasDerivAt_q16 z).deriv,Real.norm_eq_abs,neg_mul,abs_neg,
      abs_of_nonneg (mul_nonneg (z16_pos z).le (sub_nonneg.mpr (z16_lt_one z).le))]
    nlinarith only [z16_lt_one z,sq_nonneg (z16 z)]
  have hh := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hasDerivAt_q16 z).differentiableAt) (fun z _ => h z) (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs,one_mul] using hh

lemma Q16_bounds (hcl : 9/10 ≤ timeFactor d t) (hcu : timeFactor d t ≤ 11/10)
    (ξ : Ambient d) : 0 < Q16 t ξ ∧ Q16 t ξ ≤ 2 := by
  have hc : 0 < timeFactor d t := by linarith
  unfold Q16
  refine ⟨mul_pos hc (q16_pos _), ?_⟩
  exact (mul_le_mul hcu (q16_bounds _).2.le (q16_pos _).le (by norm_num)).trans (by norm_num)

lemma Q16_difference_le (hcl : 9/10 ≤ timeFactor d t) (hcu : timeFactor d t ≤ 11/10)
    (ξ v : Ambient d) :
    |Q16 t (ξ+v)-Q16 t ξ| ≤ 4 * |⟪ξ+(1/2:ℝ) • v,v⟫_ℝ| := by
  let c := timeFactor d t
  have hc : 0 < c := by dsimp [c];linarith
  have hc' : c ≤ 11/10 := hcu
  have he : ((d:ℝ)/2-c*‖ξ+v‖^2)-((d:ℝ)/2-c*‖ξ‖^2) =
      -(2*c)*⟪ξ+(1/2:ℝ) • v,v⟫_ℝ := by
    rw [norm_add_sq_real,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    ring
  have h := q16_lipschitz ((d:ℝ)/2-c*‖ξ+v‖^2) ((d:ℝ)/2-c*‖ξ‖^2)
  rw [he,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 2*c)] at h
  rw [Q16,Q16,← mul_sub,abs_mul,abs_of_pos hc]
  apply (mul_le_mul_of_nonneg_left h hc.le).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith : c*(2*c) ≤ 4) (abs_nonneg _)

/-- The vector of weighted coordinate multipliers. -/
def Y16 (t : ℝ) (ξ : Ambient d) := Q16 t ξ • ξ

theorem Y16_difference_le (hcl : 9/10 ≤ timeFactor d t) (hcu : timeFactor d t ≤ 11/10)
    (ξ v : Ambient d) :
    ‖Y16 t (ξ+v)-Y16 t ξ‖^2 ≤
      32 * (‖ξ+(1/2:ℝ) • v‖^2 * ⟪ξ+(1/2:ℝ) • v,v⟫_ℝ^2) + 8 * ‖v‖^2 := by
  let η := ξ+(1/2:ℝ) • v
  let a := Q16 t (ξ+v)-Q16 t ξ
  let b := (Q16 t (ξ+v)+Q16 t ξ)/2
  have ha := pow_le_pow_left₀ (abs_nonneg _) (Q16_difference_le hcl hcu ξ v) 2
  rw [sq_abs,mul_pow,sq_abs] at ha
  have hb : |b| ≤ 2 := by
    obtain ⟨h₁,h₂⟩ := Q16_bounds hcl hcu ξ
    obtain ⟨h₃,h₄⟩ := Q16_bounds hcl hcu (ξ+v)
    dsimp only [b]
    rw [abs_of_pos (by positivity)]
    linarith
  have he : Y16 t (ξ+v)-Y16 t ξ = a • η + b • v := by
    dsimp only [Y16,a,η,b]
    module
  rw [he]
  apply (norm_add_sq_le_two (a • η) (b • v)).trans
  rw [norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs]
  have h₁ := mul_le_mul_of_nonneg_right ha (sq_nonneg ‖η‖)
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hb 2) (sq_nonneg ‖v‖)
  dsimp only [a,η] at *
  linarith only [h₁,h₂]

def coordinateTranslation (t : ℝ) (u : Ambient d → Ambient d) (v : Ambient d) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal (g16 t ξ * g16 t (ξ+v) * ‖u (ξ+v)-u ξ‖^2) ∂angularFrequencyMeasure d

def coordinate16Constant := 656000 * weight16Mass

lemma coordinate16Constant_nonneg : 0 ≤ coordinate16Constant :=
  mul_nonneg (by norm_num) weight16Mass_nonneg

lemma displacement_exp_le {r : ℝ} (hr : 0 ≤ r) :
    exp (-r/16) * r ≤ 80 * (1-exp (-r/4)) := by
  have h : exp (-r/16) * r ≤ 16 * min 1 r := by
    by_cases h : r ≤ 1
    · rw [min_eq_right h]
      exact mul_le_mul_of_nonneg_right ((exp_le_one_iff.mpr (by linarith :
        -r/16 ≤ 0)).trans (by norm_num)) hr
    · rw [min_eq_left (le_of_not_ge h),mul_one,neg_div,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
      linarith only [Real.add_one_le_exp (r/16)]
  linarith only [h,min_one_le_gaussianLoss hr]

private lemma coordinateTranslation_bound (hd : 16 ≤ d) (hL : 1 ≤ scale d)
    (ht : |t| ≤ 8 * log (scale d)) (hcl : 9/10 ≤ timeFactor d t) (hcu : timeFactor d t ≤ 11/10)
    (u : Ambient d → Ambient d) (v : Ambient d) (D : ℝ) (hD : 0 ≤ D)
    (F : Ambient d → ℝ) (hF : Integrable F (angularFrequencyMeasure d)) (hF₀ : ∀ ξ, 0 ≤ F ξ)
    (hu : ∀ ξ, frequencyWeight16 d (ξ+(1/2:ℝ) • v) * ‖u (ξ+v)-u ξ‖^2 ≤ F (ξ+(1/2:ℝ) • v))
    (hI : (∫ ξ, F ξ ∂angularFrequencyMeasure d) ≤
      8200 * D * ‖v‖^2 * radialWeylDensity d * weight16Mass) :
    coordinateTranslation t u v ≤ ENNReal.ofReal
      (coordinate16Constant * scale d ^ 20 * D * radialWeylDensity d * (1-exp (-‖v‖^2/4))) := by
  let c := exp (-‖v‖^2/16) * scale d ^ 20
  have hc : 0 ≤ c := by unfold c;positivity
  let a := (1/2:ℝ) • v
  have hi := (hF.comp_add_right a).const_mul c
  have hh : coordinateTranslation t u v ≤
      ∫⁻ ξ, ENNReal.ofReal (c * F (ξ+a)) ∂angularFrequencyMeasure d := by
    apply lintegral_mono
    intro ξ
    apply ENNReal.ofReal_le_ofReal
    apply (mul_le_mul_of_nonneg_right
      (g16_translated_majorant (by omega) hL ht hcl hcu ξ v) (sq_nonneg _)).trans
    rw [← mul_assoc (exp _),mul_assoc (exp _ * _)]
    exact mul_le_mul_of_nonneg_left (hu ξ) hc
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ξ => mul_nonneg hc (hF₀ (ξ+a))),
      integral_const_mul,integral_add_right_eq_self F a] at hh
  apply hh.trans
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_left hI hc).trans
  have hw := (radialWeylDensity_pos (show 0 < d by omega)).le
  have hj := weight16Mass_nonneg
  have hb := mul_le_mul_of_nonneg_left (displacement_exp_le (sq_nonneg ‖v‖))
    (by positivity : 0 ≤ 8200 * scale d ^ 20 * D * radialWeylDensity d * weight16Mass)
  unfold coordinate16Constant
  dsimp only [c]
  linarith only [hb]

theorem coordinateTranslation_X16 (hd : 16 ≤ d) (hL : 1 ≤ scale d)
    (ht : |t| ≤ 8 * log (scale d)) (hcl : 9/10 ≤ timeFactor d t) (hcu : timeFactor d t ≤ 11/10)
    (v : Ambient d) :
    coordinateTranslation t id v ≤ ENNReal.ofReal
      (coordinate16Constant * scale d ^ 20 * radialWeylDensity d * (1-exp (-‖v‖^2/4))) := by
  have hw := (radialWeylDensity_pos (show 0 < d by omega)).le
  have hj := weight16Mass_nonneg
  rw [← mul_one (coordinate16Constant * scale d ^ 20)]
  refine coordinateTranslation_bound hd hL ht hcl hcu id v 1 zero_le_one
    (fun ξ => frequencyWeight16 d ξ * ‖v‖^2)
    ((integrable_frequencyWeight16 d).mul_const _)
    (fun ξ => mul_nonneg (frequencyWeight16_pos d ξ).le (sq_nonneg _)) ?_ ?_
  · intro ξ
    simp only [id_eq,add_sub_cancel_left,le_refl]
  · rw [integral_mul_const]
    apply (mul_le_mul_of_nonneg_right (integral_frequencyWeight16_le hd) (sq_nonneg ‖v‖)).trans
    linarith only [show 0 ≤ ‖v‖^2 * radialWeylDensity d * weight16Mass by positivity]

private def yMajorant (v ξ : Ambient d) :=
  32 * (frequencyWeight16 d ξ * ‖ξ‖^2 * ⟪ξ,v⟫_ℝ^2) + (8 * ‖v‖^2) * frequencyWeight16 d ξ

private lemma yMajorant_integrable (v : Ambient d) :
    Integrable (yMajorant v) (angularFrequencyMeasure d) := by
  have hi := (integrable_frequencyWeight16_mixed d v).const_mul (32:ℝ)
  have hi' := (integrable_frequencyWeight16 d).const_mul (8 * ‖v‖^2)
  exact hi.add hi'

private lemma yMajorant_nonneg (v ξ : Ambient d) : 0 ≤ yMajorant v ξ := by
  have := frequencyWeight16_pos d ξ
  unfold yMajorant
  positivity

private lemma yMajorant_bound (hcl : 9/10 ≤ timeFactor d t) (hcu : timeFactor d t ≤ 11/10)
    (v ξ : Ambient d) :
    frequencyWeight16 d (ξ+(1/2:ℝ) • v) * ‖Y16 t (ξ+v)-Y16 t ξ‖^2 ≤ yMajorant v (ξ+(1/2:ℝ) • v) := by
  apply (mul_le_mul_of_nonneg_left (Y16_difference_le hcl hcu ξ v)
    (frequencyWeight16_pos d (ξ+(1/2:ℝ) • v)).le).trans_eq
  unfold yMajorant
  ring

private lemma yMajorant_integral (hd : 16 ≤ d) (v : Ambient d) :
    (∫ ξ, yMajorant v ξ ∂angularFrequencyMeasure d) ≤
      8200 * (d:ℝ) * ‖v‖^2 * radialWeylDensity d * weight16Mass := by
  unfold yMajorant
  have hw := (radialWeylDensity_pos (show 0 < d by omega)).le
  have hj := weight16Mass_nonneg
  have hi := (integrable_frequencyWeight16_mixed d v).const_mul (32:ℝ)
  have hi' := (integrable_frequencyWeight16 d).const_mul (8 * ‖v‖^2)
  rw [integral_add hi hi',integral_const_mul,integral_const_mul]
  have h₁ := integral_frequencyWeight16_mixed_le hd v
  have h₂ := mul_le_mul_of_nonneg_left (integral_frequencyWeight16_le hd)
    (by positivity : 0 ≤ 8 * ‖v‖^2)
  have h₃ := mul_le_mul_of_nonneg_right
    (show (1:ℝ) ≤ d by exact_mod_cast (show 1 ≤ d by omega))
    (by positivity : 0 ≤ ‖v‖^2 * radialWeylDensity d * weight16Mass)
  linarith only [h₁,h₂,h₃]

theorem coordinateTranslation_Y16 (hd : 16 ≤ d) (hL : 1 ≤ scale d)
    (ht : |t| ≤ 8 * log (scale d)) (hcl : 9/10 ≤ timeFactor d t) (hcu : timeFactor d t ≤ 11/10)
    (v : Ambient d) :
    coordinateTranslation t (Y16 t) v ≤ ENNReal.ofReal
      (coordinate16Constant * scale d ^ 20 * (d:ℝ) * radialWeylDensity d * (1-exp (-‖v‖^2/4))) := by
  exact coordinateTranslation_bound hd hL ht hcl hcu (Y16 t) v d (by positivity)
    (yMajorant v) (yMajorant_integrable v) (yMajorant_nonneg v) (yMajorant_bound hcl hcu v)
    (yMajorant_integral hd v)

end HighDimPolya.Quantitative
end
end
