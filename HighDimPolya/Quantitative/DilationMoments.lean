/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.RadialWeight
public import HighDimPolya.Quantitative.Multiplier
public import HighDimPolya.Quantitative.Window

/-! # Midpoint decay for translated products of the dilated profile -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Real Set
open scoped InnerProductSpace
set_option maxHeartbeats 800000

variable {d : ℕ} {t : ℝ}

def g16 (t : ℝ) (ξ : Ambient d) := scaledSymbol16 d (timeFactor d t) ξ

def Q16 (t : ℝ) (ξ : Ambient d) :=
  timeFactor d t * q16 ((d:ℝ)/2 - timeFactor d t * ‖ξ‖^2)

theorem g16_pos (t : ℝ) (ξ : Ambient d) : 0 < g16 t ξ := scaledSymbol16_pos _ _

theorem continuous_g16 (d : ℕ) (t : ℝ) : Continuous (g16 (d := d) t) :=
  scaledSymbol16_continuous d _

theorem continuous_Q16 (d : ℕ) (t : ℝ) : Continuous (Q16 (d := d) t) :=
  continuous_const.mul
    ((show Differentiable ℝ q16 from fun x => (hasDerivAt_q16 x).differentiableAt).continuous.comp
      (continuous_const.sub (continuous_const.mul (continuous_norm.pow 2))))

theorem g16_eq (hd : 0 < d) (t : ℝ) (ξ : Ambient d) :
    g16 t ξ = profile16 (t - timeFactor d t * (‖ξ‖^2-(d:ℝ)/2)) := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  unfold g16 scaledSymbol16 timeFactor
  congr 1
  field_simp
  ring

theorem g16_sq_le (hd : 0 < d) (hL : 1 ≤ scale d) (ht : |t| ≤ 8 * log (scale d))
    (hcl : 9/10 ≤ timeFactor d t) (hcu : timeFactor d t ≤ 11/10) (ξ : Ambient d) :
    g16 t ξ^2 ≤ scale d ^ 20 * frequencyWeight16 d ξ := by
  rw [g16_eq hd]
  exact profile16_tail_sq hL (le_trans (le_abs_self t) ht) hcl hcu

lemma profile16_shift_decay (x : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    profile16 (x-a) ≤ exp (-a/4) * profile16 x := by
  rw [profile16,profile16,← mul_div_assoc,← exp_add,show (x-a)/4 = -a/4+x/4 by ring]
  apply div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
  gcongr
  linarith

theorem g16_translated_product (hcl : 9/10 ≤ timeFactor d t) (ξ v : Ambient d) :
    g16 t ξ * g16 t (ξ+v) ≤ exp (-‖v‖^2/16) * g16 t (ξ+(1/2:ℝ) • v)^2 := by
  let c := timeFactor d t
  have hc : 0 < c := by dsimp [c]; linarith
  have mid : ((d:ℝ)/2-c*‖ξ‖^2+((d:ℝ)/2-c*‖ξ+v‖^2))/2 =
      (d:ℝ)/2-c*‖ξ+(1/2:ℝ) • v‖^2 - c*‖v‖^2/4 := by
    rw [norm_add_sq_real,norm_add_sq_real,real_inner_smul_right,norm_smul,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    ring
  have hh := profile16_log_midpoint ((d:ℝ)/2-c*‖ξ‖^2) ((d:ℝ)/2-c*‖ξ+v‖^2)
  rw [mid] at hh
  refine hh.trans ((pow_le_pow_left₀ (profile16_pos _).le
    (profile16_shift_decay _ (by positivity : 0 ≤ c*‖v‖^2/4)) 2).trans ?_)
  rw [mul_pow,pow_two (exp _),← exp_add]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply exp_le_exp.mpr
  have hc' : 9 / 10 ≤ c := hcl
  linarith only [mul_le_mul_of_nonneg_right hc' (sq_nonneg ‖v‖),sq_nonneg ‖v‖]

theorem g16_translated_majorant (hd : 0 < d) (hL : 1 ≤ scale d) (ht : |t| ≤ 8 * log (scale d))
    (hcl : 9/10 ≤ timeFactor d t) (hcu : timeFactor d t ≤ 11/10) (ξ v : Ambient d) :
    g16 t ξ * g16 t (ξ+v) ≤
      exp (-‖v‖^2/16) * (scale d ^ 20 * frequencyWeight16 d (ξ+(1/2:ℝ) • v)) :=
  (g16_translated_product hcl ξ v).trans
    (mul_le_mul_of_nonneg_left (g16_sq_le hd hL ht hcl hcu _) (exp_pos _).le)

lemma integrable_frequencyWeight16_fourth (d : ℕ) :
    Integrable (fun ξ => frequencyWeight16 d ξ * ‖ξ‖^2 * ‖ξ‖^2) (angularFrequencyMeasure d) := by
  refine ((integrable_gaussian_norm d (by norm_num : (0:ℝ) < 1/2)).const_mul
    (16 * exp ((d:ℝ)/2))).mono'
    (((continuous_frequencyWeight16 d).mul (continuous_norm.pow 2)).mul
      (continuous_norm.pow 2)).aestronglyMeasurable ?_
  apply ae_of_all
  intro ξ
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (frequencyWeight16_pos d ξ).le
    (sq_nonneg _)) (sq_nonneg _)),mul_assoc,← sq]
  have ht : ‖ξ‖^2 ≤ 4 * exp (‖ξ‖^2/4) := by linarith only [Real.add_one_le_exp (‖ξ‖^2/4)]
  apply (mul_le_mul (frequencyWeight16_gaussian d ξ)
    (pow_le_pow_left₀ (sq_nonneg _) ht 2) (sq_nonneg _) (by positivity)).trans_eq
  rw [mul_pow,pow_two (exp _),← exp_add (‖ξ‖^2/4),mul_mul_mul_comm,
    ← exp_add, mul_comm (exp ((d:ℝ)/2)) (4^2)]
  congr 2 <;> ring

lemma radialWeight16_density_fourth {p : ℝ} (hp : 8 ≤ p) (s : ℝ) :
    radialDensity p s * (radialWeight16 s * (p+s) * (p+s)) ≤
      (32*p)^2 * radial16Envelope s := by
  have hp0 : 0 < p := by linarith
  have haux : |p+s| ≤ (32*p)*exp (|s|/32) := by
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (|s|/32)) (by positivity : 0 ≤ 32*p)
    have hb := abs_add_le p s
    rw [abs_of_pos hp0] at hb
    nlinarith only [hp,he,hb,abs_nonneg s,mul_le_mul_of_nonneg_right hp (abs_nonneg s)]
  have hs := pow_le_pow_left₀ (abs_nonneg _) haux 2
  rw [sq_abs, mul_pow,pow_two (exp _),← exp_add] at hs
  rw [mul_assoc (radialWeight16 s), ← sq, ← mul_assoc]
  apply (mul_le_mul (radialWeight16_density_le hp s) hs (sq_nonneg _) (exp_pos _).le).trans_eq
  rw [mul_left_comm,← exp_add,radial16Envelope]
  congr 2
  ring

lemma integral_frequencyWeight16_fourth_le (hd : 16 ≤ d) :
    (∫ ξ, frequencyWeight16 d ξ * ‖ξ‖^2 * ‖ξ‖^2 ∂angularFrequencyMeasure d) ≤
      radialWeylDensity d * ((32*((d:ℝ)/2))^2 * weight16Mass) := by
  have hd' : 0 < d := by omega
  have hp : 8 ≤ (d:ℝ)/2 := by linarith only [show (16:ℝ) ≤ d by exact_mod_cast hd]
  have he := angular_integral_radialDensity hd'
    (fun s => radialWeight16 s * ((d:ℝ)/2+s) * ((d:ℝ)/2+s))
  simp only [add_sub_cancel] at he
  unfold frequencyWeight16
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (radialWeylDensity_pos hd').le
  rw [weight16Mass, ← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (integrable_radial16Envelope.const_mul _) ?_
  · apply ae_of_all
    intro s
    change 0 ≤ radialDensity ((d:ℝ)/2) s * (radialWeight16 s * ((d:ℝ)/2+s) * ((d:ℝ)/2+s))
    rw [mul_assoc (radialWeight16 s),← sq]
    exact mul_nonneg (radialDensity_bounds (by linarith : 2 ≤ (d:ℝ)/2) s).1
      (mul_nonneg (radialWeight16_pos s).le (sq_nonneg _))
  · exact ae_of_all _ fun s => radialWeight16_density_fourth hp s

lemma integrable_frequencyWeight16_mixed (d : ℕ) (v : Ambient d) :
    Integrable (fun ξ => frequencyWeight16 d ξ * ‖ξ‖^2 * ⟪ξ,v⟫_ℝ^2)
      (angularFrequencyMeasure d) :=
  integrable_radial_direction (fun r => radialWeight16 (r-(d:ℝ)/2) * r)
    ((continuous_radialWeight16.comp (continuous_id.sub continuous_const)).mul continuous_id).measurable
    (integrable_frequencyWeight16_fourth d) v

lemma integral_frequencyWeight16_mixed_le (hd : 16 ≤ d) (v : Ambient d) :
    (∫ ξ, frequencyWeight16 d ξ * ‖ξ‖^2 * ⟪ξ,v⟫_ℝ^2 ∂angularFrequencyMeasure d) ≤
      256 * (d:ℝ) * ‖v‖^2 * radialWeylDensity d * weight16Mass := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  have he := radial_direction_second_moment (fun r => radialWeight16 (r-(d:ℝ)/2) * r)
    ((continuous_radialWeight16.comp (continuous_id.sub continuous_const)).mul continuous_id).measurable
    (integrable_frequencyWeight16_fourth d) v
  apply le_of_mul_le_mul_left _ hd'
  unfold frequencyWeight16
  rw [he]
  apply (mul_le_mul_of_nonneg_left (integral_frequencyWeight16_fourth_le hd) (sq_nonneg ‖v‖)).trans_eq
  ring

end HighDimPolya.Quantitative
end
end
