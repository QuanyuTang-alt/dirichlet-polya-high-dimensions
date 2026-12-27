/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.Radial

/-! # Uniform angular moments of the radial majorant -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Real
open scoped InnerProductSpace
set_option maxHeartbeats 700000

lemma continuous_radialWeight16 : Continuous radialWeight16 := by
  unfold radialWeight16
  fun_prop

lemma radialWeight16_gaussian (s : ℝ) : radialWeight16 s ≤ exp (-s) := by
  apply exp_le_exp.mpr
  rcases le_total s 0 with hs | hs
  · rw [max_eq_left (neg_nonneg.mpr hs), max_eq_right hs]
    linarith
  · rw [max_eq_right (neg_nonpos.mpr hs), max_eq_left hs]
    linarith

/-- In dimension at least sixteen the exponent of the polar density
absorbs the growth of the majorant inside the ball. -/
lemma radialWeight16_density_le {p : ℝ} (hp : 8 ≤ p) (s : ℝ) :
    radialDensity p s * radialWeight16 s ≤ exp (-|s|/8) := by
  have hp0 : 0 < p := by linarith
  by_cases h : -p < s
  · have hb : 0 < 1 + s / p := by
      have hh : -1 < s / p := (lt_div_iff₀ hp0).2 (by linarith)
      linarith
    rw [radialDensity, ite_eq_left h, Real.rpow_def_of_pos hb, radialWeight16, ← exp_add, exp_le_exp]
    have hlog : log (1 + s / p) ≤ s / p := by
      linarith only [Real.log_le_sub_one_of_pos hb]
    have hmul := mul_le_mul_of_nonneg_right hlog (show 0 ≤ p - 1 by linarith)
    rw [show s / p * (p - 1) = s * ((p - 1) / p) by ring] at hmul
    rcases le_total s 0 with hs | hs
    · have hlow : (7:ℝ)/8 ≤ (p-1)/p := (le_div_iff₀ hp0).mpr (by linarith)
      rw [max_eq_left (neg_nonneg.mpr hs), max_eq_right hs, abs_of_nonpos hs]
      linarith only [hmul,mul_le_mul_of_nonpos_left hlow hs]
    · have hhigh : (p-1)/p ≤ 1 := (div_le_iff₀ hp0).mpr (by linarith)
      rw [max_eq_right (neg_nonpos.mpr hs), max_eq_left hs, abs_of_nonneg hs]
      linarith only [hmul,mul_le_mul_of_nonneg_left hhigh hs]
  · rw [radialDensity, ite_eq_right h, zero_mul]
    exact (exp_pos _).le

def radial16Envelope (s : ℝ) := exp (-|s|/16)

lemma integrable_radial16Envelope : Integrable radial16Envelope := by
  have hi : IntegrableOn (fun s : ℝ => Real.exp (-s/16)) (Ioi 0) := by
    have hi := (integrableOn_Ioi_comp_mul_left_iff (fun s : ℝ => Real.exp (-s)) 0
      (by norm_num : (0:ℝ) < 1/16)).mpr (by simpa using integrableOn_exp_neg_Ioi 0)
    simpa only [neg_mul, div_eq_mul_inv, mul_comm, one_mul] using hi
  have hi' : IntegrableOn (fun s : ℝ => Real.exp (-s/16)) (Ici (-0)) := by
    rw [neg_zero,integrableOn_Ici_iff_integrableOn_Ioi]
    exact hi
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
  constructor
  · apply hi'.comp_neg_Iic.congr_fun _ measurableSet_Iic
    intro s hs
    simp only [radial16Envelope,abs_of_nonpos (show s ≤ 0 from hs)]
  · apply hi.congr_fun _ measurableSet_Ioi
    intro s hs
    simp only [radial16Envelope,abs_of_pos (show 0 < s from hs)]

lemma radialWeight16_density_radius {p : ℝ} (hp : 8 ≤ p) (s : ℝ) :
    0 ≤ radialDensity p s * (radialWeight16 s * (p+s)) ∧
      radialDensity p s * (radialWeight16 s * (p+s)) ≤ (16*p) * radial16Envelope s := by
  have hp0 : 0 < p := by linarith
  have hρ := (radialDensity_bounds (by linarith : 2 ≤ p) s).1
  rw [← mul_assoc]
  by_cases h : -p < s
  · have hs : 0 ≤ p+s := by linarith
    have hup : p+s ≤ (16*p)*exp (|s|/16) := by
      have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (|s|/16)) (by positivity : 0 ≤ 16*p)
      nlinarith only [hp,he,le_abs_self s,abs_nonneg s,mul_le_mul_of_nonneg_right hp (abs_nonneg s)]
    refine ⟨mul_nonneg (mul_nonneg hρ (radialWeight16_pos _).le) hs, ?_⟩
    apply (mul_le_mul (radialWeight16_density_le hp s) hup hs (exp_pos _).le).trans_eq
    rw [mul_left_comm, ← exp_add, radial16Envelope]
    congr 2
    ring
  · rw [radialDensity, ite_eq_right h, zero_mul, zero_mul]
    exact ⟨le_rfl, mul_nonneg (by positivity) (exp_pos _).le⟩

def frequencyWeight16 (d : ℕ) (ξ : Ambient d) := radialWeight16 (‖ξ‖^2 - (d:ℝ)/2)

lemma frequencyWeight16_pos (d : ℕ) (ξ : Ambient d) : 0 < frequencyWeight16 d ξ :=
  radialWeight16_pos _

lemma continuous_frequencyWeight16 (d : ℕ) : Continuous (frequencyWeight16 d) :=
  continuous_radialWeight16.comp ((continuous_norm.pow 2).sub continuous_const)

lemma frequencyWeight16_gaussian (d : ℕ) (ξ : Ambient d) :
    frequencyWeight16 d ξ ≤ exp ((d:ℝ)/2) * exp (-1 * ‖ξ‖^2) := by
  rw [← exp_add,neg_one_mul,← sub_eq_add_neg,← neg_sub]
  exact radialWeight16_gaussian _

lemma integrable_frequencyWeight16 (d : ℕ) :
    Integrable (frequencyWeight16 d) (angularFrequencyMeasure d) := by
  refine ((integrable_gaussian_norm d (by norm_num : (0:ℝ) < 1)).const_mul
    (exp ((d:ℝ)/2))).mono' (continuous_frequencyWeight16 d).aestronglyMeasurable ?_
  exact ae_of_all _ fun ξ => by
    rw [Real.norm_of_nonneg (frequencyWeight16_pos d ξ).le]
    exact frequencyWeight16_gaussian d ξ

lemma integrable_frequencyWeight16_norm_sq (d : ℕ) :
    Integrable (fun ξ => frequencyWeight16 d ξ * ‖ξ‖^2) (angularFrequencyMeasure d) := by
  refine ((integrable_gaussian_norm d (by norm_num : (0:ℝ) < 1/2)).const_mul
    (2 * exp ((d:ℝ)/2))).mono'
    ((continuous_frequencyWeight16 d).mul (continuous_norm.pow 2)).aestronglyMeasurable ?_
  apply ae_of_all
  intro ξ
  rw [Real.norm_of_nonneg (mul_nonneg (frequencyWeight16_pos d ξ).le (sq_nonneg _))]
  have ht : ‖ξ‖^2 ≤ 2 * exp (‖ξ‖^2/2) := by linarith only [Real.add_one_le_exp (‖ξ‖^2/2)]
  apply (mul_le_mul (frequencyWeight16_gaussian d ξ) ht (sq_nonneg _) (by positivity)).trans_eq
  rw [mul_mul_mul_comm, ← exp_add, mul_comm (exp ((d:ℝ)/2)) 2]
  congr 2
  ring

def weight16Mass := ∫ s : ℝ, radial16Envelope s

lemma weight16Mass_nonneg : 0 ≤ weight16Mass := integral_nonneg (fun _ => (exp_pos _).le)

lemma integral_frequencyWeight16_le {d : ℕ} (hd : 16 ≤ d) :
    (∫ ξ, frequencyWeight16 d ξ ∂angularFrequencyMeasure d) ≤
      radialWeylDensity d * weight16Mass := by
  have hd' : 0 < d := by omega
  have hp : 8 ≤ (d:ℝ)/2 := by linarith only [show (16:ℝ) ≤ d by exact_mod_cast hd]
  unfold frequencyWeight16
  rw [angular_integral_radialDensity hd' radialWeight16]
  apply mul_le_mul_of_nonneg_left _ (radialWeylDensity_pos hd').le
  refine integral_mono_of_nonneg ?_ integrable_radial16Envelope ?_
  · exact ae_of_all _ fun s =>
      mul_nonneg (radialDensity_bounds (by linarith : 2 ≤ (d:ℝ)/2) s).1 (radialWeight16_pos s).le
  · exact ae_of_all _ fun s =>
      (radialWeight16_density_le hp s).trans (exp_le_exp.mpr (by linarith [abs_nonneg s] : -|s|/8 ≤ -|s|/16))

lemma integral_frequencyWeight16_norm_sq_le {d : ℕ} (hd : 16 ≤ d) :
    (∫ ξ, frequencyWeight16 d ξ * ‖ξ‖^2 ∂angularFrequencyMeasure d) ≤
      radialWeylDensity d * (16*((d:ℝ)/2) * weight16Mass) := by
  have hd' : 0 < d := by omega
  have hp : 8 ≤ (d:ℝ)/2 := by linarith only [show (16:ℝ) ≤ d by exact_mod_cast hd]
  have he := angular_integral_radialDensity hd' (fun s => radialWeight16 s * ((d:ℝ)/2+s))
  simp only [add_sub_cancel] at he
  unfold frequencyWeight16
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (radialWeylDensity_pos hd').le
  rw [weight16Mass, ← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (integrable_radial16Envelope.const_mul _) ?_
  · exact ae_of_all _ fun s => (radialWeight16_density_radius hp s).1
  · exact ae_of_all _ fun s => (radialWeight16_density_radius hp s).2

lemma integrable_frequencyWeight16_direction (d : ℕ) (v : Ambient d) :
    Integrable (fun ξ => frequencyWeight16 d ξ * ⟪ξ,v⟫_ℝ^2) (angularFrequencyMeasure d) :=
  integrable_radial_direction (fun r => radialWeight16 (r-(d:ℝ)/2))
    (continuous_radialWeight16.comp (continuous_id.sub continuous_const)).measurable
    (integrable_frequencyWeight16_norm_sq d) v

lemma integral_frequencyWeight16_direction_le {d : ℕ} (hd : 16 ≤ d) (v : Ambient d) :
    (∫ ξ, frequencyWeight16 d ξ * ⟪ξ,v⟫_ℝ^2 ∂angularFrequencyMeasure d) ≤
      8 * ‖v‖^2 * radialWeylDensity d * weight16Mass := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  have he := radial_direction_second_moment (fun r => radialWeight16 (r-(d:ℝ)/2))
    (continuous_radialWeight16.comp (continuous_id.sub continuous_const)).measurable
    (integrable_frequencyWeight16_norm_sq d) v
  apply le_of_mul_le_mul_left _ hd'
  unfold frequencyWeight16
  rw [he]
  apply (mul_le_mul_of_nonneg_left (integral_frequencyWeight16_norm_sq_le hd) (sq_nonneg ‖v‖)).trans_eq
  ring

end HighDimPolya.Quantitative
end
end
