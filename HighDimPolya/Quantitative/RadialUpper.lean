/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.RadialWeight
public import HighDimPolya.Frame.Mask

/-! # Heat-scale commutator bounds for the profile and its scalar transforms -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

variable {d : ℕ} {K : ℝ}

/-- One endpoint of a symmetric bound on the translation difference. -/
private def endpoint (K : ℝ) (v ξ : Ambient d) : ℝ :=
  if ‖v‖^2 ≤ 1 then
    (16*K) * (frequencyWeight16 d ξ * ⟪ξ,v⟫_ℝ^2) +
      (4*K*‖v‖^4) * frequencyWeight16 d ξ
  else (4*K) * frequencyWeight16 d ξ

private lemma endpoint_nonneg (hK : 0 ≤ K) (v ξ : Ambient d) : 0 ≤ endpoint K v ξ := by
  have h := frequencyWeight16_pos d ξ
  unfold endpoint
  split <;> positivity

private lemma endpoint_integrable (K : ℝ) (v : Ambient d) :
    Integrable (endpoint K v) (angularFrequencyMeasure d) := by
  unfold endpoint
  by_cases hv : ‖v‖^2 ≤ 1
  · simp only [ite_eq_left hv]
    exact ((integrable_frequencyWeight16_direction d v).const_mul (16*K)).add
      ((integrable_frequencyWeight16 d).const_mul (4*K*‖v‖^4))
  · simp only [ite_eq_right hv]
    exact (integrable_frequencyWeight16 d).const_mul (4*K)

private lemma endpoint_integral_le (hd : 16 ≤ d) (hK : 0 ≤ K) (v : Ambient d) :
    (∫ ξ, endpoint K v ξ ∂angularFrequencyMeasure d) ≤
      132 * K * radialWeylDensity d * weight16Mass * min 1 (‖v‖^2) := by
  have hw := radialWeylDensity_pos (show 0 < d by omega)
  have hw' := weight16Mass_nonneg
  have hi := integral_frequencyWeight16_le hd
  by_cases hv : ‖v‖^2 ≤ 1
  · simp only [endpoint, ite_eq_left hv, min_eq_right hv]
    rw [integral_add ((integrable_frequencyWeight16_direction d v).const_mul _)
      ((integrable_frequencyWeight16 d).const_mul _), integral_const_mul, integral_const_mul]
    have hv' : ‖v‖^4 ≤ ‖v‖^2 := by nlinarith only [mul_nonneg (sq_nonneg ‖v‖) (sub_nonneg.mpr hv)]
    have h₁ := mul_le_mul_of_nonneg_left (integral_frequencyWeight16_direction_le hd v)
      (by positivity : 0 ≤ 16 * K)
    have h₂ := (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 4*K*‖v‖^4)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv' (by positivity : 0 ≤ 4*K))
        (by positivity : 0 ≤ radialWeylDensity d * weight16Mass))
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  · simp only [endpoint, ite_eq_right hv, min_eq_left (le_of_not_ge hv), mul_one]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 4*K)).trans
      (by nlinarith only [show 0 ≤ K*radialWeylDensity d*weight16Mass by positivity])

private lemma moment_endpoint (ξ : Ambient d) :
    profile16 ((d:ℝ)/2-‖ξ‖^2) + profile16 ((d:ℝ)/2-‖ξ‖^2)^3 ≤ 2 * frequencyWeight16 d ξ := by
  have h := profile16_moment_weight (‖ξ‖^2-(d:ℝ)/2)
  rw [neg_sub] at h
  exact h

private lemma endpoint_sum_le (m : ℝ → ℝ) (hK : 0 ≤ K)
    (hm : ∀ x, m x ^ 2 ≤ K * (profile16 x + profile16 x ^ 3))
    (hmd : ∀ x y, (m x - m y)^2 ≤ K * (x-y)^2 *
      (profile16 x + profile16 x ^ 3 + (profile16 y + profile16 y ^ 3)))
    (v ξ : Ambient d) :
    (m ((d:ℝ)/2-‖ξ+v‖^2) - m ((d:ℝ)/2-‖ξ‖^2))^2 ≤ endpoint K v ξ + endpoint K v (ξ+v) := by
  by_cases hv : ‖v‖^2 ≤ 1
  · simp only [endpoint, ite_eq_left hv]
    have hh := (hmd ((d:ℝ)/2-‖ξ+v‖^2) ((d:ℝ)/2-‖ξ‖^2)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (moment_endpoint (ξ+v)) (moment_endpoint ξ))
        (by positivity))
    rw [show (((d:ℝ)/2-‖ξ+v‖^2)-((d:ℝ)/2-‖ξ‖^2))^2 = (‖ξ+v‖^2-‖ξ‖^2)^2 by ring] at hh
    have hl := norm_square_translation_difference ξ v
    have hr := norm_square_translation_difference (ξ+v) (-v)
    simp only [add_neg_cancel_right, inner_neg_right, norm_neg, neg_sq] at hr
    rw [show (‖ξ‖^2-‖ξ+v‖^2)^2 = (‖ξ+v‖^2-‖ξ‖^2)^2 by ring] at hr
    have h₁ := mul_le_mul_of_nonneg_left hl
      (mul_nonneg hK (frequencyWeight16_pos d ξ).le)
    have h₂ := mul_le_mul_of_nonneg_left hr
      (mul_nonneg hK (frequencyWeight16_pos d (ξ+v)).le)
    linarith only [hh,h₁,h₂]
  · simp only [endpoint, ite_eq_right hv]
    have h (x : Ambient d) := (hm ((d:ℝ)/2-‖x‖^2)).trans
      (mul_le_mul_of_nonneg_left (moment_endpoint x) hK)
    linarith only [h ξ, h (ξ+v),
      sq_nonneg (m ((d:ℝ)/2-‖ξ+v‖^2) + m ((d:ℝ)/2-‖ξ‖^2))]

def radial16Constant : ℝ := 1320 * weight16Mass

lemma radial16Constant_nonneg : 0 ≤ radial16Constant :=
  mul_nonneg (by norm_num) weight16Mass_nonneg

lemma radial16_translation_upper (hd : 16 ≤ d)
    (g : Lp ℂ ⊤ (angularFrequencyMeasure d)) (m : ℝ → ℝ)
    (hg : (g : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (m ((d:ℝ)/2-‖ξ‖^2):ℂ))
    (hK : 0 ≤ K)
    (hm : ∀ x, m x ^ 2 ≤ K * (profile16 x + profile16 x ^ 3))
    (hmd : ∀ x y, (m x - m y)^2 ≤ K * (x-y)^2 *
      (profile16 x + profile16 x ^ 3 + (profile16 y + profile16 y ^ 3)))
    (v : Ambient d) :
    (∫⁻ ξ, ENNReal.ofReal (‖g (ξ+v)-g ξ‖^2) ∂angularFrequencyMeasure d) ≤
      ENNReal.ofReal (radial16Constant * K * radialWeylDensity d *
        (1-Real.exp (-‖v‖^2/4))) := by
  have ht := (measurePreserving_add_right (angularFrequencyMeasure d) v).quasiMeasurePreserving.ae hg
  have hi := endpoint_integrable K v
  have hi' := hi.comp_add_right v
  have hb : (∫⁻ ξ, ENNReal.ofReal (‖g (ξ+v)-g ξ‖^2) ∂angularFrequencyMeasure d) ≤
      ∫⁻ ξ, ENNReal.ofReal (endpoint K v ξ + endpoint K v (ξ+v)) ∂angularFrequencyMeasure d := by
    apply lintegral_mono_ae
    filter_upwards [ht,hg] with ξ hshift hbase
    rw [hshift,hbase,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact ENNReal.ofReal_le_ofReal (endpoint_sum_le m hK hm hmd v ξ)
  have hsum : Integrable (fun ξ => endpoint K v ξ + endpoint K v (ξ+v)) (angularFrequencyMeasure d) :=
    hi.add hi'
  rw [← ofReal_integral_eq_lintegral_ofReal hsum
      (ae_of_all _ fun ξ => add_nonneg (endpoint_nonneg hK v ξ) (endpoint_nonneg hK v (ξ+v))),
      integral_add hi hi', integral_add_right_eq_self (endpoint K v) v] at hb
  apply hb.trans
  apply ENNReal.ofReal_le_ofReal
  have he := (endpoint_integral_le hd hK v).trans
    (mul_le_mul_of_nonneg_left (min_one_le_gaussianLoss (sq_nonneg ‖v‖))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK)
        (radialWeylDensity_pos (by omega : 0 < d)).le) weight16Mass_nonneg))
  exact (add_le_add he he).trans_eq (by unfold radial16Constant; ring)

/-- A profile transform satisfying the two endpoint estimates costs at most
a universal constant times the squared amplitude times the heat scale. -/
theorem radial16_commutator_upper (hd : 16 ≤ d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    (g : Lp ℂ ⊤ (angularFrequencyMeasure d)) (m : ℝ → ℝ)
    (hg : (g : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (m ((d:ℝ)/2-‖ξ‖^2):ℂ))
    (hK : 0 ≤ K)
    (hm : ∀ x, m x ^ 2 ≤ K * (profile16 x + profile16 x ^ 3))
    (hmd : ∀ x y, (m x - m y)^2 ≤ K * (x-y)^2 *
      (profile16 x + profile16 x ^ 3 + (profile16 y + profile16 y ^ 3)))
    {κ : Type*} [Countable κ] (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (fourierMultiplierCommutator hs g) c ≤
      ENNReal.ofReal (radial16Constant * K * quantumHeatScale Ω) := by
  have hdim : 0 < d := by omega
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let : IsProbabilityMeasure (fourierIntensityMeasure Ω) := fourierIntensityMeasure_isProbability hs hp hf
  let C := radial16Constant * K * radialWeylDensity d
  let L : Ambient d → ℝ := fun v => 1-Real.exp (-‖v‖^2/4)
  have hL0 (v : Ambient d) : 0 ≤ L v := by
    have hh := Real.exp_le_one_iff.mpr (show -‖v‖^2/4 ≤ 0 by
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
    dsimp only [L]
    linarith only [hh]
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg radial16Constant_nonneg hK) (radialWeylDensity_pos hdim).le
  have hiL : Integrable L (fourierIntensityMeasure Ω) := by
    apply Integrable.of_bound (by fun_prop) 1
    apply Filter.Eventually.of_forall
    intro v
    rw [Real.norm_of_nonneg (hL0 v)]
    dsimp only [L]
    linarith only [(Real.exp_pos (-‖v‖^2/4)).le]
  have hInt : ENNReal.ofReal (C * heatDeficit Ω ((d:ℝ)/2)) =
      ∫⁻ v, ENNReal.ofReal (C * L v) ∂fourierIntensityMeasure Ω := by
    rw [heatDeficit_at_half_dimension hdim hs hp hf]
    change ENNReal.ofReal (C * ∫ v, L v ∂fourierIntensityMeasure Ω) = _
    rw [← integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal (hiL.const_mul C)
      (Filter.Eventually.of_forall fun v => mul_nonneg hC (hL0 v))
  have hle := lintegral_mono (μ := fourierIntensityMeasure Ω)
    (radial16_translation_upper hd g m hg hK hm hmd)
  change _ ≤ ∫⁻ v, ENNReal.ofReal (C * L v) ∂fourierIntensityMeasure Ω at hle
  rw [← hInt] at hle
  have hbound := mul_le_mul_right hle (volume Ω)
  rw [← fourierMultiplierCommutator_energy_probability hs hp hf g c] at hbound
  have hV : ENNReal.ofReal (realVolume Ω) = volume Ω := by
    rw [realVolume, domainVolume, ENNReal.ofReal_toReal hf.ne]
  rw [← hV, ← ENNReal.ofReal_mul (realVolume_pos hp hf).le] at hbound
  have he : realVolume Ω * (C * heatDeficit Ω ((d:ℝ)/2)) =
      radial16Constant * K * quantumHeatScale Ω := by
    dsimp only [C, quantumHeatScale]
    ring
  rwa [he] at hbound

lemma profile16_sq_le_moments (x : ℝ) :
    profile16 x ^ 2 ≤ profile16 x + profile16 x ^ 3 := by
  have h := (profile16_pos x).le
  nlinarith only [mul_nonneg h (sq_nonneg (1-profile16 x)), sq_nonneg (profile16 x)]

lemma profile16_diff_bound (x y : ℝ) :
    |profile16 x - profile16 y| ≤ 2 * |x-y| * max (profile16 x) (profile16 y) := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x, max_comm]
    exact this y x (le_of_not_ge hxy)
  have h := strictMono_profile16.monotone hxy
  rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr hxy),max_eq_right h]
  have hq : q16 y ≤ 2 := by linarith only [(q16_bounds y).2]
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq (profile16_pos y).le)
    (sub_nonneg.mpr hxy)
  linarith only [profile16_tangent y x,hmul]

lemma profile16_diff_sq_moments (x y : ℝ) :
    (profile16 x-profile16 y)^2 ≤ 4 * (x-y)^2 *
      (profile16 x + profile16 x ^ 3 + (profile16 y + profile16 y ^ 3)) := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (profile16_diff_bound x y) 2
  rw [sq_abs,mul_pow,mul_pow,sq_abs,show (2:ℝ)^2 = 4 by norm_num] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hx := profile16_sq_le_moments x
  have hy := profile16_sq_le_moments y
  rcases le_total (profile16 x) (profile16 y) with h|h
  · rw [max_eq_right h]
    linarith only [hx,hy,sq_nonneg (profile16 x)]
  · rw [max_eq_left h]
    linarith only [hx,hy,sq_nonneg (profile16 y)]

theorem radialSymbol16_commutator_upper (hd : 16 ≤ d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {κ : Type*} [Countable κ] (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (fourierMultiplierCommutator hs (radialSymbol16Top d)) c ≤
      ENNReal.ofReal (radial16Constant * 4 * quantumHeatScale Ω) := by
  refine radial16_commutator_upper hd hs hp hf _ profile16 (radialSymbol16Top_coeFn d)
    (by norm_num) ?_ profile16_diff_sq_moments c
  intro x
  linarith only [profile16_sq_le_moments x, sq_nonneg (profile16 x)]

end HighDimPolya.Quantitative
end
end
