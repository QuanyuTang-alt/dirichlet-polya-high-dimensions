/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.Profile
public import HighDimPolya.Moments.Radial

/-! # The radial multiplier and its correlation in angular frequencies -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory

/-- The scalar symbol g at t=0. -/
def radialSymbol16 (d : ℕ) (ξ : Ambient d) : ℝ := profile16 ((d:ℝ)/2 - ‖ξ‖^2)

lemma radialSymbol16_pos (d : ℕ) (ξ : Ambient d) : 0 < radialSymbol16 d ξ := profile16_pos _
lemma radialSymbol16_continuous (d : ℕ) : Continuous (radialSymbol16 d) :=
  continuous_profile16.comp (continuous_const.sub (continuous_norm.pow 2))

lemma radialSymbol16_le (d : ℕ) (ξ : Ambient d) : radialSymbol16 d ξ ≤ profile16 ((d:ℝ)/2) :=
  strictMono_profile16.monotone (sub_le_self _ (sq_nonneg _))

lemma integrable_radialSymbol16 (d : ℕ) : Integrable (radialSymbol16 d) (angularFrequencyMeasure d) := by
  refine ((integrable_gaussian_norm d (by norm_num : (0:ℝ) < 1/4)).const_mul
    (Real.exp (((d:ℝ)/2)/4))).mono' (radialSymbol16_continuous d).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro ξ
  rw [Real.norm_of_nonneg (radialSymbol16_pos d ξ).le]
  have hh := profile16_le_exp ((d:ℝ)/2-‖ξ‖^2)
  have he : Real.exp (((d:ℝ)/2-‖ξ‖^2)/4) =
      Real.exp (((d:ℝ)/2)/4) * Real.exp (-(1/4)*‖ξ‖^2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  exact hh.trans_eq he

/-- The shifted radial square-profile remains genuinely integrable. -/
lemma integrable_shifted_radialSymbol16_sq (d : ℕ) (a : ℝ) :
    Integrable (fun ξ : Ambient d => profile16 ((d:ℝ)/2 - ‖ξ‖^2-a)^2) (angularFrequencyMeasure d) := by
  refine ((integrable_gaussian_norm d (by norm_num : (0:ℝ) < 1/2)).const_mul
    (Real.exp (((d:ℝ)/2-a)/2))).mono'
    ((continuous_profile16.comp ((continuous_const.sub (continuous_norm.pow 2)).sub continuous_const)).pow 2).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro ξ
  change ‖profile16 ((d:ℝ)/2 - ‖ξ‖^2-a)^2‖ ≤ Real.exp (((d:ℝ)/2-a)/2) * Real.exp (-(1/2)*‖ξ‖^2)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hh := pow_le_pow_left₀ (profile16_pos _).le (profile16_le_exp ((d:ℝ)/2-‖ξ‖^2-a)) 2
  have he : Real.exp (((d:ℝ)/2-‖ξ‖^2-a)/4)^2 =
      Real.exp (((d:ℝ)/2-a)/2) * Real.exp (-(1/2)*‖ξ‖^2) := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  exact hh.trans_eq he

lemma integrable_radialSymbol16_sq (d : ℕ) :
    Integrable (fun ξ => radialSymbol16 d ξ ^ 2) (angularFrequencyMeasure d) := by
  simpa only [radialSymbol16, sub_zero] using integrable_shifted_radialSymbol16_sq d 0

lemma radialSymbol16_complex_memLp_two (d : ℕ) :
    MemLp (fun ξ => (radialSymbol16 d ξ : ℂ)) 2 (angularFrequencyMeasure d) := by
  apply (memLp_two_iff_integrable_sq_norm
    (Complex.continuous_ofReal.comp (radialSymbol16_continuous d)).aestronglyMeasurable).mpr
  simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs] using integrable_radialSymbol16_sq d

lemma radialSymbol16_complex_memLp_top (d : ℕ) :
    MemLp (fun ξ => (radialSymbol16 d ξ : ℂ)) ⊤ (angularFrequencyMeasure d) := by
  apply memLp_top_of_bound (Complex.continuous_ofReal.comp (radialSymbol16_continuous d)).aestronglyMeasurable
    (profile16 ((d:ℝ)/2))
  apply Filter.Eventually.of_forall
  intro ξ
  change ‖(radialSymbol16 d ξ : ℂ)‖ ≤ profile16 ((d:ℝ)/2)
  rw [Complex.norm_real, Real.norm_of_nonneg (radialSymbol16_pos d ξ).le]
  exact radialSymbol16_le d ξ

/-- The radial symbol, as an actual bounded multiplier. -/
def radialSymbol16Top (d : ℕ) : Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  (radialSymbol16_complex_memLp_top d).toLp (fun ξ => (radialSymbol16 d ξ : ℂ))

lemma radialSymbol16Top_coeFn (d : ℕ) :
    (radialSymbol16Top d : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (radialSymbol16 d ξ : ℂ) :=
  (radialSymbol16_complex_memLp_top d).coeFn_toLp

/-- The same symbol as an actual square-integrable class. -/
def radialSymbol16Two (d : ℕ) : Lp ℂ 2 (angularFrequencyMeasure d) :=
  (radialSymbol16_complex_memLp_two d).toLp (fun ξ => (radialSymbol16 d ξ : ℂ))

lemma radialSymbol16Two_coeFn (d : ℕ) :
    (radialSymbol16Two d : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (radialSymbol16 d ξ : ℂ) :=
  (radialSymbol16_complex_memLp_two d).coeFn_toLp

lemma radialSymbol16Two_eq_top (d : ℕ) :
    (radialSymbol16Two d : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] radialSymbol16Top d :=
  (radialSymbol16Two_coeFn d).trans (radialSymbol16Top_coeFn d).symm

lemma radialSymbol16_memLp_two (d : ℕ) : MemLp (radialSymbol16 d) 2 (angularFrequencyMeasure d) := by
  apply (memLp_two_iff_integrable_sq_norm (radialSymbol16_continuous d).aestronglyMeasurable).mpr
  simpa only [Real.norm_eq_abs, sq_abs] using integrable_radialSymbol16_sq d

lemma integrable_radialSymbol16_correlation (d : ℕ) (v : Ambient d) :
    Integrable (fun ξ => radialSymbol16 d ξ * radialSymbol16 d (ξ+v)) (angularFrequencyMeasure d) := by
  have ht := (radialSymbol16_memLp_two d).comp_measurePreserving
    (measurePreserving_add_right (angularFrequencyMeasure d) v)
  exact (radialSymbol16_memLp_two d).integrable_mul ht

/-- The power at the endpoint vanishes because the exponent is positive. -/
lemma radialDensity_neg_eq {p : ℝ} (hp : 2 ≤ p) (x : ℝ) :
    radialDensity p (-x) = max (1-x/p) 0 ^ (p-1) := by
  have hp0 : 0 < p := by linarith
  rw [radialDensity, neg_div, ← sub_eq_add_neg]
  split_ifs with hx
  · have hx' : x/p ≤ 1 := (div_le_iff₀ hp0).mpr (by linarith)
    rw [max_eq_left (sub_nonneg.mpr hx')]
  · have hx' : 1 ≤ x/p := (le_div_iff₀ hp0).mpr (by linarith)
    rw [max_eq_right (sub_nonpos.mpr hx'), Real.zero_rpow (by linarith : p-1 ≠ 0)]

lemma angular_integral_profile16 {d : ℕ} (hd : 4 ≤ d) (g : ℝ → ℝ) :
    (∫ ξ : Ambient d, g ((d:ℝ)/2 - ‖ξ‖^2) ∂angularFrequencyMeasure d) =
      radialWeylDensity d * ∫ x, g x * max (1-x/((d:ℝ)/2)) 0 ^ ((d:ℝ)/2-1) := by
  have hd' : 0 < d := by omega
  have hp : 2 ≤ (d:ℝ)/2 := by linarith only [show (4:ℝ) ≤ d by exact_mod_cast hd]
  have he := angular_integral_radialDensity hd' (fun s => g (-s))
  simp only [neg_sub] at he
  rw [he, radialWeylDensity]
  congr 1
  rw [← integral_neg_eq_self (fun s : ℝ => radialDensity ((d:ℝ)/2) s * g (-s)) volume]
  simp only [neg_neg, radialDensity_neg_eq hp, mul_comm]

lemma integral_shifted_radialSymbol16_sq {d : ℕ} (hd : 4 ≤ d) (a : ℝ) :
    (∫ ξ : Ambient d, profile16 ((d:ℝ)/2 - ‖ξ‖^2-a)^2 ∂angularFrequencyMeasure d) =
      radialWeylDensity d *
        ∫ x : ℝ, profile16 (x-a)^2 * max (1-x/((d:ℝ)/2)) 0 ^ ((d:ℝ)/2-1) :=
  angular_integral_profile16 hd (fun x => profile16 (x-a)^2)

lemma integral_radialSymbol16_sq {d : ℕ} (hd : 4 ≤ d) :
    (∫ ξ, radialSymbol16 d ξ^2 ∂angularFrequencyMeasure d) =
      radialWeylDensity d *
        ∫ x : ℝ, profile16 (x-0)^2 * max (1-x/((d:ℝ)/2)) 0 ^ ((d:ℝ)/2-1) := by
  simpa only [radialSymbol16, sub_zero] using integral_shifted_radialSymbol16_sq hd 0

lemma radialSymbol16_correlation_le {d : ℕ} (hd : 4 ≤ d) (v : Ambient d) :
    (∫ ξ, radialSymbol16 d ξ * radialSymbol16 d (ξ+v) ∂angularFrequencyMeasure d) ≤
      radialWeylDensity d *
        ∫ x : ℝ, profile16 (x-‖v‖^2/4)^2 * max (1-x/((d:ℝ)/2)) 0 ^ ((d:ℝ)/2-1) := by
  have hi := (integrable_shifted_radialSymbol16_sq d (‖v‖^2/4)).comp_add_right ((1/2:ℝ) • v)
  have he := integral_add_right_eq_self
    (fun ξ : Ambient d => profile16 ((d:ℝ)/2-‖ξ‖^2-‖v‖^2/4)^2) ((1/2:ℝ) • v)
    (μ := angularFrequencyMeasure d)
  have hb := integral_mono (integrable_radialSymbol16_correlation d v) hi
    (profile16_radial_midpoint ((d:ℝ)/2) · v)
  rw [he, integral_shifted_radialSymbol16_sq hd] at hb
  exact hb

lemma integrable_radialSymbol16_difference_sq (d : ℕ) (v : Ambient d) :
    Integrable (fun ξ => (radialSymbol16 d (ξ+v) - radialSymbol16 d ξ)^2) (angularFrequencyMeasure d) := by
  have ht := (radialSymbol16_memLp_two d).comp_measurePreserving
    (measurePreserving_add_right (angularFrequencyMeasure d) v)
  have hh := ht.sub (radialSymbol16_memLp_two d)
  simpa only [Function.comp_apply, Pi.sub_apply, Real.norm_eq_abs, sq_abs] using hh.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)

lemma integral_radialSymbol16_difference_sq (d : ℕ) (v : Ambient d) :
    (∫ ξ, (radialSymbol16 d (ξ+v)-radialSymbol16 d ξ)^2 ∂angularFrequencyMeasure d) =
      2 * ((∫ ξ, radialSymbol16 d ξ^2 ∂angularFrequencyMeasure d) -
        ∫ ξ, radialSymbol16 d ξ * radialSymbol16 d (ξ+v) ∂angularFrequencyMeasure d) := by
  have ht := (integrable_radialSymbol16_sq d).comp_add_right v
  have hc := integrable_radialSymbol16_correlation d v
  have he : (fun ξ => (radialSymbol16 d (ξ+v)-radialSymbol16 d ξ)^2) =
      fun ξ => radialSymbol16 d (ξ+v)^2 + radialSymbol16 d ξ^2 -
        2 * (radialSymbol16 d ξ * radialSymbol16 d (ξ+v)) := by
    funext ξ
    ring
  rw [he]
  have hsum : Integrable (fun ξ => radialSymbol16 d (ξ+v)^2 + radialSymbol16 d ξ^2) (angularFrequencyMeasure d) :=
    ht.add (integrable_radialSymbol16_sq d)
  rw [integral_sub hsum (hc.const_mul 2),
    integral_add ht (integrable_radialSymbol16_sq d), integral_const_mul,
    integral_add_right_eq_self (fun ξ => radialSymbol16 d ξ^2) v]
  ring

open Set
open scoped ComplexConjugate

lemma radialSymbol16Top_translation (d : ℕ) (v : Ambient d) :
    (∫⁻ ξ, ENNReal.ofReal (‖radialSymbol16Top d (ξ+v) - radialSymbol16Top d ξ‖^2)
      ∂angularFrequencyMeasure d) =
      ENNReal.ofReal (∫ ξ, (radialSymbol16 d (ξ+v)-radialSymbol16 d ξ)^2 ∂angularFrequencyMeasure d) := by
  have ht := (measurePreserving_add_right (angularFrequencyMeasure d) v).quasiMeasurePreserving.ae
    (radialSymbol16Top_coeFn d)
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_radialSymbol16_difference_sq d v)
    (Filter.Eventually.of_forall fun ξ => sq_nonneg _)]
  apply lintegral_congr_ae
  filter_upwards [ht, radialSymbol16Top_coeFn d] with ξ hshift hbase
  rw [hshift, hbase, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The radial commutator is Hilbert–Schmidt. -/
lemma radialSymbol16_commutator_energy_lt_top {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι κ : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (fourierMultiplierCommutator hs (radialSymbol16Top d)) c < ⊤ := by
  have hr : (star (radialSymbol16Top d) : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] radialSymbol16Top d := by
    filter_upwards [radialSymbol16Top_coeFn d] with ξ hx
    change star (radialSymbol16Top d ξ) = radialSymbol16Top d ξ
    rw [hx]
    change conj (radialSymbol16 d ξ : ℂ) = (radialSymbol16 d ξ : ℂ)
    exact Complex.conj_ofReal _
  have hh := fourierMultiplierCommutator_energy_le hs (radialSymbol16Two d) (radialSymbol16Top d)
    (radialSymbol16Two_eq_top d) hr b c
  apply hh.trans_lt
  have hf : volume Ω < ⊤ := by simpa using measure_lt_top (volume.restrict Ω) univ
  exact ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top hf ENNReal.ofReal_lt_top)

/-- Radial commutator energy formula with a real translation integral. -/
lemma radial16_commutator_energy_integral {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    [IsFiniteMeasure (volume.restrict Ω)] {κ : Type*} [Countable κ]
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (fourierMultiplierCommutator hs (radialSymbol16Top d)) c =
      volume Ω * (∫⁻ v, ENNReal.ofReal (∫ ξ,
        (radialSymbol16 d (ξ+v)-radialSymbol16 d ξ)^2 ∂angularFrequencyMeasure d)
        ∂fourierIntensityMeasure Ω) := by
  rw [fourierMultiplierCommutator_energy_probability hs hp hf]
  congr 1
  apply lintegral_congr
  intro v
  exact radialSymbol16Top_translation d v

end HighDimPolya.Quantitative
end
end
