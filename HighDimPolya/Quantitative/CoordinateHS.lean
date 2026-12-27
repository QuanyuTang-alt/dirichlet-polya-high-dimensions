/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.CoordinateBounds
public import HighDimPolya.Scalar.Mixed
public import HighDimPolya.Frame.Mask

/-! # Coordinate commutators with the sandwiched Fourier projection -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Real Set
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 800000

variable {d : ℕ} {t : ℝ} {Ω : Set (Ambient d)}


/-- The positive operator on all frequencies, including the nullspace. -/
def frequencySandwich16 (hs : MeasurableSet Ω) (G : (Lp ℂ ⊤ (angularFrequencyMeasure d))) : (Lp ℂ 2 (angularFrequencyMeasure d)) →L[ℂ] (Lp ℂ 2 (angularFrequencyMeasure d)) :=
  boundedMultiplier (angularFrequencyMeasure d) G * domainFourierProjection hs * boundedMultiplier (angularFrequencyMeasure d) G

private def productTop (G A : (Lp ℂ ⊤ (angularFrequencyMeasure d))) : (Lp ℂ ⊤ (angularFrequencyMeasure d)) :=
  ((Lp.memLp G).fun_mul (Lp.memLp A) (r := ⊤)).toLp _

private lemma productTop_coe (G A : (Lp ℂ ⊤ (angularFrequencyMeasure d))) :
    (productTop G A : Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d)] fun ξ => G ξ * A ξ :=
  ((Lp.memLp G).fun_mul (Lp.memLp A) (r := ⊤)).coeFn_toLp

lemma multiplier_commute16 (G A : (Lp ℂ ⊤ (angularFrequencyMeasure d))) : Commute (boundedMultiplier (angularFrequencyMeasure d) G) (boundedMultiplier (angularFrequencyMeasure d) A) :=
  boundedMultiplier_comp_comm (angularFrequencyMeasure d) G A

private lemma coordinate_kernel (hs : MeasurableSet Ω) (G A : (Lp ℂ ⊤ (angularFrequencyMeasure d))) :
    frequencySandwich16 hs G * boundedMultiplier (angularFrequencyMeasure d) A -
      boundedMultiplier (angularFrequencyMeasure d) A * frequencySandwich16 hs G =
      twoMultiplierKernelOperator hs G (productTop G A) := by
  have he : boundedMultiplier (angularFrequencyMeasure d) (productTop G A) =
      boundedMultiplier (angularFrequencyMeasure d) G * boundedMultiplier (angularFrequencyMeasure d) A :=
    boundedMultiplier_comp_of_ae (angularFrequencyMeasure d) G A _ (productTop_coe G A)
  rw [twoMultiplierKernelOperator,he,frequencySandwich16,
    mul_assoc _ (boundedMultiplier (angularFrequencyMeasure d) G) (boundedMultiplier (angularFrequencyMeasure d) A),
    ← mul_assoc (boundedMultiplier (angularFrequencyMeasure d) A),
    ← mul_assoc (boundedMultiplier (angularFrequencyMeasure d) A), (multiplier_commute16 A G).eq]

private lemma coordinate_difference_sq {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖(√a:ℂ) * ((√b:ℂ) * y) - ((√a:ℂ) * x) * (√b:ℂ)‖^2 = a * b * (y-x)^2 := by
  have he : (√a:ℂ) * ((√b:ℂ) * y) - ((√a:ℂ) * x) * (√b:ℂ) =
      (↑(√a * √b * (y-x)) : ℂ) := by
    push_cast
    ring
  rw [he,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,mul_pow,sq_sqrt ha,sq_sqrt hb]

private lemma coordinate_sum_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (f : ℝ → ℝ) (hf : LipschitzWith 1 f) (x y : Ambient d) :
    (∑ j : Fin d, ENNReal.ofReal
      (‖(√a:ℂ) * ((√b:ℂ) * f (y j)) - ((√a:ℂ) * f (x j)) * (√b:ℂ)‖^2)) ≤
      ENNReal.ofReal (a * b * ‖y-x‖^2) := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have h := hf.dist_le_mul (y j) (x j)
  simp only [Real.dist_eq,NNReal.coe_one,one_mul] at h
  rw [coordinate_difference_sq ha hb,PiLp.sub_apply,Real.norm_eq_abs,← sq_abs (f _-f _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h 2) (mul_nonneg ha hb)

private lemma coordinate_kernel_translation (G : (Lp ℂ ⊤ (angularFrequencyMeasure d))) (A : Fin d → (Lp ℂ ⊤ (angularFrequencyMeasure d)))
    (hG : (G : Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d)] fun ξ => (√(g16 t ξ):ℂ))
    (u : Ambient d → Ambient d) (f : ℝ → ℝ) (hf : LipschitzWith 1 f)
    (hA : ∀ j, (A j : Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d)] fun ξ => (f (u ξ j):ℂ)) (v : Ambient d) :
    (∫⁻ ξ, ∑ j, ENNReal.ofReal
      (‖G ξ * productTop G (A j) (ξ+v) - productTop G (A j) ξ * G (ξ+v)‖^2) ∂(angularFrequencyMeasure d)) ≤
        coordinateTranslation t u v := by
  have h : ∀ᵐ ξ ∂(angularFrequencyMeasure d), ∀ j, productTop G (A j) ξ = (√(g16 t ξ):ℂ) * (f (u ξ j):ℂ) := by
    apply Filter.eventually_all.mpr
    intro j
    filter_upwards [productTop_coe G (A j),hG,hA j] with ξ h₁ h₂ h₃
    rw [h₁,h₂,h₃]
  have hm := (measurePreserving_add_right (angularFrequencyMeasure d) v).quasiMeasurePreserving
  apply lintegral_mono_ae
  filter_upwards [hG,h,hm.ae hG,hm.ae h] with ξ hξ hξ' hη hη'
  simp only [hξ,hξ',hη,hη']
  exact coordinate_sum_le _ _ (g16_pos t ξ).le (g16_pos t (ξ+v)).le f hf _ _

/-- Translation bounds imply the same heat-scale bound on a sum of coordinate
commutator energies, uniformly over all contractions applied to the coordinates. -/
theorem coordinate_HS16 (hd : 0 < d)
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    (G : (Lp ℂ ⊤ (angularFrequencyMeasure d))) (A : Fin d → (Lp ℂ ⊤ (angularFrequencyMeasure d)))
    (hG : (G : Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d)] fun ξ => (√(g16 t ξ):ℂ))
    (u : Ambient d → Ambient d) (f : ℝ → ℝ) (hL : LipschitzWith 1 f)
    (hA : ∀ j, (A j : Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d)] fun ξ => (f (u ξ j):ℂ))
    {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ v, coordinateTranslation t u v ≤
      ENNReal.ofReal (B * radialWeylDensity d * (1-exp (-‖v‖^2/4))))
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    (∑ j, hilbertSchmidtEnergy (frequencySandwich16 hs G * boundedMultiplier (angularFrequencyMeasure d) (A j) -
        boundedMultiplier (angularFrequencyMeasure d) (A j) * frequencySandwich16 hs G) b) ≤
      ENNReal.ofReal (B * quantumHeatScale Ω) := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let : IsProbabilityMeasure (fourierIntensityMeasure Ω) := fourierIntensityMeasure_isProbability hs hp hf
  let C := B * radialWeylDensity d
  let L : Ambient d → ℝ := fun v => 1-Real.exp (-‖v‖^2/4)
  have hL0 (v : Ambient d) : 0 ≤ L v := by
    have hh := Real.exp_le_one_iff.mpr (show -‖v‖^2/4 ≤ 0 by
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
    dsimp only [L]
    linarith only [hh]
  have hC : 0 ≤ C := mul_nonneg hB (radialWeylDensity_pos hd).le
  have hiL : Integrable L (fourierIntensityMeasure Ω) := by
    apply Integrable.of_bound (by fun_prop) 1
    apply Filter.Eventually.of_forall
    intro v
    rw [Real.norm_of_nonneg (hL0 v)]
    dsimp only [L]
    linarith only [(Real.exp_pos (-‖v‖^2/4)).le]
  have hInt : ENNReal.ofReal (C * heatDeficit Ω ((d:ℝ)/2)) =
      ∫⁻ v, ENNReal.ofReal (C * L v) ∂fourierIntensityMeasure Ω := by
    rw [heatDeficit_at_half_dimension hd hs hp hf]
    change ENNReal.ofReal (C * ∫ v, L v ∂fourierIntensityMeasure Ω) = _
    rw [← integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal (hiL.const_mul C)
      (Filter.Eventually.of_forall fun v => mul_nonneg hC (hL0 v))
  simp_rw [coordinate_kernel hs G]
  rw [twoMultiplierKernelOperator_sum_energy_probability hs hp hf G (fun j => productTop G (A j)) b]
  have hle := lintegral_mono (μ := fourierIntensityMeasure Ω) (fun v =>
    (coordinate_kernel_translation G A hG u f hL hA v).trans (hu v))
  change _ ≤ ∫⁻ v, ENNReal.ofReal (C * L v) ∂fourierIntensityMeasure Ω at hle
  rw [← hInt] at hle
  apply (mul_le_mul_right hle (volume Ω)).trans_eq
  have hV : ENNReal.ofReal (realVolume Ω) = volume Ω := by
    rw [realVolume, domainVolume, ENNReal.ofReal_toReal hf.ne]
  rw [← hV, ← ENNReal.ofReal_mul (realVolume_pos hp hf).le]
  congr 1
  dsimp only [C, quantumHeatScale]
  ring

/-- A concrete representative of the square root, bounded at each fixed dimension. -/
lemma sqrtG16_memLp_top (d : ℕ) (hc : 0 < timeFactor d t) :
    MemLp (fun ξ : Ambient d => (√(g16 t ξ):ℂ)) ⊤ (angularFrequencyMeasure d) := by
  apply memLp_top_of_bound
    (Complex.continuous_ofReal.comp (continuous_g16 d t).sqrt).aestronglyMeasurable
    (√(profile16 ((d:ℝ)/2)))
  filter_upwards with ξ
  rw [Function.comp_apply, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _)]
  exact sqrt_le_sqrt (scaledSymbol16_le hc ξ)

def sqrtG16Top (d : ℕ) (hc : 0 < timeFactor d t) : (Lp ℂ ⊤ (angularFrequencyMeasure d)) :=
  (sqrtG16_memLp_top d hc).toLp _

lemma sqrtG16Top_coeFn (d : ℕ) (hc : 0 < timeFactor d t) :
    (sqrtG16Top d hc : Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d)] fun ξ => (√(g16 t ξ):ℂ) :=
  (sqrtG16_memLp_top d hc).coeFn_toLp

def clip16 (R x : ℝ) := min (max x (-|R|)) |R|

lemma clip16_lipschitz (R : ℝ) : LipschitzWith 1 (clip16 R) :=
  (LipschitzWith.id.max_const (-|R|)).min_const |R|

lemma clip16_le (R x : ℝ) : |clip16 R x| ≤ |R| :=
  abs_le.mpr ⟨le_min (le_max_right _ _) (neg_le_self (abs_nonneg _)),min_le_right _ _⟩

lemma clip16_eq {R x : ℝ} (hx : |x| ≤ |R|) : clip16 R x = x := by
  rw [clip16,max_eq_left (abs_le.mp hx).1,min_eq_left (abs_le.mp hx).2]

lemma clip16_memLp_top (R : ℝ) {u : Ambient d → ℝ} (hu : Continuous u) :
    MemLp (fun ξ => (clip16 R (u ξ) : ℂ)) ⊤ (angularFrequencyMeasure d) := by
  apply memLp_top_of_bound
    (Complex.continuous_ofReal.comp ((clip16_lipschitz R).continuous.comp hu)).aestronglyMeasurable
    |R|
  filter_upwards with ξ
  rw [Function.comp_apply, Function.comp_apply, Complex.norm_real, Real.norm_eq_abs]
  exact clip16_le _ _

def xTop16 (d : ℕ) (R : ℝ) (j : Fin d) : (Lp ℂ ⊤ (angularFrequencyMeasure d)) :=
  (clip16_memLp_top R (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j)).toLp _

lemma xTop16_coeFn (d : ℕ) (R : ℝ) (j : Fin d) :
    (xTop16 d R j : Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d)] fun ξ => (clip16 R (ξ j) : ℂ) :=
  (clip16_memLp_top R (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j)).coeFn_toLp

lemma continuous_Y16 (d : ℕ) (t : ℝ) : Continuous (Y16 (d := d) t) :=
  (continuous_Q16 d t).smul continuous_id

def yTop16 (d : ℕ) (t R : ℝ) (j : Fin d) : (Lp ℂ ⊤ (angularFrequencyMeasure d)) :=
  (clip16_memLp_top R ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).comp
    (continuous_Y16 d t))).toLp _

lemma yTop16_coeFn (d : ℕ) (t R : ℝ) (j : Fin d) :
    (yTop16 d t R j : Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d)] fun ξ => (clip16 R (Y16 t ξ j) : ℂ) :=
  (clip16_memLp_top R ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).comp
    (continuous_Y16 d t))).coeFn_toLp

def A16 (d : ℕ) (R : ℝ) (j : Fin d) : (Lp ℂ 2 (angularFrequencyMeasure d)) →L[ℂ] (Lp ℂ 2 (angularFrequencyMeasure d)) := boundedMultiplier (angularFrequencyMeasure d) (xTop16 d R j)

def B16 (d : ℕ) (t R : ℝ) (j : Fin d) : (Lp ℂ 2 (angularFrequencyMeasure d)) →L[ℂ] (Lp ℂ 2 (angularFrequencyMeasure d)) := boundedMultiplier (angularFrequencyMeasure d) (yTop16 d t R j)

theorem commute_A16_B16 (d : ℕ) (t R : ℝ) (j : Fin d) : Commute (A16 d R j) (B16 d t R j) :=
  multiplier_commute16 _ _

theorem A16_selfAdjoint (d : ℕ) (R : ℝ) (j : Fin d) : IsSelfAdjoint (A16 d R j) := by
  apply boundedMultiplier_isSelfAdjoint_of_real
  filter_upwards [xTop16_coeFn d R j] with ξ hx
  change star (xTop16 d R j ξ) = _
  rw [hx]
  exact Complex.conj_ofReal _

theorem B16_selfAdjoint (d : ℕ) (t R : ℝ) (j : Fin d) : IsSelfAdjoint (B16 d t R j) := by
  apply boundedMultiplier_isSelfAdjoint_of_real
  filter_upwards [yTop16_coeFn d t R j] with ξ hx
  change star (yTop16 d t R j ξ) = _
  rw [hx]
  exact Complex.conj_ofReal _

/-- The first sum of commutator energies is independent of dimension except for the window. -/
theorem coordinate_HS16_X (hd : 16 ≤ d) (hL : 1 ≤ scale d)
    (ht : |t| ≤ 8 * log (scale d)) (hcl : 9/10 ≤ timeFactor d t) (hcu : timeFactor d t ≤ 11/10)
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    (hc : 0 < timeFactor d t)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) (R : ℝ) :
    (∑ j, hilbertSchmidtEnergy (frequencySandwich16 hs (sqrtG16Top d hc) * A16 d R j -
        A16 d R j * frequencySandwich16 hs (sqrtG16Top d hc)) b) ≤
      ENNReal.ofReal (coordinate16Constant * scale d ^ 20 * quantumHeatScale Ω) :=
  coordinate_HS16 (by omega) hs hp hf _ (xTop16 d R) (sqrtG16Top_coeFn d hc) id
    (clip16 R) (clip16_lipschitz R) (xTop16_coeFn d R)
    (mul_nonneg coordinate16Constant_nonneg (by positivity)) (coordinateTranslation_X16 hd hL ht hcl hcu) b

/-- The weighted coordinate sum has a single additional factor of dimension. -/
theorem coordinate_HS16_Y (hd : 16 ≤ d) (hL : 1 ≤ scale d)
    (ht : |t| ≤ 8 * log (scale d)) (hcl : 9/10 ≤ timeFactor d t) (hcu : timeFactor d t ≤ 11/10)
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    (hc : 0 < timeFactor d t)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) (R : ℝ) :
    (∑ j, hilbertSchmidtEnergy (frequencySandwich16 hs (sqrtG16Top d hc) * B16 d t R j -
        B16 d t R j * frequencySandwich16 hs (sqrtG16Top d hc)) b) ≤
      ENNReal.ofReal (coordinate16Constant * scale d ^ 20 * (d:ℝ) * quantumHeatScale Ω) :=
  coordinate_HS16 (by omega) hs hp hf _ (yTop16 d t R) (sqrtG16Top_coeFn d hc) (Y16 t)
    (clip16 R) (clip16_lipschitz R) (yTop16_coeFn d t R)
    (mul_nonneg (mul_nonneg coordinate16Constant_nonneg (by positivity)) (by positivity))
    (coordinateTranslation_Y16 hd hL ht hcl hcu) b

end HighDimPolya.Quantitative
end
end
