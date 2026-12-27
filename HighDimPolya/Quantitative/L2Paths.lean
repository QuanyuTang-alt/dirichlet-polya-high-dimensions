/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.L2Symbols

/-! # Coordinate cutoffs and derivatives in complex L² -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 600000

variable {d : ℕ} {t : ℝ}

lemma symbolBound16_integrable_sq (hc : 0 < timeFactor d t) :
    Integrable (fun ξ : Ambient d => symbolBound16 t ξ ^ 2) (angularFrequencyMeasure d) :=
  gaussian16_integrable_sq _ _ (by positivity)

private lemma cutoff_tendsto (hc : 0 < timeFactor d t)
    (F : ℝ → Lp ℂ 2 (angularFrequencyMeasure d)) (G : Lp ℂ 2 (angularFrequencyMeasure d))
    (f : ℝ → Ambient d → ℝ) (g : Ambient d → ℝ)
    (hF : ∀ R, (F R : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (f R ξ : ℂ))
    (hG : (G : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (g ξ : ℂ))
    (hf : ∀ R ξ, |f R ξ| ≤ |g ξ|) (hg : ∀ ξ, |g ξ| ≤ symbolBound16 t ξ)
    (he : ∀ ξ, ∀ᶠ R : ℝ in atTop, f R ξ = g ξ) :
    Tendsto F atTop (𝓝 G) := by
  refine l2_symbol_tendsto _ F G f g (fun ξ => 2*symbolBound16 t ξ)
    (Eventually.of_forall hF) hG ?_ ?_ ?_
  · simp only [mul_pow]
    exact (symbolBound16_integrable_sq hc).const_mul _
  · exact Eventually.of_forall fun R ξ => (abs_sub _ _).trans (by linarith only [hf R ξ,hg ξ])
  · exact fun ξ => tendsto_const_nhds.congr' ((he ξ).mono fun _ h => h.symm)

lemma clip16_eventually (x : ℝ) : ∀ᶠ R : ℝ in atTop, clip16 R x = x := by
  filter_upwards [eventually_ge_atTop |x|] with R h
  exact clip16_eq (h.trans (le_abs_self _))

theorem A16CutTwo_tendsto (hc : 0 < timeFactor d t) (j : Fin d) :
    Tendsto (A16CutTwo t j) atTop (𝓝 (A16Two t j)) := by
  refine cutoff_tendsto hc _ _ _ _ (A16CutTwo_coeFn hc j) (A16Two_coeFn hc j)
    (symbolACut16_le t j) (fun ξ => (symbols16_bounds hc j ξ).2.1) ?_
  intro ξ
  filter_upwards [clip16_eventually (ξ j)] with R hx
  rw [symbolACut16,symbolA16,hx]

theorem B16CutTwo_tendsto (hc : 0 < timeFactor d t) (j : Fin d) :
    Tendsto (B16CutTwo t j) atTop (𝓝 (B16Two t j)) := by
  refine cutoff_tendsto hc _ _ _ _ (B16CutTwo_coeFn hc j) (B16Two_coeFn hc j)
    (symbolBCut16_le t j) (fun ξ => (symbols16_bounds hc j ξ).2.2.1) ?_
  intro ξ
  filter_upwards [clip16_eventually (Y16 t ξ j)] with R hx
  rw [symbolBCut16,symbolB16,hx]

theorem C16CutTwo_tendsto (hc : 0 < timeFactor d t) (j : Fin d) :
    Tendsto (C16CutTwo t j) atTop (𝓝 (C16Two t j)) := by
  refine cutoff_tendsto hc _ _ _ _ (C16CutTwo_coeFn hc j) (C16Two_coeFn hc j)
    (symbolCCut16_le t j) (fun ξ => (symbols16_bounds hc j ξ).2.2.2) ?_
  intro ξ
  filter_upwards [clip16_eventually (ξ j),clip16_eventually (Y16 t ξ j)] with R hx hy
  rw [symbolCCut16,symbolC16,hx,hy]

def shift16 (j : Fin d) (z : ℝ) : Ambient d := z • EuclideanSpace.single j (1:ℝ)

@[simp] lemma shift16_zero (j : Fin d) : shift16 j 0 = 0 := by simp [shift16]

lemma shift16_norm (j : Fin d) (z : ℝ) : ‖shift16 j z‖ = |z| := by
  rw [shift16,norm_smul,EuclideanSpace.single,PiLp.norm_single,norm_one,mul_one,Real.norm_eq_abs]

lemma g16_translate_deriv (j : Fin d) (ξ : Ambient d) (z : ℝ) :
    HasDerivAt (fun r => g16 t (ξ+shift16 j r)) (-2*symbolB16 t j (ξ+shift16 j z)) z := by
  let c := timeFactor d t
  have h := (((hasDerivAt_id z).smul_const (EuclideanSpace.single j (1:ℝ))).const_add ξ)
  have hs := (h.norm_sq.const_mul c).const_sub ((d:ℝ)/2)
  convert! (hasDerivAt_profile16 _).comp z hs using 1
  simp only [symbolB16,Y16,Q16,PiLp.smul_apply,smul_eq_mul,g16,scaledSymbol16,
    id_eq,one_smul,EuclideanSpace.inner_single_right,RCLike.conj_to_real,shift16,c]
  ring

lemma symbolA16_translate_deriv (j : Fin d) (ξ : Ambient d) (z : ℝ) :
    HasDerivAt (fun r => symbolA16 t j (ξ+shift16 j r))
      (g16 t (ξ+shift16 j z) - 2*symbolC16 t j (ξ+shift16 j z)) z := by
  have hh := hasDerivAt_scalar_shift_coordinate 0 ξ j z
  simp only [zero_add] at hh
  convert! hh.mul (g16_translate_deriv (t := t) j ξ z) using 1
  simp only [symbolC16,symbolB16,shift16]
  ring

def shiftBound16 (t : ℝ) (ξ : Ambient d) :=
  gaussian16 (gaussianCoefficient16 d (timeFactor d t) * exp (timeFactor d t/8))
    (timeFactor d t/16) ξ

lemma symbolBound16_shift (hc : 0 < timeFactor d t) (j : Fin d)
    (z : ℝ) (hz : z ∈ Metric.ball (0:ℝ) 1) (ξ : Ambient d) :
    symbolBound16 t (ξ+shift16 j z) ≤ shiftBound16 t ξ := by
  have hv : ‖shift16 j z‖ ≤ 1 := by
    rw [shift16_norm]
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using (Metric.mem_ball.mp hz).le
  have h := norm_add_sq_le_two (ξ+shift16 j z) (-shift16 j z)
  rw [add_neg_cancel_right,norm_neg] at h
  have he : ‖ξ‖^2 ≤ 2 * ‖ξ+shift16 j z‖^2 + 2 := by
    nlinarith only [h,pow_le_pow_left₀ (norm_nonneg _) hv 2]
  rw [symbolBound16,shiftBound16,gaussian16,gaussian16,mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (gaussianCoefficient16_pos d hc).le
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left he hc.le]

lemma shiftBound16_integrable_sq (hc : 0 < timeFactor d t) (r : ℝ) :
    Integrable (fun ξ : Ambient d => (r*shiftBound16 t ξ) ^ 2) (angularFrequencyMeasure d) := by
  simp only [mul_pow]
  exact (gaussian16_integrable_sq d _ (by positivity : 0 < timeFactor d t/16)).const_mul _

lemma frequencyTranslation_ofReal_coeFn {u : Lp ℂ 2 (angularFrequencyMeasure d)} {f : Ambient d → ℝ}
    (hu : (u : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (f ξ : ℂ)) (v : Ambient d) :
    (frequencyTranslation d v u : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (f (ξ+v) : ℂ) :=
  by
    have ht := (measurePreserving_add_right (angularFrequencyMeasure d) v).quasiMeasurePreserving.ae hu
    filter_upwards [frequencyTranslation_coeFn v u,ht] with ξ h₁ h₂
    exact h₁.trans h₂

theorem M16Two_translation_hasDerivAt (hc : 0 < timeFactor d t) (j : Fin d) :
    HasDerivAt (fun r => frequencyTranslation d (shift16 j r) (M16Two d t))
      ((-2:ℝ) • B16Two t j) 0 := by
  refine l2_symbol_hasDerivAt _ _ _ (fun r ξ => g16 t (ξ+shift16 j r))
    (fun r ξ => -2*symbolB16 t j (ξ+shift16 j r)) (fun ξ => 2 * shiftBound16 t ξ)
    0 (by norm_num : (0:ℝ) < 1)
    (fun z _ => frequencyTranslation_ofReal_coeFn (M16Two_coeFn hc) _) ?_
    (shiftBound16_integrable_sq hc 2) (fun z _ ξ => g16_translate_deriv j ξ z) ?_
  · filter_upwards [Lp.coeFn_smul (-2:ℝ) (B16Two t j),B16Two_coeFn hc j] with ξ h₁ h₂
    rw [h₁,Pi.smul_apply,h₂,shift16_zero,add_zero,Complex.real_smul,Complex.ofReal_mul]
  · intro z hz ξ
    rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left ((symbols16_bounds hc j _).2.2.1.trans
      (symbolBound16_shift hc j z hz ξ)) (by norm_num)

theorem A16Two_translation_hasDerivAt (hc : 0 < timeFactor d t) (j : Fin d) :
    HasDerivAt (fun r => frequencyTranslation d (shift16 j r) (A16Two t j))
      (M16Two d t - (2:ℝ) • C16Two t j) 0 := by
  refine l2_symbol_hasDerivAt _ _ _ (fun r ξ => symbolA16 t j (ξ+shift16 j r))
    (fun r ξ => g16 t (ξ+shift16 j r)-2*symbolC16 t j (ξ+shift16 j r))
    (fun ξ => 3 * shiftBound16 t ξ) 0 (by norm_num : (0:ℝ) < 1)
    (fun z _ => frequencyTranslation_ofReal_coeFn (A16Two_coeFn hc j) _) ?_
    (shiftBound16_integrable_sq hc 3) (fun z _ ξ => symbolA16_translate_deriv j ξ z) ?_
  · filter_upwards [Lp.coeFn_sub (M16Two d t) ((2:ℝ) • C16Two t j),
      Lp.coeFn_smul (2:ℝ) (C16Two t j),M16Two_coeFn hc,C16Two_coeFn hc j] with ξ h₁ h₂ h₃ h₄
    rw [h₁,Pi.sub_apply,h₂,Pi.smul_apply,h₃,h₄,shift16_zero,add_zero,
      Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_mul]
  · intro z hz ξ
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hb := symbols16_bounds hc j (ξ+shift16 j z)
    linarith only [hb.1,hb.2.2.2,symbolBound16_shift hc j z hz ξ]

def g16TimeSlope (t : ℝ) (ξ : Ambient d) :=
  1/((d:ℝ)/2) * ‖ξ‖^2 * q16 ((d:ℝ)/2-timeFactor d t*‖ξ‖^2) * g16 t ξ

lemma g16_time_hasDerivAt (t : ℝ) (ξ : Ambient d) :
    HasDerivAt (fun s => g16 s ξ) (g16TimeSlope t ξ) t := by
  have hc : HasDerivAt (timeFactor d) (-(1/((d:ℝ)/2))) t :=
    ((hasDerivAt_id' t).div_const ((d:ℝ)/2)).const_sub 1
  have h := (hc.mul_const (‖ξ‖^2)).const_sub ((d:ℝ)/2)
  convert! (hasDerivAt_profile16 _).comp t h using 1
  simp only [g16TimeSlope,g16,scaledSymbol16]
  ring

lemma g16TimeSlope_le {c : ℝ} (hc : 0 < c) (hct : c ≤ timeFactor d t) (ξ : Ambient d) :
    |g16TimeSlope t ξ| ≤ (2/((d:ℝ)/2)) * gaussian16 (gaussianCoefficient16 d c) (c/8) ξ := by
  have hg : g16 t ξ ≤ scaledSymbol16 d c ξ :=
    strictMono_profile16.monotone (sub_le_sub_left
      (mul_le_mul_of_nonneg_right hct (sq_nonneg _)) _)
  have hq : q16 ((d:ℝ)/2-timeFactor d t*‖ξ‖^2) ≤ 2 := by
    linarith only [(q16_bounds ((d:ℝ)/2-timeFactor d t*‖ξ‖^2)).2]
  have hx : ‖ξ‖^2 ≤ (1+2*c)*(1+‖ξ‖^2) :=
    (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
  rw [g16TimeSlope,abs_of_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (by positivity) (sq_nonneg _)) (q16_pos _).le) (g16_pos _ _).le)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (scaled_gaussian16 hc ξ) (by positivity))
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hq
    (by positivity : 0 ≤ 1/((d:ℝ)/2) * ‖ξ‖^2)) hg (g16_pos t ξ).le (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx
    (scaledSymbol16_pos c ξ).le) (by positivity : 0 ≤ 2/((d:ℝ)/2)))
  exact le_of_eq (by ring)

lemma sum_symbolC16 (t : ℝ) (ξ : Ambient d) :
    ∑ j, symbolC16 t j ξ = ‖ξ‖^2 * Q16 t ξ * g16 t ξ := by
  rw [EuclideanSpace.norm_sq_eq,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [symbolC16,Y16,PiLp.smul_apply,smul_eq_mul,Real.norm_eq_abs,sq_abs]
  ring

lemma M16Two_time_slope_coeFn (hc : 0 < timeFactor d t) :
    (((1 / ((d:ℝ)/2 * timeFactor d t)) • ∑ j, C16Two t j : Lp ℂ 2 (angularFrequencyMeasure d)) :
      Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (g16TimeSlope t ξ : ℂ) := by
  have hh : ∀ᵐ ξ ∂angularFrequencyMeasure d, ∀ j, C16Two t j ξ = (symbolC16 t j ξ : ℂ) :=
    Filter.eventually_all.mpr (C16Two_coeFn hc)
  filter_upwards [Lp.coeFn_smul (1 / ((d:ℝ)/2 * timeFactor d t)) (∑ j, C16Two t j),
    Lp.coeFn_finsetSum Finset.univ (C16Two t),hh] with ξ h₁ h₂ h₃
  rw [h₁,Pi.smul_apply,h₂,Finset.sum_apply,Complex.real_smul]
  simp_rw [h₃]
  rw [← Complex.ofReal_sum,← Complex.ofReal_mul,sum_symbolC16,Q16,g16TimeSlope]
  congr 1
  rw [div_mul_eq_div_div]
  field_simp

theorem M16Two_time_hasDerivAt (hc : 0 < timeFactor d t) :
    HasDerivAt (M16Two d) ((1/((d:ℝ)/2*timeFactor d t)) • ∑ j, C16Two t j) t := by
  let c := timeFactor d t / 2
  have hc' : 0 < c := half_pos hc
  have hcont : Continuous (timeFactor d) := by unfold timeFactor; fun_prop
  obtain ⟨R,hR,hR'⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const hcont).mem_nhds (show c < timeFactor d t from half_lt_self hc))
  have hlt (z : ℝ) (hz : z ∈ Metric.ball t R) : c < timeFactor d z := hR' hz
  refine l2_symbol_hasDerivAt _ _ _ g16 g16TimeSlope
    (fun ξ => (2/((d:ℝ)/2)) * gaussian16 (gaussianCoefficient16 d c) (c/8) ξ) t hR
    (fun z hz => M16Two_coeFn (hc'.trans (hlt z hz))) (M16Two_time_slope_coeFn hc)
    ?_ (fun z _ ξ => g16_time_hasDerivAt z ξ)
    (fun z hz ξ => g16TimeSlope_le hc' (hlt z hz).le ξ)
  simp only [mul_pow]
  exact (gaussian16_integrable_sq d _ (by positivity : 0 < c/8)).const_mul _

end HighDimPolya.Quantitative
end
end
