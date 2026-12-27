/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.ProjectedHeat

/-! # The Gaussian average of a measurable indicator and its directional derivative -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {Ω : Set (Ambient d)}

lemma projectedShift16_continuous (J : Ambient d →L[ℝ] Ambient d) (b : ℝ) :
    Continuous (projectedShift16 J b) := by unfold projectedShift16;fun_prop

variable (J : Ambient d →L[ℝ] Ambient d) (b : ℝ)

def weightedShift16 (Ω : Set (Ambient d)) (k : Ambient d → ℝ) (x : Ambient d) :=
  ∫ y, k y * chi16 Ω (x + projectedShift16 J b y)

lemma weightedShift16_integrable_at (hs : MeasurableSet Ω) {k : Ambient d → ℝ}
    (hk : Integrable k) (x : Ambient d) :
    Integrable (fun y => k y * chi16 Ω (x + projectedShift16 J b y)) := by
  refine hk.mul_bdd (c := 1) ((chi16_measurable hs).comp
    (measurable_const.add (projectedShift16_continuous J b).measurable)).aestronglyMeasurable ?_
  exact ae_of_all _ fun y => by
    rw [Real.norm_of_nonneg (chi16_bounds Ω _).1]
    exact (chi16_bounds Ω _).2

lemma weightedShift16_pair_measurable (hs : MeasurableSet Ω) {k : Ambient d → ℝ}
    (hk : Measurable k) :
    Measurable (fun p : Ambient d × Ambient d =>
      k p.2 * chi16 Ω (p.1 + projectedShift16 J b p.2)) :=
  (hk.comp measurable_snd).mul ((chi16_measurable hs).comp
    (measurable_fst.add ((projectedShift16_continuous J b).measurable.comp measurable_snd)))

lemma weightedShift16_measurable (hs : MeasurableSet Ω) {k : Ambient d → ℝ}
    (hk : Measurable k) : Measurable (weightedShift16 J b Ω k) :=
  (weightedShift16_pair_measurable J b hs hk).stronglyMeasurable.integral_prod_right'.measurable

lemma weightedShift16_pair_integrable (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    {k : Ambient d → ℝ} (hm : Measurable k) (hk : Integrable k) :
    Integrable (fun p : Ambient d × Ambient d => k p.2 * chi16 Ω (p.1 + projectedShift16 J b p.2))
      (volume.prod volume) := by
  refine (integrable_prod_iff' (weightedShift16_pair_measurable J b hs hm).aestronglyMeasurable).mpr
    ⟨ae_of_all _ (fun y => ((chi16_integrable hs hf).comp_add_right (projectedShift16 J b y)).const_mul (k y)),?_⟩
  simp only [norm_mul, integral_const_mul,integral_add_right_eq_self (fun x => ‖chi16 Ω x‖)]
  exact hk.norm.mul_const _

lemma weightedShift16_integrable (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    {k : Ambient d → ℝ} (hm : Measurable k) (hk : Integrable k) :
    Integrable (weightedShift16 J b Ω k) :=
  (weightedShift16_pair_integrable J b hs hf hm hk).integral_prod_left

def projectedSmooth16 (Ω : Set (Ambient d)) := weightedShift16 J b Ω (freeHeatKernel d (1/4))

def fluxKernel16 (e y : Ambient d) := freeHeatKernel d (1/4) y * ⟪e,y⟫_ℝ

lemma fluxKernel16_integrable (e : Ambient d) : Integrable (fluxKernel16 e) := by
  refine (quarterHeat_directional_integrable e).mono' (by unfold fluxKernel16 freeHeatKernel; fun_prop) ?_
  exact ae_of_all _ fun y => by
    rw [fluxKernel16,Real.norm_eq_abs,abs_mul,abs_of_pos (freeHeatKernel_pos _ (by norm_num) _)]

lemma fluxKernel16_integral (e : Ambient d) : (∫ y, fluxKernel16 e y) = 0 := by
  have hh := integral_neg_eq_self (fluxKernel16 e) volume
  have he (y : Ambient d) : fluxKernel16 e (-y) = -fluxKernel16 e y := by
    rw [fluxKernel16,fluxKernel16,freeHeatKernel_quarter,freeHeatKernel_quarter,
      norm_neg,inner_neg_right,mul_neg]
  simp_rw [he] at hh
  rw [integral_neg] at hh
  linarith

def projectedGradient16 (Ω : Set (Ambient d)) (e x : Ambient d) :=
  (weightedShift16 J b Ω (fluxKernel16 e) x) / b

lemma projectedSmooth16_measurable (hs : MeasurableSet Ω) :
    Measurable (projectedSmooth16 J b Ω) :=
  weightedShift16_measurable J b hs (by unfold freeHeatKernel;fun_prop)

lemma projectedSmooth16_integrable (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    Integrable (projectedSmooth16 J b Ω) :=
  weightedShift16_integrable J b hs hf (by unfold freeHeatKernel;fun_prop)
    (integrable_freeHeatKernel _ (by norm_num))

lemma projectedGradient16_measurable (hs : MeasurableSet Ω) (e : Ambient d) :
    Measurable (projectedGradient16 J b Ω e) :=
  (weightedShift16_measurable J b hs
    (show Measurable (fluxKernel16 e) by unfold fluxKernel16 freeHeatKernel;fun_prop)).div_const b

lemma projectedGradient16_integrable (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (e : Ambient d) :
    Integrable (projectedGradient16 J b Ω e) :=
  (weightedShift16_integrable J b hs hf
    (by unfold fluxKernel16 freeHeatKernel;fun_prop) (fluxKernel16_integrable e)).div_const b

lemma quarter_shift_le {e : Ambient d} (he : ‖e‖ = 1) (y : Ambient d) {s : ℝ} (hs : |s| ≤ 1) :
    |fluxKernel16 e (y-s • e)| ≤ freeHeatKernel d (1/4) y * exp ⟪(3:ℝ) • e,y⟫_ℝ +
      freeHeatKernel d (1/4) y * exp ⟪(-3:ℝ) • e,y⟫_ℝ := by
  have h₁ : freeHeatKernel d (1/4) (y-s • e) ≤
      freeHeatKernel d (1/4) y * exp (2*|⟪e,y⟫_ℝ|) := by
    rw [freeHeatKernel_quarter,freeHeatKernel_quarter,mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp,norm_sub_sq_real,real_inner_smul_right,real_inner_comm e y]
    have hp : s*⟪e,y⟫_ℝ ≤ |⟪e,y⟫_ℝ| := (le_abs_self (s*⟪e,y⟫_ℝ)).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hs)
    linarith only [hp,sq_nonneg ‖s • e‖]
  have h₂ : |⟪e,y-s • e⟫_ℝ| ≤ exp |⟪e,y⟫_ℝ| := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,one_pow,mul_one]
    exact (abs_sub _ _).trans ((add_le_add le_rfl hs).trans (add_one_le_exp _))
  rw [fluxKernel16,abs_mul,abs_of_pos (freeHeatKernel_pos _ (by norm_num) _)]
  apply (mul_le_mul h₁ h₂ (abs_nonneg _) (mul_nonneg
    (freeHeatKernel_pos _ (by norm_num) _).le (exp_pos _).le)).trans
  rw [mul_assoc,← exp_add,← mul_add,real_inner_smul_left,real_inner_smul_left]
  apply mul_le_mul_of_nonneg_left _ (freeHeatKernel_pos _ (by norm_num) _).le
  rcases le_total 0 ⟪e,y⟫_ℝ with h|h
  · rw [abs_of_nonneg h,show 2*⟪e,y⟫_ℝ+⟪e,y⟫_ℝ=3*⟪e,y⟫_ℝ by ring]
    exact le_add_of_nonneg_right (exp_pos _).le
  · rw [abs_of_nonpos h,show 2*(-⟪e,y⟫_ℝ)+(-⟪e,y⟫_ℝ)= -3*⟪e,y⟫_ℝ by ring]
    exact le_add_of_nonneg_left (exp_pos _).le

lemma quarter_shift_deriv (e y : Ambient d) (s : ℝ) :
    HasDerivAt (fun r => freeHeatKernel d (1/4) (y-r • e))
      (2 * fluxKernel16 e (y-s • e)) s := by
  have hh := ((hasDerivAt_id' s).smul_const e).const_sub y
  convert! (freeHeatKernel_quarter_hasFDerivAt _).comp_hasDerivAt s hh using 1
  rw [quarterHeatDifferential_apply,one_smul,inner_neg_right,real_inner_comm,fluxKernel16]
  ring

theorem projectedSmooth16_shift (Ω : Set (Ambient d)) {e : Ambient d} (hJe : J e = e)
    (x : Ambient d) (s : ℝ) :
    projectedSmooth16 J b Ω (x + (2*b*s) • e) =
      ∫ y, freeHeatKernel d (1/4) (y-s • e) * chi16 Ω (x+projectedShift16 J b y) := by
  rw [← integral_add_right_eq_self
    (fun y => freeHeatKernel d (1/4) (y-s • e) * chi16 Ω (x+projectedShift16 J b y)) (s • e)]
  simp only [projectedSmooth16,weightedShift16,projectedShift16,add_sub_cancel_right,
    map_add,map_smul,hJe,smul_add,smul_smul]
  simp only [add_comm,add_assoc]

theorem projectedSmooth16_scaled_deriv (hs : MeasurableSet Ω)
    {e : Ambient d} (he : ‖e‖ = 1) (hJe : J e = e) (x : Ambient d) :
    HasDerivAt (fun s => projectedSmooth16 J b Ω (x + (2*b*s) • e))
      (2 * weightedShift16 J b Ω (fluxKernel16 e) x) 0 := by
  let F := fun (s : ℝ) (y : Ambient d) =>
    freeHeatKernel d (1/4) (y-s • e) * chi16 Ω (x+projectedShift16 J b y)
  let F' := fun (s : ℝ) (y : Ambient d) =>
    2 * fluxKernel16 e (y-s • e) * chi16 Ω (x+projectedShift16 J b y)
  let B := fun y : Ambient d =>
    2 * (freeHeatKernel d (1/4) y * exp ⟪(3:ℝ) • e,y⟫_ℝ +
      freeHeatKernel d (1/4) y * exp ⟪(-3:ℝ) • e,y⟫_ℝ)
  have hm := (chi16_measurable hs).comp
    ((continuous_const (y := x)).add (projectedShift16_continuous J b)).measurable
  have hF : ∀ s, AEStronglyMeasurable (F s) volume := by
    intro s
    exact ((show Continuous (fun y => freeHeatKernel d (1/4) (y-s • e))
      from by unfold freeHeatKernel;fun_prop).measurable.mul hm).aestronglyMeasurable
  have hF' : AEStronglyMeasurable (F' 0) volume := by
    exact ((show Continuous (fun y => 2*fluxKernel16 e (y-(0:ℝ) • e))
      from by unfold fluxKernel16 freeHeatKernel;fun_prop).measurable.mul hm).aestronglyMeasurable
  have hi : Integrable (F 0) := by
    simp only [F,zero_smul,sub_zero]
    exact weightedShift16_integrable_at J b hs (integrable_freeHeatKernel _ (by norm_num)) x
  have hB : Integrable B := ((quarterHeat_tilt_integrable ((3:ℝ) • e)).add
    (quarterHeat_tilt_integrable ((-3:ℝ) • e))).const_mul 2
  have hb : ∀ᵐ y ∂volume, ∀ s ∈ Icc (-1:ℝ) 1, ‖F' s y‖ ≤ B y := by
    apply ae_of_all
    intro y s h
    dsimp only [F',B]
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_nonneg (chi16_bounds Ω _).1]
    exact (mul_le_of_le_one_right (by positivity) (chi16_bounds Ω _).2).trans
      (mul_le_mul_of_nonneg_left (quarter_shift_le he y (abs_le.mpr h)) (by norm_num))
  have hd : ∀ᵐ y ∂volume, ∀ s ∈ Icc (-1:ℝ) 1, HasDerivAt (fun r => F r y) (F' s y) s :=
    ae_of_all _ fun y s _ => (quarter_shift_deriv e y s).mul_const _
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Icc_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1))
    (Eventually.of_forall hF) hi hF' hb hB hd).2
  simp only [F',zero_smul,sub_zero,mul_assoc,integral_const_mul] at hh
  simp_rw [projectedSmooth16_shift J b Ω hJe]
  exact hh

theorem projectedSmooth16_hasDerivAt (hb : 0 < b) (hs : MeasurableSet Ω)
    {e : Ambient d} (he : ‖e‖ = 1) (hJe : J e = e) (x : Ambient d) :
    HasDerivAt (fun s : ℝ => projectedSmooth16 J b Ω (x+s • e))
      (projectedGradient16 J b Ω e x) 0 := by
  have hd := projectedSmooth16_scaled_deriv J b hs he hJe x
  have h0 : (0:ℝ) = (fun r : ℝ => r / (2*b)) 0 := (zero_div _).symm
  rw [h0] at hd
  convert! hd.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).div_const (2*b)) using 1
  · ext r
    dsimp only [Function.comp_apply]
    rw [mul_div_cancel₀ _ (by positivity : 2*b ≠ 0)]
  · unfold projectedGradient16
    field_simp

end HighDimPolya.Quantitative
end
end
