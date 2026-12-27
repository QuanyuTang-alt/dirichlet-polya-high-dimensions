/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.HeatFrame

/-! # Fourier transform of a directional derivative under partial smoothing -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {Ω : Set (Ambient d)}

open scoped ComplexConjugate

variable (J : Ambient d →L[ℝ] Ambient d) (b : ℝ)

def smoothPosition16 (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) : SignedPositionData d :=
  ⟨projectedSmooth16 J b Ω,projectedSmooth16_measurable J b hs,projectedSmooth16_integrable J b hs hf⟩

def roughPosition16 (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) : SignedPositionData d :=
  ⟨chi16 Ω - projectedSmooth16 J b Ω,
    (chi16_measurable hs).sub (projectedSmooth16_measurable J b hs),
    (chi16_integrable hs hf).sub (projectedSmooth16_integrable J b hs hf)⟩

def gradientPosition16 (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (e : Ambient d) :
    SignedPositionData d :=
  ⟨projectedGradient16 J b Ω e,projectedGradient16_measurable J b hs e,
    projectedGradient16_integrable J b hs hf e⟩

lemma weightedShift16_angular (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    {k : Ambient d → ℝ} (hm : Measurable k) (hk : Integrable k) (v : Ambient d) :
    angularFourier (fun x => (weightedShift16 J b Ω k x : ℂ)) v =
      (∫ y, (k y:ℂ) * planeWave v (projectedShift16 J b y)) * domainFourierIndicator Ω v := by
  let F := fun x y => Complex.exp (-(↑(⟪x,v⟫_ℝ) * Complex.I)) *
    ((k y * chi16 Ω (x+projectedShift16 J b y):ℝ):ℂ)
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hc := weightedShift16_pair_integrable J b hs hf hm hk
    have hΦ : Continuous (fun p : Ambient d × Ambient d =>
        Complex.exp (-(↑(⟪p.1,v⟫_ℝ) * Complex.I))) := by fun_prop
    exact (Complex.ofRealCLM.integrable_comp hc).bdd_mul (c := 1) hΦ.aestronglyMeasurable
      (ae_of_all _ fun p => by rw [← planeWave_conj,RCLike.norm_conj,planeWave_norm])
  have hχ : (fun x => (chi16 Ω x:ℂ)) = Ω.indicator (fun _ => (1:ℂ)) := by
    funext x
    by_cases hx : x∈Ω <;> simp [chi16,hx]
  rw [angularFourier,← integral_mul_const]
  simp only [weightedShift16,← integral_complex_ofReal,← integral_const_mul]
  change (∫ x, ∫ y, F x y) = _
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  refine ae_of_all _ (fun y => ?_)
  dsimp only
  rw [mul_assoc,domainFourierIndicator_eq hs,← hχ,← angular_shift16,angularFourier,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp only [F,Complex.ofReal_mul];ring

lemma quarterHeat16_flux_frequency {e : Ambient d} (he : ‖e‖ = 1) (hJe : J e = e)
    (v : Ambient d) :
    (∫ y, (fluxKernel16 e y:ℂ) * planeWave v (projectedShift16 J b y)) =
      b * (⟪e,v⟫_ℝ:ℂ) * Complex.I *
      (∫ y, (freeHeatKernel d (1/4) y:ℂ) * planeWave v (projectedShift16 J b y)) := by
  let H := fun y => planeWave v (projectedShift16 J b y)
  have hH : Continuous H := by unfold H projectedShift16 planeWave;fun_prop
  let F := fun (s : ℝ) (y : Ambient d) =>
    (freeHeatKernel d (1/4) (y-s • e):ℂ) * H y
  let F' := fun (s : ℝ) (y : Ambient d) =>
    ((2 * fluxKernel16 e (y-s • e):ℝ):ℂ) * H y
  let B := fun y : Ambient d =>
    2 * (freeHeatKernel d (1/4) y * exp ⟪(3:ℝ) • e,y⟫_ℝ +
      freeHeatKernel d (1/4) y * exp ⟪(-3:ℝ) • e,y⟫_ℝ)
  have hF : ∀ s, AEStronglyMeasurable (F s) volume := by
    intro s
    unfold F freeHeatKernel
    fun_prop
  have hF' : AEStronglyMeasurable (F' 0) volume := by
    unfold F' fluxKernel16 freeHeatKernel
    fun_prop
  have hi : Integrable (F 0) := by
    simp only [F,zero_smul,sub_zero]
    exact (Complex.ofRealCLM.integrable_comp (integrable_freeHeatKernel d
      (by norm_num : (0:ℝ)<1/4))).mul_bdd (c := 1) hH.aestronglyMeasurable
        (ae_of_all _ fun y => (planeWave_norm _ _).le)
  have hB : Integrable B := ((quarterHeat_tilt_integrable ((3:ℝ) • e)).add
    (quarterHeat_tilt_integrable ((-3:ℝ) • e))).const_mul 2
  have hb : ∀ᵐ y ∂volume, ∀ s ∈ Icc (-1:ℝ) 1, ‖F' s y‖ ≤ B y := by
    apply ae_of_all
    intro y s h
    dsimp only [F',B,H]
    rw [norm_mul,planeWave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (quarter_shift_le he y (abs_le.mpr h)) (by norm_num)
  have hd : ∀ᵐ y ∂volume, ∀ s ∈ Icc (-1:ℝ) 1, HasDerivAt (fun r => F r y) (F' s y) s :=
    ae_of_all _ fun y s _ => (quarter_shift_deriv e y s).ofReal_comp.mul_const _
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Icc_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1))
    (Eventually.of_forall hF) hi hF' hb hB hd).2
  let c : ℝ := 2*b*⟪e,v⟫_ℝ
  have heq (s : ℝ) : (∫ y, F s y) =
      Complex.exp ((s*c:ℝ) * Complex.I) * ∫ y, (freeHeatKernel d (1/4) y:ℂ) * H y := by
    rw [← integral_add_right_eq_self (F s) (s • e),← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    simp only [F,H,projectedShift16,planeWave,add_sub_cancel_right,map_add,map_smul,hJe,
      real_inner_smul_left,inner_add_left,Complex.ofReal_mul,c]
    rw [mul_left_comm (Complex.exp _),← Complex.exp_add,Complex.ofReal_add,Complex.ofReal_mul]
    congr 2
    ring
  simp_rw [heq] at hh
  have he' := ((((hasDerivAt_id' (0:ℝ)).mul_const c).ofReal_comp.mul_const Complex.I).cexp).mul_const
    (∫ y, (freeHeatKernel d (1/4) y:ℂ) * H y)
  have hx := hh.unique he'
  simp only [F',zero_smul,sub_zero,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_assoc,
    integral_const_mul,zero_mul,Complex.ofReal_zero,Complex.exp_zero,one_mul,H,c] at hx
  linear_combination (1/2:ℂ) * hx

def FourierGradient16 (r r' : SignedPositionData d) (e : Ambient d) : Prop :=
  ∀ v : Ambient d, angularFourier (fun x => (r'.value x:ℂ)) v =
    (⟪e,v⟫_ℝ:ℂ) * Complex.I * angularFourier (fun x => (r.value x:ℂ)) v

theorem gradientPosition16_fourier (hb : 0 < b) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    {e : Ambient d} (he : ‖e‖ = 1) (hJe : J e = e) :
    FourierGradient16 (smoothPosition16 J b hs hf) (gradientPosition16 J b hs hf e) e := by
  intro v
  have hh : angularFourier (fun x => ((gradientPosition16 J b hs hf e).value x:ℂ)) v =
      angularFourier (fun x => (weightedShift16 J b Ω (fluxKernel16 e) x:ℂ)) v / b := by
    simp only [angularFourier,gradientPosition16,projectedGradient16,Complex.ofReal_div,
      ← mul_div_assoc,integral_div]
  rw [hh,weightedShift16_angular J b hs hf (by unfold fluxKernel16 freeHeatKernel;fun_prop)
    (fluxKernel16_integrable e),quarterHeat16_flux_frequency J b he hJe]
  unfold smoothPosition16 projectedSmooth16
  dsimp only
  rw [weightedShift16_angular J b hs hf (by unfold freeHeatKernel;fun_prop)
    (integrable_freeHeatKernel _ (by norm_num))]
  have hbn : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp

end HighDimPolya.Quantitative
end
end
