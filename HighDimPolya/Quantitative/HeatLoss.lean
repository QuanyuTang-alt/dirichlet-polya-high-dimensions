/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.ProjectedGradient

/-! # A dimension-free L¹ smoothing estimate for a domain indicator -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {Ω : Set (Ambient d)}

variable (J : Ambient d →L[ℝ] Ambient d) (b : ℝ)

lemma shift16_difference (hs : MeasurableSet Ω) {k : Ambient d → ℝ} (hk : Integrable k)
    (x : Ambient d) :
    Integrable (fun y => k y * (chi16 Ω (x+projectedShift16 J b y) - chi16 Ω x)) ∧
    (∫ y, k y * (chi16 Ω (x+projectedShift16 J b y) - chi16 Ω x)) =
      weightedShift16 J b Ω k x - (∫ y, k y) * chi16 Ω x := by
  simp_rw [mul_sub]
  have hi := weightedShift16_integrable_at J b hs hk x
  exact ⟨hi.sub (hk.mul_const _), by rw [integral_sub hi (hk.mul_const _),
    integral_mul_const,weightedShift16]⟩

def heatLossPair16 (Ω : Set (Ambient d)) (e x y : Ambient d) :=
  heatWeight16 e y * |chi16 Ω (x+projectedShift16 J b y) - chi16 Ω x|

lemma heatLossPair16_bound (hb : 0 < b) (hs : MeasurableSet Ω) (e x : Ambient d) :
    |chi16 Ω x-projectedSmooth16 J b Ω x| + b * |projectedGradient16 J b Ω e x|
      ≤ ∫ y, heatLossPair16 J b Ω e x y := by
  obtain ⟨hi,ha⟩ := shift16_difference J b hs
    (integrable_freeHeatKernel _ (by norm_num : (0:ℝ)<1/4)) x
  obtain ⟨hj,hc⟩ := shift16_difference J b hs (fluxKernel16_integrable e) x
  rw [integral_freeHeatKernel _ (by norm_num),one_mul] at ha
  rw [fluxKernel16_integral,zero_mul,sub_zero] at hc
  rw [projectedGradient16,abs_div,abs_of_pos hb,mul_div_cancel₀ _ hb.ne',abs_sub_comm,
    projectedSmooth16,← ha,← hc]
  apply (add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs).trans
  rw [← integral_add hi.abs hj.abs]
  apply le_of_eq
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    dsimp only [heatLossPair16,heatWeight16,fluxKernel16]
    simp only [abs_mul,abs_of_pos (freeHeatKernel_pos _ (by norm_num : (0:ℝ)<1/4) _)]
    ring

lemma heatLossPair16_integrable (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (e : Ambient d) :
    Integrable (Function.uncurry (heatLossPair16 J b Ω e)) (volume.prod volume) := by
  have hi := weightedShift16_pair_integrable J b hs hf
    (by unfold heatWeight16 freeHeatKernel;fun_prop) (heatWeight16_integrable e)
  have hj := (chi16_integrable hs hf).mul_prod (heatWeight16_integrable e)
  refine (hi.sub hj).abs.congr (ae_of_all _ ?_)
  rintro ⟨x,y⟩
  dsimp only [Function.uncurry,heatLossPair16,Pi.sub_apply]
  rw [mul_comm (chi16 Ω x),← mul_sub,abs_mul,abs_of_pos (heatWeight16_pos _ _)]

lemma heatLossPair16_integral_le (hb : 0 < b) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (e : Ambient d) :
    (∫ x, |chi16 Ω x-projectedSmooth16 J b Ω x|) + b * (∫ x, |projectedGradient16 J b Ω e x|)
      ≤ ∫ y, heatWeight16 e y * ∫ v, ‖domainFourierIndicator Ω v‖^2 *
          ‖planeWave v (projectedShift16 J b y)-1‖^2 ∂angularFrequencyMeasure d := by
  have hi : Integrable (fun x => |chi16 Ω x - projectedSmooth16 J b Ω x|) := ((chi16_integrable hs hf).sub (projectedSmooth16_integrable J b hs hf)).abs
  have hj := (projectedGradient16_integrable J b hs hf e).abs.const_mul b
  have hk := heatLossPair16_integrable J b hs hf e
  rw [← integral_const_mul,← integral_add hi hj]
  apply (integral_mono (hi.add hj) hk.integral_prod_left (heatLossPair16_bound J b hb hs e)).trans
  erw [integral_integral_swap hk]
  simp only [heatLossPair16,integral_const_mul,chi16_translation_loss hs hf]
  exact le_rfl

lemma projectedLoss16_integrable (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    Integrable (fun v => ‖domainFourierIndicator Ω v‖^2 * projectedLoss16 J b v)
      (angularFrequencyMeasure d) := by
  apply (integrable_domainFourierIndicator_sq hs hf).mul_bdd (c := 1)
  · unfold projectedLoss16;fun_prop
  · exact ae_of_all _ fun v => by
      rw [Real.norm_of_nonneg (projectedLoss16_nonneg J b _)]
      exact min_le_left _ _

lemma heatLossPair16_frequency_integrable (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (e : Ambient d) :
    Integrable (Function.uncurry (fun y v => heatWeight16 e y *
      (‖domainFourierIndicator Ω v‖^2 * ‖planeWave v (projectedShift16 J b y)-1‖^2)))
      (volume.prod (angularFrequencyMeasure d)) := by
  have hi := (heatWeight16_integrable e).mul_prod (integrable_domainFourierIndicator_sq hs hf)
  refine (hi.mul_const 4).mono' ?_ (ae_of_all _ ?_)
  · have hm := domainFourierIndicator_continuous hs hf
    unfold Function.uncurry heatWeight16 freeHeatKernel planeWave projectedShift16
    fun_prop
  · rintro ⟨y,v⟩
    have hn := heatWeight16_pos e y
    dsimp only [Function.uncurry]
    rw [Real.norm_of_nonneg (by positivity),← mul_assoc]
    have hh := pow_le_pow_left₀ (norm_nonneg _) (phase16_uniform v (projectedShift16 J b y)) 2
    norm_num at hh
    exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem projectedSmooth16_heatL1 (hJ : ∀ x y, ⟪J x,y⟫_ℝ = ⟪x,J y⟫_ℝ)
    (hb : 0 < b) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) {e : Ambient d} (he : ‖e‖ ≤ 1) :
    (∫ x, |chi16 Ω x-projectedSmooth16 J b Ω x|) + b * (∫ x, |projectedGradient16 J b Ω e x|)
      ≤ (128*exp 1) * ∫ v, ‖domainFourierIndicator Ω v‖^2 * projectedLoss16 J b v
          ∂angularFrequencyMeasure d := by
  apply (heatLossPair16_integral_le J b hb hs hf e).trans
  have hi := heatLossPair16_frequency_integrable J b hs hf e
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hi]
  apply integral_mono hi.integral_prod_right ((projectedLoss16_integrable J b hs hf).const_mul _)
  intro v
  dsimp only [Function.uncurry]
  simp_rw [mul_left_comm _ (‖domainFourierIndicator Ω v‖^2),integral_const_mul]
  exact mul_le_mul_of_nonneg_left (projectedPhase16_integral J hJ b he v) (sq_nonneg _)

end HighDimPolya.Quantitative
end
end
