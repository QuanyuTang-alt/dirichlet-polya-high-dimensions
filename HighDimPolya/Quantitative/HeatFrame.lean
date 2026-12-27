/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.HeatLoss

/-! # Heat smoothing in all coordinates and in a selected frame -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {Ω : Set (Ambient d)}
variable {L : ℕ}

def axis16 (i : Fin d) : Ambient d := EuclideanSpace.single i 1

lemma axis16_norm (i : Fin d) : ‖axis16 i‖ = 1 := by simp [axis16]

lemma axis16_inner (i : Fin d) (v : Ambient d) : ⟪axis16 i,v⟫_ℝ = v i := by
  simp [axis16,EuclideanSpace.inner_single_left]

set_option synthInstance.maxHeartbeats 110000 in
def frameProj16 (a : Fin L → Fin d) : Ambient d →L[ℝ] Ambient d :=
    LinearMap.toContinuousLinearMap {
  toFun v := ∑ i, v (a i) • axis16 (a i)
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' t x := by simp [Finset.smul_sum,smul_smul] }

lemma frameProj16_inner (a : Fin L → Fin d) (v w : Ambient d) :
    ⟪frameProj16 a v,w⟫_ℝ = ∑ i, v (a i) * w (a i) := by
  change ⟪∑ i, v (a i) • axis16 (a i),w⟫_ℝ = _
  simp_rw [sum_inner,real_inner_smul_left,axis16_inner]

lemma frameProj16_symmetric (a : Fin L → Fin d) (v w : Ambient d) :
    ⟪frameProj16 a v,w⟫_ℝ = ⟪v,frameProj16 a w⟫_ℝ := by
  rw [real_inner_comm (frameProj16 a w) v,frameProj16_inner,frameProj16_inner]
  simp [mul_comm]

lemma frameProj16_axis {a : Fin L → Fin d} (ha : Function.Injective a) (i : Fin L) :
    frameProj16 a (axis16 (a i)) = axis16 (a i) := by
  change (∑ j, axis16 (a i) (a j) • axis16 (a j)) = _
  simp [axis16,PiLp.single_apply,ha.eq_iff]

lemma frameProj16_norm_sq {a : Fin L → Fin d} (ha : Function.Injective a) (v : Ambient d) :
    ‖frameProj16 a v‖^2 = ∑ i, v (a i)^2 := by
  rw [← real_inner_self_eq_norm_sq,frameProj16_inner]
  simp_rw [← axis16_inner _ (frameProj16 a v),← frameProj16_symmetric,
    frameProj16_axis ha,axis16_inner,sq]

lemma frameProj16_loss_le {a : Fin L → Fin d} (ha : Function.Injective a) (b : ℝ) (v : Ambient d) :
    projectedLoss16 (frameProj16 a) b v ≤
      projectedLoss16 (.id ℝ _) 1 v + (2*b^2) * frameWeight a v := by
  have hn := (frameWeight_bounds ha v).1
  by_cases h : 1 ≤ ‖v‖^2
  · simp only [projectedLoss16,one_pow,one_mul,ContinuousLinearMap.id_apply,min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (by positivity))
  · apply le_add_of_nonneg_of_le (projectedLoss16_nonneg _ _ _)
    unfold projectedLoss16 frameWeight
    rw [frameProj16_norm_sq ha,mul_div_assoc']
    apply (min_le_right _ _).trans
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left (not_le.mp h).le
      (by positivity : 0 ≤ b^2 * (∑ i, v (a i)^2))]

lemma projectedLoss16_id_integral (hd : 0 < d)
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤) :
    (∫ v, projectedLoss16 (.id ℝ _) 1 v ∂fourierIntensityMeasure Ω)
      ≤ 5 * heatDeficit Ω ((d:ℝ)/2) := by
  let μ := fourierIntensityMeasure Ω
  have : IsProbabilityMeasure μ := fourierIntensityMeasure_isProbability hs hp hf
  let g := fun v : Ambient d => 1 - exp (-‖v‖^2/4)
  have hg : Integrable g μ := by
    apply Integrable.of_bound (by unfold g;fun_prop) 1
    filter_upwards with v
    dsimp only [g]
    rw [Real.norm_eq_abs,abs_le]
    have hl : -‖v‖^2/4 ≤ 0 := by nlinarith
    constructor <;> linarith [exp_pos (-‖v‖^2/4),exp_le_one_iff.mpr hl]
  have hi : Integrable (projectedLoss16 (.id ℝ _) 1) μ := by
    apply Integrable.of_bound (by unfold projectedLoss16;fun_prop) 1
    exact ae_of_all _ fun v => by
      rw [Real.norm_of_nonneg (projectedLoss16_nonneg _ _ _)]
      exact min_le_left _ _
  rw [heatDeficit_at_half_dimension hd hs hp hf,← integral_const_mul]
  apply integral_mono hi (hg.const_mul 5)
  intro v
  simpa [projectedLoss16,g] using min_one_le_gaussianLoss (sq_nonneg ‖v‖)

lemma projectedLoss16_id_scale (hd : 0 < d)
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤) :
    radialWeylDensity d * (∫ v, ‖domainFourierIndicator Ω v‖^2 * projectedLoss16 (.id ℝ _) 1 v
      ∂angularFrequencyMeasure d) ≤ 5 * quantumHeatScale Ω := by
  have h := projectedLoss16_id_integral hd hs hp hf
  rw [integral_fourierIntensityMeasure hs hp hf] at h
  have hv : 0 < realVolume Ω := ENNReal.toReal_pos hp.ne' hf.ne
  have h' := mul_le_mul_of_nonneg_left h hv.le
  rw [← mul_assoc,mul_inv_cancel₀ hv.ne',one_mul] at h'
  apply (mul_le_mul_of_nonneg_left h' (radialWeylDensity_pos hd).le).trans_eq
  rw [quantumHeatScale_eq,weylTerm,radialWeylDensity]
  ring

def SelectedFrame16 (a : Fin L → Fin d) (Ω : Set (Ambient d)) : Prop :=
  Function.Injective a ∧
  radialWeylDensity d * (∫ v, ‖domainFourierIndicator Ω v‖^2 * frameWeight a v
        ∂angularFrequencyMeasure d) ≤ 5 * (L:ℝ) / d * quantumHeatScale Ω

lemma selectedFrame16_exists (hd : 0 < d) (hL : L ≤ d)
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤) :
    ∃ a : Fin L → Fin d, SelectedFrame16 a Ω := exists_frame hd hL hs hp hf

lemma projectedLoss16_frame_scale (hd : 0 < d)
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {a : Fin L → Fin d} (ha : SelectedFrame16 a Ω) {b : ℝ} (hbL : b^2 * L ≤ 4 * d) :
    radialWeylDensity d * (∫ v, ‖domainFourierIndicator Ω v‖^2 * projectedLoss16 (frameProj16 a) b v
      ∂angularFrequencyMeasure d) ≤ 45 * quantumHeatScale Ω := by
  have hi := projectedLoss16_integrable (.id ℝ _) 1 hs hf
  have hm : Continuous (frameWeight a) := by
    unfold frameWeight
    refine Continuous.div ?_ ?_ ?_
    · exact continuous_finsetSum (f := fun i (v : Ambient d) => v (a i) ^ 2) Finset.univ
        (fun i _ => (PiLp.continuous_apply 2 (fun _ => ℝ) (a i)).pow 2)
    · exact continuous_const.add (continuous_norm.pow 2)
    · intro v; change 1 + ‖v‖^2 ≠ 0; positivity
  have hj : Integrable (fun v => ‖domainFourierIndicator Ω v‖^2 * frameWeight a v)
      (angularFrequencyMeasure d) := by
    refine (integrable_domainFourierIndicator_sq hs hf).mul_bdd (c := 1)
      hm.aestronglyMeasurable (ae_of_all _ ?_)
    intro v
    rw [Real.norm_of_nonneg (frameWeight_bounds ha.1 v).1]
    exact (frameWeight_bounds ha.1 v).2
  have h := integral_mono (projectedLoss16_integrable (frameProj16 a) b hs hf)
      (hi.add (hj.const_mul (2*b^2))) (fun v => by
    dsimp only
    simpa only [Pi.add_apply,mul_add,mul_left_comm (2*b^2)] using mul_le_mul_of_nonneg_left
      (frameProj16_loss_le ha.1 b v) (sq_nonneg ‖domainFourierIndicator Ω v‖))
  simp only [Pi.add_apply] at h
  rw [integral_add hi (hj.const_mul _),integral_const_mul] at h
  apply (mul_le_mul_of_nonneg_left h (radialWeylDensity_pos hd).le).trans
  rw [mul_add,mul_left_comm _ (2*b^2)]
  apply (add_le_add (projectedLoss16_id_scale hd hs hp hf)
    (mul_le_mul_of_nonneg_left ha.2 (by positivity : 0 ≤ 2*b^2))).trans
  rw [← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (quantumHeatScale_pos hd hs hp hf).le
  rw [← mul_div_assoc]
  have hd' : 0 < (d:ℝ) := by positivity
  rw [← le_sub_iff_add_le',div_le_iff₀ hd']
  linarith only [hbL]

def heatLossConstant16 := 45 * (128*exp 1)

lemma heatLossConstant16_pos : 0 < heatLossConstant16 := by unfold heatLossConstant16;positivity

theorem projectedSmooth16_heat_bound {J : Ambient d →L[ℝ] Ambient d}
    (hJ : ∀ x y, ⟪J x,y⟫_ℝ = ⟪x,J y⟫_ℝ) {b : ℝ} (hb : 0 < b)
    (hd : 0 < d) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (hl : radialWeylDensity d * (∫ v, ‖domainFourierIndicator Ω v‖^2 * projectedLoss16 J b v
      ∂angularFrequencyMeasure d) ≤ 45 * quantumHeatScale Ω)
    {e : Ambient d} (he : ‖e‖ ≤ 1) :
    (∫ x, |chi16 Ω x-projectedSmooth16 J b Ω x|) + b * (∫ x, |projectedGradient16 J b Ω e x|)
      ≤ heatLossConstant16 * (quantumHeatScale Ω / radialWeylDensity d) := by
  apply (projectedSmooth16_heatL1 J b hJ hb hs hf he).trans
  apply (mul_le_mul_of_nonneg_left ((le_div_iff₀' (radialWeylDensity_pos hd)).mpr hl)
    (by positivity : 0 ≤ 128*exp 1)).trans_eq
  unfold heatLossConstant16
  ring

theorem projectedSmooth16_id_bound (hd : 0 < d) (hs : MeasurableSet Ω)
    (hp : 0 < volume Ω) (hf : volume Ω < ⊤) {e : Ambient d} (he : ‖e‖ ≤ 1) :
    (∫ x, |chi16 Ω x-projectedSmooth16 (.id ℝ _) 1 Ω x|) +
      (∫ x, |projectedGradient16 (.id ℝ _) 1 Ω e x|)
      ≤ heatLossConstant16 * (quantumHeatScale Ω / radialWeylDensity d) := by
  rw [← one_mul (∫ x, |projectedGradient16 (.id ℝ _) 1 Ω e x|)]
  apply projectedSmooth16_heat_bound (fun _ _ => rfl) zero_lt_one hd hs hf _ he
  exact (projectedLoss16_id_scale hd hs hp hf).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (quantumHeatScale_pos hd hs hp hf).le)

theorem projectedSmooth16_frame_bound (hd : 0 < d) (hs : MeasurableSet Ω)
    (hp : 0 < volume Ω) (hf : volume Ω < ⊤) {a : Fin L → Fin d} (ha : SelectedFrame16 a Ω)
    {b : ℝ} (hb : 0 < b) (hbL : b^2 * L ≤ 4 * d) {e : Ambient d} (he : ‖e‖ ≤ 1) :
    (∫ x, |chi16 Ω x-projectedSmooth16 (frameProj16 a) b Ω x|) +
      b * (∫ x, |projectedGradient16 (frameProj16 a) b Ω e x|)
      ≤ heatLossConstant16 * (quantumHeatScale Ω / radialWeylDensity d) :=
  projectedSmooth16_heat_bound (frameProj16_symmetric a) hb hd hs hf
    (projectedLoss16_frame_scale hd hs hp hf ha hbL) he

end HighDimPolya.Quantitative
end
end
