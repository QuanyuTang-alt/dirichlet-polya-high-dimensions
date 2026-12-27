/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Frame.Cyclic
public import HighDimPolya.Quantitative.Closing
import Mathlib.Tactic

/-! # Selection of coordinates by the Fourier heat loss -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory

open Set Filter Metric
open scoped Classical ENNReal
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {Ω : Set (Ambient d)}

/-- Normalized squared length of the selected coordinates. -/
def frameWeight (e : Fin L → Fin d) (v : Ambient d) :=
  (∑ i, v (e i) ^ 2) / (1 + ‖v‖ ^ 2)

theorem frameWeight_bounds {e : Fin L → Fin d} (he : Function.Injective e) (v : Ambient d) :
    0 ≤ frameWeight e v ∧ frameWeight e v ≤ 1 := by
  have h : (∑ i, v (e i) ^ 2) ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_image (f := fun i => v i ^ 2) he.injOn]
    exact Finset.sum_le_univ_sum_of_nonneg (fun i => sq_nonneg _)
  unfold frameWeight
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

theorem frameWeight_integrable {e : Fin L → Fin d} (he : Function.Injective e)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] : Integrable (frameWeight e) μ := by
  have hc : Continuous (frameWeight e) := by
    unfold frameWeight
    refine Continuous.div ?_ ?_ ?_
    · exact continuous_finsetSum (f := fun i (v : Ambient d) => v (e i) ^ 2) Finset.univ (fun i _ => (PiLp.continuous_apply 2 (fun _ => ℝ) (e i)).pow 2)
    · exact continuous_const.add (continuous_norm.pow 2)
    · intro v; change 1 + ‖v‖^2 ≠ 0; positivity
  apply Integrable.of_bound hc.aestronglyMeasurable 1
  filter_upwards with v
  rw [Real.norm_of_nonneg (frameWeight_bounds he v).1]
  exact (frameWeight_bounds he v).2

theorem frameWeight_sum [NeZero d] (e : Fin L → Fin d) (v : Ambient d) :
    (∑ s, frameWeight (cyclicCoordinateFrame e s) v) ≤
      (L:ℝ) * (5 * (1 - Real.exp (-‖v‖^2/4))) := by
  unfold frameWeight
  rw [← Finset.sum_div,cyclic_projection_sum,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (min_one_le_gaussianLoss (sq_nonneg _))
  exact le_min ((div_le_one (by positivity)).mpr (by linarith))
    (div_le_self (sq_nonneg _) (by nlinarith))

/-- Cyclic averaging gives an injective choice of L axes for the heat deficit. -/
theorem exists_frame_weight (hd : 0 < d) (hL : L ≤ d)
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤) :
    ∃ e : Fin L → Fin d, Function.Injective e ∧
      (∫ v, frameWeight e v ∂fourierIntensityMeasure Ω) ≤
        5 * (L:ℝ) / d * heatDeficit Ω ((d:ℝ)/2) := by
  have : NeZero d := ⟨hd.ne'⟩
  let μ := fourierIntensityMeasure Ω
  have : IsProbabilityMeasure μ := fourierIntensityMeasure_isProbability hs hp hf
  let e := Fin.castLE hL
  have he : Function.Injective e := Fin.castLE_injective hL
  let f := fun s => frameWeight (cyclicCoordinateFrame e s)
  have hi (s) : Integrable (f s) μ :=
    frameWeight_integrable (cyclicCoordinateFrame_injective he s) μ
  let g := fun v : Ambient d => 1 - Real.exp (-‖v‖^2/4)
  have hg : Integrable g μ := by
    apply Integrable.of_bound (by unfold g; fun_prop) 1
    filter_upwards with v
    dsimp only [g]
    rw [Real.norm_eq_abs,abs_le]
    have hl : -‖v‖^2/4 ≤ 0 := by nlinarith
    constructor <;> linarith [Real.exp_pos (-‖v‖^2/4),Real.exp_le_one_iff.mpr hl]
  let B := 5 * (L:ℝ) / d * heatDeficit Ω ((d:ℝ)/2)
  have hsum : (∑ s : Fin d, ∫ v, f s v ∂μ) ≤ ∑ _ : Fin d, B := by
    rw [← integral_finsetSum _ (fun s _ => hi s)]
    apply (integral_mono (integrable_finsetSum _ (fun s _ => hi s))
      ((hg.const_mul 5).const_mul (L:ℝ)) (frameWeight_sum e)).trans_eq
    rw [integral_const_mul,integral_const_mul,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    unfold B
    rw [heatDeficit_at_half_dimension hd hs hp hf]
    change (L:ℝ) * (5 * ∫ v, g v ∂μ) = (d:ℝ) * (5 * (L:ℝ) / d * ∫ v, g v ∂μ)
    have h : (d:ℝ) ≠ 0 := by positivity
    field_simp
  obtain ⟨s,_,hle⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨_,cyclicCoordinateFrame_injective he s,hle⟩

/-- The projected frequency bound with the angular-frequency normalization. -/
theorem exists_frame (hd : 0 < d) (hL : L ≤ d)
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤) :
    ∃ e : Fin L → Fin d, Function.Injective e ∧
      radialWeylDensity d * (∫ v, ‖domainFourierIndicator Ω v‖^2 * frameWeight e v
        ∂angularFrequencyMeasure d) ≤ 5 * (L:ℝ) / d * quantumHeatScale Ω := by
  obtain ⟨e,he,h⟩ := exists_frame_weight hd hL hs hp hf
  refine ⟨e,he,?_⟩
  rw [integral_fourierIntensityMeasure hs hp hf] at h
  have hv : 0 < realVolume Ω := ENNReal.toReal_pos hp.ne' hf.ne
  have h' := mul_le_mul_of_nonneg_left h hv.le
  rw [← mul_assoc,mul_inv_cancel₀ hv.ne',one_mul] at h'
  apply (mul_le_mul_of_nonneg_left h' (radialWeylDensity_pos hd).le).trans_eq
  rw [quantumHeatScale_eq,weylTerm,radialWeylDensity]
  ring

end HighDimPolya.Quantitative
end
end
