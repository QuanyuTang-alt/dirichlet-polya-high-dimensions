/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.Subdivision
import Mathlib.Tactic

/-! # Small interval estimates for the conditional translations -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory

open Set Filter Metric
open scoped Classical ENNReal
set_option maxHeartbeats 310000


/-- Conditioning on five uniforms bounds the density of the mean by six. -/
theorem block_window_bound (a w : ℝ) :
    blockLaw {u | |meanSix u - a| ≤ w} ≤ ENNReal.ofReal (12*w) := by
  let F := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (5+1) => ℝ) 0).symm
  let E : Set UniformBlock := {u | |meanSix u - a| ≤ w}
  have hE : MeasurableSet E :=
    measurableSet_le (meanSix_continuous.sub continuous_const).abs.measurable measurable_const
  have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (5+1) => uniform16) 0).symm _
  rw [show blockLaw {u | |meanSix u - a| ≤ w} = _ from
    (hp.measure_preimage hE.nullMeasurableSet).symm,
    Measure.prod_apply_symm (hp.measurable hE)]
  apply lintegral_le_const
  filter_upwards with z
  let s := ∑ i, z i
  have he (x : ℝ) : meanSix (F (x,z)) = (x+s)/6 := by
    unfold meanSix s
    rw [Fin.sum_univ_succ]
    simp [F,MeasurableEquiv.piFinSuccAbove_symm_apply]
  apply le_trans (measure_mono (μ := uniform16)
    (t := Icc (6*(a-w)-s) (6*(a+w)-s)) ?_)
  · apply (Measure.restrict_le_self _).trans
    rw [Real.volume_Icc]
    exact le_of_eq (by congr 1; ring)
  intro x hx
  change |meanSix (F (x,z)) - a| ≤ w at hx
  rw [he,abs_le] at hx
  constructor <;> linarith

variable {d : ℕ}

/-- Conditional on one coordinate, each of sixteen distinct other
coordinates has to lie in its own short interval. Their probabilities
multiply even when the centers depend on the conditioning coordinate. -/
theorem sixteen_windows (j : Option (Fin d)) (r : Fin 16 → Option (Fin d))
    (hr : Function.Injective r) (hj : ∀ k, r k ≠ j) (f : Option (Fin d) → UniformBlock → ℝ)
    (hf : ∀ i, Measurable (f i)) (w : ℝ) :
    drawLaw d {z | ∀ k, |meanSix (z (r k)) - f (r k) (z j)| ≤ w} ≤
      ENNReal.ofReal (12*w) ^ 16 := by
  let E : Set (Draw d) := {z | ∀ k, |meanSix (z (r k)) - f (r k) (z j)| ≤ w}
  have hE : MeasurableSet E := by
    unfold E
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro k
    exact measurableSet_le ((meanSix_continuous.measurable.comp (measurable_pi_apply _)).sub
      ((hf _).comp (measurable_pi_apply _))).abs measurable_const
  let p : Option (Fin d) → Prop := fun i => i = j
  let j₀ : {i // p i} := ⟨j,rfl⟩
  let r₀ : Fin 16 → {i // ¬p i} := fun k => ⟨r k,hj k⟩
  have hr₀ : Function.Injective r₀ := fun _ _ he => hr (congrArg Subtype.val he)
  have hp := (measurePreserving_piEquivPiSubtypeProd (fun _ : Option (Fin d) => blockLaw) p).symm _
  rw [show drawLaw d _ = _ from (hp.measure_preimage hE.nullMeasurableSet).symm,
    Measure.prod_apply (hp.measurable hE)]
  apply lintegral_le_const
  filter_upwards with a
  let W := fun i : {i // ¬p i} => {u | |meanSix u - f i.val (a j₀)| ≤ w}
  let T := Finset.univ.image r₀
  apply le_trans (measure_mono (t := (↑T : Set _).pi W) ?_)
  · rw [Measure.pi_pi_finset]
    have h := Finset.prod_le_prod (s := T) (f := fun i => blockLaw (W i))
      (g := fun _ => ENNReal.ofReal (12*w)) (fun i _ => block_window_bound _ _)
    simpa only [Finset.prod_const,T,Finset.card_image_of_injective _ hr₀,
      Finset.card_univ,Fintype.card_fin] using h
  intro z hz i hi
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
  have ht := (show (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => UniformBlock) p).symm
    (a,z) ∈ E from hz) k
  simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dite_eq_right (show ¬p (r k) from hj k),
    dite_eq_left (show p j from rfl)] at ht
  exact ht

/-- Product bound for affine strips with a common nonzero slope. -/
theorem sixteen_strips (j : Option (Fin d)) (r : Fin 16 → Option (Fin d))
    (hr : Function.Injective r) (hj : ∀ k, r k ≠ j) (f : Option (Fin d) → UniformBlock → ℝ)
    (hf : ∀ i, Measurable (f i)) {s : ℝ} (hs : s ≠ 0) (R : ℝ) :
    drawLaw d {z | ∀ k, |s * meanSix (z (r k)) + f (r k) (z j)| ≤ R} ≤
      ENNReal.ofReal (12*(R/|s|)) ^ 16 := by
  apply le_trans _ (sixteen_windows j r hr hj (fun i u => -f i u / s)
    (fun i => (hf i).neg.div_const _) (R/|s|))
  apply measure_mono
  intro z hz k
  rw [le_div_iff₀ (abs_pos.mpr hs),← abs_mul,sub_mul,div_mul_cancel₀ _ hs,sub_neg_eq_add,mul_comm]
  exact hz k

end HighDimPolya.Quantitative
end
end
