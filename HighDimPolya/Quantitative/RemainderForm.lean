/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.KernelForms
public import HighDimPolya.Quantitative.TurnSplit
import Mathlib.Tactic

/-! # The localized kernels sum to the heat-filtered remainder -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {e : Fin L → Fin d}

open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

variable {Ω : Set (Ambient d)}

theorem defect16_matrix (e : Fin L → Fin d) (ξ η : Ambient d) (i j : AllRows16 d L) :
    (rotationPlan16 e ξ).defect16 (rotationPlan16 e η) (L+2*d) i j =
      rotationDelta16 e ξ η i j := by
  rw [rotationDelta16,sub_mul,(rotationSystem16 e).orthogonal]
  rfl

lemma not_large16_iff (e : Fin L → Fin d) (ξ : Ambient d) :
    ξ ∉ large16 e ↔ inFrameBox e ξ := by
  simp [large16,inFrameBox]

lemma highFactor16_mass (he : Function.Injective e) (v : Ambient d) :
    highFactor16 e (width d) v =
      (1-Real.exp (-projMass e v / width d^2))^4 := by
  rw [highFactor16,frameProj16_norm_sq he,neg_div]
  rfl

theorem remainderEntry16_form (he : Function.Injective e) (hs : MeasurableSet Ω)
    (hf : volume Ω < ⊤) (i j : Fin L)
    (u : Lp ℂ 2 (rowMeasure16 e i)) (v : Lp ℂ 2 (rowMeasure16 e j)) :
    ⟪u,remainderEntry16 e (width d) hs hf (firstRow16 d i) (firstRow16 d j) v⟫_ℂ =
    ∫ r, kernelForm16 u v (residualKernel16 e Ω i j) r
      ∂(rowMeasure16 e i).prod (rowMeasure16 e j) := by
  have hI := (retainedRow16_open e (firstRow16 d i)).measurableSet
  have hJ := (retainedRow16_open e (firstRow16 d j)).measurableSet
  have hh (k : Fin L) : firstRow16 d k ∈ headRows16 d L :=
    Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
  have hi := hI.diff (large16_measurable e)
  have hj := hJ.diff (large16_measurable e)
  rw [remainderEntry16,ite_eq_left ⟨hh i,hh j⟩,entryPart16,comp_apply,adjoint_inner_right,
    comp_apply,(defectBlock16_rep _ _ _ _ _ _ _ _).2,
    Measure.prod_restrict,← integral_indicator (hI.prod hJ)]
  apply integral_congr_ae
  have h₁ := cutRoot16_coe e hi
  have h₂ := cutRoot16_coe e hj
  have hu := zeroExtendL2_coeFn hI u
  have hv := zeroExtendL2_coeFn hJ v
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h₁,
      Measure.quasiMeasurePreserving_snd.ae h₂,
      Measure.quasiMeasurePreserving_fst.ae hu,
      Measure.quasiMeasurePreserving_snd.ae hv] with p hp₁ hp₂ hpu hpv
  simp only [pairKernel16,nearRoot16,retainedExtension16,rowExtension16,
    LinearIsometry.coe_toContinuousLinearMap,hp₁,hp₂,hpu,hpv,highPosition16_fourier,
    highFactor16_mass he,defect16_matrix]
  by_cases h : p ∈ retainedRow16 e (firstRow16 d i) ×ˢ retainedRow16 e (firstRow16 d j)
  · rw [indicator_of_mem h]
    have h₃ := h.1
    have h₄ := h.2
    simp only [kernelForm16,residualKernel16,firstKernel16,
      rotationKernel16,Real.sqrt_mul (envelope16_nonneg _ _)]
    by_cases hx : p.1 ∈ large16 e
    · simp [h₃,h₄,hx,← not_large16_iff]
    by_cases hy : p.2 ∈ large16 e
    · simp [h₃,h₄,hy,← not_large16_iff]
    simp [h₃,h₄,hx,hy,← not_large16_iff]
    ring
  rw [Set.indicator_of_notMem h]
  rcases not_and_or.mp h with hx|hy
  · simp [hx]
  · simp [hy]

theorem sliceForm_remainder16 (T : KernelFamily16 e Ω)
    (hL : 0 < L) (he : Function.Injective e) (J : PlaneList L) (hw : 0 < width d)
    (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    ∀ᵐ z ∂drawLaw d, ∀ i j : Fin L,
      ∀ (u : Lp ℂ 2 (rowMeasure16 e i)) (v : Lp ℂ 2 (rowMeasure16 e j)),
        HasSum (fun p : Slice16 d L =>
          ⟪u,(sliceKernel16 T J (width d) p.1 p.2 hs hf z i j).op v⟫_ℂ)
          ⟪u,remainderEntry16 e (width d) hs hf (firstRow16 d i) (firstRow16 d j) v⟫_ℂ := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  filter_upwards [sliceForm_hasSum16 T hL he J hw hs hf i j] with z hz
  intro u v
  rw [remainderEntry16_form he]
  exact hz u v

end HighDimPolya.Quantitative
end
end
