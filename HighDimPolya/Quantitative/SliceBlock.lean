/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.SliceCut
import Mathlib.Tactic

/-! # Lifting localized row kernels to the full space of retained rows -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {e : Fin L → Fin d}


open scoped InnerProductSpace ComplexConjugate Topology
open ContinuousLinearMap
variable {Ω : Set (Ambient d)}
variable (T : KernelFamily16 e Ω) (J : PlaneList L)
  (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
local notation "H" => RestrictedRows16 (retainedRow16 e)

def headProjection16 (e : Fin L → Fin d) (i : Fin L) :
    RestrictedRows16 (retainedRow16 e) →L[ℂ] Lp ℂ 2 (rowMeasure16 e i) :=
  PiLp.proj 2 (PhysicalShiftBlockSpace (retainedRow16 e)) (firstRow16 d i)

def sliceBlock16 (z : Draw d) (p : Slice16 d L) : H →L[ℂ] H :=
  ∑ i : Fin L, ∑ j : Fin L, (adjoint (headProjection16 e i)).comp
    (((sliceKernel16 T J (width d) p.1 p.2 hs hf z i j).op).comp (headProjection16 e j))

theorem sliceBlock16_inner (z : Draw d) (p : Slice16 d L) (u v : H) :
    ⟪u,sliceBlock16 T J hs hf z p v⟫_ℂ =
      ∑ i : Fin L, ∑ j : Fin L, ⟪u (firstRow16 d i),
        (sliceKernel16 T J (width d) p.1 p.2 hs hf z i j).op (v (firstRow16 d j))⟫_ℂ := by
  simp only [sliceBlock16,sum_apply,comp_apply,inner_sum,adjoint_inner_right]
  rfl

lemma headRows16_sum (f : AllRows16 d L → ℂ) (h : ∀ i, i ∉ headRows16 d L → f i = 0) :
    ∑ i, f i = ∑ i : Fin L, f (firstRow16 d i) := by
  rw [← Finset.sum_subset (Finset.subset_univ (headRows16 d L)) (fun i _ hi => h i hi)]
  exact Finset.sum_image (firstRow16_inj d L).injOn

theorem remainder16_inner (u v : H) :
    ⟪u,remainder16 e (width d) hs hf v⟫_ℂ =
      ∑ i : Fin L, ∑ j : Fin L, ⟪u (firstRow16 d i),
        remainderEntry16 e (width d) hs hf (firstRow16 d i) (firstRow16 d j)
          (v (firstRow16 d j))⟫_ℂ := by
  simp only [PiLp.inner_apply,remainder16,pairedBlockFromEntries_apply,inner_sum]
  rw [headRows16_sum _ (by intro i hi; simp [remainderEntry16,hi])]
  refine Finset.sum_congr rfl fun i _ => headRows16_sum _ ?_
  intro j hj
  simp [remainderEntry16,hj]


theorem sliceBlock16_hasSum (hL : 0 < L) (he : Function.Injective e) (hw : 0 < width d) :
    ∀ᵐ z ∂drawLaw d, ∀ (u v : H),
      HasSum (fun p : Slice16 d L => ⟪u,sliceBlock16 T J hs hf z p v⟫_ℂ)
        ⟪u,remainder16 e (width d) hs hf v⟫_ℂ := by
  filter_upwards [sliceForm_remainder16 T hL he J hw hs hf] with z hz
  intro u v
  simp_rw [sliceBlock16_inner,remainder16_inner]
  exact hasSum_sum fun i _ => hasSum_sum fun j _ => hz i j _ _

theorem sliceBlock16_hasSum_left (hL : 0 < L) (he : Function.Injective e) (hw : 0 < width d) :
    ∀ᵐ z ∂drawLaw d, ∀ (u v : H),
      HasSum (fun p : Slice16 d L => ⟪sliceBlock16 T J hs hf z p v,u⟫_ℂ)
        ⟪remainder16 e (width d) hs hf v,u⟫_ℂ := by
  filter_upwards [sliceBlock16_hasSum T J hs hf hL he hw] with z hz
  intro u v
  simpa only [Function.comp_def,inner_conj_symm] using
    (hz u v).map (starRingEnd ℂ) (by fun_prop)

end HighDimPolya.Quantitative
end
end
