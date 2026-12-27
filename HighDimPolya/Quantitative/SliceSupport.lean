/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.SliceData
import Mathlib.Tactic

/-! # Finite energy and directional witnesses for nonzero localized operators -/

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

theorem sliceBlock16_finite {κ : AllRows16 d L → Type*} [∀ i, Countable (κ i)]
    (b : ∀ i, HilbertBasis (κ i) ℂ (PhysicalShiftBlockSpace (retainedRow16 e) i))
    (z : Draw d) (p : Slice16 d L) :
    hilbertSchmidtEnergy (sliceBlock16 T J hs hf z p) (pairedBlockBasis b) < ⊤ := by
  rw [sliceBlock16_energy]
  refine ENNReal.sum_lt_top.mpr fun i _ => ENNReal.sum_lt_top.mpr fun j _ => ?_
  let K := sliceKernel16 T J (width d) p.1 p.2 hs hf z i j
  exact l2KernelEvaluation_hilbertSchmidtEnergy_lt_top _ K.sectionFn K.lp (b (firstRow16 d j))

theorem sliceBlock16_witness (z : Draw d) (p : Slice16 d L)
    (h : sliceBlock16 T J hs hf z p ≠ 0) :
    ∃ ξ η, fullSlice16 e J p ξ η z := by
  by_contra! h₁
  apply h
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [sliceBlock16_inner,zero_apply,inner_zero_right]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have hm : Measurable (Function.uncurry
      (fun ξ η => sliceEntry16 e J (width d) p.1 p.2 Ω ξ η z i j)) :=
    sliceEntry16_measurable e J _ _ _ hs hf _ _ measurable_const measurable_fst measurable_snd
  rw [IntegralKernel16.form _ hm]
  simp [kernelForm16,fullSlice_entry,h₁]

end HighDimPolya.Quantitative
end
end
