/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.TraceAssembly
public import HighDimPolya.Quantitative.SquareCommutator
import Mathlib.Tactic

/-! # Trace class of the restricted background operator -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate Topology NNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false


variable {d L : ℕ} {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)]

def restrictedSRow16 (hd : 0 < d) (e : Fin L → Fin d) (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (i : AllRows16 d L) :=
  pairedFiniteBlockEntry (restrictedS16 hd e Ω) i i

theorem restrictedS16_eq_diagonal (hd : 0 < d) (e : Fin L → Fin d)
    (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    restrictedS16 hd e Ω =
      pairedFiniteBlockDiagonal (blocks := PhysicalShiftBlockSpace (retainedRow16 e))
        (restrictedSRow16 hd e Ω) := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro i
  rw [pairedFiniteBlock_apply_eq_sum_entries,Fintype.sum_eq_single i]
  · rfl
  intro j hj
  rw [restrictedS16_off hd e hs hf (Ne.symm hj),zero_apply]

theorem restrictedSRow16_trace (hd : 0 < d) (e : Fin L → Fin d)
    (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (i : AllRows16 d L) :
    TraceBudget16 (restrictedSRow16 hd e Ω i)
      (extendedTraceNorm (restrictedSRow16 hd e Ω i)).toReal := by
  let E := (retainedExtension16 e i).toContinuousLinearMap
  let T := (domainPositionData hs hf).fourierProduct (sqrtEnvelope16Two e) (sqrtEnvelope16Two e)
  have hp : T.IsPositive := by
    unfold T
    rw [domain_fourierProduct_factor]
    exact isPositive_self_comp_adjoint _
  have he : ‖E‖ ≤ 1 := (retainedExtension16 e i).norm_toContinuousLinearMap_le
  have ht : extendedTraceNorm T < ⊤ :=
    ((domainPositionData hs hf).fourierProduct_traceNorm_le _ _).trans_lt ENNReal.ofReal_lt_top
  have hb := (TraceBudget16.of_trace hp ht).sandwich E he
  rw [restrictedSRow16,restrictedS16_diagonal hd e hs hf]
  exact TraceBudget16.of_trace hb.pos hb.finite

theorem restrictedS16_trace (hd : 0 < d) (e : Fin L → Fin d)
    (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    TraceBudget16 (restrictedS16 hd e Ω) (extendedTraceNorm (restrictedS16 hd e Ω)).toReal := by
  have h := traceBudget16_diagonal (restrictedSRow16_trace hd e hs hf)
  rw [restrictedS16_eq_diagonal hd e hs hf]
  exact TraceBudget16.of_trace h.pos h.finite

end HighDimPolya.Quantitative
end
end
