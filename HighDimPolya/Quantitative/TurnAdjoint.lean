/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.TurnSplit

/-! # Adjoint symmetry of the retained high-pass perturbation -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {Ω : Set (Ambient d)}
open scoped ComplexConjugate SchwartzMap

open ContinuousLinearMap

variable {L : ℕ}
local notation "F₂" => Lp ℂ 2 (angularFrequencyMeasure d)
local notation "Rι" => AllRows16 d L

lemma defectBlock16_adjoint (r : SignedPositionData d) (a : Fin L → Fin d)
    (i k : Rι) (g f : F₂) :
    adjoint (defectBlock16 r a i k g f) = defectBlock16 r a k i f g := by
  simp only [defectBlock16,map_sub,map_sum,tailMask16_real,SignedPositionData.fourierProduct_adjoint]
  by_cases h : i = k
  · subst k
    simp [SignedPositionData.fourierProduct_adjoint]
  · rw [ite_eq_right h,ite_eq_right (Ne.symm h),map_zero]

lemma entryPart16_adjoint (r : SignedPositionData d) (a : Fin L → Fin d)
    (i k : Rι) (g f : F₂) :
    adjoint (entryPart16 r a i k g f) = entryPart16 r a k i f g := by
  rw [entryPart16,adjoint_comp,adjoint_comp,adjoint_adjoint,defectBlock16_adjoint,comp_assoc]
  rfl

lemma remainderEntry16_adjoint (a : Fin L → Fin d) (ρ : ℝ) (hs : MeasurableSet Ω)
    (hf : volume Ω < ⊤) (i k : Rι) :
    adjoint (remainderEntry16 a ρ hs hf i k) = remainderEntry16 a ρ hs hf k i := by
  unfold remainderEntry16
  by_cases hi : i ∈ headRows16 d L ∧ k ∈ headRows16 d L
  · rw [ite_eq_left hi,ite_eq_left hi.symm,entryPart16_adjoint]
  · rw [ite_eq_right hi,ite_eq_right (fun hk => hi hk.symm),map_zero]

theorem remainder16_selfAdjoint (a : Fin L → Fin d) (ρ : ℝ)
    (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    IsSelfAdjoint (remainder16 a ρ hs hf) := by
  rw [isSelfAdjoint_iff']
  apply pairedBlock_ext_entries
  intro i k
  rw [pairedFiniteBlockEntry_adjoint,remainder16,pairedBlockFromEntries_entry,
    pairedBlockFromEntries_entry,remainderEntry16_adjoint]

theorem restrictedD16_selfAdjoint (hd : 0 < d) (a : Fin L → Fin d) (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] : IsSelfAdjoint (restrictedD16 hd a Ω) :=
  rowCompression16_selfAdjoint _ ((envelopeData16 hd a).D_selfAdjoint Ω)

theorem smallPerturbation16_selfAdjoint (hd : 0 < d) (a : Fin L → Fin d) (ρ : ℝ)
    [IsFiniteMeasure (volume.restrict Ω)] (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    IsSelfAdjoint (smallPerturbation16 hd a ρ hs hf) :=
  by
    rw [isSelfAdjoint_iff',smallPerturbation16,map_sub,
      isSelfAdjoint_iff'.mp (restrictedD16_selfAdjoint hd a Ω),
      isSelfAdjoint_iff'.mp (remainder16_selfAdjoint a ρ hs hf)]

end HighDimPolya.Quantitative
end
end
