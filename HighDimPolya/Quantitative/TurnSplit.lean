/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.TurnMass

/-! # Splitting the exact compressed perturbation into high and low parts -/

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
local notation "ν₂" => Measure.prod (angularFrequencyMeasure d) (angularFrequencyMeasure d)

lemma defectBlock16_add_left (r : SignedPositionData d) (a : Fin L → Fin d)
    (i k : Rι) (g g' f : F₂) :
    defectBlock16 r a i k (g+g') f =
      defectBlock16 r a i k g f + defectBlock16 r a i k g' f := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  obtain ⟨hi,h⟩ := defectBlock16_rep r a i k g f u v
  obtain ⟨hi',h'⟩ := defectBlock16_rep r a i k g' f u v
  rw [add_apply,inner_add_right,h,h',← integral_add hi hi',(defectBlock16_rep r a i k _ _ u v).2]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add g g')] with p hp
  simp only [pairKernel16,hp,Pi.add_apply,add_mul,map_add,mul_add]

lemma defectBlock16_add_right (r : SignedPositionData d) (a : Fin L → Fin d)
    (i k : Rι) (g f f' : F₂) :
    defectBlock16 r a i k g (f+f') =
      defectBlock16 r a i k g f + defectBlock16 r a i k g f' := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  obtain ⟨hi,h⟩ := defectBlock16_rep r a i k g f u v
  obtain ⟨hi',h'⟩ := defectBlock16_rep r a i k g f' u v
  rw [add_apply,inner_add_right,h,h',← integral_add hi hi',(defectBlock16_rep r a i k _ _ u v).2]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add f f')] with p hp
  simp only [pairKernel16,hp,Pi.add_apply,add_mul,mul_add]

def fullRoot16 (a : Fin L → Fin d) (i : Rι) :=
  cutRoot16 a (retainedRow16_open a i).measurableSet

def farRoot16 (a : Fin L → Fin d) (i : Rι) :=
  cutRoot16 a ((retainedRow16_open a i).measurableSet.inter (large16_measurable a))

def nearRoot16 (a : Fin L → Fin d) (i : Rι) :=
  cutRoot16 a ((retainedRow16_open a i).measurableSet.diff (large16_measurable a))

lemma root16_split (a : Fin L → Fin d) (i : Rι) :
    fullRoot16 a i = farRoot16 a i + nearRoot16 a i := by
  have hm := (retainedRow16_open a i).measurableSet
  apply Lp.ext
  filter_upwards [cutRoot16_coe a hm,cutRoot16_coe a (hm.inter (large16_measurable a)),
    cutRoot16_coe a (hm.diff (large16_measurable a)),Lp.coeFn_add (farRoot16 a i) (nearRoot16 a i)]
    with ξ h₁ h₂ h₃ h₄
  rw [h₄,Pi.add_apply,fullRoot16,nearRoot16,farRoot16,h₁,h₂,h₃]
  by_cases h : ξ ∈ large16 a <;> by_cases h' : ξ ∈ retainedRow16 a i <;> simp [h,h']

def entryPart16 (r : SignedPositionData d) (a : Fin L → Fin d)
    (i k : Rι) (g f : F₂) :=
  (adjoint (retainedExtension16 a i).toContinuousLinearMap).comp
    ((defectBlock16 r a i k g f).comp (retainedExtension16 a k).toContinuousLinearMap)

lemma entryPart16_trace_le (r : SignedPositionData d) (a : Fin L → Fin d)
    (i k : Rι) (g f : F₂) :
    extendedTraceNorm (entryPart16 r a i k g f) ≤ extendedTraceNorm (defectBlock16 r a i k g f) :=
  extendedTraceNorm_cross_isometry_le _ _ _

def remainderEntry16 (a : Fin L → Fin d) (ρ : ℝ) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (i k : Rι) :=
  if i ∈ headRows16 d L ∧ k ∈ headRows16 d L then
    entryPart16 (highPosition16 a ρ hs hf) a i k (nearRoot16 a i) (nearRoot16 a k)
  else 0

def remainder16 (a : Fin L → Fin d) (ρ : ℝ) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :=
  pairedBlockFromEntries (spaces := PhysicalShiftBlockSpace (retainedRow16 a))
    (remainderEntry16 a ρ hs hf)

def smallPerturbation16 (hd : 0 < d) (a : Fin L → Fin d) (ρ : ℝ)
    [IsFiniteMeasure (volume.restrict Ω)] (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :=
  restrictedD16 hd a Ω - remainder16 a ρ hs hf

variable (hd : 0 < d) (a : Fin L → Fin d) (ρ : ℝ) [IsFiniteMeasure (volume.restrict Ω)]
  (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)

theorem restrictedD16_entryPart (i k : Rι) :
    pairedFiniteBlockEntry (restrictedD16 hd a Ω) i k =
      entryPart16 (domainPositionData hs hf) a i k (fullRoot16 a i) (fullRoot16 a k) := by
  rw [restrictedD16_entry hd a hs hf,retainedBlock16_cut]
  rfl

lemma smallPerturbation16_entry (i k : Rι) :
    pairedFiniteBlockEntry (smallPerturbation16 hd a ρ hs hf) i k =
      pairedFiniteBlockEntry (restrictedD16 hd a Ω) i k - remainderEntry16 a ρ hs hf i k := by
  have hsub (B C : RestrictedRows16 (retainedRow16 a) →L[ℂ] RestrictedRows16 (retainedRow16 a)) :
      pairedFiniteBlockEntry (B-C) i k = pairedFiniteBlockEntry B i k - pairedFiniteBlockEntry C i k := by
    rw [pairedFiniteBlockEntry,sub_comp,comp_sub]
    rfl
  rw [smallPerturbation16,hsub,remainder16,pairedBlockFromEntries_entry]

lemma smallPerturbation16_tail {i k : Rι} (h : ¬(i ∈ headRows16 d L ∧ k ∈ headRows16 d L)) :
    pairedFiniteBlockEntry (smallPerturbation16 hd a ρ hs hf) i k =
      pairedFiniteBlockEntry (restrictedD16 hd a Ω) i k := by
  rw [smallPerturbation16_entry,remainderEntry16,ite_eq_right h,sub_zero]

omit [IsFiniteMeasure (volume.restrict Ω)] in
lemma entryPart16_split (i k : Rι) :
    entryPart16 (domainPositionData hs hf) a i k (fullRoot16 a i) (fullRoot16 a k) =
      entryPart16 (domainPositionData hs hf) a i k (farRoot16 a i) (fullRoot16 a k) +
      entryPart16 (domainPositionData hs hf) a i k (nearRoot16 a i) (farRoot16 a k) +
      entryPart16 (domainPositionData hs hf) a i k (nearRoot16 a i) (nearRoot16 a k) := by
  simp only [entryPart16,root16_split,defectBlock16_add_left,defectBlock16_add_right,add_comp,comp_add]
  abel

theorem smallPerturbation16_head {i k : Rι} (hi : i ∈ headRows16 d L) (hk : k ∈ headRows16 d L) :
    pairedFiniteBlockEntry (smallPerturbation16 hd a ρ hs hf) i k =
      entryPart16 (domainPositionData hs hf) a i k (farRoot16 a i) (fullRoot16 a k) +
      entryPart16 (domainPositionData hs hf) a i k (nearRoot16 a i) (farRoot16 a k) +
      entryPart16 (lowPosition16 a ρ hs hf) a i k (nearRoot16 a i) (nearRoot16 a k) := by
  rw [smallPerturbation16_entry,restrictedD16_entryPart hd a hs hf,entryPart16_split,
    remainderEntry16,ite_eq_left ⟨hi,hk⟩]
  simp only [entryPart16,defectBlock16_high_split hs hf a ρ,add_comp,comp_add]
  abel

end HighDimPolya.Quantitative
end
end
