/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.TurnBounds
public import HighDimPolya.Quantitative.RotationRestriction

/-! # Identification of the full-space perturbation with its signed rotation blocks -/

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

section PiEntries
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {E : ι → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, CompleteSpace (E i)]

omit [∀ i, CompleteSpace (E i)] in
lemma piSingle16_inner (i : ι) (v : E i) (u : PiLp 2 E) :
    ⟪PiLp.single 2 i v,u⟫_ℂ = ⟪v,u i⟫_ℂ := by
  rw [PiLp.inner_apply,Fintype.sum_eq_single i]
  · rw [PiLp.single_eq_same]
  · intro j hj
    rw [PiLp.single_eq_of_ne 2 hj,inner_zero_left]

omit [Fintype ι] [∀ i, CompleteSpace (E i)] in
lemma piSingle16_paired (i : ι) (v : E i) :
    pairedFiniteBlockInclusion (blocks := E) i v = PiLp.single 2 i v := by
  have hh : (fun a b : ι => Classical.propDecidable (a=b)) = (inferInstance : DecidableEq ι) :=
    Subsingleton.elim _ _
  rw [pairedFiniteBlockInclusion_apply,hh]

omit [Fintype ι] [∀ i, CompleteSpace (E i)] in
lemma piSingle16_entry (A : PiLp 2 E →L[ℂ] PiLp 2 E) (i k : ι) (v : E k) :
    pairedFiniteBlockEntry A i k v = A (PiLp.single 2 k v) i := by
  rw [pairedFiniteBlockEntry,comp_apply,comp_apply,PiLp.proj_apply,piSingle16_paired]

end PiEntries

variable {L : ℕ}

section Gram

def sourceEntry16 (A : RotationSource Ω (AllRows16 d L) →L[ℂ] RotationSpace d (AllRows16 d L))
    (i k : AllRows16 d L) : ComplexDomainL2 Ω →L[ℂ] RotationL2 d :=
  (PiLp.proj 2 (fun _ : AllRows16 d L => RotationL2 d) i).comp
    (A.comp (pairedFiniteBlockInclusion (blocks := fun _ : AllRows16 d L => ComplexDomainL2 Ω) k))

lemma sourceEntry16_adjoint
    (A : RotationSource Ω (AllRows16 d L) →L[ℂ] RotationSpace d (AllRows16 d L))
    (i k : AllRows16 d L) (u : RotationL2 d) :
    adjoint A (PiLp.single 2 i u) k = adjoint (sourceEntry16 A i k) u := by
  apply ext_inner_left ℂ
  intro v
  rw [← piSingle16_inner (E := fun _ : AllRows16 d L => ComplexDomainL2 Ω) k v _,adjoint_inner_right,adjoint_inner_right,
    ← inner_conj_symm,piSingle16_inner (E := fun _ : AllRows16 d L => RotationL2 d) i u _,inner_conj_symm]
  rw [sourceEntry16,comp_apply,comp_apply,PiLp.proj_apply,piSingle16_paired]


theorem gramEntry16
    (A : RotationSource Ω (AllRows16 d L) →L[ℂ] RotationSpace d (AllRows16 d L))
    (i k : AllRows16 d L) :
    pairedFiniteBlockEntry (A.comp (adjoint A)) i k =
      ∑ j, (sourceEntry16 A i j).comp (adjoint (sourceEntry16 A k j)) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [piSingle16_entry,comp_apply,← piSingle16_inner (E := fun _ : AllRows16 d L => RotationL2 d) i v _,
    ← adjoint_inner_left,PiLp.inner_apply,sum_apply,inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  erw [sourceEntry16_adjoint A i j v,sourceEntry16_adjoint A k j u,comp_apply,adjoint_inner_left]

variable [IsFiniteMeasure (volume.restrict Ω)]
variable (hd : 0 < d) (a : Fin L → Fin d)

local notation "T₀" => envelopeData16 hd a

lemma tailMask16_zero (i j : AllRows16 d L) (ξ : Ambient d) :
    (tailMask16 a (L+2*d) 0 i j).weight ξ =
      ((rotationSystem16 a).rotation ξ i j:ℂ) := by
  simp only [tailMask16,RotationPlan.tail16,show (rotationPlan16 a ξ).product 0 = 1 from rfl,
    Matrix.transpose_one,Matrix.mul_one]
  rfl

lemma envRoot16_factor (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)] :
    positiveMultiplierFactor Ω (T₀).env (T₀).ce (fun ξ => ((T₀).he ξ).le) (T₀).ie =
      weightedDomainFourier Ω (star (sqrtEnvelope16Two a)) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [positiveMultiplierFactor_coeFn Ω (T₀).env (T₀).ce
    (fun ξ => ((T₀).he ξ).le) (T₀).ie u,
    weightedDomainFourier_coeFn Ω (star (sqrtEnvelope16Two a)) u,
    Lp.coeFn_star (sqrtEnvelope16Two a),sqrtEnvelope16Two_coeFn a] with ξ h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,Pi.star_apply,h₄,Complex.star_def,Complex.conj_ofReal]
  rfl

lemma base_single16 (u : ComplexDomainL2 Ω) (k j : AllRows16 d L) :
    (T₀).base Ω (PiLp.single 2 k u) j =
      if j = k then weightedDomainFourier Ω (star (sqrtEnvelope16Two a)) u else 0 := by
  change positiveMultiplierFactor Ω (T₀).env (T₀).ce (fun ξ => ((T₀).he ξ).le) (T₀).ie ((PiLp.single 2 k u : RotationSource Ω _) j) = _
  rw [envRoot16_factor hd a]
  by_cases h : j = k
  · subst j
    rw [PiLp.single_eq_same,ite_eq_left rfl]
  · rw [PiLp.single_eq_of_ne 2 h,map_zero,ite_eq_right h]

lemma envelopeEntry16 (i j : AllRows16 d L) (v : RotationL2 d) :
    (T₀).entry i j v = (tailMask16 a (L+2*d) 0 i j).multiplier v := by
  apply Lp.ext
  filter_upwards [unitMultiplier16_coe _ ((T₀).P.rotation_measurable i j) ((T₀).entry_bound i j) v,
    (tailMask16 a (L+2*d) 0 i j).multiplier_actual v] with ξ h₁ h₂
  rw [h₂,tailMask16_zero]
  exact h₁

end Gram
end HighDimPolya.Quantitative
end
end
