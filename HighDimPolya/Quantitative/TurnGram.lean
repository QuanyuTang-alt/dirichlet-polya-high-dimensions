/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.GramEntries

/-! # Exact signed Fourier formula for every block of the perturbation -/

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
variable {L : ℕ} (hd : 0 < d) (a : Fin L → Fin d) [IsFiniteMeasure (volume.restrict Ω)]
local notation "T₀" => envelopeData16 hd a
local notation "V" => weightedDomainFourier Ω (star (sqrtEnvelope16Two a))
local notation "M" => tailMask16 a (L+2*d) 0

lemma sourceEntry16_base (i j : AllRows16 d L) :
    sourceEntry16 ((T₀).base Ω) i j = if i = j then V else 0 := by
  ext u : 1
  rw [sourceEntry16,comp_apply,comp_apply,PiLp.proj_apply,piSingle16_paired,base_single16]
  split <;> rfl

lemma sourceEntry16_rotated (i j : AllRows16 d L) :
    sourceEntry16 ((T₀).R Ω true) i j = ((M) i j).multiplier.comp V := by
  apply ContinuousLinearMap.ext
  intro u
  rw [sourceEntry16,comp_apply,comp_apply,PiLp.proj_apply,piSingle16_paired,
    RotationData16.R,ite_eq_left rfl,comp_apply,comp_apply]
  change ((∑ k, ((T₀).entry i k).comp
    (PiLp.proj 2 (fun _ : AllRows16 d L => RotationL2 d) k))
      ((T₀).base Ω (PiLp.single 2 j u))) = _
  rw [sum_apply,Fintype.sum_eq_single j]
  · rw [comp_apply,PiLp.proj_apply,base_single16,ite_eq_left rfl,envelopeEntry16]
  · intro k hk
    rw [comp_apply,PiLp.proj_apply,base_single16,ite_eq_right hk,map_zero]

lemma tailMask16_real (i j : AllRows16 d L) :
    ((M) i j).conjugate = (M) i j := by
  have hh : (fun ξ => conj (((M) i j).weight ξ)) = ((M) i j).weight := by
    funext ξ
    rw [tailMask16_zero,Complex.conj_ofReal]
  unfold EndpointUnitMask.conjugate
  congr 1

theorem sourceEntry16_product (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (i j k : AllRows16 d L) :
    (sourceEntry16 ((T₀).R Ω true) i j).comp
      (adjoint (sourceEntry16 ((T₀).R Ω true) k j)) =
    (domainPositionData hs hf).fourierProduct
      (((M) i j).conjugate.multiplier (sqrtEnvelope16Two a))
      (((M) k j).multiplier (sqrtEnvelope16Two a)) := by
  rw [sourceEntry16_rotated,sourceEntry16_rotated,adjoint_comp,
    SignedPositionData.fourierProduct_endpoints,EndpointUnitMask.multiplier_conjugate,
    adjoint_adjoint,domain_fourierProduct_factor,← EndpointUnitMask.multiplier_conjugate,
    tailMask16_real]
  simp only [comp_assoc]

theorem envelopeS16_entry (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (i k : AllRows16 d L) :
    pairedFiniteBlockEntry ((T₀).S Ω) i k =
      if i = k then (domainPositionData hs hf).fourierProduct (sqrtEnvelope16Two a)
        (sqrtEnvelope16Two a) else 0 := by
  rw [RotationData16.S,gramEntry16,Fintype.sum_eq_single i]
  · rw [sourceEntry16_base,sourceEntry16_base,ite_eq_left rfl,domain_fourierProduct_factor]
    by_cases h : i = k
    · subst k
      simp only [ite_true]
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h),map_zero,comp_zero]
  · intro j hj
    rw [sourceEntry16_base,ite_eq_right (Ne.symm hj),zero_comp]

theorem envelopeD16_entry (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (i k : AllRows16 d L) :
    pairedFiniteBlockEntry ((T₀).D Ω) i k =
      defectBlock16 (domainPositionData hs hf) a i k (sqrtEnvelope16Two a) (sqrtEnvelope16Two a) := by
  have h := (T₀).R_gram Ω true
  rw [ite_eq_left rfl] at h
  have hd' : (T₀).D Ω = ((T₀).R Ω true).comp (adjoint ((T₀).R Ω true)) - (T₀).S Ω := by
    rw [h,add_sub_cancel_left]
  have hsub (B C : RotationSpace d (AllRows16 d L) →L[ℂ] RotationSpace d (AllRows16 d L)) :
      pairedFiniteBlockEntry (B-C) i k = pairedFiniteBlockEntry B i k - pairedFiniteBlockEntry C i k := by
    rw [pairedFiniteBlockEntry,sub_comp,comp_sub]
    rfl
  rw [hd',hsub,gramEntry16,envelopeS16_entry hd a hs hf,defectBlock16]
  congr 1
  exact Finset.sum_congr rfl fun j _ => sourceEntry16_product hd a hs hf i j k

end HighDimPolya.Quantitative
end
end
