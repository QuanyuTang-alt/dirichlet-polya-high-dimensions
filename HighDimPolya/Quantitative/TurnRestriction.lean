/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.TurnGram

/-! # Compression of signed rotation blocks to the retained frequency sets -/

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

section Restrict
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Set (Ambient d)}
    (hA : ∀ i, MeasurableSet (A i))

def rowExtension16 (i : ι) : PhysicalShiftBlockSpace A i →ₗᵢ[ℂ] RotationL2 d :=
  zeroExtendL2 (μ := angularFrequencyMeasure d) (hA i)

omit [Fintype ι] [DecidableEq ι] in
lemma rowExtension16_adjoint (v : RotationSpace d ι) (i : ι) :
    rowRestriction16 A v i = adjoint (rowExtension16 hA i).toContinuousLinearMap (v i) := by
  rw [rowExtension16,zeroExtendL2_adjoint_eq_restrict]
  rfl

lemma rowRestriction16_single (k : ι) (u : PhysicalShiftBlockSpace A k) :
    adjoint (rowRestriction16 A) (PiLp.single 2 k u) =
      PiLp.single 2 k (rowExtension16 hA k u) := by
  apply ext_inner_right ℂ
  intro v
  rw [adjoint_inner_left,piSingle16_inner,piSingle16_inner,rowExtension16_adjoint hA,
    adjoint_inner_right]
  rfl

theorem rowCompression16_entry (B : RotationSpace d ι →L[ℂ] RotationSpace d ι) (i k : ι) :
    pairedFiniteBlockEntry (rowCompression16 A B) i k =
      (adjoint (rowExtension16 hA i).toContinuousLinearMap).comp
        ((pairedFiniteBlockEntry B i k).comp (rowExtension16 hA k).toContinuousLinearMap) := by
  apply ContinuousLinearMap.ext
  intro u
  rw [piSingle16_entry,rowCompression16,comp_apply,comp_apply,rowRestriction16_single hA,
    rowExtension16_adjoint hA,comp_apply,comp_apply,piSingle16_entry]
  rfl

end Restrict

variable {L : ℕ}

def retainedExtension16 (a : Fin L → Fin d) (i : AllRows16 d L) :
    PhysicalShiftBlockSpace (retainedRow16 a) i →ₗᵢ[ℂ] RotationL2 d :=
  rowExtension16 (A := retainedRow16 a) (fun j => (retainedRow16_open a j).measurableSet) i

def retainedBlock16 (r : SignedPositionData d) (a : Fin L → Fin d) (i k : AllRows16 d L) :=
  (adjoint (retainedExtension16 a i).toContinuousLinearMap).comp
    ((defectBlock16 r a i k (sqrtEnvelope16Two a) (sqrtEnvelope16Two a)).comp
      (retainedExtension16 a k).toContinuousLinearMap)

theorem restrictedD16_entry (hd : 0 < d) (a : Fin L → Fin d)
    [IsFiniteMeasure (volume.restrict Ω)] (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (i k : AllRows16 d L) :
    pairedFiniteBlockEntry (restrictedD16 hd a Ω) i k =
      retainedBlock16 (domainPositionData hs hf) a i k := by
  rw [restrictedD16,rowCompression16_entry (A := retainedRow16 a)
    (fun j => (retainedRow16_open a j).measurableSet),envelopeD16_entry hd a hs hf]
  rfl

theorem retainedBlock16_split (a : Fin L → Fin d) (ρ : ℝ)
    (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (i k : AllRows16 d L) :
    retainedBlock16 (domainPositionData hs hf) a i k =
      retainedBlock16 (highPosition16 a ρ hs hf) a i k +
        retainedBlock16 (lowPosition16 a ρ hs hf) a i k := by
  simp only [retainedBlock16,defectBlock16_high_split hs hf a ρ,add_comp,comp_add]

def cutMask16 {s : Set (Ambient d)} (hs : MeasurableSet s) : EndpointUnitMask d where
  weight := s.indicator (fun _ => (1:ℂ))
  measurable_weight := measurable_const.indicator hs
  norm_le_one ξ := by by_cases h : ξ ∈ s <;> simp [h]

def cutRoot16 (a : Fin L → Fin d) {s : Set (Ambient d)} (hs : MeasurableSet s) :=
  (cutMask16 hs).multiplier (sqrtEnvelope16Two a)

lemma cutRoot16_coe (a : Fin L → Fin d) {s : Set (Ambient d)} (hs : MeasurableSet s) :
    (cutRoot16 a hs : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      s.indicator (fun ξ => (√(envelope16 (coordinateAverage16 a) ξ) : ℂ)) := by
  filter_upwards [(cutMask16 hs).multiplier_actual (sqrtEnvelope16Two a),
    sqrtEnvelope16Two_coeFn a] with ξ h₁ h₂
  rw [cutRoot16,h₁,h₂]
  by_cases h : ξ ∈ s <;> simp [cutMask16,h]

lemma cutRoot16_norm_sq (a : Fin L → Fin d) {s : Set (Ambient d)} (hs : MeasurableSet s) :
    ‖cutRoot16 a hs‖^2 =
      ∫ ξ in s, envelope16 (coordinateAverage16 a) ξ ∂angularFrequencyMeasure d := by
  rw [sq_norm_L2_eq_integral,← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [cutRoot16_coe a hs] with ξ hξ
  rw [hξ]
  by_cases h : ξ ∈ s
  · rw [indicator_of_mem h,indicator_of_mem h,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt (envelope16_nonneg _ _)]
  · simp [h]

lemma cutRoot16_product (a : Fin L → Fin d) (i : AllRows16 d L)
    (v : PhysicalShiftBlockSpace (retainedRow16 a) i) :
    ∀ᵐ ξ ∂angularFrequencyMeasure d,
      cutRoot16 a (retainedRow16_open a i).measurableSet ξ * retainedExtension16 a i v ξ =
      sqrtEnvelope16Two a ξ * retainedExtension16 a i v ξ := by
  have hm := (retainedRow16_open a i).measurableSet
  have hz : (retainedExtension16 a i v : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      (retainedRow16 a i).indicator v := zeroExtendL2_coeFn hm v
  filter_upwards [cutRoot16_coe a hm,sqrtEnvelope16Two_coeFn a,hz] with ξ hξ hξ' hz'
  rw [hξ,hξ',hz']
  by_cases h : ξ ∈ retainedRow16 a i <;> simp [h]

theorem retainedBlock16_cut (r : SignedPositionData d) (a : Fin L → Fin d)
    (i k : AllRows16 d L) :
    retainedBlock16 r a i k =
      (adjoint (retainedExtension16 a i).toContinuousLinearMap).comp
        ((defectBlock16 r a i k (cutRoot16 a (retainedRow16_open a i).measurableSet)
          (cutRoot16 a (retainedRow16_open a k).measurableSet)).comp
          (retainedExtension16 a k).toContinuousLinearMap) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [retainedBlock16,comp_apply,comp_apply,comp_apply,comp_apply,
    adjoint_inner_right,adjoint_inner_right,
    (defectBlock16_rep r a i k _ _ _ _).2,(defectBlock16_rep r a i k _ _ _ _).2]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (cutRoot16_product a i v),
    Measure.quasiMeasurePreserving_snd.ae (cutRoot16_product a k u)] with p hp hq
  simp only [pairKernel16,LinearIsometry.coe_toContinuousLinearMap,hp,hq]

theorem retainedBlock16_trace_le (r : SignedPositionData d) (a : Fin L → Fin d)
    (i k : AllRows16 d L) :
    extendedTraceNorm (retainedBlock16 r a i k) ≤
      extendedTraceNorm (defectBlock16 r a i k
        (cutRoot16 a (retainedRow16_open a i).measurableSet)
        (cutRoot16 a (retainedRow16_open a k).measurableSet)) := by
  rw [retainedBlock16_cut]
  exact extendedTraceNorm_cross_isometry_le _ _ _

end HighDimPolya.Quantitative
end
end
