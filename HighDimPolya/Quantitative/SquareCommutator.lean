/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.CellFourier

/-! # Product cutoff commutators on unrestricted and retained frequency spaces -/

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

variable {L m : ℕ} {h : ℝ}
local notation "F₂" => Lp ℂ 2 (angularFrequencyMeasure d)

lemma mask16_mul_conjugate (A B : EndpointUnitMask d) :
    (A.mul B).conjugate.multiplier = B.conjugate.multiplier.comp A.conjugate.multiplier := by
  rw [EndpointUnitMask.multiplier_conjugate,EndpointUnitMask.multiplier_mul,adjoint_comp,
    EndpointUnitMask.multiplier_conjugate,EndpointUnitMask.multiplier_conjugate]

lemma weightedCommutator16_mul (r : SignedPositionData d) (A B : EndpointUnitMask d) (g f : F₂) :
    weightedCommutator16 r (A.mul B) g f =
      weightedCommutator16 r B (A.conjugate.multiplier g) f +
      weightedCommutator16 r A g (B.multiplier f) := by
  simp only [weightedCommutator16,mask16_mul_conjugate,EndpointUnitMask.multiplier_mul,comp_apply]
  abel

def squareMask16 (a : Fin L → Fin d) (k j : Fin L) (h : ℝ) (s : Square16 L m) :=
  (cellMask16 (a k) h s.1).mul (cellMask16 (a j) h s.2)

lemma squareMask16_weight (a : Fin L → Fin d) (k j : Fin L) (h : ℝ) (s : Square16 L m)
    (ξ : Ambient d) :
    (squareMask16 a k j h s).weight ξ = (squareCut16 a k j h s ξ:ℂ) := by
  rw [squareCut16,Complex.ofReal_mul]
  rfl

theorem squareMask16_trace (hd : 0 < d) (hs : MeasurableSet Ω)
    (hp : 0 < volume Ω) (hf : volume Ω < ⊤) (hh : 0 < h) (hh' : h ≤ 1)
    (a : Fin L → Fin d) (k j : Fin L) (s : Square16 L m) (g f : F₂) :
    extendedTraceNorm (weightedCommutator16 (domainPositionData hs hf) (squareMask16 a k j h s) g f) ≤
      ENNReal.ofReal (2*cellCost16 * h⁻¹ * (quantumHeatScale Ω / radialWeylDensity d) * ‖g‖ * ‖f‖) := by
  let A := cellMask16 (a k) h s.1
  let B := cellMask16 (a j) h s.2
  have hc := cellCost16_pos
  have hq := quantumHeatScale_pos hd hs hp hf
  have hw := radialWeylDensity_pos hd
  rw [squareMask16,weightedCommutator16_mul]
  apply (extendedTraceNorm_add_le _ _).trans
  apply (add_le_add (cellMask16_trace hd hs hp hf hh hh' (a j) s.2 (A.conjugate.multiplier g) f)
    (cellMask16_trace hd hs hp hf hh hh' (a k) s.1 g (B.multiplier f))).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  let C := cellCost16 * h⁻¹ * (quantumHeatScale Ω / radialWeylDensity d)
  have hC : 0 ≤ C := by unfold C;positivity
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mask16_norm_le A.conjugate g) hC) (norm_nonneg f)
  have h₂ := mul_le_mul_of_nonneg_left (mask16_norm_le B f) (mul_nonneg hC (norm_nonneg g))
  exact (add_le_add h₁ h₂).trans_eq (by unfold C;ring)

variable {s : Set (Ambient d)} (hs : MeasurableSet s)

def restrictMask16 (A : EndpointUnitMask d) :=
  let E := (zeroExtendL2 (μ := angularFrequencyMeasure d) hs).toContinuousLinearMap
  (adjoint E).comp (A.multiplier.comp E)

lemma restrictMask16_coe (A : EndpointUnitMask d)
    (u : Lp ℂ 2 ((angularFrequencyMeasure d).restrict s)) :
    (restrictMask16 hs A u : Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d).restrict s]
      fun ξ => A.weight ξ * u ξ := by
  simp only [restrictMask16,zeroExtendL2_adjoint_eq_restrict,comp_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  let E := zeroExtendL2 (μ := angularFrequencyMeasure d) hs
  filter_upwards [LpToLpRestrictCLM_coeFn ℂ s (A.multiplier (E u)),
    (A.multiplier_actual (E u)).filter_mono ae_restrict_le,
    (zeroExtendL2_coeFn hs u).filter_mono ae_restrict_le,ae_restrict_mem hs] with ξ h₁ h₂ h₃ h₄
  exact h₁.trans (h₂.trans (congrArg (A.weight ξ * ·) (h₃.trans (indicator_of_mem h₄ _))))

lemma restrictMask16_right (A : EndpointUnitMask d) :
    let E := (zeroExtendL2 (μ := angularFrequencyMeasure d) hs).toContinuousLinearMap
    E.comp (restrictMask16 hs A) = A.multiplier.comp E := by
  intro E
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  have hx := ae_restrict_iff' hs |>.mp (restrictMask16_coe hs A u)
  filter_upwards [zeroExtendL2_coeFn hs (restrictMask16 hs A u),A.multiplier_actual (E u),
    zeroExtendL2_coeFn hs u,hx] with ξ h₁ h₂ h₃ h₄
  change zeroExtendL2 hs (restrictMask16 hs A u) ξ = A.multiplier (E u) ξ
  rw [h₁,h₂]
  change _ = A.weight ξ * zeroExtendL2 hs u ξ
  rw [h₃]
  by_cases h : ξ ∈ s
  · rw [indicator_of_mem h,indicator_of_mem h,h₄ h]
  · simp [h]

lemma restrictMask16_left (A : EndpointUnitMask d) :
    let E := (zeroExtendL2 (μ := angularFrequencyMeasure d) hs).toContinuousLinearMap
    (restrictMask16 hs A).comp (adjoint E) = (adjoint E).comp A.multiplier := by
  intro E
  unfold E
  rw [zeroExtendL2_adjoint_eq_restrict]
  apply ContinuousLinearMap.ext
  intro u
  let R := LpToLpRestrictCLM _ ℂ ℂ (angularFrequencyMeasure d) 2 s
  apply Lp.ext
  filter_upwards [restrictMask16_coe hs A (R u),LpToLpRestrictCLM_coeFn ℂ s u,
    LpToLpRestrictCLM_coeFn ℂ s (A.multiplier u),
    (A.multiplier_actual u).filter_mono ae_restrict_le] with ξ h₁ h₂ h₃ h₄
  exact (h₁.trans (congrArg (A.weight ξ * ·) h₂)).trans (h₃.trans h₄).symm

theorem restrictMask16_commutator (A : EndpointUnitMask d) (r : SignedPositionData d) (g f : F₂) :
    let E := (zeroExtendL2 (μ := angularFrequencyMeasure d) hs).toContinuousLinearMap
    let S := (adjoint E).comp ((r.fourierProduct g f).comp E)
    (restrictMask16 hs A).comp S - S.comp (restrictMask16 hs A) =
      (adjoint E).comp ((weightedCommutator16 r A g f).comp E) := by
  intro E S
  unfold S
  rw [← comp_assoc,restrictMask16_left hs,comp_assoc (adjoint E),comp_assoc (adjoint E),
    comp_assoc (r.fourierProduct g f),
    restrictMask16_right hs,weightedCommutator16_eq,sub_comp,comp_sub]
  rfl

lemma restrictedS16_diagonal (hd : 0 < d) (a : Fin L → Fin d)
    [IsFiniteMeasure (volume.restrict Ω)] (hΩ : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (i : AllRows16 d L) :
    pairedFiniteBlockEntry (restrictedS16 hd a Ω) i i =
      (adjoint (retainedExtension16 a i).toContinuousLinearMap).comp
        (((domainPositionData hΩ hf).fourierProduct (sqrtEnvelope16Two a) (sqrtEnvelope16Two a)).comp
          (retainedExtension16 a i).toContinuousLinearMap) := by
  rw [restrictedS16,rowCompression16_entry (A := retainedRow16 a)
    (fun j => (retainedRow16_open a j).measurableSet),envelopeS16_entry hd a hΩ hf,ite_eq_left rfl]
  rfl

lemma restrictedS16_off (hd : 0 < d) (a : Fin L → Fin d)
    [IsFiniteMeasure (volume.restrict Ω)] (hΩ : MeasurableSet Ω) (hf : volume Ω < ⊤)
    {i k : AllRows16 d L} (hik : i ≠ k) :
    pairedFiniteBlockEntry (restrictedS16 hd a Ω) i k = 0 := by
  rw [restrictedS16,rowCompression16_entry (A := retainedRow16 a)
    (fun j => (retainedRow16_open a j).measurableSet),envelopeS16_entry hd a hΩ hf,ite_eq_right hik,
    zero_comp,comp_zero]

def squareRow16 (a : Fin L → Fin d) (k j : Fin L) (h : ℝ) (s : Square16 L m)
    (i : AllRows16 d L) :=
  if i ∈ headRows16 d L then
    restrictMask16 (retainedRow16_open a i).measurableSet (squareMask16 a k j h s)
  else 0

def squareCommutator16 (hd : 0 < d) (a : Fin L → Fin d) (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (k j : Fin L) (h : ℝ) (s : Square16 L m)
    (i : AllRows16 d L) :=
  let A := squareRow16 a k j h s i
  let S := pairedFiniteBlockEntry (restrictedS16 hd a Ω) i i
  A.comp S - S.comp A

lemma squareCommutator16_tail (hd : 0 < d) (a : Fin L → Fin d) (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (k j : Fin L) (h : ℝ) (s : Square16 L m)
    {i : AllRows16 d L} (hi : i ∉ headRows16 d L) :
    squareCommutator16 hd a Ω k j h s i = 0 := by
  simp [squareCommutator16,squareRow16,hi]

lemma squareCommutator16_head (hd : 0 < d) (a : Fin L → Fin d)
    [IsFiniteMeasure (volume.restrict Ω)] (hΩ : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (k j : Fin L) (h : ℝ) (s : Square16 L m) {i : AllRows16 d L} (hi : i ∈ headRows16 d L) :
    extendedTraceNorm (squareCommutator16 hd a Ω k j h s i) ≤
      extendedTraceNorm (weightedCommutator16 (domainPositionData hΩ hf)
        (squareMask16 a k j h s) (sqrtEnvelope16Two a) (sqrtEnvelope16Two a)) := by
  simp only [squareCommutator16,squareRow16,hi,ite_true,restrictedS16_diagonal hd a hΩ hf,
    retainedExtension16,rowExtension16]
  rw [restrictMask16_commutator]
  exact extendedTraceNorm_cross_isometry_le _ _ _

end HighDimPolya.Quantitative
end
end
