/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.GridLocal
public import HighDimPolya.Quantitative.GridTrace
public import HighDimPolya.Quantitative.GridExpansion
public import HighDimPolya.Quantitative.PencilBound
public import HighDimPolya.Quantitative.RotationVariation
public import HighDimPolya.Quantitative.TurnAdjoint

/-! # Global and local pencils for the retained rotation spaces -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set ContinuousLinearMap Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {e : Fin L → Fin d} {Ω : Set (Ambient d)}
  [IsFiniteMeasure (volume.restrict Ω)] {δ t y : ℝ}
local notation "H" => RestrictedRows16 (retainedRow16 e)

/-- The reference operator and the diagonal majorant are fixed before drawing
the shift parameters. -/
structure GridInstance16 (e : Fin L → Fin d) (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] where
  P : TurnParameters16 e Ω (width d)
  J : PlaneList L
  g : GridBudget16 d L
  B : ∀ i, PhysicalShiftBlockSpace (retainedRow16 e) i →L[ℂ]
    PhysicalShiftBlockSpace (retainedRow16 e) i
  hB : P.GridMajorant J g B

def globalRoot16 (e : Fin L → Fin d) (T : RotationData16 d (AllRows16 d L)) :
    RestrictedRows16 (retainedRow16 e) →L[ℂ] RestrictedRows16 (retainedRow16 e) :=
  CFC.sqrt (T.restrictedU (retainedRow16 e))

theorem globalRoot16_selfAdjoint (e : Fin L → Fin d) (T : RotationData16 d (AllRows16 d L)) :
    IsSelfAdjoint (globalRoot16 e T) :=
  (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg _)).isSelfAdjoint

theorem globalRoot16_norm (e : Fin L → Fin d) (T : RotationData16 d (AllRows16 d L)) :
    ‖globalRoot16 e T‖ ≤ 1 := by
  rw [globalRoot16,RotationData16.restrictedRoot16_eq]
  exact T.restrictedRoot16_norm _ _

def gridDraw16 (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    (hy : y ∈ levelRange d) (he : Function.Injective e) {z : Draw d}
    (hz : ∀ j, ∀ k, z j k ∈ Icc 0 1) :=
  rotationData16 hd ht (meanSix_mem (hz none)).1 he (fun j => meanSix_mem (hz (some j))) hy

namespace GridInstance16
variable (G : GridInstance16 e Ω) (T : RotationData16 d (AllRows16 d L))

def S : H →L[ℂ] H := restrictedS16 G.P.pos e Ω

def majorant : H →L[ℂ] H := pairedFiniteBlockDiagonal G.B

def commutator (i : GridIndex16 d L) : H →L[ℂ] H := gridAbs16 G.P.pos e Ω G.J i

def localB (i : GridIndex16 d L) : H →L[ℂ] H :=
  localMajorant16 (gridCutoff16 e G.J i) (G.commutator i) G.majorant

theorem majorant_trace : TraceBudget16 G.majorant
    (majorantCost16 * (1+(L:ℝ))^3 * scale d^11 * quantumHeatScale Ω) :=
  G.P.gridMajorant_diagonal G.J G.g G.hB

theorem localB_trace (i : GridIndex16 d L) : TraceBudget16 (G.localB i)
    (majorantCost16 * (1+(L:ℝ))^3 * scale d^11 * quantumHeatScale Ω +
      gridTraceCost16 Ω L * (dyadicStep (width d) i.1)⁻¹) :=
  G.P.gridMajorant_local G.J G.g G.hB i

def gridRoot16 (hδ : 0 < δ) :
    PencilRoot (globalRoot16 e T * G.majorant * globalRoot16 e T) δ :=
  Classical.choice (PencilRoot.exists_root
    (G.majorant_trace.weighted (globalRoot16_selfAdjoint e T)).pos hδ)

def gridLocalRoot16 (hδ : 0 < δ) (i : GridIndex16 d L) :
    PencilRoot (regularizer16 G.majorant (gridCutoff16 e G.J i) (G.commutator i)
      (gridLocal16 e G.J T i)) δ :=
  Classical.choice (PencilRoot.exists_root
    ((G.localB_trace i).weighted (gridLocal16_selfAdjoint e G.J T i)).pos hδ)

def gridWindowAt16 (hδ : 0 < δ) : ℝ :=
  ∑' i : CompactEigenIndex (normalized16 (G.gridRoot16 T hδ)
    (globalRoot16 e T * G.S * globalRoot16 e T)), windowTraceWeight (width d) δ i.1.re

def gridColumn16 (hδ : 0 < δ) :=
  columnMap16 G.S G.majorant (gridCutoff16 e G.J) G.commutator
    (gridLocal16 e G.J T) gridWeight16 (G.gridLocalRoot16 T hδ)

variable {κ : Type*}

def gridPencilCostAt16 (u : HilbertBasis κ ℂ H) (K : KernelFamily16 e Ω)
    (z : Draw d) (T : RotationData16 d (AllRows16 d L)) (hδ : 0 < δ) : ℝ≥0∞ :=
  pencilCost16 u (weightedBlock16 (G.gridColumn16 T hδ)
    (liftedPieces16 (gridLocal16 e G.J T) (gridR16 K G.J G.P.hs G.P.hf z)))

def gridWindow16 (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    (hy : y ∈ levelRange d) (he : Function.Injective e) (hδ : 0 < δ) (z : Draw d) : ℝ := by
  classical
  exact if hz : ∀ j, ∀ k, z j k ∈ Icc 0 1 then
    G.gridWindowAt16 (gridDraw16 hd ht hy he hz) hδ else 0

def gridPencilCost16 (u : HilbertBasis κ ℂ H) (K : KernelFamily16 e Ω)
    (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    (hy : y ∈ levelRange d) (he : Function.Injective e) (hδ : 0 < δ) (z : Draw d) : ℝ≥0∞ := by
  classical
  exact if hz : ∀ j, ∀ k, z j k ∈ Icc 0 1 then
    G.gridPencilCostAt16 u K z (gridDraw16 hd ht hy he hz) hδ else 0

end GridInstance16
end HighDimPolya.Quantitative
end
end
