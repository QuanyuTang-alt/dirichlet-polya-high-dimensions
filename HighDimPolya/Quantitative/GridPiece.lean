/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.GridCosts

/-! # A single localized energy term and its averaged estimate -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set ContinuousLinearMap Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {e : Fin L → Fin d} {Ω : Set (Ambient d)}
  [IsFiniteMeasure (volume.restrict Ω)] {δ t y : ℝ}

def GridInstance16.gridPieceCost16 {κ : Type*} (G : GridInstance16 e Ω)
    (u : HilbertBasis κ ℂ (RestrictedRows16 (retainedRow16 e))) (K : KernelFamily16 e Ω)
    (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    (hy : y ∈ levelRange d) (he : Function.Injective e) (hδ : 0 < δ)
    (p : Slice16 d L) (z : Draw d) : ℝ≥0∞ := by
  classical
  exact if hz : ∀ j k, z j k ∈ Icc 0 1 then
    hilbertSchmidtEnergy
      (weightedBlock16 (G.gridColumn16 (gridDraw16 hd ht hy he hz) hδ)
        (liftedPieces16 (gridLocal16 e G.J (gridDraw16 hd ht hy he hz))
          (gridR16 K G.J G.P.hs G.P.hf z)) (gridPair16 p).1 (gridPair16 p).2) u
    else 0

def GridPieceEstimate16 (A : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ hd : trialStart ≤ d, ∀ Ω : Set (Ambient d),
    ∀ [IsFiniteMeasure (volume.restrict Ω)],
    ∀ e : Fin (retainedDim d) → Fin d, ∀ he : Function.Injective e,
    ∀ G : GridInstance16 e Ω, ∀ t : ℝ, ∀ ht : |t| ≤ 8 * Real.log (scale d),
    ∀ y : ℝ, ∀ hy : y ∈ levelRange d,
    ∀ κ : AllRows16 d (retainedDim d) → Type, ∀ [∀ i, Countable (κ i)],
    ∀ b : ∀ i, HilbertBasis (κ i) ℂ (PhysicalShiftBlockSpace (retainedRow16 e) i),
    ∀ K : KernelFamily16 e Ω, ∀ δ : ℝ, ∀ hδ : 0 < δ, ∀ p : Slice16 d (retainedDim d),
    let f := G.gridPieceCost16 (pairedBlockBasis b) K hd ht hy he hδ p
    AEMeasurable f (drawLaw d) ∧
      (∫⁻ z, f z ∂drawLaw d) ≤
        ENNReal.ofReal (A * (retainedDim d:ℝ)^2 * (dyadicStep (width d) p.1)⁻¹^12) *
          ∫⁻ z, hilbertSchmidtEnergy (sliceBlock16 K G.J G.P.hs G.P.hf z p)
            (pairedBlockBasis b) ∂drawLaw d

end HighDimPolya.Quantitative
end
end
