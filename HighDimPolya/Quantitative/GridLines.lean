/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.GridGram
public import HighDimPolya.Quantitative.GridPairResolvent
public import HighDimPolya.Quantitative.RedrawPlane
import Mathlib.Tactic

/-! # Two simultaneous directions for the actual signed traces -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {e : Fin L → Fin d}


open ContinuousLinearMap
open scoped InnerProductSpace Topology
variable {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)]
variable {δ t y : ℝ}
local notation "H" => RestrictedRows16 (retainedRow16 e)
namespace GridInstance16
variable (G : GridInstance16 e Ω)
  (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d)) (hy : y ∈ levelRange d)
  (he : Function.Injective e) (hδ : 0 < δ)

variable {κ : Type*} (b : HilbertBasis κ ℂ (RestrictedRows16 (retainedRow16 e)))
  (p : Slice16 d L)
local notation "X₁" => Prod.fst (gridPair16 p)
local notation "X₂" => Prod.snd (gridPair16 p)
local notation "R₀" => H →L[ℂ] H

variable (i : GridDraw d (gridSize d p.1)) {z : Draw d}
  (hz : ∀ j k, z j k ∈ Icc (0:ℝ) 1)


def planeRes16 (z : Draw d) (q : GridIndex16 d L) (δ σ : ℝ) (w : ℝ × ℝ) :=
  G.localRes16 hd ht hy he q (planeSample16 e G.J p i z w) σ δ

def chordCost16 (p : Slice16 d L) : ℝ :=
  7200000 * (L:ℝ) * (dyadicStep (width d) p.1)⁻¹^2

include hδ in
lemma planeRes16_continuous (z : Draw d) (q : GridIndex16 d L) (σ : ℝ) (hσ : |σ| = 1) :
    Continuous (G.planeRes16 hd ht hy he p i z q δ σ) :=
  (G.localRes16_continuous hd ht hy he hδ q hσ).comp (planeSample16_continuous e G.J p i z)

include hz hδ in
theorem planeRes16_pair (hs : ∃ ξ η, fullSlice16 e G.J p ξ η (coarseDraw i))
    (σ τ : ℝ) (hσ : |σ| = 1) (hτ : |τ| = 1) :
    ∃ u, TwoLines16 (G.planeRes16 hd ht hy he p i z X₁ δ σ)
      (G.planeRes16 hd ht hy he p i z X₂ δ τ) u (chordCost16 p) := by
  have hh := G.P.step_mem p.1
  obtain ⟨u,hu⟩ := gridPairSector16 hd ht hy he G.J p i hz hh hs hσ hτ
  refine ⟨u,?_⟩
  intro a c l r hl hseg
  obtain ⟨hx,hy'⟩ := hu a c l r hl hseg
  exact ⟨hx.resolvent hh hl hseg G.S_trace.pos.isSelfAdjoint (G.localB_trace X₁).pos
      G.S_trace.compact (G.localB_trace X₁).compact hδ,
    hy'.resolvent hh hl hseg G.S_trace.pos.isSelfAdjoint (G.localB_trace X₂).pos
      G.S_trace.compact (G.localB_trace X₂).compact hδ⟩


include hz in
lemma planeRes16_real (q : GridIndex16 d L) (δ σ : ℝ)
    {w : UniformBlock × UniformBlock}
    (h₁ : ∀ j, w.1 j ∈ Icc (0:ℝ) 1) (h₂ : ∀ j, w.2 j ∈ Icc (0:ℝ) 1) :
    G.planeRes16 hd ht hy he p i z q δ σ (meanPair16 w) =
      G.localRes16 hd ht hy he q (planeBlocks16 e G.J p i z w.1 w.2) σ δ := by
  rw [planeRes16,localRes16,localRes16,gridLocalSquare16_plane hd ht hy he G.J q p i hz h₁ h₂]
  rfl

include hz hδ in
theorem planeTrace16_gram {R : R₀} (hr : hilbertSchmidtEnergy R b < ⊤) :
    ∀ᵐ w ∂planeLaw16,
      let E := G.fixedCost16 hd ht hy he b p R (planeBlocks16 e G.J p i z w.1 w.2) δ
      E ≠ ⊤ ∧ fourValues16 (fun s r => pairTrace16 b hr
        (G.planeRes16 hd ht hy he p i z X₁ δ s (meanPair16 w))
        (G.planeRes16 hd ht hy he p i z X₂ δ r (meanPair16 w))) =
        -4 * (gridWeight16 X₁:ℂ)^2 * (E.toReal:ℂ) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_block_mem,
    Measure.quasiMeasurePreserving_snd.ae ae_block_mem] with w h₁ h₂
  have h₃ := planeBlocks16_mem e G.J p i hz h₁ h₂
  simp only [G.planeRes16_real hd ht hy he p i hz _ _ _ (w := w) h₁ h₂]
  exact G.fixedCost16_gram hd ht hy he b p hr h₃ hδ

end GridInstance16

end HighDimPolya.Quantitative
end
end
