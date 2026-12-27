/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.GridPencil

/-! # The two averaged estimates for the retained grid pencils -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set ContinuousLinearMap Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

def GridWindowEstimate16 (A : ℝ) (k : ℕ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ hd : trialStart ≤ d, ∀ Ω : Set (Ambient d),
    ∀ [IsFiniteMeasure (volume.restrict Ω)],
    ∀ e : Fin (retainedDim d) → Fin d, ∀ he : Function.Injective e,
    ∀ G : GridInstance16 e Ω, ∀ t : ℝ, ∀ ht : |t| ≤ 8 * Real.log (scale d),
    ∀ y : ℝ, ∀ hy : y ∈ levelRange d,
    ∃ b : ℝ, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ hδ : 0 < δ,
      Integrable (G.gridWindow16 hd ht hy he hδ) (drawLaw d) ∧
      (∫ z, G.gridWindow16 hd ht hy he hδ z ∂drawLaw d) ≤
        A * (1 + Real.log d)^k * scale d^11 * quantumHeatScale Ω + b * δ

def GridEnergyEstimate16 (A : ℝ) (k : ℕ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ hd : trialStart ≤ d, ∀ Ω : Set (Ambient d),
    ∀ [IsFiniteMeasure (volume.restrict Ω)],
    ∀ e : Fin (retainedDim d) → Fin d, ∀ he : Function.Injective e,
    ∀ G : GridInstance16 e Ω, ∀ t : ℝ, ∀ ht : |t| ≤ 8 * Real.log (scale d),
    ∀ y : ℝ, ∀ hy : y ∈ levelRange d,
    ∀ κ : AllRows16 d (retainedDim d) → Type, ∀ [∀ i, Countable (κ i)],
    ∀ u : ∀ i, HilbertBasis (κ i) ℂ (PhysicalShiftBlockSpace (retainedRow16 e) i),
    ∀ K : KernelFamily16 e Ω, ∀ δ : ℝ, ∀ hδ : 0 < δ,
    let f := G.gridPencilCost16 (pairedBlockBasis u) K hd ht hy he hδ
    AEMeasurable f (drawLaw d) ∧
      (∫⁻ z, f z ∂drawLaw d) ≤ ENNReal.ofReal
        (A * (1 + Real.log d)^k * scale d^22 * width d^3 * quantumHeatScale Ω)

end HighDimPolya.Quantitative
end
end
