/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.GridPencil
public import HighDimPolya.Quantitative.RestrictedTrace

/-! # The two contributions to the actual random index change -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set ContinuousLinearMap Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {e : Fin L → Fin d} {Ω : Set (Ambient d)}
  [IsFiniteMeasure (volume.restrict Ω)] {δ t y : ℝ}
local notation "H" => RestrictedRows16 (retainedRow16 e)

namespace GridInstance16
variable (G : GridInstance16 e Ω) (T : RotationData16 d (AllRows16 d L))

theorem S_trace : TraceBudget16 G.S (extendedTraceNorm G.S).toReal :=
  restrictedS16_trace G.P.pos e G.P.hs G.P.hf

theorem SD_selfAdjoint : IsSelfAdjoint (G.S + restrictedD16 G.P.pos e Ω) :=
  by
    rw [isSelfAdjoint_iff',S,map_add,isSelfAdjoint_iff'.mp (restrictedS16_selfAdjoint G.P.pos e Ω),
      isSelfAdjoint_iff'.mp (restrictedD16_selfAdjoint G.P.pos e Ω)]

theorem SD_compact : IsCompactOperator (G.S + restrictedD16 G.P.pos e Ω) := by
  let A := envelopeData16 G.P.pos e
  unfold S restrictedS16 restrictedD16
  rw [← rowCompression16_add]
  exact rowCompression16_compact _ ((A.S_compact Ω).add (A.D_compact Ω))

theorem gridWindowAt16_nonneg (hδ : 0 < δ) :
    0 ≤ G.gridWindowAt16 T hδ := by
  have h₁ := G.S_trace.weighted (globalRoot16_selfAdjoint e T)
  have h₂ := G.majorant_trace.weighted (globalRoot16_selfAdjoint e T)
  have hc := normalized16_compact (G.gridRoot16 T hδ) h₂.compact h₁.compact
  have hp := normalized16_positive (G.gridRoot16 T hδ) hδ h₂.pos h₁.pos
  exact tsum_nonneg fun i => windowTraceWeight_nonneg G.P.hρ
    (positive_compactEigenIndex_nonneg _ hc hp i)

variable {κ : Type*}

theorem grid_bound_at16 (u : HilbertBasis κ ℂ H) (K : KernelFamily16 e Ω) (z : Draw d)
    (hδ : 0 < δ) (hw : width d * δ ≤ 1/2)
    (hexp : ∀ x v : H, Tendsto (fun s : Finset (GridIndex16 d L) =>
        ∑ i ∈ s, ∑ j ∈ s, ⟪gridR16 K G.J G.P.hs G.P.hf z i j (gridCutoff16 e G.J j v),
          gridCutoff16 e G.J i x⟫_ℂ)
        atTop (𝓝 ⟪remainder16 e (width d) G.P.hs G.P.hf v,x⟫_ℂ))
    (hm : G.gridPencilCostAt16 u K z T hδ < ⊤) :
    |T.restrictedIndex (retainedRow16 e) (G.S + restrictedD16 G.P.pos e Ω) -
      T.restrictedIndex (retainedRow16 e) G.S| ≤
        4 * width d * G.gridWindowAt16 T hδ + 400 / width d ^ 2 *
          (G.gridPencilCostAt16 u K z T hδ).toReal := by
  refine weighted_index16 (A := restrictedD16 G.P.pos e Ω)
    (F := smallPerturbation16 G.P.pos e (width d) G.P.hs G.P.hf)
    hδ G.majorant_trace G.S_trace G.SD_selfAdjoint G.SD_compact G.hB.dominates G.P.hρ hw G.hB.small
    u (gridCutoff16 e G.J) G.commutator (gridLocal16 e G.J T)
    (globalRoot16_selfAdjoint e T) (gridCutoff16_norm e G.J) (gridCutoff16_selfAdjoint e G.J)
    (gridLocal16_selfAdjoint e G.J T) (gridLocal16_left e G.J T) (gridLocal16_right e G.J T)
    (fun i => gridAbs16_eq e G.J i G.P.pos G.P.hs G.P.hf)
    gridWeight16 (gridWeight16_pos G.P.hρ)
    (fun s => (G.g.weight s).trans (by norm_num))
    (G.P.gridMajorant_budget G.J G.g G.hB)
    (gridR16 K G.J G.P.hs G.P.hf z) ?_ (G.gridRoot16 T hδ) (G.gridLocalRoot16 T hδ) hm
  intro x
  rw [smallPerturbation16,sub_sub_cancel]
  exact hexp x x

variable (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    (hy : y ∈ levelRange d) (he : Function.Injective e) (hδ : 0 < δ)

theorem gridWindow16_nonneg (z : Draw d) :
    0 ≤ G.gridWindow16 hd ht hy he hδ z := by
  unfold gridWindow16
  split
  · exact G.gridWindowAt16_nonneg _ hδ
  · exact le_rfl

theorem grid_bound_ae16
    (u : HilbertBasis κ ℂ H) (K : KernelFamily16 e Ω) (hw : width d * δ ≤ 1/2) :
    ∀ᵐ z ∂drawLaw d, G.gridPencilCost16 u K hd ht hy he hδ z < ⊤ →
      |indexChange16 hd Ω ht hy he z| ≤
        4 * width d * G.gridWindow16 hd ht hy he hδ z + 400 / width d ^ 2 *
          (G.gridPencilCost16 u K hd ht hy he hδ z).toReal := by
  filter_upwards [ae_draw_mem d,
    gridR16_tendsto K G.J G.P.hs G.P.hf G.P.hL he G.P.hρ] with z hz hexp
  rw [indexChange16,dite_eq_left hz,gridWindow16,dite_eq_left hz,gridPencilCost16,dite_eq_left hz]
  exact G.grid_bound_at16 (gridDraw16 hd ht hy he hz) u K z hδ hw hexp

end GridInstance16
end HighDimPolya.Quantitative
end
end
