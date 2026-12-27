/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.GridContinuous
public import HighDimPolya.Quantitative.GridBound
public import HighDimPolya.Quantitative.TraceLines
import Mathlib.Tactic

/-! # Real resolvents of the actual localized weights -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {e : Fin L → Fin d}


open ContinuousLinearMap
open scoped InnerProductSpace

theorem sector_square16 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (hv : ‖V‖ ≤ 1)
    {σ : ℝ} (hσ : |σ| = 1) : RowSector16 (V*V) σ 0 1 := by
  have he (x : H) : ⟪x,(V*V) x⟫_ℂ = ((‖V x‖:ℝ):ℂ)^2 := by
    change ⟪x,V (V x)⟫_ℂ = _
    rw [← adjoint_inner_left,isSelfAdjoint_iff'.mp hV,inner_self_eq_norm_sq_to_K]
    rfl
  refine ⟨hσ,le_rfl,zero_lt_one,fun x => ?_,fun x => ?_⟩
  · rw [he,one_mul,← Complex.ofReal_pow,Complex.ofReal_re]
    exact contraction_sq16 hv (V x)
  · rw [he,← Complex.ofReal_pow,Complex.ofReal_im,mul_zero,zero_mul]


open ContinuousLinearMap
open scoped InnerProductSpace Topology
variable {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)]
variable {δ t y : ℝ}
local notation "H" => RestrictedRows16 (retainedRow16 e)
namespace GridInstance16
variable (G : GridInstance16 e Ω)
  (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d)) (hy : y ∈ levelRange d)
  (he : Function.Injective e) (hδ : 0 < δ)

def localRes16 (p : GridIndex16 d L) (z : Draw d) (σ : ℝ) (δ : ℝ) :=
  rowRes16 (gridLocalSquare16 hd ht hy he G.J p z) G.S (G.localB p) σ δ


include hδ in
lemma localRes16_mem (p : GridIndex16 d L) (z : Draw d) {σ : ℝ} (hσ : |σ| = 1) :
    pencilPole16 σ δ ∈ resolventSet ℂ
      (rowPencil16 (gridLocalSquare16 hd ht hy he G.J p z) G.S (G.localB p) σ) := by
  let T := gridDraw16 hd ht hy he (clipGridDraw16_mem z)
  have h₁ := sector_square16 (gridLocal16_selfAdjoint e G.J T p) (gridLocal16_norm _ _ _ _) hσ
  have h₂ := h₁.mem G.S_trace.pos.isSelfAdjoint (G.localB_trace p).pos zero_lt_one hδ
    G.S_trace.compact (G.localB_trace p).compact
  rw [mul_one] at h₂
  exact h₂

include hδ in
theorem localRes16_continuous (p : GridIndex16 d L) {σ : ℝ} (hσ : |σ| = 1) :
    Continuous fun z => G.localRes16 hd ht hy he p z σ δ := by
  rw [continuous_iff_continuousAt]
  intro z
  exact (rowRes16_differentiableAt (G.localRes16_mem hd ht hy he hδ p z hσ)).continuousAt.comp
    (gridLocalSquare16_continuous hd ht hy he G.J p).continuousAt


theorem localRes16_difference (p : GridIndex16 d L) {z : Draw d}
    (hz : ∀ j k, z j k ∈ Icc (0:ℝ) 1) :
    let T := gridDraw16 hd ht hy he hz
    (2*Complex.I*(gridWeight16 p:ℂ)) •
      columnGram16 (gridLocal16 e G.J T p) (G.gridColumn16 T hδ p) =
    G.localRes16 hd ht hy he p z (-1) δ - G.localRes16 hd ht hy he p z 1 δ := by
  intro T
  have hm (σ) (hσ : |σ| = 1) := G.localRes16_mem hd ht hy he hδ p z hσ
  simp only [localRes16,gridLocalSquare16_eq hd ht hy he G.J p hz] at hm ⊢
  exact columnGram16_signed (B := G.localB p) (S := G.S) (V := gridLocal16 e G.J T p)
    (G.gridLocalRoot16 T hδ p) G.S_trace.pos.isSelfAdjoint (gridLocal16_selfAdjoint _ _ _ _)
    (G.localB_trace p).pos.isSelfAdjoint hm (gridWeight16_pos G.P.hρ p)

end GridInstance16

end HighDimPolya.Quantitative
end
end
