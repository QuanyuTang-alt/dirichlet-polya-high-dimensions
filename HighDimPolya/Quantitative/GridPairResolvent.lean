/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.GridPairSector
public import HighDimPolya.Quantitative.TraceLines
import Mathlib.Tactic

/-! # Holomorphic resolvent lines on the selected pair of rows -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Set Filter MeasureTheory
open scoped Topology Real ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {d L : ℕ} {e : Fin L → Fin d} {k j : Fin L} {t h y l r σ : ℝ} {u : PlaneVelocity}
  {i : AllRows16 d L}

local notation "H" => RestrictedRows16 (retainedRow16 e)
variable {hd : trialStart ≤ d} {ht : |t| ≤ 8 * Real.log (scale d)}
    {hy : y ∈ levelRange d} {he : Function.Injective e} {J : PlaneList L}
    {p : Slice16 d L} {i : GridDraw d (gridSize d p.1)} {z : Draw d}
    {q : GridIndex16 d L} {a b δ : ℝ}

theorem GridMultiplierLine16.resolvent
    (h : GridMultiplierLine16 hd ht hy he J p i z q u a b l r σ)
    (hh : dyadicStep (width d) p.1 ∈ Ioc (0:ℝ) 1) (_hlr : l ≤ r)
    (hsec : Icc l r ⊆ lineSection16 u a b)
    {S B : H →L[ℂ] H} (hS : IsSelfAdjoint S) (hB : B.IsPositive)
    (cs : IsCompactOperator S) (cb : IsCompactOperator B) (hδ : 0 < δ) :
    OperatorLine16 (fun w => rowRes16
      (gridLocalSquare16 hd ht hy he J q (planeSample16 e J p i z w)) S B σ δ)
      u a b l r (7200000 * (L:ℝ) * (dyadicStep (width d) p.1)⁻¹^2) := by
  obtain ⟨V,hV,hD,hA⟩ := h
  let R := fun T : H →L[ℂ] H => rowRes16 T S B σ δ
  have h₀ (w : ℂ) (hw : w ∈ Icc l r ×ℂ Icc 0 1) : DifferentiableAt ℂ (R ∘ V) w := by
    have hm := (hA w hw).mem hS hB zero_lt_one hδ cs cb
    rw [mul_one] at hm
    have hw' : w ∈ directionBox16 := parameterBox_subset ⟨(hsec hw.1).1,hw.2⟩
    have ho : IsOpen directionBox16 := isOpen_Ioo.reProdIm isOpen_Ioo
    exact (rowRes16_differentiableAt hm).comp w
      ((hD w hw').differentiableAt (ho.mem_nhds hw'))
  refine ⟨R ∘ V,?_,fun w hw => (h₀ w hw).continuousAt.continuousWithinAt,?_,?_⟩
  · intro x hx
    rw [Function.comp_apply,hV x hx]
  · intro w hw
    exact h₀ w ⟨Ioo_subset_Icc_self hw.1,Ioo_subset_Icc_self hw.2⟩
  · intro w hw
    have h₁ := (hA w ⟨hw.1,Ioc_subset_Icc_self hw.2⟩).norm hS hB zero_lt_one hδ cs cb
      (pairGamma16_pos (Fin.pos p.2.1) hh.1 hw.2.1)
    rw [mul_one] at h₁
    refine (mul_le_mul_of_nonneg_left h₁ hw.2.1.le).trans_eq ?_
    have hu := hw.2.1
    unfold pairGamma16 pairSpeed16 pairKappa16
    field_simp
    ring

end HighDimPolya.Quantitative
