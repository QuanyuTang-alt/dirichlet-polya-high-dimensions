/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.SquareBudget

/-! # The row multiplier and the absolute value of its full commutator -/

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

variable {L m : ℕ} {h : ℝ} {a : Fin L → Fin d} {ρ : ℝ}
local notation "Rι" => AllRows16 d L

def squareK16 (a : Fin L → Fin d) (k j : Fin L) (h : ℝ) (s : Square16 L m) :=
  pairedFiniteBlockDiagonal (blocks := PhysicalShiftBlockSpace (retainedRow16 a))
    (squareRow16 a k j h s)

theorem squareK16_selfAdjoint (a : Fin L → Fin d) (k j : Fin L) (h : ℝ) (s : Square16 L m) :
    IsSelfAdjoint (squareK16 a k j h s) :=
  pairedFiniteBlockDiagonal_isSelfAdjoint (spaces := PhysicalShiftBlockSpace (retainedRow16 a))
    _ (squareRow16_selfAdjoint a k j h s)

theorem squareK16_norm (a : Fin L → Fin d) (k j : Fin L) (h : ℝ) (s : Square16 L m) :
    ‖squareK16 a k j h s‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro i _
  rw [squareK16,pairedFiniteBlockDiagonal_apply]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact ((squareRow16 a k j h s i).le_opNorm (u i)).trans
    ((mul_le_mul_of_nonneg_right (squareRow16_norm a k j h s i) (norm_nonneg _)).trans_eq
      (one_mul _))

set_option synthInstance.maxHeartbeats 120000 in
theorem traceAbs16_diagonal {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, CompleteSpace (E i)] (T : PiLp 2 E →L[ℂ] PiLp 2 E)
    (A : ∀ i, E i →L[ℂ] E i) (hA : ∀ (u : PiLp 2 E) i, T u i = A i (u i)) :
    pairedFiniteBlockDiagonal (fun i => traceAbs16 (A i)) = traceAbs16 T := by
  symm
  unfold traceAbs16
  apply CFC.sqrt_unique _ (nonneg_iff_isPositive.mpr
    (pairedFiniteBlockDiagonal_isPositive _ (fun i => traceAbs16_positive (A i))))
  let B := pairedFiniteBlockDiagonal (fun i => traceAbs16 (A i))
  change B.comp B = (adjoint T).comp T
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [comp_apply,comp_apply,adjoint_inner_right,PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  unfold B
  rw [pairedFiniteBlockDiagonal_apply,pairedFiniteBlockDiagonal_apply,hA,hA,
    ← comp_apply,traceAbs16_square,comp_apply,adjoint_inner_right]

variable [IsFiniteMeasure (volume.restrict Ω)]

lemma restrictedS16_apply (hd : 0 < d) (a : Fin L → Fin d) (hs : MeasurableSet Ω)
    (hf : volume Ω < ⊤) (u : RestrictedRows16 (retainedRow16 a)) (i : Rι) :
    restrictedS16 hd a Ω u i = pairedFiniteBlockEntry (restrictedS16 hd a Ω) i i (u i) := by
  rw [pairedFiniteBlock_apply_eq_sum_entries,Fintype.sum_eq_single i]
  intro l hl
  rw [restrictedS16_off hd a hs hf (Ne.symm hl),zero_apply]

theorem squareAbs16_eq (hd : 0 < d) (a : Fin L → Fin d) (hs : MeasurableSet Ω)
    (hf : volume Ω < ⊤) (k j : Fin L) (h : ℝ) (s : Square16 L m) :
    squareAbs16 hd a Ω k j h s =
      traceAbs16 ((squareK16 a k j h s).comp (restrictedS16 hd a Ω) -
        (restrictedS16 hd a Ω).comp (squareK16 a k j h s)) := by
  apply traceAbs16_diagonal _ (squareCommutator16 hd a Ω k j h s)
  intro u i
  rw [sub_apply,comp_apply,comp_apply,PiLp.sub_apply,squareK16,pairedFiniteBlockDiagonal_apply,
    restrictedS16_apply hd a hs hf,restrictedS16_apply hd a hs hf,pairedFiniteBlockDiagonal_apply]
  rfl

end HighDimPolya.Quantitative
end
end
