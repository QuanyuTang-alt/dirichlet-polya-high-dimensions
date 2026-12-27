/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.GridMajorant
import Mathlib.Tactic

/-! # Common trace-class majorant for all grid cutoffs and all parameter draws -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate Topology NNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {a : Fin L → Fin d} {Ω : Set (Ambient d)}
  [IsFiniteMeasure (volume.restrict Ω)] (P : TurnParameters16 a Ω (width d))
  (J : PlaneList L)

def gridTraceCost16 (Ω : Set (Ambient d)) (L : ℕ) :=
  2 * squareCost16 * (1+(L:ℝ))^3 * scale d^11 * quantumHeatScale Ω

def majorantCost16 := 3 * turnSumCost16 + 8 * squareCost16

theorem majorantCost16_pos : 0 < majorantCost16 :=
  add_pos (mul_pos (by norm_num) turnSumCost16_pos) (mul_pos (by norm_num) squareCost16_pos)

namespace TurnParameters16

include P

omit [IsFiniteMeasure (volume.restrict Ω)] in
theorem step_mem (n : ℕ) : 0 < dyadicStep (width d) n ∧ dyadicStep (width d) n ≤ 1 := by
  have hp := P.hρ
  unfold dyadicStep
  refine ⟨by positivity,?_⟩
  exact (mul_le_of_le_one_right hp.le (pow_le_one₀ (by norm_num) (by norm_num))).trans P.hρ₁

theorem gridAbs_finite (i : AllRows16 d L) (p : GridIndex16 d L) :
    extendedTraceNorm (gridAbsRow16 P.pos a Ω J p i) < ⊤ := by
  have h := P.H_traceClass (P.step_mem p.1).1 (P.step_mem p.1).2
    p.2.1 (J.axis p.2.1 p.2.2.1) p.2.2.2 i i
  rw [squareAbs16_diagonal] at h
  exact h

theorem gridAbs_weighted (p : GridIndex16 d L) :
    (∑ i, rowCost16 i * (extendedTraceNorm (gridAbsRow16 P.pos a Ω J p i)).toReal) ≤
      gridTraceCost16 Ω L * (dyadicStep (width d) p.1)⁻¹ := by
  let A := gridAbs16 P.pos a Ω J p
  have h := P.H_sum (P.step_mem p.1).1 (P.step_mem p.1).2
    p.2.1 (J.axis p.2.1 p.2.2.1) p.2.2.2
  change turnTrace16 a A ≤ _ at h
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
  have hi : pairedFiniteBlockEntry A i i = gridAbsRow16 P.pos a Ω J p i :=
    squareAbs16_diagonal _ _ _ _ _ _ _ _
  rw [← hi]
  refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (rowCost16_nonneg i))
    ENNReal.toReal_nonneg).trans ?_
  exact Finset.single_le_sum (f := fun j => (rowCost16 i + rowCost16 j) *
    (extendedTraceNorm (pairedFiniteBlockEntry A i j)).toReal)
    (fun j _ => mul_nonneg (add_nonneg (rowCost16_nonneg i) (rowCost16_nonneg j))
      ENNReal.toReal_nonneg) (Finset.mem_univ i)

def gridFamily (g : GridBudget16 d L) :
    CutoffFamily16 (PhysicalShiftBlockSpace (retainedRow16 a)) (GridIndex16 d L) rowCost16
      (gridTraceCost16 Ω L) where
  K i j := gridRow16 a J j i
  J i j := gridAbsRow16 P.pos a Ω J j i
  τ := gridWeight16
  contract i j := gridRow16_norm _ _ _ _
  positive i j := traceAbs16_positive _
  finite := P.gridAbs_finite J
  nonneg j := (gridWeight16_pos P.hρ j).le
  small := g.weight
  cost s := by
    have hn : 0 ≤ gridTraceCost16 Ω L := by
      have hp := squareCost16_pos
      have hq := quantumHeatScale_pos P.pos P.hs P.hp P.hf
      unfold gridTraceCost16 scale
      positivity
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (g.loss s) hn).trans_eq (mul_one _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    refine (mul_le_mul_of_nonneg_left (P.gridAbs_weighted J j)
      (gridWeight16_pos P.hρ j).le).trans_eq ?_
    have hh := (P.step_mem j.1).1
    rw [gridWeight16]
    field_simp

variable (g : GridBudget16 d L)

def gridRows (i : AllRows16 d L) :=
  (P.gridFamily J g).rows (rowCost16_one_le P.pos) i

abbrev GridMajorant (B : ∀ i, PhysicalShiftBlockSpace (retainedRow16 a) i →L[ℂ]
    PhysicalShiftBlockSpace (retainedRow16 a) i) :=
  CommonMajorant16 (restrictedD16 P.pos a Ω) (smallPerturbation16 P.pos a (width d) P.hs P.hf)
    (width d) rowCost16 (P.gridRows J g) B

theorem exists_gridMajorant :
    ∃ B, P.GridMajorant J g B :=
  exists_commonMajorant16 P.D_traceClass P.F_traceClass P.hρ rowCost16_nonneg (P.gridRows J g)

theorem gridMajorant_trace {B} (h : P.GridMajorant J g B) :
    (∑ i, rowCost16 i * (extendedTraceNorm (B i)).toReal) ≤
      majorantCost16 * (1+(L:ℝ))^3 * scale d^11 * quantumHeatScale Ω := by
  refine h.trace.trans ?_
  have hcost := (P.gridFamily J g).rows_cost (rowCost16_one_le P.pos)
  have hρ := P.hρ
  refine (add_le_add (add_le_add P.D_sum (mul_le_mul_of_nonneg_left P.F_sum
    (show 0 ≤ 2 / width d by positivity))) (mul_le_mul_of_nonneg_left hcost
      (show (0:ℝ) ≤ 4 by norm_num))).trans_eq ?_
  unfold majorantCost16 gridTraceCost16
  field_simp
  ring

theorem gridMajorant_diagonal {B} (h : P.GridMajorant J g B) :
    TraceBudget16 (pairedFiniteBlockDiagonal B)
      (majorantCost16 * (1+(L:ℝ))^3 * scale d^11 * quantumHeatScale Ω) :=
  (h.diagonal (rowCost16_one_le P.pos)).mono (P.gridMajorant_trace J g h)

theorem gridMajorant_budget {B} (h : P.GridMajorant J g B)
    (s : Finset (GridIndex16 d L)) (x : RestrictedRows16 (retainedRow16 a)) :
    (∑ j ∈ s, gridWeight16 j *
      (opForm16 (localMajorant16 (gridCutoff16 a J j) (gridAbs16 P.pos a Ω J j)
        (pairedFiniteBlockDiagonal B)) (gridCutoff16 a J j x) +
        opForm16 (gridAbs16 P.pos a Ω J j) x)) ≤ opForm16 (pairedFiniteBlockDiagonal B) x := by
  have he (j : GridIndex16 d L) :
      localMajorant16 (gridCutoff16 a J j) (gridAbs16 P.pos a Ω J j)
        (pairedFiniteBlockDiagonal B) =
      pairedFiniteBlockDiagonal (blocks := PhysicalShiftBlockSpace (retainedRow16 a))
        (fun i => localMajorant16 (gridRow16 a J j i) (gridAbsRow16 P.pos a Ω J j i) (B i)) := by
    simp only [localMajorant16,isSelfAdjoint_iff'.mp (gridCutoff16_selfAdjoint a J j),
      isSelfAdjoint_iff'.mp (gridRow16_selfAdjoint a J j _)]
    rfl
  simp_rw [he,gridAbs16,opForm16_block,← Finset.sum_add_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ => h.form_budget i s (x i)

theorem gridAbs_trace (p : GridIndex16 d L) :
    TraceBudget16 (gridAbs16 P.pos a Ω J p)
      (gridTraceCost16 Ω L * (dyadicStep (width d) p.1)⁻¹) := by
  have hb := traceBudget16_diagonal (B := gridAbsRow16 P.pos a Ω J p)
    fun i => TraceBudget16.of_trace (traceAbs16_positive _) (P.gridAbs_finite J i p)
  exact hb.mono (le_trans (Finset.sum_le_sum fun i _ =>
    le_mul_of_one_le_left ENNReal.toReal_nonneg (rowCost16_one_le P.pos i))
    (P.gridAbs_weighted J p))

theorem gridMajorant_local {B} (h : P.GridMajorant J g B) (p : GridIndex16 d L) :
    TraceBudget16 (localMajorant16 (gridCutoff16 a J p) (gridAbs16 P.pos a Ω J p)
      (pairedFiniteBlockDiagonal B))
      (majorantCost16 * (1+(L:ℝ))^3 * scale d^11 * quantumHeatScale Ω +
        gridTraceCost16 Ω L * (dyadicStep (width d) p.1)⁻¹) := by
  have hk : ‖adjoint (gridCutoff16 a J p)‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact gridCutoff16_norm a J p
  have hb := (P.gridMajorant_diagonal J g h).sandwich _ hk
  rw [adjoint_adjoint] at hb
  exact hb.add (P.gridAbs_trace J p)

end TurnParameters16

end HighDimPolya.Quantitative
end
end
