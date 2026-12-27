/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.SquareBudget
public import HighDimPolya.Quantitative.ScaleBudget
public import HighDimPolya.Quantitative.TraceAssembly
public import HighDimPolya.Quantitative.TurnParameters
import Mathlib.Tactic

/-! # Fixed grid cutoffs and their absolute commutators -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate Topology NNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ}

abbrev GridIndex16 (d L : ℕ) := (n : ℕ) × Label16 L (gridSize d n)

def gridRow16 (a : Fin L → Fin d) (J : PlaneList L) (p : GridIndex16 d L) (i : AllRows16 d L) :=
  squareRow16 a p.2.1 (J.axis p.2.1 p.2.2.1) (dyadicStep (width d) p.1) p.2.2.2 i

def gridCutoff16 (a : Fin L → Fin d) (J : PlaneList L) (p : GridIndex16 d L) :=
  pairedFiniteBlockDiagonal (blocks := PhysicalShiftBlockSpace (retainedRow16 a))
    (gridRow16 a J p)

def gridWeight16 (p : GridIndex16 d L) := dyadicStep (width d) p.1 ^ 4

def gridAbsRow16 (hd : 0 < d) (a : Fin L → Fin d) (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (J : PlaneList L) (p : GridIndex16 d L)
    (i : AllRows16 d L) :=
  squareAbsRow16 hd a Ω p.2.1 (J.axis p.2.1 p.2.2.1) (dyadicStep (width d) p.1) p.2.2.2 i

def gridAbs16 (hd : 0 < d) (a : Fin L → Fin d) (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (J : PlaneList L) (p : GridIndex16 d L) :=
  pairedFiniteBlockDiagonal (blocks := PhysicalShiftBlockSpace (retainedRow16 a))
    (gridAbsRow16 hd a Ω J p)

theorem gridRow16_norm (a : Fin L → Fin d) (J : PlaneList L) (p : GridIndex16 d L)
    (i : AllRows16 d L) : ‖gridRow16 a J p i‖ ≤ 1 :=
  squareRow16_norm _ _ _ _ _ _

theorem gridCutoff16_norm (a : Fin L → Fin d) (J : PlaneList L) (p : GridIndex16 d L) :
    ‖gridCutoff16 a J p‖ ≤ 1 :=
  norm_pairedBlockDiagonal_le (spaces := PhysicalShiftBlockSpace (retainedRow16 a)) _ zero_le_one
    (gridRow16_norm a J p)

theorem gridWeight16_pos (h : 0 < width d) (p : GridIndex16 d L) :
    0 < gridWeight16 p := by unfold gridWeight16 dyadicStep; positivity

theorem gridAbs16_positive (hd : 0 < d) (a : Fin L → Fin d) (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (J : PlaneList L) (p : GridIndex16 d L) :
    (gridAbs16 hd a Ω J p).IsPositive :=
  squareAbs16_positive _ _ _ _ _ _ _

theorem gridRow16_selfAdjoint (a : Fin L → Fin d) (J : PlaneList L) (p : GridIndex16 d L)
    (i : AllRows16 d L) : IsSelfAdjoint (gridRow16 a J p i) := by
  by_cases hi : i ∈ headRows16 d L
  · apply isSelfAdjoint_iff_isSymmetric.mpr
    intro u v
    unfold gridRow16
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [squareRow16_coe a p.2.1 (J.axis p.2.1 p.2.2.1)
        (dyadicStep (width d) p.1) p.2.2.2 hi u,
      squareRow16_coe a p.2.1 (J.axis p.2.1 p.2.2.1)
        (dyadicStep (width d) p.1) p.2.2.2 hi v] with ξ hu hv
    simp only [ContinuousLinearMap.coe_coe,hu,hv,RCLike.inner_apply',map_mul,Complex.conj_ofReal]
    ring
  · simp [gridRow16,squareRow16,hi]
    apply isSelfAdjoint_iff_isSymmetric.mpr
    intro u v
    simp

theorem gridCutoff16_selfAdjoint (a : Fin L → Fin d) (J : PlaneList L) (p : GridIndex16 d L) :
    IsSelfAdjoint (gridCutoff16 a J p) := by
  apply isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  rw [PiLp.inner_apply,PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ =>
    (isSelfAdjoint_iff_isSymmetric.mp (gridRow16_selfAdjoint a J p i)) (x i) (y i)

structure GridBudget16 (d L : ℕ) : Prop where
  weight : ∀ s : Finset (GridIndex16 d L), (∑ j ∈ s, gridWeight16 j) ≤ 1/2
  loss : ∀ s : Finset (GridIndex16 d L),
    (∑ j ∈ s, dyadicStep (width d) j.1 ^ 3) ≤ 1

theorem gridBudget16_eventually : ∀ᶠ d : ℕ in atTop, GridBudget16 d (retainedDim d) := by
  filter_upwards [labelCount16_budget,width_small] with d h hρ
  have hw := hρ.1
  have hp (n : ℕ) : 0 ≤ dyadicStep (width d) n := by unfold dyadicStep; positivity
  exact ⟨sigmaCost16 (ι := fun n => Label16 (retainedDim d) (gridSize d n))
    (r := fun n => dyadicStep (width d) n ^ 4)
    (fun n => pow_nonneg (hp n) _) h.2.2.1 h.2.2.2,
    sigmaCost16 (ι := fun n => Label16 (retainedDim d) (gridSize d n))
      (r := fun n => dyadicStep (width d) n ^ 3)
      (fun n => pow_nonneg (hp n) _) h.1 h.2.1⟩

theorem rowCost16_one_le (hd : 0 < d) (i : AllRows16 d L) : 1 ≤ rowCost16 i := by
  unfold rowCost16
  split
  · exact le_rfl
  · exact_mod_cast hd

end HighDimPolya.Quantitative
end
end
