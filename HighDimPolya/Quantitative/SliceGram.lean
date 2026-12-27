/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.SliceBlock
import Mathlib.Tactic

/-! # Hilbert–Schmidt energy of a full slice in the retained space -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {e : Fin L → Fin d}


open scoped InnerProductSpace ComplexConjugate Topology
open ContinuousLinearMap
variable {Ω : Set (Ambient d)}
variable (T : KernelFamily16 e Ω) (J : PlaneList L)
  (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
local notation "H" => RestrictedRows16 (retainedRow16 e)

local notation "G" => PhysicalShiftBlockSpace (retainedRow16 e)
local notation "I" => AllRows16 d L

lemma headRows16_mass (f : I → ℝ≥0∞) (h : ∀ i, i ∉ headRows16 d L → f i = 0) :
    ∑ i, f i = ∑ i : Fin L, f (firstRow16 d i) := by
  rw [← Finset.sum_subset (Finset.subset_univ (headRows16 d L)) (fun i _ hi => h i hi)]
  exact Finset.sum_image (firstRow16_inj d L).injOn

lemma sliceBlock16_entry_inner (z : Draw d) (p : Slice16 d L)
    (i j : I) (u : G i) (v : G j) :
    ⟪u,pairedFiniteBlockEntry (sliceBlock16 T J hs hf z p) i j v⟫_ℂ =
      ⟪PiLp.single 2 i u,sliceBlock16 T J hs hf z p (PiLp.single 2 j v)⟫_ℂ := by
  rw [pairedFiniteBlockEntry_apply,PiLp.inner_apply,Fintype.sum_eq_single i,PiLp.single_eq_same]
  · have h : (fun a b : I => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq I) :=
      Subsingleton.elim _ _
    rw [h]
  intro k hk
  rw [PiLp.single_eq_of_ne 2 hk,inner_zero_left]

theorem sliceBlock16_entry (z : Draw d) (p : Slice16 d L) (i j : Fin L) :
    pairedFiniteBlockEntry (sliceBlock16 T J hs hf z p) (firstRow16 d i) (firstRow16 d j) =
      (sliceKernel16 T J (width d) p.1 p.2 hs hf z i j).op := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [sliceBlock16_entry_inner,sliceBlock16_inner,Fintype.sum_eq_single i]
  · rw [Fintype.sum_eq_single j,PiLp.single_eq_same,PiLp.single_eq_same]
    intro k hk
    rw [PiLp.single_eq_of_ne 2 ((firstRow16_inj d L).ne hk),map_zero,inner_zero_right]
  intro k hk
  apply Finset.sum_eq_zero
  intro l _
  rw [PiLp.single_eq_of_ne 2 ((firstRow16_inj d L).ne hk),inner_zero_left]

theorem sliceBlock16_zero (z : Draw d) (p : Slice16 d L) {i j : I}
    (h : i ∉ headRows16 d L ∨ j ∉ headRows16 d L) :
    pairedFiniteBlockEntry (sliceBlock16 T J hs hf z p) i j = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [sliceBlock16_entry_inner,sliceBlock16_inner,zero_apply,inner_zero_right]
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
  rcases h with h|h
  · have hk : firstRow16 d k ≠ i := fun hh => h (hh ▸ firstRow16_mem d k)
    rw [PiLp.single_eq_of_ne 2 hk,inner_zero_left]
  · have hl : firstRow16 d l ≠ j := fun hh => h (hh ▸ firstRow16_mem d l)
    rw [PiLp.single_eq_of_ne 2 hl,map_zero,inner_zero_right]


variable {κ : AllRows16 d L → Type*} (b : ∀ i, HilbertBasis (κ i) ℂ
  (PhysicalShiftBlockSpace (retainedRow16 e) i))

theorem sliceBlock16_energy (z : Draw d) (p : Slice16 d L) :
    hilbertSchmidtEnergy (sliceBlock16 T J hs hf z p) (pairedBlockBasis b) =
      ∑ i : Fin L, ∑ j : Fin L,
        hilbertSchmidtEnergy (sliceKernel16 T J (width d) p.1 p.2 hs hf z i j).op
          (b (firstRow16 d j)) := by
  rw [pairedBlockBasis_energy_eq_sum,Finset.sum_comm]
  rw [headRows16_mass _ (by
    intro i hi
    apply Finset.sum_eq_zero
    intro j _
    rw [sliceBlock16_zero T J hs hf z p (Or.inl hi)]
    simp [hilbertSchmidtEnergy])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [headRows16_mass _ (by
    intro j hj
    rw [sliceBlock16_zero T J hs hf z p (Or.inr hj)]
    simp [hilbertSchmidtEnergy])]
  simp_rw [sliceBlock16_entry]

theorem sliceBlock16_average (n : ℕ) [∀ i, Countable (κ i)] :
    (∫⁻ z, ∑ p : Piece16 L (gridSize d n),
      hilbertSchmidtEnergy (sliceBlock16 T J hs hf z ⟨n,p⟩) (pairedBlockBasis b)
        ∂drawLaw d) ≤ scaleEnergy16 e J Ω n := by
  have h := sliceEnergyOp16_bound T J n hs hf (fun j => b (firstRow16 d j))
  simp only [sliceEnergyOp16,RowPiece16,Fintype.sum_prod_type] at h
  simp only [sliceBlock16_energy,Fintype.sum_prod_type]
  exact h

end HighDimPolya.Quantitative
end
end
