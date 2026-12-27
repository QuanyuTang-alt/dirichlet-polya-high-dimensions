/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.Selection
import Mathlib.Tactic

/-! # The selected plane depends only on the coarse data -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {e : Fin L → Fin d}

def gridSize (d n : ℕ) := ⌈scale d ^ 32⌉₊ * 2 ^ n

lemma gridSize_factor {n m : ℕ} (h : m ≤ n) (d : ℕ) :
    gridSize d n = gridSize d m * 2 ^ (n-m) := by
  rw [gridSize,gridSize,mul_assoc,← pow_add,Nat.add_sub_of_le h]

def frameCoordinates (e : Fin L → Fin d) :=
  Finset.univ.image fun i => some (e i)

def coarseDraw {m : ℕ} (i : GridDraw d m) : Draw d :=
  fun j l => inCell (i j l,0)

lemma roundedMean_coarse (e : Fin L → Fin d) {n : ℕ} (i : GridDraw d (gridSize d n)) :
    ∀ᵐ z ∂drawLaw d, ∀ m ≤ n, ∀ k : Fin L,
      roundedMean (dyadicStep (width d) m) (resample (frameCoordinates e) (i,z) (some (e k))) =
      roundedMean (dyadicStep (width d) m) (coarseDraw i (some (e k))) := by
  filter_upwards [rounded_coordinates (frameCoordinates e) i] with z hz
  intro m hm k
  apply congrArg meanSix
  ext l
  rw [show (dyadicStep (width d) m)⁻¹ = (gridSize d m:ℝ) from dyadicStep_inv_nat _ _]
  have hj : some (e k) ∈ frameCoordinates e := Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
  rw [hz _ hj l _ _ (gridSize_factor hm d),coarseDraw,
    inCell_floor_coarse _ _ _ (gridSize_factor hm d) (by constructor <;> norm_num)]

lemma selected_coarse (e : Fin L → Fin d) (J : PlaneList L) {n : ℕ}
    (i : GridDraw d (gridSize d n)) :
    ∀ᵐ z ∂drawLaw d, ∀ (k : Fin L) (l : Fin 16) (ξ η : Ambient d),
      selected e J (width d) n k l ξ η (resample (frameCoordinates e) (i,z)) ↔
      selected e J (width d) n k l ξ η (coarseDraw i) := by
  filter_upwards [roundedMean_coarse e i] with z hz
  intro k l ξ η
  have ht (m : ℕ) (hm : m ≤ n) (b : Fin 16) :
      planeSuccess L (dyadicStep (width d) m) (resample (frameCoordinates e) (i,z))
        (e k) (e (J.axis k b)) ξ η ↔
      planeSuccess L (dyadicStep (width d) m) (coarseDraw i)
        (e k) (e (J.axis k b)) ξ η := by
    unfold planeSuccess planeSize planeDet planeShift
    simp only [hz m hm]
  unfold selected chosenPlane
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr ?_ (and_congr (ht _ le_rfl _)
      (forall_congr' fun b => forall_congr' fun _ => not_congr (ht _ le_rfl b)))
  exact forall_congr' fun m => forall_congr' fun hm =>
    forall_congr' fun b => not_congr (ht m (Nat.le_of_lt hm) b)

end HighDimPolya.Quantitative
end
end
