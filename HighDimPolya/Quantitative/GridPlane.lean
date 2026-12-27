/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.GridContinuous
import Mathlib.Tactic

/-! # Plane samples inside prescribed dyadic cells -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Set Filter MeasureTheory
open scoped Topology Real ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {d L : ℕ} {e : Fin L → Fin d} {k j : Fin L} {t h y l r σ : ℝ} {u : PlaneVelocity}
  {i : AllRows16 d L}

def planeUpdate16 (e : Fin L → Fin d) (J : PlaneList L) (p : Slice16 d L)
    (z : Draw d) (U V : UniformBlock) : Draw d :=
  Function.update (Function.update z (some (e p.2.1)) U) (some (e (J.axis p.2.1 p.2.2.1))) V

def planeBlocks16 (e : Fin L → Fin d) (J : PlaneList L) (p : Slice16 d L)
    (i : GridDraw d (gridSize d p.1)) (z : Draw d) (U V : UniformBlock) : Draw d :=
  resample (frameCoordinates e) (i,planeUpdate16 e J p z U V)

def planeSample16 (e : Fin L → Fin d) (J : PlaneList L) (p : Slice16 d L)
    (i : GridDraw d (gridSize d p.1)) (z : Draw d) (w : ℝ × ℝ) : Draw d :=
  planeBlocks16 e J p i z (fun _ => w.1) (fun _ => w.2)

variable (e : Fin L → Fin d) (J : PlaneList L) (p : Slice16 d L)
  (i : GridDraw d (gridSize d p.1)) {z : Draw d} {U V : UniformBlock} {w : ℝ × ℝ}

theorem planeSample16_continuous (z : Draw d) : Continuous (planeSample16 e J p i z) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro k
  simp only [planeSample16,planeBlocks16,resample,planeUpdate16,Function.update_apply]
  split_ifs <;> first | (unfold sampleBlock inCell; fun_prop) | fun_prop

lemma planeUpdate16_mem (hz : ∀ j k, z j k ∈ Icc (0:ℝ) 1)
    (hU : ∀ k, U k ∈ Icc (0:ℝ) 1) (hV : ∀ k, V k ∈ Icc (0:ℝ) 1) (j) (k) :
    planeUpdate16 e J p z U V j k ∈ Icc (0:ℝ) 1 := by
  simp only [planeUpdate16,Function.update_apply]
  split_ifs <;> first | exact hz _ _ | exact hU _ | exact hV _

lemma planeBlocks16_mem (hz : ∀ j k, z j k ∈ Icc (0:ℝ) 1)
    (hU : ∀ k, U k ∈ Icc (0:ℝ) 1) (hV : ∀ k, V k ∈ Icc (0:ℝ) 1) (j) (k) :
    planeBlocks16 e J p i z U V j k ∈ Icc (0:ℝ) 1 := by
  have h₀ := planeUpdate16_mem e J p hz hU hV j k
  simp only [planeBlocks16,resample]
  split
  · have h₁ : ((i j k).val:ℝ)+1 ≤ gridSize d p.1 := by exact_mod_cast (i j k).isLt
    have hm : (0:ℝ) < gridSize d p.1 := by exact_mod_cast (i j k).pos
    exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) h₀.1) hm.le,
      (div_le_one hm).mpr (by linarith [h₀.2])⟩
  · exact h₀

lemma planeSample16_mem (hz : ∀ j k, z j k ∈ Icc (0:ℝ) 1)
    (hw : w ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) (j) (k) :
    planeSample16 e J p i z w j k ∈ Icc (0:ℝ) 1 :=
  planeBlocks16_mem e J p i hz (fun _ => hw.1) (fun _ => hw.2) j k

theorem planeBlocks16_mean (z : Draw d) (U V : UniformBlock) (j) :
    meanSix (planeBlocks16 e J p i z U V j) =
      meanSix (planeSample16 e J p i z (meanSix U,meanSix V) j) := by
  have hh : meanSix (planeUpdate16 e J p z U V j) =
      meanSix (planeUpdate16 e J p z (fun _ => meanSix U) (fun _ => meanSix V) j) := by
    simp only [planeUpdate16,Function.update_apply]
    split_ifs <;> simp [meanSix]
  simp only [planeSample16,planeBlocks16,resample]
  split
  · rw [meanSix_sampleBlock,meanSix_sampleBlock,hh]
  · exact hh

variable {e}
theorem gridDraw16_mean (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    (hy : y ∈ levelRange d) (he : Function.Injective e) {w : Draw d}
    (hz : ∀ j k, z j k ∈ Icc (0:ℝ) 1) (hw : ∀ j k, w j k ∈ Icc (0:ℝ) 1)
    (hm : ∀ j, meanSix (z j) = meanSix (w j)) :
    gridDraw16 hd ht hy he hz = gridDraw16 hd ht hy he hw := by
  have h {a b : ℝ} {f g : Fin d → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hf : ∀ j, f j ∈ Icc 0 1) (hg : ∀ j, g j ∈ Icc 0 1) (hab : a = b) (hfg : f = g) :
      rotationData16 hd ht ha he hf hy = rotationData16 hd ht hb he hg hy := by
    subst a f
    rfl
  exact h (meanSix_mem (hz none)).1 (meanSix_mem (hw none)).1
    (fun j => meanSix_mem (hz (some j))) (fun j => meanSix_mem (hw (some j)))
    (hm none) (funext (fun j => hm (some j)))

theorem gridLocalSquare16_plane (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    (hy : y ∈ levelRange d) (he : Function.Injective e) (J : PlaneList L)
    (q : GridIndex16 d L) (p : Slice16 d L) (i : GridDraw d (gridSize d p.1))
    (hz : ∀ j k, z j k ∈ Icc (0:ℝ) 1)
    (hU : ∀ k, U k ∈ Icc (0:ℝ) 1) (hV : ∀ k, V k ∈ Icc (0:ℝ) 1) :
    gridLocalSquare16 hd ht hy he J q (planeBlocks16 e J p i z U V) =
    gridLocalSquare16 hd ht hy he J q (planeSample16 e J p i z (meanSix U,meanSix V)) := by
  have hb := planeBlocks16_mem e J p i hz hU hV
  have hs := planeSample16_mem e J p i (w := (meanSix U,meanSix V)) hz
    ⟨meanSix_mem hU,meanSix_mem hV⟩
  rw [gridLocalSquare16_eq hd ht hy he J q hb,gridLocalSquare16_eq hd ht hy he J q hs,
    gridDraw16_mean hd ht hy he hb hs (planeBlocks16_mean e J p i z U V)]

end HighDimPolya.Quantitative
