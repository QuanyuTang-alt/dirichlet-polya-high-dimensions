/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.Directions
public import HighDimPolya.Quantitative.PieceEnergy
import Mathlib.Tactic

/-! # Square labels and supports at a fixed scale -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {e : Fin L → Fin d}

abbrev Cell16 (L m : ℕ) := Fin (32 * L * m + 1)
abbrev Square16 (L m : ℕ) := Cell16 L m × Cell16 L m
abbrev Label16 (L m : ℕ) := Fin L × Fin 16 × Square16 L m

/-- Number of cutoff labels at scale h = 1/m. -/
lemma label16_count {m : ℕ} (hL : 0 < L) (hm : 0 < m) :
    (Fintype.card (Label16 L m) : ℝ) ≤ 17424 * (L:ℝ)^4 * (m:ℝ)^2 := by
  have h : (32:ℝ)*L*m+1 ≤ 33*L*m := by
    have h' : (1:ℝ) ≤ (L:ℝ)*m := by exact_mod_cast Nat.mul_pos hL hm
    linarith
  have h' : (L:ℝ) ≤ (L:ℝ)^2 := by
    have h₁ : (1:ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  simp only [Label16,Square16,Cell16,Fintype.card_prod,Fintype.card_fin]
  push_cast
  calc
    _ ≤ (L:ℝ)^2 * (16 * (33*L*m * (33*L*m))) := by gcongr
    _ = _ := by ring

variable {m : ℕ}
def cellLeft16 (h : ℝ) (a : Cell16 L m) : ℝ := (a.val:ℝ)*h/16 - L
def belongs16 (h : ℝ) (a : Cell16 L m) (x : ℝ) : Prop := ⌊((L:ℝ)+x)*16/h⌋₊ = a.val

lemma belongs16_exists {h x : ℝ} (_hh : 0 < h) (hm : h⁻¹ = (m:ℝ)) (hx : |x| ≤ L) :
    ∃ a : Cell16 L m, belongs16 h a x := by
  have hu : ((L:ℝ)+x)*16/h ≤ (↑(32 * L * m : ℕ) : ℝ) := by
    push_cast
    rw [div_eq_mul_inv,hm]
    rw [mul_assoc 32,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hx).2]) (by positivity)
  exact ⟨⟨_,Nat.lt_succ_of_le (Nat.floor_le_of_le hu)⟩,rfl⟩

lemma belongs16_close {h x : ℝ} (hh : 0 < h) (hx : |x| ≤ L)
    {a : Cell16 L m} (ha : belongs16 h a x) :
    x - cellLeft16 h a ∈ Ico 0 (h/16) := by
  have hp : 0 ≤ ((L:ℝ)+x)*16/h :=
    div_nonneg (mul_nonneg (by linarith [(abs_le.mp hx).1]) (by norm_num)) hh.le
  have h₁ := Nat.floor_le hp
  have h₂ := Nat.lt_floor_add_one (((L:ℝ)+x)*16/h)
  unfold belongs16 at ha
  rw [ha,le_div_iff₀ hh] at h₁
  rw [ha,div_lt_iff₀ hh] at h₂
  unfold cellLeft16
  constructor <;> linarith

def inSquare16 (e : Fin L → Fin d) (k j : Fin L) (h : ℝ)
    (a : Square16 L m) (ξ : Ambient d) : Prop :=
  belongs16 h a.1 (ξ (e k)) ∧ belongs16 h a.2 (ξ (e j))

lemma inSquare16_unique {k j : Fin L} {h : ℝ} {a b : Square16 L m} {ξ : Ambient d}
    (ha : inSquare16 e k j h a ξ) (hb : inSquare16 e k j h b ξ) : a = b :=
  Prod.ext (Fin.ext (ha.1.symm.trans hb.1)) (Fin.ext (ha.2.symm.trans hb.2))

lemma inSquare16_exists {h : ℝ} (hh : 0 < h) (hm : h⁻¹ = (m:ℝ)) {ξ : Ambient d}
    (hx : inFrameBox e ξ) (k j : Fin L) :
    ∃ a : Square16 L m, inSquare16 e k j h a ξ := by
  obtain ⟨a,ha⟩ := belongs16_exists hh hm (hx k)
  obtain ⟨b,hb⟩ := belongs16_exists hh hm (hx j)
  exact ⟨(a,b),ha,hb⟩

open RotationCutoff
open scoped ContDiff

def gridGate16 := gate true (-1/2) 0 1 (3/2)

theorem gridGate16_smooth : ContDiff ℝ ∞ gridGate16 := gate_smooth _ _ _ _ _

theorem gridGate16_compact : HasCompactSupport gridGate16 := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1/2:ℝ)) (b := 3/2))
  intro x hx
  by_contra h
  exact hx (gate_zero (by norm_num : (-1/2:ℝ) < 0) (by norm_num : (1:ℝ) < 3/2)
    (by simp only [mem_Icc] at h; rcases not_and_or.mp h with h|h
        · exact Or.inl (le_of_not_ge h)
        · exact Or.inr ⟨rfl,le_of_not_ge h⟩))

def cellCut16 (h : ℝ) (a : Cell16 L m) (x : ℝ) :=
  gridGate16 ((x-cellLeft16 h a)*16/h)

theorem cellCut16_mem (h : ℝ) (a : Cell16 L m) (x : ℝ) : cellCut16 h a x ∈ Icc 0 1 :=
  gate_mem _ _ _ _ _ _

theorem cellCut16_continuous (h : ℝ) (a : Cell16 L m) : Continuous (cellCut16 h a) :=
  gridGate16_smooth.continuous.comp
    (((continuous_id.sub continuous_const).mul continuous_const).div_const _)

theorem cellCut16_one {h x : ℝ} (hh : 0 < h) (hx : |x| ≤ L) {a : Cell16 L m}
    (ha : belongs16 h a x) : cellCut16 h a x = 1 := by
  obtain ⟨hl,hu⟩ := belongs16_close hh hx ha
  refine gate_one (by norm_num : (-1/2:ℝ) < 0) (by norm_num : (1:ℝ) < 3/2)
    (by exact div_nonneg (mul_nonneg hl (by norm_num)) hh.le) (fun _ => ?_)
  exact (div_le_one hh).mpr (by linarith)

theorem cellCut16_close {h x y : ℝ} (hh : 0 < h) (hx : |x| ≤ L) {a : Cell16 L m}
    (ha : belongs16 h a x) (hy : cellCut16 h a y ≠ 0) : |y-x| ≤ h/4 := by
  obtain ⟨hl,hu⟩ := belongs16_close hh hx ha
  have hy' : ¬((y-cellLeft16 h a)*16/h ≤ -1/2 ∨
      (true = true ∧ 3/2 ≤ (y-cellLeft16 h a)*16/h)) :=
    fun h₀ => hy (gate_zero (by norm_num : (-1/2:ℝ) < 0) (by norm_num : (1:ℝ) < 3/2) h₀)
  rw [div_le_iff₀ hh,le_div_iff₀ hh] at hy'
  push Not at hy'
  rw [abs_le]
  constructor <;> linarith [hy'.2 rfl]

def squareCut16 (e : Fin L → Fin d) (k j : Fin L) (h : ℝ)
    (a : Square16 L m) (ξ : Ambient d) : ℝ :=
  cellCut16 h a.1 (ξ (e k)) * cellCut16 h a.2 (ξ (e j))

lemma squareCut16_mem (e : Fin L → Fin d) (k j : Fin L) (h : ℝ)
    (a : Square16 L m) (ξ : Ambient d) : squareCut16 e k j h a ξ ∈ Icc 0 1 :=
  ⟨mul_nonneg (cellCut16_mem _ _ _).1 (cellCut16_mem _ _ _).1,
    (mul_le_of_le_one_right (cellCut16_mem _ _ _).1 (cellCut16_mem _ _ _).2).trans
      (cellCut16_mem _ _ _).2⟩

lemma squareCut16_one {k j : Fin L} {h : ℝ} {a : Square16 L m} {ξ : Ambient d}
    (hh : 0 < h) (hx : inFrameBox e ξ) (ha : inSquare16 e k j h a ξ) :
    squareCut16 e k j h a ξ = 1 := by
  rw [squareCut16,cellCut16_one hh (hx k) ha.1,cellCut16_one hh (hx j) ha.2,one_mul]

theorem squareCut16_direction {k j : Fin L} {h s : ℝ} {a : Square16 L m}
    {ξ r : Ambient d} {u : PlaneVelocity} (hh : 0 < h) (hx : inFrameBox e ξ)
    (ha : inSquare16 e k j h a ξ) (hu : localDirection e k j h s u r ξ)
    (w r' : Ambient d) (hw : squareCut16 e k j h a w ≠ 0)
    (hr : ∀ b, |r' (e b) - r (e b)| ≤ h/4) :
    h/2 ≤ s*u.dot (w (e k)+r' (e k)) (w (e j)+r' (e j)) ∧
    s*u.dot (w (e k)+r' (e k)) (w (e j)+r' (e j)) ≤ 4*L :=
  hu w r' (cellCut16_close hh (hx k) ha.1 (left_ne_zero_of_mul hw))
    (cellCut16_close hh (hx j) ha.2 (right_ne_zero_of_mul hw)) (hr k) (hr j)

end HighDimPolya.Quantitative
end
end
