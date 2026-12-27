/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.RotationFrame
public import HighDimPolya.Frame.Rows
import Mathlib.Tactic

/-! # Squared differences of the selected rows

A fresh auxiliary row is orthogonal to both previous central rows.
Consequently a single update adds at most the squared differences of the
two trigonometric coefficients, without multiplying the earlier errors.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Set Real Matrix
set_option maxHeartbeats 1200000

namespace RotationPlan
variable {m : ℕ} (p q : RotationPlan m)

def angle (i : Fin m) := flatSplitAngle 0 1 (p.parameter i)

theorem other_row (i j : Fin m) (h : j ≠ i) (k : Option (Fin m)) :
    p.product (i.val+1) (some j) k = p.product i.val (some j) k := by
  rw [product_succ]
  simp [Matrix.mul_apply,Fintype.sum_option,step,partitionGivens,h]

theorem future_row (i : Fin m) {n : ℕ} (hn : n ≤ i.val) (k : Option (Fin m)) :
    p.product n (some i) k = if some i = k then 1 else 0 := by
  induction n with
  | zero => simp [product,Matrix.one_apply]
  | succ n ih =>
    let j : Fin m := ⟨n,by omega⟩
    exact (p.other_row j i (by intro he; have h' : i.val = n := congrArg Fin.val he; omega) k).trans (ih (by omega))

theorem finished_row (i : Fin m) {n : ℕ} (h₁ : i.val < n) (h₂ : n ≤ m) (k : Option (Fin m)) :
    p.product n (some i) k = p.product (i.val+1) (some i) k := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = i.val
    · rw [h]
    let j : Fin m := ⟨n,h₂⟩
    exact (p.other_row j i (by intro he; have h' : i.val = n := congrArg Fin.val he; omega) k).trans (ih (by omega) (by omega))

theorem central_zero (i : Fin m) :
    p.product i.val none (some i) = 0 := by
  have h := congrArg (fun M : Matrix (Option (Fin m)) (Option (Fin m)) ℝ =>
    M (some i) none) (p.orthogonal i.val)
  simpa [Matrix.mul_apply,transpose_apply,p.future_row i le_rfl,Matrix.one_apply] using h

theorem central_unit (n : ℕ) :
    ∑ k, p.product n none k ^ 2 = 1 := by
  have h := congrArg (fun M : Matrix (Option (Fin m)) (Option (Fin m)) ℝ =>
    M none none) (p.orthogonal n)
  simpa [Matrix.mul_apply,sq] using h

theorem next_central (i : Fin m) (k : Option (Fin m)) :
    p.product (i.val+1) none k =
      cos (p.angle i) * p.product i.val none k +
        (-sin (p.angle i)) * (if some i = k then 1 else 0) := by
  rw [product_succ]
  simp [Matrix.mul_apply,Fintype.sum_option,step,partitionGivens,p.future_row i le_rfl,angle]
  split <;> simp

theorem next_auxiliary (i : Fin m) (k : Option (Fin m)) :
    p.product (i.val+1) (some i) k =
      sin (p.angle i) * p.product i.val none k +
        cos (p.angle i) * (if some i = k then 1 else 0) := by
  rw [product_succ]
  simp [Matrix.mul_apply,Fintype.sum_option,step,partitionGivens,p.future_row i le_rfl,angle]

private theorem distance_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : ι → ℝ) (i : ι) (hf : ∑ k, f k ^ 2 = 1) (hg : ∑ k, g k ^ 2 = 1)
    (hfi : f i = 0) (hgi : g i = 0) {a b c d : ℝ} (ha : |a| ≤ 1) (hc : |c| ≤ 1) :
    ∑ k, ((a * f k + b * (if i = k then 1 else 0)) -
      (c * g k + d * (if i = k then 1 else 0)))^2 ≤
        (∑ k, (f k - g k)^2) + ((a-c)^2+(b-d)^2) := by
  have he (k : ι) :
      ((a * f k + b * (if i = k then 1 else 0)) -
        (c * g k + d * (if i = k then 1 else 0)))^2 =
      a*c*(f k - g k)^2 + (a^2-a*c)*f k^2 + (c^2-a*c)*g k^2 +
        (if i=k then (b-d)^2 else 0) := by
    by_cases h : i=k
    · subst k
      simp [hfi,hgi]
    · simp [h]
      ring
  have hcoeff : a*c ≤ 1 :=
    (le_abs_self _).trans (by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hc).trans ha)
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,hf,hg,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  linarith only [mul_le_of_le_one_left (Finset.sum_nonneg (s := Finset.univ)
    (fun k _ => sq_nonneg (f k - g k))) hcoeff]


def rowSq (n : ℕ) (i : Option (Fin m)) :=
  ∑ k, (p.product n i k - q.product n i k)^2

theorem next_rowSq (i : Fin m) :
    p.rowSq q (i.val+1) none ≤ p.rowSq q i.val none + 2*(p.angle i - q.angle i)^2 ∧
    p.rowSq q (i.val+1) (some i) ≤ p.rowSq q i.val none + 2*(p.angle i - q.angle i)^2 := by
  have hc : (cos (p.angle i) - cos (q.angle i))^2 ≤ (p.angle i - q.angle i)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (Real.abs_cos_sub_cos_le (p.angle i) (q.angle i)) 2
  have hs : (sin (p.angle i) - sin (q.angle i))^2 ≤ (p.angle i - q.angle i)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (Real.abs_sin_sub_sin_le (p.angle i) (q.angle i)) 2
  unfold rowSq
  constructor
  · simp_rw [next_central]
    refine (distance_update _ _ _ (p.central_unit _) (q.central_unit _)
      (p.central_zero i) (q.central_zero i) (abs_cos_le_one _) (abs_cos_le_one _)).trans ?_
    linarith only [hc,hs]
  · simp_rw [next_auxiliary]
    refine (distance_update _ _ _ (p.central_unit _) (q.central_unit _)
      (p.central_zero i) (q.central_zero i) (abs_sin_le_one _) (abs_sin_le_one _)).trans ?_
    linarith only [hc,hs]

private def cost {L : ℕ} (f : Fin L → ℝ) (n : ℕ) := ∑ j, if j.val < n then f j else 0

private theorem cost_succ {L : ℕ} (f : Fin L → ℝ) (j : Fin L) :
    cost f (j.val+1) = cost f j.val + f j := by
  have h (i : Fin L) : (if i.val < j.val+1 then f i else 0) =
      (if i.val < j.val then f i else 0) + (if i=j then f i else 0) := by
    by_cases he : i = j
    · simp [he]
    rw [ite_eq_right he,add_zero]
    split_ifs <;> first | rfl | omega
  simp only [cost,h,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem first_rows_le {d L : ℕ} (u w : RotationPlan (L+2*d)) (f : Fin L → ℝ)
    (hf : ∀ i, 0 ≤ f i)
    (hh : ∀ i, 2 * (u.angle (firstSlot16 d i) - w.angle (firstSlot16 d i))^2 ≤ f i)
    (i : Fin L) :
    u.rowSq w (L+2*d) (some (firstSlot16 d i)) ≤ ∑ j, f j := by
  have hcen (n : ℕ) (hn : n ≤ L) : u.rowSq w n none ≤ cost f n := by
    induction n with
    | zero => simp [rowSq,product,cost]
    | succ n ih =>
      let j : Fin L := ⟨n,hn⟩
      refine (u.next_rowSq w (firstSlot16 d j)).1.trans ?_
      exact (add_le_add (ih (by omega)) (hh j)).trans_eq (cost_succ f j).symm
  let j := firstSlot16 d i
  have he : u.rowSq w (L+2*d) (some j) = u.rowSq w (j.val+1) (some j) := by
    unfold rowSq
    simp_rw [finished_row _ j j.isLt le_rfl]
  rw [he]
  refine (u.next_rowSq w j).2.trans ((add_le_add
    (hcen i.val i.isLt.le) (hh i)).trans ?_)
  rw [← cost_succ f i]
  apply Finset.sum_le_sum
  intro k _
  split
  · exact le_rfl
  · exact hf k

end RotationPlan

variable {d L : ℕ}

/-- The matrix factor in the kernel of the conjugation difference. -/
def rotationDelta16 (e : Fin L → Fin d) (ξ η : Ambient d) :=
  ((rotationSystem16 e).rotation ξ - (rotationSystem16 e).rotation η) *
    ((rotationSystem16 e).rotation η).transpose

theorem rotationDelta16_norm (e : Fin L → Fin d) (ξ η : Ambient d)
    (i : Option (RotationIndex16 d L)) :
    (∑ j, (rotationDelta16 e ξ η i j)^2) =
      (rotationSystem16 e).rowDistanceSq i η ξ := by
  let S := rotationSystem16 e
  let M := S.rotation ξ - S.rotation η
  let N := rotationDelta16 e ξ η
  have hu : (S.rotation η).transpose * S.rotation η = 1 :=
    mul_eq_one_comm.mp (S.orthogonal η)
  have h : N * N.transpose = M * M.transpose := by
    change (M * (S.rotation η).transpose) * (M * (S.rotation η).transpose).transpose = _
    rw [transpose_mul,transpose_transpose,mul_assoc,← mul_assoc _ (S.rotation η),
      hu,one_mul]
  change (∑ j, (N i j)^2) = ∑ j, (M i j)^2
  simpa only [Matrix.mul_apply,transpose_apply,pow_two] using
    congrArg (fun A : Matrix _ _ ℝ => A i i) h

def selectedAngleConstant16 : ℝ := 2 * RotationCutoff.central_angle_lipschitz.choose ^ 2

theorem selectedAngleConstant16_nonneg : 0 ≤ selectedAngleConstant16 := by
  unfold selectedAngleConstant16
  positivity

theorem rotationPlan16_first_diff (e : Fin L → Fin d) (ξ η : Ambient d) (i : Fin L) :
    (rotationSystem16 e).rowDistanceSq (some (firstSlot16 d i)) η ξ ≤
      selectedAngleConstant16 * ∑ j, (ξ (e j) - η (e j)) ^ 2 := by
  rw [Finset.mul_sum]
  refine RotationPlan.first_rows_le (rotationPlan16 e ξ) (rotationPlan16 e η)
    (fun j => selectedAngleConstant16 * (ξ (e j) - η (e j)) ^ 2)
    (fun j => mul_nonneg selectedAngleConstant16_nonneg (sq_nonneg _)) ?_ i
  intro j
  have he (z : Ambient d) :
      (rotationPlan16 e z).angle (firstSlot16 d j) = RotationCutoff.angle true (z (e j)) := by
    simp only [RotationPlan.angle,rotationPlan16,rotationForm16_first,RotationCutoff.angle,
      show decide ((firstSlot16 d j).val < L) = true by exact decide_eq_true j.isLt]
  rw [he,he]
  have hs := RotationCutoff.central_angle_lipschitz.choose_spec.2 (ξ (e j)) (η (e j))
  have h := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs,mul_pow,sq_abs] at h
  unfold selectedAngleConstant16
  linarith only [h]

/-- The squared Hilbert–Schmidt distance of the first L rows, including
right multiplication by the transpose at the second frequency. -/
theorem rotationDelta16_selected (e : Fin L → Fin d) (ξ η : Ambient d) :
    (∑ i : Fin L, ∑ j, (rotationDelta16 e ξ η (some (firstSlot16 d i)) j)^2) ≤
      (L:ℝ) * selectedAngleConstant16 * ∑ j, (ξ (e j) - η (e j)) ^ 2 := by
  simp_rw [rotationDelta16_norm]
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    rotationPlan16_first_diff e ξ η i).trans_eq ?_
  simp [mul_assoc]

theorem rotationDelta16_shift (e : Fin L → Fin d) (ξ v : Ambient d) :
    (∑ i : Fin L, ∑ j, (rotationDelta16 e ξ (ξ+v) (some (firstSlot16 d i)) j)^2) ≤
      (L:ℝ) * selectedAngleConstant16 * ∑ j, v (e j) ^ 2 := by
  simpa only [PiLp.add_apply,sub_add_cancel_left,neg_sq] using
    rotationDelta16_selected e ξ (ξ+v)

end HighDimPolya.Quantitative
end
end
