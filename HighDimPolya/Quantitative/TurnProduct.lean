/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.TurnTrace

/-! # Telescoping the finite product of Givens rotations -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open Matrix

namespace RotationPlan
variable {m : ℕ} (p q : RotationPlan m)

def tail16 (n j : ℕ) := p.product n * (p.product j)ᵀ

lemma tail16_orthogonal (n j : ℕ) : p.tail16 n j * (p.tail16 n j)ᵀ = 1 := by
  rw [tail16,Matrix.transpose_mul,Matrix.transpose_transpose,← Matrix.mul_assoc,
    Matrix.mul_assoc (p.product n),mul_eq_one_comm.mp (p.orthogonal j),Matrix.mul_one,p.orthogonal]

lemma tail16_bound (n j : ℕ) (i k : Option (Fin m)) : |p.tail16 n j i k| ≤ 1 := by
  have h := congrArg (fun M : Matrix (Option (Fin m)) (Option (Fin m)) ℝ => M i i)
    (p.tail16_orthogonal n j)
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq,← sq] at h
  rw [← sq_le_one_iff_abs_le_one,← h]
  exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k)

lemma tail16_succ (n : ℕ) (j : Fin m) :
    p.tail16 n (j.val+1) = p.tail16 n j.val * (p.step j)ᵀ := by
  rw [tail16,tail16,product_succ,Matrix.transpose_mul,Matrix.mul_assoc]

lemma tail16_cancel (n : ℕ) (j : Fin m) :
    p.tail16 n (j.val+1) * p.step j = p.tail16 n j.val := by
  have h : p.step j * (p.step j)ᵀ = 1 := partitionGivens_orthogonal _ _ _ _
  rw [tail16_succ,Matrix.mul_assoc,mul_eq_one_comm.mp h,Matrix.mul_one]

lemma tail16_diff (n : ℕ) (j : Fin m) :
    p.tail16 n j.val * (q.tail16 n j.val)ᵀ -
      p.tail16 n (j.val+1) * (q.tail16 n (j.val+1))ᵀ =
    p.tail16 n (j.val+1) * (p.step j - q.step j) * (q.tail16 n j.val)ᵀ := by
  rw [Matrix.mul_sub,Matrix.sub_mul,tail16_cancel,q.tail16_succ,Matrix.transpose_mul,
    Matrix.transpose_transpose,Matrix.mul_assoc (p.tail16 n (j.val+1))]

lemma product_difference16 {n : ℕ} (hn : n ≤ m) :
    p.product n * (q.product n)ᵀ - 1 =
      ∑ j : Fin n, p.tail16 n (j.val+1) * (p.step (Fin.castLE hn j) - q.step (Fin.castLE hn j)) *
        (q.tail16 n j.val)ᵀ := by
  let f := fun k => p.tail16 n k * (q.tail16 n k)ᵀ
  have h (j : Fin n) : f j.val - f (j.val+1) =
      p.tail16 n (j.val+1) * (p.step (Fin.castLE hn j) - q.step (Fin.castLE hn j)) *
        (q.tail16 n j.val)ᵀ := p.tail16_diff q n (Fin.castLE hn j)
  simp_rw [← h]
  rw [Fin.sum_univ_eq_sum_range (fun k => f k - f (k+1)),Finset.sum_range_sub']
  simp [f,tail16,orthogonal,show p.product 0 = 1 from rfl,show q.product 0 = 1 from rfl]

lemma step_difference16 (j : Fin m) :
    p.step j - q.step j =
      single none none (cos (p.angle j)-cos (q.angle j)) -
      single none (some j) (sin (p.angle j)-sin (q.angle j)) +
      single (some j) none (sin (p.angle j)-sin (q.angle j)) +
      single (some j) (some j) (cos (p.angle j)-cos (q.angle j)) := by
  ext a b
  cases a <;> cases b <;> simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.single_apply,
    step,partitionGivens,angle,Option.some.injEq]
  all_goals simp [eq_comm (a := j)]
  all_goals split_ifs <;> first | tauto | ring

lemma sandwich_single16 (A B : Matrix (Option (Fin m)) (Option (Fin m)) ℝ)
    (a b i k : Option (Fin m)) (c : ℝ) :
    (A * single a b c * Bᵀ) i k = A i a * c * B k b := by
  rw [Matrix.mul_apply,Finset.sum_eq_single b]
  · rw [Matrix.mul_single_apply_same,Matrix.transpose_apply]
  · exact fun x _ hx => by rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hx,zero_mul]
  · simp

def piece16 (n : ℕ) (j : Fin m) (i k : Option (Fin m)) (sine : Bool)
    (a b : Option (Fin m)) :=
  p.tail16 n (j.val+1) i a *
    ((if sine then sin (p.angle j) else cos (p.angle j)) -
      (if sine then sin (q.angle j) else cos (q.angle j))) *
    q.tail16 n j.val k b

def turn16 (n : ℕ) (j : Fin m) (i k : Option (Fin m)) :=
  p.piece16 q n j i k false none none -
    p.piece16 q n j i k true none (some j) +
    p.piece16 q n j i k true (some j) none +
    p.piece16 q n j i k false (some j) (some j)

def defect16 (n : ℕ) (i k : Option (Fin m)) := (p.product n * (q.product n)ᵀ - 1) i k

lemma defect16_sum {n : ℕ} (hn : n ≤ m) (i k : Option (Fin m)) :
    p.defect16 q n i k = ∑ j : Fin n, p.turn16 q n (Fin.castLE hn j) i k := by
  rw [defect16,product_difference16 p q hn,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [step_difference16,Matrix.mul_sub,Matrix.mul_add,Matrix.sub_mul,Matrix.add_mul,
    Matrix.add_apply,Matrix.sub_apply,sandwich_single16]
  rfl

lemma defect16_first {n : ℕ} (hn : n ≤ m) {i k : Fin m} (hi : i.val < n) (hk : k.val < n) :
    p.defect16 q m (some i) (some k) = p.defect16 q n (some i) (some k) := by
  simp only [defect16,Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply,
    p.finished_row i i.isLt le_rfl,q.finished_row k k.isLt le_rfl,
    p.finished_row i hi hn,q.finished_row k hk hn]

end RotationPlan

variable {d L : ℕ}

def tailMask16 (a : Fin L → Fin d) (n j : ℕ) (i k : Option (RotationIndex16 d L)) :
    EndpointUnitMask d where
  weight ξ := ((rotationPlan16 a ξ).tail16 n j i k : ℂ)
  measurable_weight := by
    have hc := RotationPlan.product_continuous (rotationPlan16 a) (rotationPlan16_parameter a)
    apply Continuous.measurable
    apply Complex.continuous_ofReal.comp
    simp only [RotationPlan.tail16,Matrix.mul_apply,Matrix.transpose_apply]
    exact continuous_finsetSum _ (fun l _ => (hc n i l).mul (hc j k l))
  norm_le_one ξ := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (rotationPlan16 a ξ).tail16_bound n j i k

lemma piece16_factor (a : Fin L → Fin d) (n : ℕ) (j : RotationIndex16 d L)
    (i k : Option (RotationIndex16 d L)) (sine : Bool)
    (r s : Option (RotationIndex16 d L)) (ξ η : Ambient d) :
    ((rotationPlan16 a ξ).piece16 (rotationPlan16 a η) n j i k sine r s:ℂ) =
      ((turnMask16 a j sine).weight ξ - (turnMask16 a j sine).weight η) *
      ((tailMask16 a n (j.val+1) i r).weight ξ * (tailMask16 a n j.val k s).weight η) := by
  cases sine
  · rw [turnMask16_cos,turnMask16_cos]
    simp only [RotationPlan.piece16,Bool.false_eq_true,ite_false,Complex.ofReal_mul,
      Complex.ofReal_sub,tailMask16]
    ring
  · rw [turnMask16_sin,turnMask16_sin]
    simp only [RotationPlan.piece16,ite_true,Complex.ofReal_mul,Complex.ofReal_sub,tailMask16]
    ring

end HighDimPolya.Quantitative
end
end
