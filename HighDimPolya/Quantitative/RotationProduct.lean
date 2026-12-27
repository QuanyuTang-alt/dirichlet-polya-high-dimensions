/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Localization.Split
import Mathlib.Tactic

/-! # Ordered star of two-row rotations

The copy indexed by none is the central copy. At stage i a Givens
rotation touches just the central copy and copy i. The new diagonal is
either unchanged or the permutation interchanging these two copies.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Matrix Set Real
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

/-- Scalar masks and angle parameters at a given frequency. -/
structure RotationPlan (m : ℕ) where
  phi : Fin m → ℝ
  theta : Fin m → ℝ
  parameter : Fin m → ℝ
  phi_mem : ∀ i, phi i ∈ Icc 0 1
  theta_mem : ∀ i, theta i ∈ Icc 0 1
  turn : ∀ i, phi i ≠ 1 → flatSplitAngle 0 1 (parameter i) = π/2
  rest : ∀ i, theta i ≠ 1 → flatSplitAngle 0 1 (parameter i) = 0

namespace RotationPlan
variable {m : ℕ} (p : RotationPlan m)

def prefixWeight : ℕ → ℝ
  | 0 => 1
  | n+1 => if h : n < m then prefixWeight n * p.phi ⟨n,h⟩ else prefixWeight n

theorem prefixWeight_succ (i : Fin m) :
    p.prefixWeight (i.val+1) = p.prefixWeight i.val * p.phi i := by
  rw [prefixWeight,dite_eq_left i.isLt]

theorem prefixWeight_mem (n : ℕ) : p.prefixWeight n ∈ Icc 0 1 := by
  induction n with
  | zero => simp [prefixWeight]
  | succ n ih =>
    rw [prefixWeight]
    split
    · exact ⟨mul_nonneg ih.1 (p.phi_mem _).1,
        (mul_le_of_le_one_right ih.1 (p.phi_mem _).2).trans ih.2⟩
    · exact ih

theorem prefixWeight_zero {i : Fin m} (hi : p.phi i = 0) {n : ℕ} (hn : i.val < n) :
    p.prefixWeight n = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i.val = n
    · subst n
      rw [prefixWeight_succ,hi,mul_zero]
    · rw [prefixWeight]
      split <;> simp [ih (by omega)]

def a (i : Fin m) := p.prefixWeight (i.val+1) * p.theta i
def b (i : Fin m) := p.prefixWeight i.val * p.theta i
def b₀ := p.prefixWeight m

theorem a_mem (i : Fin m) : p.a i ∈ Icc 0 1 :=
  ⟨mul_nonneg (p.prefixWeight_mem _).1 (p.theta_mem _).1,
    (mul_le_of_le_one_right (p.prefixWeight_mem _).1 (p.theta_mem _).2).trans
      (p.prefixWeight_mem _).2⟩

theorem b_mem (i : Fin m) : p.b i ∈ Icc 0 1 :=
  ⟨mul_nonneg (p.prefixWeight_mem _).1 (p.theta_mem _).1,
    (mul_le_of_le_one_right (p.prefixWeight_mem _).1 (p.theta_mem _).2).trans
      (p.prefixWeight_mem _).2⟩

def stage (n : ℕ) : Option (Fin m) → ℝ
  | none => p.prefixWeight n
  | some i => if i.val < n then p.b i else p.a i

theorem stage_mem (n : ℕ) (i : Option (Fin m)) : p.stage n i ∈ Icc 0 1 := by
  cases i with
  | none => exact p.prefixWeight_mem n
  | some i =>
    simp only [stage]
    split
    · exact p.b_mem i
    · exact p.a_mem i

def step (i : Fin m) := partitionGivens i 0 1 (p.parameter i)

def product : ℕ → Matrix (Option (Fin m)) (Option (Fin m)) ℝ
  | 0 => 1
  | n+1 => if h : n < m then p.step ⟨n,h⟩ * product n else product n

theorem product_succ (i : Fin m) : p.product (i.val+1) = p.step i * p.product i.val := by
  rw [product,dite_eq_left i.isLt]

theorem orthogonal (n : ℕ) : p.product n * (p.product n).transpose = 1 := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    rw [product]
    split
    · rw [transpose_mul,mul_assoc,← mul_assoc (p.product n),ih,one_mul]
      exact partitionGivens_orthogonal _ _ _ _
    · exact ih

theorem partial_turn (i : Fin m) (h : p.phi i ≠ 1) : p.theta i = 1 := by
  by_contra h'
  have hu := p.turn i h
  rw [p.rest i h'] at hu
  linarith [Real.pi_pos]

theorem previous_row (i j : Fin m) (h : j ≠ i) :
    p.stage (i.val+1) (some j) = p.stage i.val (some j) := by
  simp only [stage]
  split_ifs <;> first | rfl | omega

theorem stage_fixed (i : Fin m) (hp : p.phi i = 1) :
    p.stage (i.val+1) = p.stage i.val := by
  funext z
  cases z with
  | none => simp [stage,prefixWeight_succ,hp]
  | some j =>
    by_cases h : j = i
    · subst j
      simp [stage,a,b,prefixWeight_succ,hp]
    · exact p.previous_row i j h

theorem stage_swap (i : Fin m) (hp : p.phi i ≠ 1) :
    p.stage (i.val+1) = p.stage i.val ∘ Equiv.swap none (some i) := by
  funext z
  cases z with
  | none => simp [stage,a,p.partial_turn i hp]
  | some j =>
    by_cases h : j = i
    · subst j
      simp [stage,b,p.partial_turn i hp]
    · rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using h)]
      exact p.previous_row i j h

theorem stage_sum {R : Type*} [AddCommMonoid R] (f : ℝ → R) {n : ℕ} (hn : n ≤ m) :
    (∑ j, f (p.stage n j)) = ∑ j, f (p.stage 0 j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let i : Fin m := ⟨n,hn⟩
    apply Eq.trans _ (ih (by omega))
    change (∑ j, f (p.stage (i.val+1) j)) = ∑ j, f (p.stage i.val j)
    by_cases h : p.phi i = 1
    · rw [p.stage_fixed i h]
    · rw [p.stage_swap i h]
      exact Equiv.sum_comp (Equiv.swap none (some i)) (fun j => f (p.stage i.val j))


theorem step_intertwines (i : Fin m) :
    p.step i * diagonal (p.stage i.val) =
      diagonal (p.stage (i.val+1)) * p.step i := by
  ext j k
  rw [mul_diagonal,diagonal_mul]
  cases j with
  | none =>
    cases k with
    | none =>
      by_cases h : p.phi i = 1
      · rw [p.stage_fixed i h,mul_comm]
      · simp [step,partitionGivens,p.turn i h]
    | some k =>
      by_cases h : k = i
      · subst k
        by_cases ht : p.theta i = 1
        · simp [stage,a,ht,mul_comm]
        · simp [step,partitionGivens,p.rest i ht]
      · simp [step,partitionGivens,h]
  | some j =>
    cases k with
    | none =>
      by_cases h : j = i
      · subst j
        by_cases ht : p.theta i = 1
        · simp [stage,b,ht,mul_comm]
        · simp [step,partitionGivens,p.rest i ht]
      · simp [step,partitionGivens,h]
    | some k =>
      by_cases hj : j = i
      · subst j
        by_cases hk : k = i
        · subst k
          by_cases h : p.phi i = 1
          · rw [p.stage_fixed i h,mul_comm]
          · simp [step,partitionGivens,p.turn i h]
        · simp [step,partitionGivens,hk]
      · rw [p.previous_row i j hj]
        by_cases h : j = k
        · subst k
          rw [mul_comm]
        · simp [step,partitionGivens,h,hj]

theorem intertwines {n : ℕ} (hn : n ≤ m) :
    p.product n * diagonal (p.stage 0) = diagonal (p.stage n) * p.product n := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    let i : Fin m := ⟨n,hn⟩
    rw [show n+1 = i.val + 1 from rfl,p.product_succ,mul_assoc,ih (by omega),
      ← mul_assoc,p.step_intertwines,mul_assoc]

theorem conjugates {n : ℕ} (hn : n ≤ m) :
    p.product n * diagonal (p.stage 0) * (p.product n).transpose = diagonal (p.stage n) := by
  rw [p.intertwines hn,mul_assoc,p.orthogonal,mul_one]

theorem stage_left (i : Fin m) : p.stage 0 (some i) = p.a i := by simp [stage]

theorem stage_right (i : Fin m) : p.stage m (some i) = p.b i := by simp [stage,i.isLt]

/-- Conservation for every scalar test, including the discontinuous
indicator of an inclusive threshold. -/
theorem total_sum {R : Type*} [AddCommMonoid R] (f : ℝ → R) :
    f 1 + ∑ i, f (p.a i) = f p.b₀ + ∑ i, f (p.b i) := by
  have h := (p.stage_sum f (le_refl m)).symm
  rw [Fintype.sum_option,Fintype.sum_option] at h
  simp_rw [stage_left,stage_right] at h
  exact h

theorem inclusive_count (q y : ℝ) :
    (if y ≤ q then 1 else 0 : ℕ) + (∑ i, if y ≤ q * p.a i then 1 else 0) =
      (if y ≤ q * p.b₀ then 1 else 0) + ∑ i, if y ≤ q * p.b i then 1 else 0 := by
  simpa only [mul_one] using p.total_sum (fun t => if y ≤ q * t then (1:ℕ) else 0)


variable {d : ℕ} (P : Ambient d → RotationPlan m)

theorem prefixWeight_continuous (hφ : ∀ i, Continuous (fun ξ => (P ξ).phi i)) (n : ℕ) :
    Continuous (fun ξ => (P ξ).prefixWeight n) := by
  induction n with
  | zero => simp only [prefixWeight]; exact continuous_const
  | succ n ih =>
    by_cases h : n < m
    · simp only [prefixWeight,dite_eq_left h]
      exact ih.mul (hφ ⟨n,h⟩)
    · simpa only [prefixWeight,dite_eq_right h] using ih

theorem stage_continuous (hφ : ∀ i, Continuous (fun ξ => (P ξ).phi i))
    (hθ : ∀ i, Continuous (fun ξ => (P ξ).theta i)) (n : ℕ) (i : Option (Fin m)) :
    Continuous (fun ξ => (P ξ).stage n i) := by
  cases i with
  | none => exact prefixWeight_continuous P hφ n
  | some i =>
    by_cases h : i.val < n
    · simp only [stage,ite_eq_left h,b]
      exact (prefixWeight_continuous P hφ _).mul (hθ _)
    · simp only [stage,ite_eq_right h,a]
      exact (prefixWeight_continuous P hφ _).mul (hθ _)

theorem step_continuous (hz : ∀ i, Continuous (fun ξ => (P ξ).parameter i))
    (i : Fin m) (j k : Option (Fin m)) :
    Continuous (fun ξ => (P ξ).step i j k) := by
  have hc : Continuous (fun ξ => flatSplitAngle 0 1 ((P ξ).parameter i)) :=
    ((contDiff_flatSplitAngle (n := 1) 0 1).continuous.comp (hz i))
  cases j <;> cases k <;> simp only [step,partitionGivens]
  all_goals try split_ifs
  all_goals first | exact Real.continuous_cos.comp hc | exact Real.continuous_sin.comp hc
                  | exact (Real.continuous_sin.comp hc).neg | exact continuous_const

theorem product_continuous (hz : ∀ i, Continuous (fun ξ => (P ξ).parameter i))
    (n : ℕ) (j k : Option (Fin m)) :
    Continuous (fun ξ => (P ξ).product n j k) := by
  induction n generalizing j k with
  | zero => simp only [product]; exact continuous_const
  | succ n ih =>
    by_cases h : n < m
    · simp only [product,dite_eq_left h,Matrix.mul_apply]
      exact continuous_finsetSum _ fun i _ => (step_continuous P hz _ _ _).mul (ih _ _)
    · simpa only [product,dite_eq_right h] using ih j k

/-- The square-root convention gives the partition system used for the
operator-valued comparison in the original library. -/
def toFlat (hφ : ∀ i, Continuous (fun ξ => (P ξ).phi i))
    (hθ : ∀ i, Continuous (fun ξ => (P ξ).theta i))
    (hz : ∀ i, Continuous (fun ξ => (P ξ).parameter i)) :
    FlatPartitionSystem d (Option (Fin m)) where
  input ξ i := √((P ξ).stage 0 i)
  output ξ i := √((P ξ).stage m i)
  rotation ξ := (P ξ).product m
  input_measurable i := (stage_continuous P hφ hθ 0 i).sqrt.measurable
  output_measurable i := (stage_continuous P hφ hθ m i).sqrt.measurable
  rotation_measurable i j := (product_continuous P hz m i j).measurable
  input_bounds ξ i := ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr ((P ξ).stage_mem _ _).2⟩
  output_bounds ξ i := ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr ((P ξ).stage_mem _ _).2⟩
  orthogonal ξ := (P ξ).orthogonal m
  conjugates ξ := by
    simp only [Real.sq_sqrt ((P ξ).stage_mem _ _).1]
    exact (P ξ).conjugates le_rfl
  inclusive_count ξ q y := by
    simp only [Real.sq_sqrt ((P ξ).stage_mem _ _).1]
    exact ((P ξ).stage_sum (fun u => if y ≤ q*u then (1:ℕ) else 0) (le_refl m)).symm

end RotationPlan
end HighDimPolya.Quantitative
end
end
