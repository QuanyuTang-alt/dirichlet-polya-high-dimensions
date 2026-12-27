/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.RowContinuation
import Mathlib.Tactic

/-! # Lipschitz bounds for the radial and rotation factors -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Set Filter MeasureTheory
open scoped Topology Real ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {d L : ℕ} {e : Fin L → Fin d} {s : Bool} {i : AllRows16 d L} {t : ℝ}

def transitionSlope16 : ℝ := 1 + (flatTransitionDerivativeBound:ℝ)

lemma transitionSlope16_one : 1 ≤ transitionSlope16 := by
  unfold transitionSlope16
  simp

lemma transitionSlope16_pos : 0 < transitionSlope16 := lt_of_lt_of_le zero_lt_one transitionSlope16_one

private lemma transition_diff (x y : ℝ) :
    |Real.smoothTransition x - Real.smoothTransition y| ≤ transitionSlope16 * |x-y| := by
  have hs : LipschitzWith flatTransitionDerivativeBound (Real.smoothTransition : ℝ → ℝ) :=
    lipschitzWith_of_nnNorm_deriv_le
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num))
      fun z => NNReal.coe_le_coe.mp (flatTransitionDerivativeBound_spec z)
  have hb := hs.dist_le_mul x y
  rw [Real.dist_eq,Real.dist_eq] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (abs_nonneg _))

private lemma cut_product_diff {a b c d : ℝ} (hb : b ∈ Icc 0 1) (hc : c ∈ Icc 0 1) :
    |a*b-c*d| ≤ |a-c|+|b-d| := by
  rw [show a*b-c*d = (a-c)*b+c*(b-d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hb.1,abs_of_nonneg hc.1]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb.2)
    (mul_le_of_le_one_left (abs_nonneg _) hc.2)

namespace RotationCutoff

private lemma rise_diff {a b : ℝ} (h : 1/128 ≤ b-a) (x y : ℝ) :
    |rise a b x - rise a b y| ≤ 128 * transitionSlope16 * |x-y| := by
  refine (transition_diff _ _).trans ?_
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos (by linarith : 0 < b-a),
    ← mul_div_assoc,div_le_iff₀ (by linarith : 0 < b-a)]
  have := transitionSlope16_pos
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ transitionSlope16 * |x-y| by positivity)]

private lemma gate_diff {a b c d : ℝ} (h : 1/128 ≤ b-a) (h' : 1/128 ≤ d-c)
    (f : Bool) (x y : ℝ) :
    |gate f a b c d x - gate f a b c d y| ≤ 256 * transitionSlope16 * |x-y| := by
  cases f
  · simp [gate]
    linarith [rise_diff h x y,abs_nonneg (rise a b x-rise a b y)]
  · simp only [gate,ite_true]
    refine (cut_product_diff (rise_mem _ _ _) (rise_mem _ _ _)).trans ?_
    have hh := rise_diff (a := -d) (b := -c) (by linarith) (-x) (-y)
    rw [show -x - -y = y-x by ring,abs_sub_comm y x] at hh
    linarith [rise_diff h x y]

lemma phi_diff (f : Bool) (x y : ℝ) :
    |phi f x - phi f y| ≤ 256 * transitionSlope16 * |x-y| := by
  rw [phi,phi,sub_sub_sub_cancel_left,abs_sub_comm]
  exact gate_diff (by norm_num) (by norm_num) _ _ _

lemma theta_diff (f : Bool) (x y : ℝ) :
    |theta f x - theta f y| ≤ 256 * transitionSlope16 * |x-y| :=
  gate_diff (by norm_num) (by norm_num) _ _ _

end RotationCutoff

lemma trialTheta_diff (x y : ℝ) :
    |trialTheta x - trialTheta y| ≤ 16 * transitionSlope16 * |x-y| := by
  unfold trialTheta
  refine (transition_diff _ _).trans ?_
  rw [← sub_div,sub_sub_sub_cancel_left,abs_div,abs_sub_comm y x]
  norm_num
  linarith [mul_nonneg transitionSlope16_pos.le (abs_nonneg (x-y))]

lemma trialZeta_diff (x y : ℝ) :
    |trialZeta x - trialZeta y| ≤ transitionSlope16 * |x-y| := by
  unfold trialZeta
  refine (transition_diff _ _).trans ?_
  rw [sub_sub_sub_cancel_left,abs_sub_comm]

lemma rotationForm16_diff (e : Fin L → Fin d) (k : RotationIndex16 d L) (ξ η : Ambient d) :
    |rotationForm16 e k ξ - rotationForm16 e k η| ≤ ‖ξ-η‖ := by
  have h (j : Fin d) : |ξ j - η j| ≤ ‖ξ-η‖ := by simpa using PiLp.norm_apply_le (ξ-η) j
  unfold rotationForm16
  split_ifs
  · exact h _
  · exact h _
  · rw [neg_sub_neg,abs_sub_comm]
    exact h _

lemma rotationPlan16_prefix_diff (e : Fin L → Fin d) (n : ℕ) (ξ η : Ambient d) :
    |(rotationPlan16 e ξ).prefixWeight n - (rotationPlan16 e η).prefixWeight n| ≤
      n * (256 * transitionSlope16 * ‖ξ-η‖) := by
  have ht := transitionSlope16_pos
  induction n with
  | zero => simp [RotationPlan.prefixWeight]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,RotationPlan.prefixWeight,RotationPlan.prefixWeight]
    split
    · refine (cut_product_diff ((rotationPlan16 e ξ).phi_mem _)
        ((rotationPlan16 e η).prefixWeight_mem _)).trans (add_le_add ih ?_)
      exact (RotationCutoff.phi_diff _ _ _).trans
        (mul_le_mul_of_nonneg_left (rotationForm16_diff _ _ _ _) (by positivity))
    · exact ih.trans (le_add_of_nonneg_right (by positivity))

def rowGrowth16 (d L : ℕ) : AllRows16 d L → ℝ
  | none => d
  | some k => if k.val < L then 1 else d

lemma rowGrowth16_one (hd : 0 < d) (i : AllRows16 d L) : 1 ≤ rowGrowth16 d L i := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast hd
  cases i <;> simp [rowGrowth16,h]; split <;> simp [h]

lemma rowGrowth16_le (hd : 0 < d) (i : AllRows16 d L) : rowGrowth16 d L i ≤ d := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast hd
  cases i <;> simp [rowGrowth16]; split <;> simp [h]

lemma rowParts16_le (hd : 0 < d) (i : AllRows16 d L) :
    (rowParts16 d L i : ℝ) ≤ 4*rowGrowth16 d L i := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast hd
  cases i
  · simp [rowParts16,rowGrowth16]; linarith
  · simp only [rowParts16,rowGrowth16]; split <;> norm_num; linarith

lemma rowWeight16_le (hd : 0 < d) (i : AllRows16 d L) :
    (rowGrowth16 d L i)⁻¹ ≤ rowWeight16 d L i := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast hd
  cases i
  · exact inv_le_one_of_one_le₀ h
  · simp only [rowWeight16,rowGrowth16]; split <;> simp

lemma rowGrowth16_bad {ξ : Ambient d} (hi : s = false ∨ i ≠ none) (h : rowCut16 e s i ξ ≠ 0) :
    rowGrowth16 d L i = 1 ∨ ξ ∈ bad16 e := by
  by_cases hh : ξ ∈ bad16 e
  · exact .inr hh
  obtain ⟨h₀,h₁⟩ := rotationPlan16_off_bad e ξ hh
  cases i with
  | none =>
    obtain rfl := hi.resolve_right (by simp)
    exact False.elim (h (by simp [rowCut16,rotationRow16_b₀,h₀]))
  | some k =>
    by_cases hk : k.val < L
    · exact .inl (by simp [rowGrowth16,hk])
    obtain ⟨ha,hb⟩ := h₁ k (not_lt.mp hk)
    cases s <;> exact False.elim (h (by simp [rowCut16,rotationRow16_a,rotationRow16_b,ha,hb]))


def rowLoss16 (d L : ℕ) (i : AllRows16 d L) :=
  transitionSlope16 * (((L:ℝ)+1) * rowGrowth16 d L i)

lemma rowLoss16_ge (hd : 0 < d) (i : AllRows16 d L) : transitionSlope16 ≤ rowLoss16 d L i :=
  le_mul_of_one_le_right transitionSlope16_pos.le
    (one_le_mul_of_one_le_of_one_le (by simp) (rowGrowth16_one hd i))

lemma rowLoss16_one (hd : 0 < d) (i : AllRows16 d L) : 1 ≤ rowLoss16 d L i :=
  transitionSlope16_one.trans (rowLoss16_ge hd i)

lemma rotationRow16_diff (hd : 0 < d) (hLd : L ≤ d) (e : Fin L → Fin d)
    (s : Bool) (i : AllRows16 d L) (ξ η : Ambient d) :
    |rotationRow16 e s i ξ - rotationRow16 e s i η| ≤
      1024 * rowLoss16 d L i * ‖ξ-η‖ := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hLd' : (L:ℝ) ≤ d := by exact_mod_cast hLd
  have ht := transitionSlope16_pos
  have h (n : ℕ) (hn : n ≤ L+2*d)
      (h' : ∀ k, i = some k → k.val < L → n ≤ L) :
      (n:ℝ)+1 ≤ 4*(((L:ℝ)+1) * rowGrowth16 d L i) := by
    have hn' : (n:ℝ) ≤ L+2*(d:ℝ) := by exact_mod_cast hn
    have h₀ : (n:ℝ)+1 ≤ 4*(((L:ℝ)+1)*d) := by nlinarith [Nat.cast_nonneg (α := ℝ) L]
    cases i with
    | none => exact h₀
    | some k =>
      simp only [rowGrowth16]
      split
      · rename_i hk
        have hl : (n:ℝ) ≤ L := by exact_mod_cast h' k rfl hk
        linarith
      · exact h₀
  have hb (n : ℕ) (hn : n ≤ L+2*d)
      (h' : ∀ k, i = some k → k.val < L → n ≤ L) :
      |(rotationPlan16 e ξ).prefixWeight n - (rotationPlan16 e η).prefixWeight n| +
      256 * transitionSlope16 * ‖ξ-η‖ ≤ 1024 * rowLoss16 d L i * ‖ξ-η‖ := by
    unfold rowLoss16
    linarith [rotationPlan16_prefix_diff e n ξ η,mul_le_mul_of_nonneg_right (h n hn h')
      (show 0 ≤ transitionSlope16 * ‖ξ-η‖ by positivity)]
  cases i with
  | none =>
    let n := if s then 0 else L+2*d
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ 256 * transitionSlope16 * ‖ξ-η‖)).trans
      (hb n (by unfold n; split <;> omega) (by simp))
  | some k =>
    have ht' : |(rotationPlan16 e ξ).theta k - (rotationPlan16 e η).theta k| ≤
        256 * transitionSlope16 * ‖ξ-η‖ := (RotationCutoff.theta_diff _ _ _).trans
      (mul_le_mul_of_nonneg_left (rotationForm16_diff _ _ _ _) (by positivity))
    have hu (n : ℕ) (hn : n ≤ L+2*d) (h' : k.val < L → n ≤ L) :
        |(rotationPlan16 e ξ).prefixWeight n * (rotationPlan16 e ξ).theta k -
          (rotationPlan16 e η).prefixWeight n * (rotationPlan16 e η).theta k| ≤
        1024 * rowLoss16 d L (some k) * ‖ξ-η‖ :=
      (cut_product_diff ((rotationPlan16 e ξ).theta_mem _)
        ((rotationPlan16 e η).prefixWeight_mem _)).trans
        ((add_le_add (le_refl _) ht').trans (hb n hn (by simpa using h')))
    cases s
    · rw [rotationRow16_b,rotationRow16_b]; exact hu k.val (by omega) (by omega)
    · rw [rotationRow16_a,rotationRow16_a]; exact hu (k.val+1) (by omega) (by omega)

lemma rowRadial16_diff (hd : 0 < d) {ξ η : Ambient d}
    (h : rowCut16 e s i ξ ≠ 0) (hξη : ‖ξ-η‖ ≤ 1) :
    |‖ξ‖^2/d - ‖η‖^2/d| ≤ 5 * ‖ξ-η‖ := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hη : ‖η‖ ≤ 3*(d:ℝ) := by
    have h₀ := norm_sub_norm_le η ξ
    rw [norm_sub_rev] at h₀
    linarith [rowCut16_norm hd h]
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d),div_le_iff₀ (by positivity : (0:ℝ) < d),
    sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  linarith [mul_le_mul (show ‖ξ‖+‖η‖ ≤ 5*(d:ℝ) by linarith [rowCut16_norm hd h])
    (abs_norm_sub_norm_le ξ η) (abs_nonneg _) (by positivity)]

lemma rowCut16_diff (hd : 0 < d) (hLd : L ≤ d) {ξ η : Ambient d}
    (h : rowCut16 e s i ξ ≠ 0) (hξη : ‖ξ-η‖ ≤ 1) :
    |rowCut16 e s i ξ - rowCut16 e s i η| ≤ 1030 * rowLoss16 d L i * ‖ξ-η‖ := by
  refine (cut_product_diff (trialZeta_bounds _) (rotationRow16_mem e s i η)).trans ?_
  have h₀ := (trialZeta_diff _ _).trans (mul_le_mul_of_nonneg_left (rowRadial16_diff hd h hξη)
    transitionSlope16_pos.le)
  linarith [rotationRow16_diff hd hLd e s i ξ η,
    mul_le_mul_of_nonneg_right (rowLoss16_ge hd i) (norm_nonneg (ξ-η)),
    mul_nonneg transitionSlope16_pos.le (norm_nonneg (ξ-η))]

end HighDimPolya.Quantitative
