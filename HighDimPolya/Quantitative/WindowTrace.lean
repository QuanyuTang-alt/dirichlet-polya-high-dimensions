/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.CrossingSpace
import Mathlib.Tactic

/-! # The regularized trace controls the full middle window -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false


open ContinuousLinearMap Module
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H} {a δ : ℝ}

/-- Spectral factor after conjugating by the square root of the regularizer. -/
def windowTraceWeight (a δ y : ℝ) := y * (a*δ^2 / ((1-y)^2+(a*δ)^2))

lemma windowTraceWeight_nonneg {y : ℝ} (hp : 0 < a) (hy : 0 ≤ y) :
    0 ≤ windowTraceWeight a δ y := by unfold windowTraceWeight; positivity

lemma windowTraceWeight_upper {y : ℝ} (hp : 0 < a) (hd : 0 < δ) (hy : 0 ≤ y) :
    windowTraceWeight a δ y ≤ y * a⁻¹ := by
  apply mul_le_mul_of_nonneg_left _ hy
  rw [div_le_iff₀ (by positivity),← div_eq_inv_mul,le_div_iff₀ hp]
  linarith [sq_nonneg (1-y)]

lemma windowTraceWeight_lower {y : ℝ} (hp : 0 < a) (hd : 0 < δ) (hs : a*δ ≤ 1/2)
    (hy : 1-a*δ ≤ y) (hy' : y ≤ 1+a*δ) : 1 ≤ 4*a * windowTraceWeight a δ y := by
  have h : (1-y)^2 ≤ (a*δ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ a*δ-(1-y) by linarith) (show 0 ≤ a*δ+(1-y) by linarith)]
  unfold windowTraceWeight
  rw [← mul_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ y by linarith) (sq_nonneg (a*δ))]

theorem count_window_trace16 (ca : IsCompactOperator A) (ha : A.IsPositive)
    (hta : Summable (fun i : CompactEigenIndex A => i.1.re))
    (hp : 0 < a) (hd : 0 < δ) (hs : a*δ ≤ 1/2) :
    (compactInclusiveCount A (1-a*δ):ℝ) - (compactInclusiveCount A (1+a*δ):ℝ) ≤
      4*a * ∑' i : CompactEigenIndex A, windowTraceWeight a δ i.1.re := by
  let S := {i : CompactEigenIndex A | 1-a*δ ≤ i.1.re}
  let T := {i : CompactEigenIndex A | 1+a*δ ≤ i.1.re}
  have hS : S.Finite := compactEigenbasis_threshold_finite A ca ha.isSelfAdjoint (by linarith)
  have ht : T ⊆ S := fun i hi => le_trans (by linarith [mul_pos hp hd]) (show 1+a*δ ≤ i.1.re from hi)
  have hT := hS.subset ht
  have hn (i) := positive_compactEigenIndex_nonneg A ca ha i
  have hsum : Summable (fun i : CompactEigenIndex A => windowTraceWeight a δ i.1.re) :=
    Summable.of_nonneg_of_le (fun i => windowTraceWeight_nonneg hp (hn i))
      (fun i => windowTraceWeight_upper hp hd (hn i)) (hta.mul_right _)
  have hU : (S \ T).Finite := hS.sdiff
  rw [compactInclusiveCount,compactInclusiveCount,Nat.card_coe_set_eq,Nat.card_coe_set_eq,
    ← Nat.cast_sub (ncard_le_ncard ht hS),← ncard_sdiff ht hT,ncard_eq_toFinset_card _ hU]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hsum.sum_le_tsum hU.toFinset (fun i _ => windowTraceWeight_nonneg hp (hn i))) (by positivity))
  rw [Finset.mul_sum]
  convert (Finset.sum_le_sum (s := hU.toFinset) (fun i hi => windowTraceWeight_lower hp hd hs
    (y := i.1.re) (hU.mem_toFinset.mp hi).1 (not_le.mp (hU.mem_toFinset.mp hi).2).le)) using 1
  simp

end HighDimPolya.Quantitative
end
end
