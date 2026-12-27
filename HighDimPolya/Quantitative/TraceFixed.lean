/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.TraceBudget
import Mathlib.Tactic

/-! # Fixed point for one row of the common positive majorant -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate Topology NNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def localMajorant16 (K H' B : H →L[ℂ] H) := K.comp (B.comp (adjoint K)) + H'

def budgetTerm16 (K H' B : H →L[ℂ] H) (t : ℝ) :=
  t • ((adjoint K).comp ((localMajorant16 K H' B).comp K) + H')

theorem budgetTerm16_trace {K H' B : H →L[ℂ] H} {t r s : ℝ} (hk : ‖K‖ ≤ 1)
    (hh : TraceBudget16 H' s) (hb : TraceBudget16 B r) (ht : 0 ≤ t) :
    TraceBudget16 (budgetTerm16 K H' B t) (t * (r+s+s)) := by
  have hk' : ‖adjoint K‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map]; exact hk
  have h := hb.sandwich _ hk'
  rw [adjoint_adjoint] at h
  exact ((((h.add hh).sandwich _ hk).add hh).smul ht)

private theorem comp_norm16 (B : H →L[ℂ] H) {K : H →L[ℂ] H} (hk : ‖K‖ ≤ 1) :
    ‖(adjoint K).comp (B.comp K)‖ ≤ ‖B‖ := by
  refine (opNorm_comp_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  refine (mul_le_of_le_one_left (norm_nonneg _) hk).trans ?_
  exact (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hk)

theorem budgetTerm16_sub {K : H →L[ℂ] H} (H' B C : H →L[ℂ] H) {t : ℝ}
    (hk : ‖K‖ ≤ 1) (ht : 0 ≤ t) :
    ‖budgetTerm16 K H' B t - budgetTerm16 K H' C t‖ ≤ t * ‖B-C‖ := by
  have hk' : ‖adjoint K‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map]; exact hk
  have h := comp_norm16 (B-C) hk'
  rw [adjoint_adjoint] at h
  unfold budgetTerm16 localMajorant16
  rw [← smul_sub,add_sub_add_right_eq_sub,← comp_sub,← sub_comp,add_sub_add_right_eq_sub,
    ← comp_sub,← sub_comp,norm_smul,Real.norm_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left ((comp_norm16 _ hk).trans h) ht

structure RowCutoffs16 (H ι : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  K : ι → H →L[ℂ] H
  comm : ι → H →L[ℂ] H
  τ : ι → ℝ
  size : ι → ℝ
  cost : ℝ
  contract : ∀ i, ‖K i‖ ≤ 1
  positive : ∀ i, TraceBudget16 (comm i) (size i)
  nonneg : ∀ i, 0 ≤ τ i
  small : ∀ a : Finset ι, (∑ i ∈ a, τ i) ≤ 1/2
  bound : ∀ a : Finset ι, (∑ i ∈ a, τ i * size i) ≤ cost

namespace RowCutoffs16

variable (D : RowCutoffs16 H ι)

theorem cost_nonneg : 0 ≤ D.cost := by simpa using D.bound ∅

def term (B : H →L[ℂ] H) (i : ι) := budgetTerm16 (D.K i) (D.comm i) B (D.τ i)

def step (A B : H →L[ℂ] H) := A + ∑' i, D.term B i

theorem term_trace {B : H →L[ℂ] H} {r : ℝ} (h : TraceBudget16 B r) :
    Summable (D.term B) ∧ TraceBudget16 (∑' i, D.term B i) (r/2 + 2*D.cost) := by
  apply TraceBudget16.tsum (fun i => budgetTerm16_trace (D.contract i)
    (D.positive i) h (D.nonneg i))
  intro a
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
  linarith [mul_le_mul_of_nonneg_right (D.small a) h.nonneg,D.bound a]

theorem term_summable (B : H →L[ℂ] H) : Summable (D.term B) := by
  have h₀ : Summable (D.term 0) := (D.term_trace TraceBudget16.zero).1
  have hτ : Summable D.τ := summable_of_sum_le D.nonneg D.small
  have h : Summable (fun i => D.term B i - D.term 0 i) :=
    Summable.of_norm_bounded (hτ.mul_right ‖B-0‖) fun i =>
      budgetTerm16_sub _ _ _ (D.contract i) (D.nonneg i)
  simpa only [sub_add_cancel] using (h.add h₀)

theorem step_contracts (A : H →L[ℂ] H) : ContractingWith (1/2) (D.step A) := by
  refine ⟨by norm_num,lipschitzWith_iff_dist_le_mul.mpr fun B C => ?_⟩
  rw [dist_eq_norm,dist_eq_norm,step,step,add_sub_add_left_eq_sub]
  have h := ((D.term_summable B).hasSum.sub (D.term_summable C).hasSum)
  refine le_of_tendsto h.norm (Eventually.of_forall fun a => ?_)
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ =>
    budgetTerm16_sub (D.comm i) B C (D.contract i) (D.nonneg i)).trans ?_
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa using D.small a

theorem exists_majorant {A : H →L[ℂ] H} {r : ℝ} (ha : TraceBudget16 A r) :
    ∃ B : H →L[ℂ] H, TraceBudget16 B (2*r+4*D.cost) ∧ A ≤ B ∧
      (∀ s : Finset ι, (∑ i ∈ s, D.term B i) ≤ B) ∧ D.step A B = B := by
  let h := D.step_contracts A
  let B := ContractingWith.fixedPoint _ h
  have hB : D.step A B = B := h.fixedPoint_isFixedPt
  have hpos : 0 ≤ 2*r+4*D.cost := by linarith [ha.nonneg,D.cost_nonneg]
  have hiter (n : ℕ) : TraceBudget16 ((D.step A)^[n] 0) (2*r+4*D.cost) := by
    induction n with
    | zero => exact TraceBudget16.zero.mono hpos
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (ha.add (D.term_trace ih).2).mono (by linarith)
  have hb : TraceBudget16 B (2*r+4*D.cost) :=
    TraceBudget16.limit (h.tendsto_iterate_fixedPoint 0) hiter
  have hterm (i : ι) : 0 ≤ D.term B i :=
    nonneg_iff_isPositive.mpr
      (budgetTerm16_trace (D.contract i) (D.positive i) hb (D.nonneg i)).pos
  have hsum := D.term_trace hb
  refine ⟨B,hb,?_,?_,hB⟩
  · exact (le_add_of_nonneg_right (nonneg_iff_isPositive.mpr hsum.2.pos)).trans_eq hB
  · intro s
    exact (hsum.1.sum_le_tsum s (fun i _ => hterm i)).trans
      ((le_add_of_nonneg_left (nonneg_iff_isPositive.mpr ha.pos)).trans_eq hB)

end RowCutoffs16

end HighDimPolya.Quantitative
end
end
