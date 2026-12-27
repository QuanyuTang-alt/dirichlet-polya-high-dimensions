/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.LocalGraph
import Mathlib.Tactic

/-! # Trace summability for the normalized compact pencil -/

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

variable {S T V K D : H →L[ℂ] H}


lemma TraceBudget16.eigen_summable {r : ℝ} (h : TraceBudget16 A r) :
    Summable (fun i : CompactEigenIndex A => i.1.re) := by
  let b := compactEigenbasis A h.compact h.pos.isSelfAdjoint
  have h₁ := h.finite
  rw [tracePositive16_eq_diagonal h.pos b,positiveDiagonalTrace] at h₁
  refine (ENNReal.summable_toReal h₁.ne).congr fun i => ?_
  rw [ENNReal.toReal_ofReal (show 0 ≤ (⟪A (b i),b i⟫_ℂ).re from h.pos.re_inner_nonneg_left _)]
  rw [show A (b i) = i.1 • b i from compactEigenbasis_eigen A _ _ i,
    inner_smul_left,inner_self_eq_norm_sq_to_K,b.orthonormal.norm_eq_one]
  simp

lemma TraceBudget16.weighted {r : ℝ} (h : TraceBudget16 A r) (hT : IsSelfAdjoint T) :
    TraceBudget16 (T*A*T) (r * ‖T‖^2) := by
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ H
  let X := CFC.sqrt A
  have hs : (adjoint X).comp X = A := by
    rw [isSelfAdjoint_iff'.mp (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A)).isSelfAdjoint]
    exact CFC.sqrt_mul_sqrt_self _ (nonneg_iff_isPositive.mpr h.pos)
  have he : (adjoint (X.comp T)).comp (X.comp T) = T*A*T := by
    rw [adjoint_comp,comp_assoc,← comp_assoc (adjoint X),hs,isSelfAdjoint_iff'.mp hT]
    rfl
  have hp := h.pos.adjoint_conj T
  rw [isSelfAdjoint_iff'.mp hT] at hp
  refine ⟨hp,mul_nonneg h.nonneg (sq_nonneg _),?_⟩
  rw [← he,traceGram16_eq_energy _ b,ENNReal.ofReal_mul h.nonneg]
  refine (hilbertSchmidtEnergy_comp_right X T b b).trans ?_
  unfold X
  rw [← tracePositive16_eq_energy h.pos b]
  exact mul_le_mul' h.trace le_rfl

lemma normalized16_summable (P : PencilRoot B δ) (hd : 0 < δ) {r s : ℝ}
    (ha : TraceBudget16 A r) (hb : TraceBudget16 B s) :
    Summable (fun i : CompactEigenIndex (normalized16 P A) => i.1.re) :=
  ((hb.add (ha.smul hd.le)).weighted P.Z_self).eigen_summable

end HighDimPolya.Quantitative
end
end
