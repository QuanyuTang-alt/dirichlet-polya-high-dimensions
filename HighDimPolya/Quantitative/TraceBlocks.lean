/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.TraceFixed
public import HighDimPolya.Pairing.Crossings
import Mathlib.Tactic

/-! # Positive diagonal majorants for compact operator matrices -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate Topology NNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I] {H : I → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]

def traceMatrixCost16 (w : I → ℝ) (D : PiLp 2 H →L[ℂ] PiLp 2 H) :=
  ∑ i, ∑ j, (w i + w j) * (extendedTraceNorm (pairedFiniteBlockEntry D i j)).toReal

def traceRowCost16 (D : PiLp 2 H →L[ℂ] PiLp 2 H) (i : I) :=
  ∑ j, (1/2:ℝ) * ((extendedTraceNorm (pairedFiniteBlockEntry D j i)).toReal +
    (extendedTraceNorm (pairedFiniteBlockEntry D i j)).toReal)

/-- Symmetrization removes any self-adjointness requirement. For a
self-adjoint matrix the two terms in each summand agree. -/
def traceMajorant16 (D : PiLp 2 H →L[ℂ] PiLp 2 H) (i : I) : H i →L[ℂ] H i :=
  ∑ j, (1/2:ℝ) • (traceAbs16 (pairedFiniteBlockEntry D j i) +
    traceAbs16 (adjoint (pairedFiniteBlockEntry D i j)))

theorem traceMajorant16_selfAdjoint {D : PiLp 2 H →L[ℂ] PiLp 2 H} (hd : IsSelfAdjoint D) (i : I) :
    traceMajorant16 D i = ∑ j, traceAbs16 (pairedFiniteBlockEntry D j i) := by
  apply Finset.sum_congr rfl
  intro j _
  rw [← pairedFiniteBlockEntry_adjoint,isSelfAdjoint_iff'.mp hd,
    ← two_smul ℝ,smul_smul]
  norm_num

theorem traceMajorant16_budget {D : PiLp 2 H →L[ℂ] PiLp 2 H}
    (ht : ∀ i j, extendedTraceNorm (pairedFiniteBlockEntry D i j) < ⊤)
    (i : I) : TraceBudget16 (traceMajorant16 D i) (traceRowCost16 D i) := by
  apply TraceBudget16.sum
  intro j
  have h : extendedTraceNorm (adjoint (pairedFiniteBlockEntry D i j)) < ⊤ := by
    rw [extendedTraceNorm_adjoint_eq]
    exact ht i j
  have h' := TraceBudget16.abs _ h
  rw [extendedTraceNorm_adjoint_eq] at h'
  exact ((TraceBudget16.abs _ (ht j i)).add h').smul (by norm_num)

omit [∀ i, CompleteSpace (H i)] in
theorem traceRowCost16_weighted (D : PiLp 2 H →L[ℂ] PiLp 2 H) (w : I → ℝ) :
    (∑ i, w i * traceRowCost16 D i) = traceMatrixCost16 w D / 2 := by
  unfold traceRowCost16 traceMatrixCost16
  simp only [Finset.mul_sum,add_mul,mul_add,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j =>
    w i * ((1/2:ℝ) * (extendedTraceNorm (pairedFiniteBlockEntry D j i)).toReal))]
  simp_rw [← mul_assoc, mul_comm _ (1/2:ℝ),mul_assoc]
  simp only [← Finset.mul_sum]
  ring

section Form
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def opForm16 (T : E →L[ℂ] E) (x : E) := (⟪T x,x⟫_ℂ).re

theorem opForm16_add (D F : E →L[ℂ] E) (x : E) :
    opForm16 (D + F) x = opForm16 D x + opForm16 F x := by
  simp only [opForm16,add_apply,inner_add_left,Complex.add_re]

theorem opForm16_smul (D : E →L[ℂ] E) (r : ℝ) (x : E) :
    opForm16 (r • D) x = r * opForm16 D x := by
  change (⟪r • D x,x⟫_ℂ).re = _
  rw [← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re]
  rfl

theorem opForm16_sum {κ : Type*} (a : Finset κ) (f : κ → E →L[ℂ] E) (x : E) :
    opForm16 (∑ j ∈ a, f j) x = ∑ j ∈ a, opForm16 (f j) x := by
  unfold opForm16
  rw [show (∑ j ∈ a, f j) x = ∑ j ∈ a, f j x from
    map_sum (ContinuousLinearMap.applyₗ E (RingHom.id ℂ) x) _ _,sum_inner,Complex.re_sum]

theorem opForm16_mono {D F : E →L[ℂ] E} (h : D ≤ F) (x : E) :
    opForm16 D x ≤ opForm16 F x := by
  have hp : 0 ≤ opForm16 (F-D) x := (ContinuousLinearMap.le_def.mp h).re_inner_nonneg_left x
  rw [opForm16,sub_apply,inner_sub_left,Complex.sub_re] at hp
  exact sub_nonneg.mp hp

end Form

omit [∀ i, CompleteSpace (H i)] in
theorem opForm16_block (M : ∀ i, H i →L[ℂ] H i) (x : PiLp 2 H) :
    opForm16 (pairedFiniteBlockDiagonal M) x = ∑ i, opForm16 (M i) (x i) := by
  simp only [opForm16,PiLp.inner_apply,Complex.re_sum,pairedFiniteBlockDiagonal_apply]

theorem traceMajorant16_dom (D : PiLp 2 H →L[ℂ] PiLp 2 H) (x : PiLp 2 H) :
    |opForm16 D x| ≤ ∑ i, opForm16 (traceMajorant16 D i) (x i) := by
  let a := fun i j => opForm16 (traceAbs16 (pairedFiniteBlockEntry D i j)) (x j)
  let b := fun i j => opForm16 (traceAbs16 (adjoint (pairedFiniteBlockEntry D i j))) (x i)
  have h (i j : I) :
      |(⟪pairedFiniteBlockEntry D i j (x j),x i⟫_ℂ).re| ≤
        (1/2:ℝ)*a i j + (1/2:ℝ)*b i j := by
    have ha : 0 ≤ a i j := (traceAbs16_positive _).re_inner_nonneg_left _
    have hb : 0 ≤ b i j := (traceAbs16_positive _).re_inner_nonneg_left _
    refine (Complex.abs_re_le_norm _).trans ((traceAbs16_cross _ _ _).trans ?_)
    change Real.sqrt (a i j) * Real.sqrt (b i j) ≤ _
    nlinarith [sq_nonneg (Real.sqrt (a i j)-Real.sqrt (b i j)),Real.sq_sqrt ha,Real.sq_sqrt hb]
  have hdiag : opForm16 D x =
      ∑ i, ∑ j, (⟪pairedFiniteBlockEntry D i j (x j),x i⟫_ℂ).re := by
    rw [opForm16,PiLp.inner_apply,Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [pairedFiniteBlock_apply_eq_sum_entries,sum_inner,Complex.re_sum]
  rw [hdiag]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h i j))).trans_eq ?_
  simp only [traceMajorant16,opForm16_sum,opForm16_smul,opForm16_add,mul_add,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => (1/2:ℝ) * a i j)]

variable {ι : Type*}

def traceBase16 (D F : PiLp 2 H →L[ℂ] PiLp 2 H) (a : ℝ) (i : I) : H i →L[ℂ] H i :=
  traceMajorant16 D i + (2/a) • traceMajorant16 F i

structure CommonMajorant16 (D F : PiLp 2 H →L[ℂ] PiLp 2 H) (a : ℝ)
    (w : I → ℝ) (P : ∀ i, RowCutoffs16 (H i) ι)
    (B : ∀ i, H i →L[ℂ] H i) : Prop where
  positive : ∀ i, (B i).IsPositive
  finite : ∀ i, extendedTraceNorm (B i) < ⊤
  dominates : ∀ x, |opForm16 D x| ≤ opForm16 (pairedFiniteBlockDiagonal B) x
  small : ∀ x, |opForm16 F x| ≤ a/2 * opForm16 (pairedFiniteBlockDiagonal B) x
  budget : ∀ i, ∀ s : Finset ι, (∑ j ∈ s, (P i).term (B i) j) ≤ B i
  fixed : ∀ i, (P i).step (traceBase16 D F a i) (B i) = B i
  trace : (∑ i, w i * (extendedTraceNorm (B i)).toReal) ≤
    traceMatrixCost16 w D + (2/a) * traceMatrixCost16 w F +
      4 * ∑ i, w i * (P i).cost

theorem exists_commonMajorant16 {D F : PiLp 2 H →L[ℂ] PiLp 2 H}
    (hd : ∀ i j, extendedTraceNorm (pairedFiniteBlockEntry D i j) < ⊤)
    (hf : ∀ i j, extendedTraceNorm (pairedFiniteBlockEntry F i j) < ⊤)
    {a : ℝ} (ha : 0 < a) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (P : ∀ i, RowCutoffs16 (H i) ι) :
    ∃ B : ∀ i, H i →L[ℂ] H i, CommonMajorant16 D F a w P B := by
  have hbase (i : I) : TraceBudget16 (traceBase16 D F a i)
      (traceRowCost16 D i + (2/a) * traceRowCost16 F i) :=
    (traceMajorant16_budget hd i).add ((traceMajorant16_budget hf i).smul (by positivity))
  choose B hb hle hbgt hfix using fun i => (P i).exists_majorant (hbase i)
  refine ⟨B,fun i => (hb i).pos,fun i => (hb i).finite,?_,?_,hbgt,hfix,?_⟩
  · intro x
    rw [opForm16_block]
    refine (traceMajorant16_dom D x).trans (Finset.sum_le_sum fun i _ => opForm16_mono
      (le_trans ?_ (hle i)) (x i))
    exact le_add_of_nonneg_right (nonneg_iff_isPositive.mpr
      ((traceMajorant16_budget hf i).smul (show 0 ≤ 2/a by positivity)).pos)
  · intro x
    rw [opForm16_block,Finset.mul_sum]
    refine (traceMajorant16_dom F x).trans (Finset.sum_le_sum fun i _ => ?_)
    have h := opForm16_mono ((le_add_of_nonneg_left
      (nonneg_iff_isPositive.mpr (traceMajorant16_budget hd i).pos)).trans (hle i)) (x i)
    rw [opForm16_smul] at h
    have hg := mul_le_mul_of_nonneg_left h (show 0 ≤ a/2 by positivity)
    rwa [← mul_assoc,show a/2*(2/a) = 1 by field_simp,one_mul] at hg
  · refine (Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (hb i).real_le (hw i))).trans_eq ?_
    have h (i : I) :
        w i * (2 * (traceRowCost16 D i + (2/a)*traceRowCost16 F i) + 4*(P i).cost) =
        (2*(w i*traceRowCost16 D i) + (4/a)*(w i*traceRowCost16 F i)) +
          4*(w i*(P i).cost) := by ring
    simp only [h,Finset.sum_add_distrib,← Finset.mul_sum,traceRowCost16_weighted]
    ring

end HighDimPolya.Quantitative
end
end
