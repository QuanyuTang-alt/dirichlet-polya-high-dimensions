/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.TraceBlocks
import Mathlib.Tactic

/-! # Assembling rowwise cutoff budgets into a single majorant -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate Topology NNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {I ι : Type*} [Fintype I] {H : I → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]

theorem traceBudget16_diagonal {B : ∀ i, H i →L[ℂ] H i} {r : I → ℝ}
    (h : ∀ i, TraceBudget16 (B i) (r i)) :
    TraceBudget16 (pairedFiniteBlockDiagonal B) (∑ i, r i) := by
  let p := fun i => PiLp.proj 2 (𝕜 := ℂ) H i
  have hp (i : I) : ‖p i‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact PiLp.norm_apply_le v i
  have hsum : pairedFiniteBlockDiagonal B = ∑ i, (adjoint (p i)).comp ((B i).comp (p i)) := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [show (∑ i, (adjoint (p i)).comp ((B i).comp (p i))) x =
      ∑ i, (adjoint (p i)) (B i (p i x)) from
        map_sum (ContinuousLinearMap.applyₗ (PiLp 2 H) (RingHom.id ℂ) x) _ _,sum_inner,PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => (adjoint_inner_left (p i) y (B i (p i x))).symm
  rw [hsum]
  exact TraceBudget16.sum _ (fun i => (h i).sandwich (p i) (hp i))

theorem sigmaCost16 {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {r : ℕ → ℝ}
    (hr : ∀ n, 0 ≤ r n) (hs : Summable fun n => (Fintype.card (ι n):ℝ) * r n)
    {b : ℝ} (hb : (∑' n, (Fintype.card (ι n):ℝ) * r n) ≤ b) (s : Finset (Sigma ι)) :
    (∑ j ∈ s, r j.1) ≤ b := by
  have h : Summable fun j : Sigma ι => r j.1 := by
    apply (summable_sigma_of_nonneg (fun j => hr j.1)).mpr
    refine ⟨fun _ => Summable.of_finite,?_⟩
    simpa only [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using hs
  refine (h.sum_le_tsum s (fun j _ => hr j.1)).trans ?_
  rw [h.tsum_sigma]
  simpa only [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using hb

structure CutoffFamily16 (H : I → Type*) [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℂ (H i)] (ι : Type*) (w : I → ℝ) (r : ℝ) where
  K : ∀ i, ι → H i →L[ℂ] H i
  J : ∀ i, ι → H i →L[ℂ] H i
  τ : ι → ℝ
  contract : ∀ i j, ‖K i j‖ ≤ 1
  positive : ∀ i j, (J i j).IsPositive
  finite : ∀ i j, extendedTraceNorm (J i j) < ⊤
  nonneg : ∀ j, 0 ≤ τ j
  small : ∀ s : Finset ι, (∑ j ∈ s, τ j) ≤ 1/2
  cost : ∀ s : Finset ι, (∑ j ∈ s, τ j *
    ∑ i, w i * (extendedTraceNorm (J i j)).toReal) ≤ r

namespace CutoffFamily16

variable {w : I → ℝ} {r : ℝ} (P : CutoffFamily16 H ι w r) (hw : ∀ i, 1 ≤ w i)

def mass (i : I) (j : ι) := P.τ j * (extendedTraceNorm (P.J i j)).toReal

omit [∀ i, CompleteSpace (H i)] in
theorem mass_nonneg (i : I) (j : ι) : 0 ≤ P.mass i j :=
  mul_nonneg (P.nonneg j) ENNReal.toReal_nonneg

omit [∀ i, CompleteSpace (H i)] in
include hw in
theorem summable_mass (i : I) : Summable (P.mass i) := by
  have hp (j : ι) (k : I) : 0 ≤ w k * (extendedTraceNorm (P.J k j)).toReal :=
    mul_nonneg (zero_le_one.trans (hw k)) ENNReal.toReal_nonneg
  apply summable_of_sum_le (P.mass_nonneg i) (c := r)
  intro s
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (P.cost s)
  exact mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left ENNReal.toReal_nonneg (hw i)).trans
    (Finset.single_le_sum (fun k _ => hp j k) (Finset.mem_univ i))) (P.nonneg j)

def rows (i : I) : RowCutoffs16 (H i) ι where
  K := P.K i
  comm := P.J i
  τ := P.τ
  size j := (extendedTraceNorm (P.J i j)).toReal
  cost := ∑' j, P.mass i j
  contract := P.contract i
  positive j := TraceBudget16.of_trace (P.positive i j) (P.finite i j)
  nonneg := P.nonneg
  small := P.small
  bound s := (P.summable_mass hw i).sum_le_tsum s (fun j _ => P.mass_nonneg i j)

theorem rows_cost : (∑ i, w i * (P.rows hw i).cost) ≤ r := by
  have h (i : I) : Summable fun j => w i * P.mass i j := (P.summable_mass hw i).mul_left (w i)
  change (∑ i, w i * (∑' j, P.mass i j)) ≤ r
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun i _ => h i)]
  apply (summable_sum (fun i _ => h i)).tsum_le_of_sum_le
  intro s
  refine le_trans ?_ (P.cost s)
  exact le_of_eq (Finset.sum_congr rfl fun j _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _)

end CutoffFamily16

namespace CommonMajorant16

variable {D F : PiLp 2 H →L[ℂ] PiLp 2 H} {a : ℝ} {w : I → ℝ}
  {P : ∀ i, RowCutoffs16 (H i) ι} {B : ∀ i, H i →L[ℂ] H i}
  (h : CommonMajorant16 D F a w P B)
include h

theorem diagonal (hw : ∀ i, 1 ≤ w i) :
    TraceBudget16 (pairedFiniteBlockDiagonal B)
      (∑ i, w i * (extendedTraceNorm (B i)).toReal) :=
  (traceBudget16_diagonal fun i => TraceBudget16.of_trace (h.positive i) (h.finite i)).mono
    (Finset.sum_le_sum fun i _ => le_mul_of_one_le_left ENNReal.toReal_nonneg (hw i))

theorem form_budget (i : I) (s : Finset ι) (x : H i) :
    (∑ j ∈ s, (P i).τ j *
      (opForm16 (localMajorant16 ((P i).K j) ((P i).comm j) (B i)) ((P i).K j x) +
        opForm16 ((P i).comm j) x)) ≤ opForm16 (B i) x := by
  refine le_trans ?_ (opForm16_mono (h.budget i s) x)
  rw [opForm16_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [RowCutoffs16.term,budgetTerm16,opForm16_smul,opForm16_add]
  simp only [opForm16,comp_apply,adjoint_inner_left,le_refl]

theorem local_budget (i : I) (j : ι) :
    TraceBudget16 (localMajorant16 ((P i).K j) ((P i).comm j) (B i))
      ((extendedTraceNorm (B i)).toReal + (P i).size j) := by
  have hk : ‖adjoint ((P i).K j)‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact (P i).contract j
  have hb := (TraceBudget16.of_trace (h.positive i) (h.finite i)).sandwich _ hk
  rw [adjoint_adjoint] at hb
  exact hb.add ((P i).positive j)

end CommonMajorant16

end HighDimPolya.Quantitative
end
end
