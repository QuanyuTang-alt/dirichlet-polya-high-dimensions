/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.GraphEnergy
import Mathlib.Tactic

/-! # A Hilbert–Schmidt bound from two weighted column estimates -/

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

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable {ι κ β : Type*}

omit [CompleteSpace H] in
lemma inner_sum16 (s : Finset ι) (u v : ι → H) :
    ‖∑ i ∈ s, ⟪u i,v i⟫_ℂ‖^2 ≤ (∑ i ∈ s, ‖u i‖^2) * ∑ i ∈ s, ‖v i‖^2 := by
  have h := (norm_sum_le s (fun i => ⟪u i,v i⟫_ℂ)).trans
    (Finset.sum_le_sum fun i _ => norm_inner_le_norm _ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => ‖u i‖) (fun i => ‖v i‖))

lemma column_adjoint16 (s : Finset ι) (Y : ι → H →L[ℂ] G)
    (hy : ∀ x, ∑ i ∈ s, ‖Y i x‖^2 ≤ 10 * ‖x‖^2) (g : ι → G) :
    ‖∑ i ∈ s, adjoint (Y i) (g i)‖^2 ≤ 10 * ∑ i ∈ s, ‖g i‖^2 := by
  let x := ∑ i ∈ s, adjoint (Y i) (g i)
  by_cases hx : x = 0
  · change ‖x‖^2 ≤ _
    rw [hx,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  have h := (inner_sum16 s g (fun i => Y i x)).trans
    (mul_le_mul_of_nonneg_left (hy x) (by positivity))
  have h₁ : ∑ i ∈ s, ⟪g i,Y i x⟫_ℂ = ⟪x,x⟫_ℂ := by
    simp_rw [← adjoint_inner_left,← sum_inner]
    rfl
  rw [h₁,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at h
  apply le_of_mul_le_mul_right _ (show 0 < ‖x‖^2 by positivity)
  change ‖x‖^2 * ‖x‖^2 ≤ _
  linarith only [h]

theorem row_energy16 [Fintype β] (b : OrthonormalBasis β ℂ H) (u : HilbertBasis κ ℂ G)
    (s : Finset ι) (Y : ι → H →L[ℂ] G) (hy : ∀ x, ∑ i ∈ s, ‖Y i x‖^2 ≤ 10 * ‖x‖^2)
    (R : ι → G →L[ℂ] G) (w : ι → ℝ)
    (hr : ∀ i ∈ s, HasSum (fun k => ‖adjoint (R i) (u k)‖^2) (w i)) :
    ∑ l, ‖∑ i ∈ s, R i (Y i (b l))‖^2 ≤ 10 * ∑ i ∈ s, w i := by
  have hl := hasSum_sum (s := Finset.univ)
    (fun l _ => hasSum_norm_sq_inner u (∑ i ∈ s, R i (Y i (b l))))
  apply hasSum_le _ hl ((hasSum_sum hr).mul_left 10)
  intro k
  have he (l) : ⟪u k,∑ i ∈ s, R i (Y i (b l))⟫_ℂ =
      ⟪∑ i ∈ s, adjoint (Y i) (adjoint (R i) (u k)),b l⟫_ℂ := by
    simp only [inner_sum,sum_inner,adjoint_inner_left]
  simp only [he,b.sum_sq_norm_inner_left]
  exact column_adjoint16 s Y hy (fun i => adjoint (R i) (u k))

def blockDiagonal16 (s : Finset ι) (Y : ι → H →L[ℂ] G) (R : ι → ι → G →L[ℂ] G)
    (x : H) : ℂ := ∑ i ∈ s, ⟪∑ j ∈ s, R i j (Y j x),Y i x⟫_ℂ

theorem block_energy16 [Fintype β] (b : OrthonormalBasis β ℂ H) (u : HilbertBasis κ ℂ G)
    (s : Finset ι) (Y : ι → H →L[ℂ] G) (hy : ∀ x, ∑ i ∈ s, ‖Y i x‖^2 ≤ 10 * ‖x‖^2)
    (R : ι → ι → G →L[ℂ] G) (w : ι → ι → ℝ)
    (hr : ∀ i ∈ s, ∀ j ∈ s, HasSum (fun k => ‖adjoint (R i j) (u k)‖^2) (w i j)) :
    ∑ l, ‖blockDiagonal16 s Y R (b l)‖^2 ≤ 100 * ∑ i ∈ s, ∑ j ∈ s, w i j := by
  calc
    _ ≤ ∑ l, (∑ i ∈ s, ‖∑ j ∈ s, R i j (Y j (b l))‖^2) * 10 := by
      refine Finset.sum_le_sum fun l _ => ?_
      apply le_trans (inner_sum16 s (fun i => ∑ j ∈ s, R i j (Y j (b l))) (fun i => Y i (b l)))
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa using hy (b l)
    _ ≤ _ := by
      rw [← Finset.sum_mul,Finset.sum_comm]
      have h := Finset.sum_le_sum (s := s) (fun i hi => row_energy16 b u s Y hy (R i) (w i) (hr i hi))
      rw [← Finset.mul_sum] at h
      exact (mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 10)).trans_eq (by ring)

open scoped Topology

/-- The result passes to an infinite expansion through convergence of the
diagonal forms alone. The argument is independent of the number of cutoffs. -/
theorem block_rank16 [FiniteDimensional ℂ H] (u : HilbertBasis κ ℂ G)
    (Y : ι → H →L[ℂ] G) (hy : ∀ (s : Finset ι) x, ∑ i ∈ s, ‖Y i x‖^2 ≤ 10 * ‖x‖^2)
    (R : ι → ι → G →L[ℂ] G) (w : ι → ι → ℝ)
    (hr : ∀ i j, HasSum (fun k => ‖adjoint (R i j) (u k)‖^2) (w i j))
    {C : ℝ} (hw : ∀ s : Finset ι, ∑ i ∈ s, ∑ j ∈ s, w i j ≤ C)
    (f : H → ℂ) (ht : ∀ x, Tendsto (fun s => blockDiagonal16 s Y R x) atTop (𝓝 (f x)))
    (ha : 0 < a) (hf : ∀ x, a/2*‖x‖^2 ≤ |(f x).re|) :
    (finrank ℂ H : ℝ) ≤ 400 / a^2 * C := by
  let b := stdOrthonormalBasis ℂ H
  have hu := tendsto_finsetSum Finset.univ fun l _ => ((ht (b l)).norm.pow 2)
  have hb : (∑ l, ‖f (b l)‖^2) ≤ 100 * C :=
    le_of_tendsto hu (Eventually.of_forall fun s =>
      (block_energy16 b u s Y (hy s) R w (fun i _ j _ => hr i j)).trans
        (mul_le_mul_of_nonneg_left (hw s) (by norm_num)))
  have h₁ (l) : (a/2)^2 ≤ ‖f (b l)‖^2 := by
    apply pow_le_pow_left₀ (by positivity)
    simpa using (hf (b l)).trans (Complex.abs_re_le_norm _)
  have h₂ := (Finset.sum_le_sum (s := Finset.univ) fun l _ => h₁ l).trans hb
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h₂
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

end HighDimPolya.Quantitative
end
end
