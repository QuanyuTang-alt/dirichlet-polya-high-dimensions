/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.Normalization
import Mathlib.Tactic

/-! # Localized graph norms and the weighted column estimate -/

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
variable {A' B' : G →L[ℂ] G}

/-- Energy duality for the positive square root of a coercive form. -/
lemma pencil_dual16 (R : PencilRoot B δ) (x y : H) :
    ⟪x,y⟫_ℂ = ⟪R.Z x,R.W y⟫_ℂ := by rw [R.innerZ,R.ZW]

theorem local_graph16 (R : PencilRoot B δ) (P : PencilRoot B' δ)
    (K : H →L[ℂ] G) (x : H) {h : ℝ} (_hh : 0 ≤ h)
    (hl : ∀ y, ‖R.W (adjoint K y)‖ ≤ ‖P.W y‖)
    (he : ∀ y, ‖⟪A' (K x) - K (A x),y⟫_ℂ‖ ≤ Real.sqrt h * ‖P.W y‖) :
    ‖P.Z (A' (K x))‖ ≤ ‖R.Z (A x)‖ + Real.sqrt h := by
  have hq (y : G) : ‖⟪A' (K x),y⟫_ℂ‖ ≤ (‖R.Z (A x)‖ + Real.sqrt h)*‖P.W y‖ := by
    have hk : ‖⟪K (A x),y⟫_ℂ‖ ≤ ‖R.Z (A x)‖ * ‖P.W y‖ := by
      rw [← adjoint_inner_right,pencil_dual16 R]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hl y) (norm_nonneg _))
    rw [add_mul]
    have hu := he y
    rw [inner_sub_left,norm_sub_rev] at hu
    exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add hk hu)
  let v := P.Z (A' (K x))
  have h₁ := hq (P.Z v)
  rw [pencil_dual16 P,P.WZ] at h₁
  change ‖⟪v,v⟫_ℂ‖ ≤ (‖R.Z (A x)‖ + Real.sqrt h) * ‖v‖ at h₁
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),sq] at h₁
  by_cases hv : v = 0
  · change ‖v‖ ≤ _
    rw [hv,norm_zero]
    positivity
  exact le_of_mul_le_mul_right h₁ (norm_pos_iff.mpr hv)

def graphEnergy16 (R : PencilRoot B δ) (A : H →L[ℂ] H) (x : H) : ℝ :=
  ‖R.W x‖^2 + ‖R.Z (A x)‖^2

/-- It suffices to check finite partial sums. In each summand the first
term pays for the compressed regularizer and the second for the commutator. -/
theorem graph_budget16 {ι : Type*} (R : PencilRoot B δ) (A : H →L[ℂ] H)
    (B' A' : ι → G →L[ℂ] G) (P : ∀ i, PencilRoot (B' i) δ) (K : ι → H →L[ℂ] G)
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) (s : Finset ι) (hs : ∑ i ∈ s, t i ≤ 1)
    (x : H) (h : ι → ℝ) (hh : ∀ i, 0 ≤ h i)
    (hl : ∀ i y, ‖R.W (adjoint (K i) y)‖ ≤ ‖(P i).W y‖)
    (he : ∀ i y, ‖⟪A' i (K i x) - K i (A x),y⟫_ℂ‖ ≤ Real.sqrt (h i) * ‖(P i).W y‖)
    (hb : ∑ i ∈ s, t i * (‖(P i).W (K i x)‖^2 + h i) ≤ ‖R.W x‖^2) :
    ∑ i ∈ s, t i * graphEnergy16 (P i) (A' i) (K i x) ≤ 2 * graphEnergy16 R A x := by
  calc
    _ ≤ ∑ i ∈ s, (2 * (t i * (‖(P i).W (K i x)‖^2 + h i)) +
          2 * ‖R.Z (A x)‖^2 * t i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h₁ := local_graph16 R (P i) (K i) x (hh i) (hl i) (he i)
      have h₂ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
      have h₃ : graphEnergy16 (P i) (A' i) (K i x) ≤
          2 * (‖(P i).W (K i x)‖^2 + h i) + 2 * ‖R.Z (A x)‖^2 := by
        unfold graphEnergy16
        linarith [Real.sq_sqrt (hh i),sq_nonneg (‖R.Z (A x)‖ - Real.sqrt (h i)),
          sq_nonneg ‖(P i).W (K i x)‖]
      exact (mul_le_mul_of_nonneg_left h₃ (ht i)).trans_eq (by ring)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,graphEnergy16]
      linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg ‖R.Z (A x)‖)]

/-- The square root and the rescaled graph term form a complex column.
The cross term is zero by self-adjointness. -/
def graphMap16 (R : PencilRoot B δ) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  R.W + Complex.I • (R.Z * A)

theorem graphMap16_norm (R : PencilRoot B δ) (ha : IsSelfAdjoint A) (x : H) :
    ‖graphMap16 R A x‖^2 = graphEnergy16 R A x := by
  have hre : (⟪x,A x⟫_ℂ).im = 0 := by
    have h : starRingEnd ℂ ⟪x,A x⟫_ℂ = ⟪x,A x⟫_ℂ := (inner_conj_symm _ _).trans (ha.isSymmetric _ _)
    exact Complex.conj_eq_iff_im.mp h
  have h₀ : (⟪R.W x,Complex.I • R.Z (A x)⟫_ℂ).re = 0 := by
    rw [inner_smul_right,R.innerW,R.WZ,Complex.mul_re,hre]
    simp
  change ‖R.W x + Complex.I • R.Z (A x)‖^2 = _
  rw [norm_add_sq (𝕜 := ℂ),RCLike.re_eq_complex_re,h₀,norm_smul,Complex.norm_I,one_mul]
  unfold graphEnergy16
  ring

end HighDimPolya.Quantitative
end
end
