/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.Variation
import Mathlib.Tactic

/-! # Reducing subspaces for inclusive thresholds -/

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

/-- The high eigenspace includes the threshold, and every nonzero vector
in the orthogonal complement has a strictly smaller Rayleigh quotient. -/
theorem high_space16 (A : H →L[ℂ] H) (hc : IsCompactOperator A)
    (ha : IsSelfAdjoint A) (hs : 0 < a) :
    ∃ E : Submodule ℂ H, ∃ _ : FiniteDimensional ℂ E,
      finrank ℂ E = compactInclusiveCount A a ∧
      (∀ x ∈ E, A x ∈ E) ∧
      (∀ x ∈ E, a * ‖x‖^2 ≤ (⟪A x,x⟫_ℂ).re) ∧
      (∀ x ∈ Eᗮ, x ≠ 0 → (⟪A x,x⟫_ℂ).re < a * ‖x‖^2) ∧
      (∀ W : Submodule ℂ H, (∀ x, A x ∈ W) → E ≤ W) := by
  let S := {i : CompactEigenIndex A | a ≤ i.1.re}
  let : Fintype S := (compactEigenbasis_threshold_finite A hc ha hs).fintype
  let b := compactEigenbasis A hc ha
  let u : S → H := fun i => b i.val
  have ho : Orthonormal ℂ u := b.orthonormal.comp Subtype.val Subtype.val_injective
  let E := Submodule.span ℂ (Set.range u)
  let : FiniteDimensional ℂ E := FiniteDimensional.span_of_finite ℂ (Set.finite_range u)
  have hE (i : S) : u i ∈ E := Submodule.subset_span (Set.mem_range_self i)
  have he (i : S) : A (u i) = i.val.1 • u i := compactEigenbasis_eigen A hc ha i.val
  refine ⟨E,inferInstance,?_,?_,?_,?_,?_⟩
  · rw [compactInclusiveCount,Nat.card_eq_fintype_card]
    exact finrank_span_eq_card ho.linearIndependent
  · have h : E ≤ E.comap A.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change A (u i) ∈ E
      rw [he]
      exact E.smul_mem _ (hE i)
    exact fun _ hx => h hx
  · intro x hx
    have hzero (i : CompactEigenIndex A) (hi : i.1.re < a) : ⟪b i,x⟫_ℂ = 0 := by
      have h : E ≤ LinearMap.ker (innerSL ℂ (b i)).toLinearMap := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,rfl⟩
        change ⟪b i,b j.val⟫_ℂ = 0
        have hne : i ≠ j.val := by
          rintro rfl
          exact hi.not_ge j.property
        exact (orthonormal_iff_ite.mp b.orthonormal i j.val).trans (ite_eq_right hne)
      exact h hx
    have hs' := (compactEigenbasis_quadratic_hasSum A hc ha x).sub
      ((hasSum_norm_sq_inner b x).mul_left a)
    apply sub_nonneg.mp
    rw [← hs'.tsum_eq]
    apply tsum_nonneg
    intro i
    by_cases hi : a ≤ i.1.re
    · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hi (sq_nonneg _))
    change 0 ≤ i.1.re * ‖⟪b i,x⟫_ℂ‖^2 - a * ‖⟪b i,x⟫_ℂ‖^2
    simp [hzero i (not_le.mp hi)]
  · intro x hx hne
    exact compactEigenbasis_quadratic_lt_of_high_coeff_zero A hc ha a x hne
      (fun i hi => (E.mem_orthogonal x).mp hx _ (hE ⟨i,hi⟩))
  · intro W hw
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hi : i.val.1 ≠ 0 := by
      have h : a ≤ i.val.1.re := i.property
      intro h₀
      rw [h₀,Complex.zero_re] at h
      exact hs.not_ge h
    have h := hw (u i)
    rw [he] at h
    simpa [inv_smul_smul₀ hi] using W.smul_mem i.val.1⁻¹ h

omit [CompleteSpace H] in
/-- Imposing orthogonality to a finite-dimensional space costs at most
its dimension, even when H and the orthogonal complement are infinite. -/
lemma high_space16_inter (E F : Submodule ℂ H)
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] :
    ∃ W : Submodule ℂ H, ∃ _ : FiniteDimensional ℂ W,
      W ≤ E ∧ W ≤ Fᗮ ∧ finrank ℂ E ≤ finrank ℂ W + finrank ℂ F := by
  let T : E →ₗ[ℂ] F := F.orthogonalProjectionOnto.toLinearMap.comp E.subtype
  let W := (LinearMap.ker T).map E.subtype
  refine ⟨W,inferInstance,?_,?_,?_⟩
  · rintro x ⟨y,_,rfl⟩
    exact y.property
  · rintro x ⟨y,hy,rfl⟩
    exact Submodule.orthogonalProjectionOnto_eq_zero_iff.mp (show T y = 0 from hy)
  · unfold W
    rw [Submodule.finrank_map_subtype_eq,← T.finrank_range_add_finrank_ker,add_comm]
    exact Nat.add_le_add_left (LinearMap.range T).finrank_le _

lemma invariant_complement16 (ha : IsSelfAdjoint A) {E : Submodule ℂ H}
    (h : ∀ x ∈ E, A x ∈ E) : ∀ x ∈ Eᗮ, A x ∈ Eᗮ := by
  intro x hx
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro y hy
  exact (ha.isSymmetric y x).symm.trans (hx _ (h y hy))

end HighDimPolya.Quantitative
end
end
