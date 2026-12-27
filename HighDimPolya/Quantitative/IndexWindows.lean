/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.SpectralBand
import Mathlib.Tactic

/-! # Spectral crossings outside a window about the threshold -/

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

theorem norm_of_quadratic16 (ha : IsSelfAdjoint A) {E : Submodule ℂ H}
    (hi : ∀ x ∈ E, A x ∈ E) (hd : 0 < δ)
    (hq : ∀ x ∈ E, |(⟪A x,x⟫_ℂ).re| ≤ δ * ‖x‖^2) {v : H} (hv : v ∈ E) :
    ‖A v‖ ≤ δ * ‖v‖ := by
  let x := (δ:ℂ) • v
  let y := A v
  have hx : x ∈ E := E.smul_mem _ hv
  have hy : y ∈ E := hi v hv
  have hxy : (⟪A x,y⟫_ℂ).re = δ * ‖y‖^2 := by
    unfold x
    rw [map_smul,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul]
    change δ * (⟪y,y⟫_ℂ).re = _
    rw [show (⟪y,y⟫_ℂ).re = ‖y‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) y]
  have hyx : (⟪A y,x⟫_ℂ).re = δ * ‖y‖^2 := by
    have he : ⟪A y,x⟫_ℂ = ⟪y,A x⟫_ℂ := ha.isSymmetric _ _
    rw [he,← inner_conj_symm,hxy.symm]; rfl
  have hu := (abs_le.mp (hq _ (E.add_mem hx hy))).2
  have hl := (abs_le.mp (hq _ (E.sub_mem hx hy))).1
  have h := parallelogram_law_with_norm ℂ x y
  simp only [map_add,map_sub,inner_add_left,inner_sub_left,inner_add_right,
    inner_sub_right,Complex.add_re,Complex.sub_re,hxy,hyx] at hu hl
  have hn : ‖y‖^2 ≤ ‖x‖^2 := by
    apply le_of_mul_le_mul_left _ hd
    linarith [congrArg (δ * ·) h]
  have hxy' := le_of_sq_le_sq hn (norm_nonneg _)
  simpa only [x,y,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd] using hxy'

def subCompression16 (E : Submodule ℂ H) [E.HasOrthogonalProjection] (B : H →L[ℂ] H) :=
  E.starProjection * B * E.starProjection

omit [CompleteSpace H] in
lemma subCompression16_apply {E : Submodule ℂ H} [E.HasOrthogonalProjection] {x : H}
    (hx : x ∈ E) : subCompression16 E B x = E.starProjection (B x) := by
  simp [subCompression16,Submodule.starProjection_eq_self_iff.mpr hx]

omit [CompleteSpace H] in
lemma subCompression16_form {E : Submodule ℂ H} [E.HasOrthogonalProjection] {x : H}
    (hx : x ∈ E) : ⟪subCompression16 E B x,x⟫_ℂ = ⟪B x,x⟫_ℂ := by
  rw [subCompression16_apply hx,E.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hx]

omit [CompleteSpace H] in
lemma projection16_compact (E : Submodule ℂ H) [FiniteDimensional ℂ E] :
    IsCompactOperator E.starProjection := by
  have hi : IsCompactOperator (id : E → E) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).mpr inferInstance
  exact (hi.comp_clm E.orthogonalProjectionOnto).clm_comp E.subtypeL

omit [CompleteSpace H] in
lemma subCompression16_compact (E : Submodule ℂ H) [E.HasOrthogonalProjection]
    (hb : IsCompactOperator B) : IsCompactOperator (subCompression16 E B) :=
  (hb.clm_comp E.starProjection).comp_clm E.starProjection

lemma subCompression16_self (E : Submodule ℂ H) [E.HasOrthogonalProjection]
    (hb : IsSelfAdjoint B) : IsSelfAdjoint (subCompression16 E B) :=
  hb.conjugate_self (E.starProjection_isSymmetric.isSelfAdjoint)

omit [CompleteSpace H] in
lemma form16_perturb (hd : ‖B-A‖ ≤ δ) (x : H) :
    |(⟪B x,x⟫_ℂ).re - (⟪A x,x⟫_ℂ).re| ≤ δ * ‖x‖^2 := by
  have h := (Complex.abs_re_le_norm ⟪(B-A) x,x⟫_ℂ).trans (norm_inner_le_norm _ _)
  rw [sub_apply,inner_sub_left,Complex.sub_re] at h
  apply h.trans
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((B-A).le_of_opNorm_le hd x) (norm_nonneg _)

/-- On a compressed crossing subspace the full unperturbed operator is
within 2δ of the identity, even when its global norm is much larger. -/
theorem crossing_norm16 (hd : 0 < δ) (hBA : ‖B-A‖ ≤ δ)
    {E : Submodule ℂ H} [E.HasOrthogonalProjection] (hi : ∀ x ∈ E, A x ∈ E)
    {C : H →L[ℂ] H} (hc : IsSelfAdjoint C) {V : Submodule ℂ H}
    (hv : V ≤ E) (hcv : ∀ x ∈ V, C x ∈ V)
    (hlo : ∀ x ∈ V, 1 * ‖x‖^2 ≤ (⟪C x,x⟫_ℂ).re)
    (hup : ∀ x ∈ V, (⟪C x,x⟫_ℂ).re ≤ ‖x‖^2 + δ * ‖x‖^2)
    (he : ∀ x ∈ E, ‖C x - x‖ = ‖E.starProjection (B x) - x‖)
    (x : H) (hx : x ∈ V) : ‖A x - x‖ ≤ 2*δ*‖x‖ := by
  have hq (y : H) (hy : y ∈ V) :
      |(⟪(C-1) y,y⟫_ℂ).re| ≤ δ * ‖y‖^2 := by
    rw [sub_apply,show (1 : H →L[ℂ] H) y = y from rfl,inner_sub_left,Complex.sub_re,
      show (⟪y,y⟫_ℂ).re = ‖y‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) y]
    exact le_trans (le_of_eq (abs_of_nonneg (by linarith [hlo y hy]))) (by linarith [hup y hy])
  have h₁ : ‖C x - x‖ ≤ δ * ‖x‖ := norm_of_quadratic16
    (hc.sub (IsSelfAdjoint.one _)) (fun y hy => V.sub_mem (hcv y hy) hy) hd hq hx
  rw [he x (hv hx)] at h₁
  have h₂ := (E.norm_starProjection_apply_le ((B-A) x)).trans ((B-A).le_of_opNorm_le hBA x)
  rw [sub_apply,map_sub,Submodule.starProjection_eq_self_iff.mpr (hi x (hv hx)),norm_sub_rev] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ (E.starProjection (B x)) _).trans
    ((add_le_add h₂ h₁).trans_eq (by ring))

end HighDimPolya.Quantitative
end
end
