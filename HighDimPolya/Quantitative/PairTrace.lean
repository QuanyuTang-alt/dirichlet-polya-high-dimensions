/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.PencilCost
import Mathlib.Tactic

/-! # The bounded bilinear trace for the two local resolvents -/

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

variable {κ : Type*} (b : HilbertBasis κ ℂ H) {R : H →L[ℂ] H}
  (hR : hilbertSchmidtEnergy R b < ⊤)
local notation "E" => H →L[ℂ] H

lemma pairComposition16_bound (R X Y : E) :
    hilbertSchmidtEnergy (X*R*Y) b ≤
      ENNReal.ofReal (‖X‖^2) * hilbertSchmidtEnergy R b * ENNReal.ofReal (‖Y‖^2) :=
  (hilbertSchmidtEnergy_comp_right (X*R) Y b b).trans
    (mul_le_mul' (hilbertSchmidtEnergy_comp_left X R b) le_rfl)

include hR in
lemma pairComposition16_finite (X Y : E) : hilbertSchmidtEnergy (X*R*Y) b < ⊤ :=
  (pairComposition16_bound b R X Y).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hR) ENNReal.ofReal_lt_top)

include hR in
lemma pairComposition16_summable (X Y : E) :
    Summable fun k => ⟪R (b k),(X*R*Y) (b k)⟫_ℂ := by
  refine ((hs_summable_columns R b hR).add
    (hs_summable_columns _ b (pairComposition16_finite b hR X Y))).of_norm_bounded ?_
  intro i
  exact (norm_inner_le_norm _ _).trans (by
    nlinarith [sq_nonneg (‖R (b i)‖ - ‖(X*R*Y) (b i)‖)])

include hR in
lemma pairComposition16_norm (X Y : E) :
    ‖hsProductTrace R (X*R*Y) b‖ ≤ (hilbertSchmidtEnergy R b).toReal * ‖X‖ * ‖Y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  refine (hsProductTrace_norm_sq_le R _ b hR (pairComposition16_finite b hR X Y)).trans ?_
  have h := ENNReal.toReal_mono
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hR)
      ENNReal.ofReal_lt_top).ne (pairComposition16_bound b R X Y)
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (sq_nonneg _)] at h
  exact (mul_le_mul_of_nonneg_left h ENNReal.toReal_nonneg).trans_eq (by ring)


def pairTrace16 : E →L[ℂ] E →L[ℂ] ℂ :=
  let f := LinearMap.mk₂ ℂ (fun X Y : E => hsProductTrace R (X*R*Y) b)
    (by
      intro X Z Y
      simp only [hsProductTrace,add_mul,add_apply,inner_add_right]
      exact (pairComposition16_summable b hR X Y).tsum_add (pairComposition16_summable b hR Z Y))
    (by
      intro c X Y
      simp only [hsProductTrace,smul_mul_assoc,smul_apply,inner_smul_right,smul_eq_mul,tsum_mul_left])
    (by
      intro X Y Z
      simp only [hsProductTrace,mul_add,add_apply,inner_add_right]
      exact (pairComposition16_summable b hR X Y).tsum_add (pairComposition16_summable b hR X Z))
    (by
      intro c X Y
      simp only [hsProductTrace,mul_smul_comm,smul_apply,inner_smul_right,smul_eq_mul,tsum_mul_left])
  f.mkContinuous₂ (hilbertSchmidtEnergy R b).toReal (pairComposition16_norm b hR)


theorem pairTrace16_apply (X Y : E) :
    pairTrace16 b hR X Y = hsProductTrace R (X*R*Y) b := rfl

omit [CompleteSpace H] in
lemma hsProductTrace16_self (R : E) (hr : hilbertSchmidtEnergy R b < ⊤) :
    hsProductTrace R R b = ((hilbertSchmidtEnergy R b).toReal : ℂ) := by
  rw [hsProductTrace,hilbertSchmidtEnergy_toReal_eq_tsum _ _ hr,Complex.ofReal_tsum]
  refine tsum_congr fun i => ?_
  rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

lemma adjoint_mul16 (X Y : E) : adjoint (X*Y) = adjoint Y * adjoint X := star_mul _ _

theorem pairTrace16_gram (F G : E) :
    pairTrace16 b hR (adjoint F * F) (G * adjoint G) =
      ((hilbertSchmidtEnergy (F*R*G) b).toReal : ℂ) := by
  let Z := F*R
  have hZ : hilbertSchmidtEnergy Z b < ⊤ :=
    (hilbertSchmidtEnergy_comp_left F R b).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hR)
  have hY : hilbertSchmidtEnergy (Z*(G*adjoint G)) b < ⊤ :=
    pairComposition16_finite b hR _ _
  have he : pairTrace16 b hR (adjoint F*F) (G*adjoint G) =
      hsProductTrace Z (Z*(G*adjoint G)) b := by
    rw [pairTrace16_apply,hsProductTrace,hsProductTrace]
    refine tsum_congr fun i => ?_
    rw [← adjoint_inner_right Z]
    rw [← adjoint_inner_right R]
    simp only [Z,adjoint_mul16,mul_assoc,← ContinuousLinearMap.comp_apply]
    rfl
  rw [he,hsProductTrace_adjoint _ _ b b hZ hY,← hsProductTrace16_self b _ (pairComposition16_finite b hR F G),
    hsProductTrace_adjoint (F*R*G) _ b b (pairComposition16_finite b hR F G)
      (pairComposition16_finite b hR F G)]
  simp only [Z,adjoint_mul16,adjoint_adjoint,hsProductTrace,mul_assoc]
  refine tsum_congr fun i => ?_
  exact (adjoint_inner_right G _ _).symm


end HighDimPolya.Quantitative
end
end
