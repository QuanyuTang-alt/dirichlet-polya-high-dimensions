/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.GraphEnergy
import Mathlib.Tactic

/-! # Local graph factorization and the imaginary part of the resolvent -/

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

open scoped ComplexOrder
open Complex

lemma imaginary_translate_unit16 (h : IsSelfAdjoint A) :
    IsUnit (1 + I • A) := by
  have hn : 0 ≤ A * A := by simpa only [show star A = A from h] using star_mul_self_nonneg A
  have he : (1+I • A) * (1-I • A) = 1 + A*A := by
    rw [add_mul,one_mul,mul_sub,mul_one,smul_mul_assoc,mul_smul_comm,smul_smul,I_mul_I,neg_one_smul]
    abel
  have hc : Commute (1+I • A) (1-I • A) := by
    show (1+I • A) * (1-I • A) = (1-I • A) * (1+I • A)
    generalize I • A = X
    noncomm_ring
  have hu := CStarAlgebra.isUnit_of_le 1 (le_add_of_nonneg_right hn)
  rw [← he,hc.isUnit_mul_iff] at hu
  exact hu.1

theorem root_unit16 (R : PencilRoot B δ) : IsUnit R.W :=
  ⟨⟨R.W,R.Z,DFunLike.ext _ _ R.WZ,DFunLike.ext _ _ R.ZW⟩,rfl⟩

lemma graphMap_unit16 (R : PencilRoot B δ) (ha : IsSelfAdjoint A) :
    IsUnit (graphMap16 R A) := by
  have h := imaginary_translate_unit16 (ha.conjugate_self R.Z_self)
  have he : graphMap16 R A = (1 + I • (R.Z * A * R.Z)) * R.W := by
    rw [graphMap16,add_mul,one_mul,smul_mul_assoc,mul_assoc,
      show R.Z * R.W = 1 from DFunLike.ext _ _ R.ZW,mul_one]
  rw [he]
  exact h.mul (root_unit16 R)

lemma graph_adj16 (R : PencilRoot B δ) (ha : IsSelfAdjoint A) :
    star (graphMap16 R A) = R.W - I • (A * R.Z) := by
  rw [graphMap16,star_add,star_smul,star_mul,show star R.Z = _ from R.Z_self,show star A = _ from ha,show star R.W = _ from R.self,
    Complex.star_def,conj_I,neg_smul,sub_eq_add_neg]

lemma graph_sym16 (R : PencilRoot B δ) (ha : IsSelfAdjoint A) :
    graphMap16 R A * R.Z + R.Z * star (graphMap16 R A) = 1+1 := by
  rw [graph_adj16 R ha,graphMap16,add_mul,mul_sub,
    show R.W * R.Z = 1 from DFunLike.ext _ _ R.WZ,
    show R.Z * R.W = 1 from DFunLike.ext _ _ R.ZW,
    smul_mul_assoc,mul_smul_comm,mul_assoc]
  abel

def localResolvent16 (B A : H →L[ℂ] H) (δ : ℝ) :=
  Ring.inverse (A - I • (δ • (1:H →L[ℂ] H) + B))

theorem localResolvent16_formula (R : PencilRoot B δ) (ha : IsSelfAdjoint A) :
    localResolvent16 B A δ = I • (Ring.inverse (graphMap16 R A) * R.Z) := by
  have h : A - I • (δ • (1:H →L[ℂ] H) + B) =
      (-I • (1 : H →L[ℂ] H)) * (R.W * graphMap16 R A) := by
    have hsq : R.W * R.W = δ • (1:H →L[ℂ] H) + B := DFunLike.ext _ _ R.square
    rw [graphMap16,mul_add,hsq,mul_smul_comm,← mul_assoc,
      show R.W * R.Z = 1 from DFunLike.ext _ _ R.WZ,one_mul,
      smul_mul_assoc,one_mul,smul_add (-I),smul_smul,neg_mul,I_mul_I,neg_neg,one_smul,neg_smul]
    abel
  have hi : IsUnit ((-I) • (1:H →L[ℂ] H)) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr I_ne_zero)).map _
  have hm : Ring.inverse ((-I) • (1:H →L[ℂ] H)) = I • (1:H →L[ℂ] H) := by
    have hl : (-I • (1:H →L[ℂ] H)) * (I • (1:H →L[ℂ] H)) = 1 := by
      rw [smul_mul_assoc,one_mul,smul_smul,neg_mul,I_mul_I,neg_neg,one_smul]
    exact (show Ring.inverse _ = _ from
      (mul_one (Ring.inverse ((-I) • (1:H →L[ℂ] H)))).symm.trans
        ((congrArg (Ring.inverse ((-I) • (1:H →L[ℂ] H)) * ·) hl.symm).trans
          (by rw [← mul_assoc,Ring.inverse_mul_cancel _ hi,one_mul])))
  have hw : Ring.inverse R.W = R.Z := by
    have h₁ := Ring.inverse_mul_cancel _ (root_unit16 R)
    have h₂ : R.W * R.Z = 1 := DFunLike.ext _ _ R.WZ
    exact left_inv_eq_right_inv h₁ h₂
  rw [localResolvent16,h,Ring.inverse_mul (Or.inl hi),
    Ring.inverse_mul (Or.inr (graphMap_unit16 R ha)),hw,hm,mul_smul_comm,mul_one]

/-- Exact imaginary-part factorization, without an unbounded inverse for
the multiplication weight. -/
theorem localResolvent16_imag (R : PencilRoot B δ) (ha : IsSelfAdjoint A) :
    localResolvent16 B A δ - star (localResolvent16 B A δ) =
      (2*I) • (Ring.inverse (graphMap16 R A) * star (Ring.inverse (graphMap16 R A))) := by
  let F := graphMap16 R A
  have hu : IsUnit F := graphMap_unit16 R ha
  have h₁ : Ring.inverse F * F = 1 := Ring.inverse_mul_cancel _ hu
  have h₂ : star F * star (Ring.inverse F) = 1 := by rw [← star_mul,h₁,star_one]
  have he := congrArg (fun C => Ring.inverse F * C * star (Ring.inverse F)) (graph_sym16 R ha)
  change Ring.inverse F * (F * R.Z + R.Z * star F) * star (Ring.inverse F) = _ at he
  rw [mul_add,mul_add,← mul_assoc,h₁,one_mul,add_mul] at he
  rw [localResolvent16_formula R ha,star_smul,star_mul,show star R.Z = _ from R.Z_self,
    Complex.star_def,conj_I,neg_smul,sub_neg_eq_add,← smul_add]
  change I • (Ring.inverse F * R.Z + R.Z * star (Ring.inverse F)) = _
  rw [mul_one,add_mul,mul_assoc (Ring.inverse F) _ (star (Ring.inverse F)),
    mul_assoc R.Z,h₂,mul_one] at he
  rw [add_comm,he,smul_add,two_mul,add_smul]

end HighDimPolya.Quantitative
end
end
