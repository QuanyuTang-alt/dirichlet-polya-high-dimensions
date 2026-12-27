/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.PencilBound
public import HighDimPolya.Quantitative.SectorResolvent
import Mathlib.Tactic

/-! # Exact relation of the two signed local inverses to the graph factors -/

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


open Complex
open scoped ComplexConjugate

def signedPencil16 (S B V : H →L[ℂ] H) (σ δ : ℝ) :=
  1 - V*S*V + ((σ:ℂ)*I) • (δ • (1:H →L[ℂ] H) + V*B*V)

omit [CompleteSpace H] in
theorem signedPencil16_neg (S B V : H →L[ℂ] H) (δ : ℝ) :
    signedPencil16 S B V (-1) δ =
      1 - V*S*V - I • (δ • (1:H →L[ℂ] H) + V*B*V) := by
  simp [signedPencil16,sub_eq_add_neg,add_comm]

theorem signedPencil16_star (hS : IsSelfAdjoint S) (hB : IsSelfAdjoint B)
    (hV : IsSelfAdjoint V) (δ : ℝ) :
    signedPencil16 S B V 1 δ = star (signedPencil16 S B V (-1) δ) := by
  rw [signedPencil16_neg,star_sub,star_sub,star_one,star_smul,star_add,star_smul,
    star_one,star_trivial δ,Complex.star_def,conj_I,isSelfAdjoint_iff.mp (hS.conjugate_self hV),
    isSelfAdjoint_iff.mp (hB.conjugate_self hV)]
  simp [signedPencil16]
  abel

lemma signedPencil16_unit_neg (P : PencilRoot (V*B*V) δ)
    (hS : IsSelfAdjoint S) (hV : IsSelfAdjoint V) :
    IsUnit (signedPencil16 S B V (-1) δ) := by
  have ha : IsSelfAdjoint (1-V*S*V) :=
    (show IsSelfAdjoint (1 : H →L[ℂ] H) from star_one _).sub (hS.conjugate_self hV)
  have he : signedPencil16 S B V (-1) δ =
      (-I • (1:H →L[ℂ] H)) * (P.W * graphMap16 P (1-V*S*V)) := by
    have hsq : P.W * P.W = δ • (1:H →L[ℂ] H) + V*B*V := DFunLike.ext _ _ P.square
    rw [signedPencil16_neg,graphMap16,mul_add,hsq,mul_smul_comm,← mul_assoc,
      show P.W * P.Z = 1 from DFunLike.ext _ _ P.WZ,one_mul,
      smul_mul_assoc,one_mul,smul_add (-I),smul_smul,neg_mul,I_mul_I,neg_neg,one_smul,neg_smul]
    abel
  rw [he,← Algebra.algebraMap_eq_smul_one]
  exact ((isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr I_ne_zero)).map _).mul
    ((root_unit16 P).mul (graphMap_unit16 P ha))


omit [CompleteSpace H] in
lemma signedPencil16_apply (S B V : H →L[ℂ] H) (σ δ : ℝ) (w : H) :
    signedPencil16 S B V σ δ w =
      pencilPole16 σ δ • w - (V*S*V) w + ((σ:ℂ)*I) • (V*B*V) w := by
  simp only [signedPencil16,add_apply,sub_apply,smul_apply,one_apply_eq_self,
    pencilPole16,add_smul,one_smul,smul_add]
  rw [show (σ:ℂ)*δ*I = (σ:ℂ)*I*δ by ring,mul_smul _ (δ:ℂ),Complex.coe_smul]
  abel

omit [CompleteSpace H] in
lemma rowRes16_factored {σ : ℝ}
    (hu : IsUnit (signedPencil16 S B V σ δ))
    (hm : pencilPole16 σ δ ∈ resolventSet ℂ (rowPencil16 (V*V) S B σ)) :
    rowRes16 (V*V) S B σ δ = V * Ring.inverse (signedPencil16 S B V σ δ) * V := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨w,hw,he⟩ := (rowRes16_resolves hm x).lift (T := V) rfl
  have hq : signedPencil16 S B V σ δ w = V x := by
    rw [signedPencil16_apply,he]
    abel
  change _ = V (Ring.inverse (signedPencil16 S B V σ δ) (V x))
  rw [← hw,← hq]
  exact congrArg V (DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu) w).symm

theorem rowRes16_difference (P : PencilRoot (V*B*V) δ)
    (hS : IsSelfAdjoint S) (hV : IsSelfAdjoint V) (hB : IsSelfAdjoint B)
    (hm : ∀ σ : ℝ, |σ| = 1 → pencilPole16 σ δ ∈ resolventSet ℂ (rowPencil16 (V*V) S B σ)) :
    let L := Ring.inverse (graphMap16 P (1 - V*S*V))
    rowRes16 (V*V) S B (-1) δ - rowRes16 (V*V) S B 1 δ =
      (2*I) • (V * (L * adjoint L) * V) := by
  intro L
  have ha : IsSelfAdjoint (1-V*S*V) :=
    (show IsSelfAdjoint (1 : H →L[ℂ] H) from star_one _).sub (hS.conjugate_self hV)
  have hn := signedPencil16_unit_neg P hS hV
  have hp : IsUnit (signedPencil16 S B V 1 δ) := by
    rw [signedPencil16_star hS hB hV]; exact hn.star
  rw [rowRes16_factored hn (hm _ (by norm_num)),rowRes16_factored hp (hm _ (by norm_num)),
    signedPencil16_star hS hB hV,Ring.inverse_star,signedPencil16_neg,
    ← sub_mul,← mul_sub]
  have h := localResolvent16_imag P ha
  unfold localResolvent16 at h
  rw [h,mul_smul_comm,smul_mul_assoc]
  rfl

end HighDimPolya.Quantitative
end
end
