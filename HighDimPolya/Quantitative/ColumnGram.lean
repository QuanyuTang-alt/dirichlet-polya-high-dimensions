/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.SignedLocal
public import HighDimPolya.Quantitative.PairTrace
import Mathlib.Tactic

/-! # The signed resolvent difference and the weighted column Gram matrix -/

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

def columnGram16 (V L : H →L[ℂ] H) :=
  (V * Ring.inverse L) * adjoint (V * Ring.inverse L)

lemma column16_rescale (P : PencilRoot B δ) (ha : IsSelfAdjoint A)
    {t : ℝ} (ht : 0 < t) :
    (Real.sqrt t:ℂ) • Ring.inverse (localColumn16 P A t) = Ring.inverse (graphMap16 P A) := by
  have h := Ring.inverse_mul_cancel _ (localColumn16_unit P ha ht)
  rw [localColumn16,mul_smul_comm,← smul_mul_assoc] at h
  exact left_inv_eq_right_inv h (Ring.mul_inverse_cancel _ (graphMap_unit16 P ha))

theorem columnGram16_signed (P : PencilRoot (V*B*V) δ)
    (hS : IsSelfAdjoint S) (hV : IsSelfAdjoint V) (hB : IsSelfAdjoint B)
    (hm : ∀ σ : ℝ, |σ| = 1 → pencilPole16 σ δ ∈ resolventSet ℂ (rowPencil16 (V*V) S B σ))
    {t : ℝ} (ht : 0 < t) :
    ((2*I)*(t:ℂ)) • columnGram16 V (localColumn16 P (localPencil16 S V) t) =
      rowRes16 (V*V) S B (-1) δ - rowRes16 (V*V) S B 1 δ := by
  have ha : IsSelfAdjoint (1-V*S*V) :=
    (show IsSelfAdjoint (1 : H →L[ℂ] H) from star_one _).sub (hS.conjugate_self hV)
  rw [rowRes16_difference P hS hV hB hm,mul_smul]
  dsimp only [localPencil16,columnGram16]
  rw [adjoint_mul16,isSelfAdjoint_iff'.mp hV,← mul_assoc,mul_assoc V _ (adjoint _),
    ← column16_rescale P ha ht]
  change _ = (2*I) • (V * ((_ • _) * star ((_ : ℂ) • _)) * V)
  simp only [star_smul,show star (Real.sqrt t:ℂ) = (Real.sqrt t:ℂ) from conj_ofReal _,
    smul_mul_assoc,mul_smul_comm]
  rw [smul_smul (Real.sqrt t:ℂ),← ofReal_mul,← sq,Real.sq_sqrt ht.le]
  rfl


variable {ι κ : Type*} (b : HilbertBasis κ ℂ H)

theorem weightedBlock16_gram (L V : ι → H →L[ℂ] H) (R : ι → ι → H →L[ℂ] H)
    (i j : ι) (hi : IsSelfAdjoint (V i)) (hr : hilbertSchmidtEnergy (R i j) b < ⊤) :
    let W := weightedBlock16 L (liftedPieces16 V R) i j
    hilbertSchmidtEnergy W b < ⊤ ∧
      pairTrace16 b hr (columnGram16 (V i) (L i)) (columnGram16 (V j) (L j)) =
        ((hilbertSchmidtEnergy W b).toReal : ℂ) := by
  intro W
  let F := adjoint (V i * Ring.inverse (L i))
  let G := V j * Ring.inverse (L j)
  have he : W = F * R i j * G := by
    simp only [W,weightedBlock16,liftedPieces16,F,G,adjoint_mul16,isSelfAdjoint_iff'.mp hi,mul_assoc]
  rw [he]
  refine ⟨pairComposition16_finite b hr F G,?_⟩
  have ht := pairTrace16_gram b hr F G
  unfold F at ht
  rw [adjoint_adjoint] at ht
  exact ht

theorem pairTrace16_signed {R : H →L[ℂ] H} (hr : hilbertSchmidtEnergy R b < ⊤)
    (X Y : ℝ → H →L[ℂ] H) {t : ℝ}
    (hx : ((2*I)*(t:ℂ)) • A = X (-1) - X 1) (hy : ((2*I)*(t:ℂ)) • B = Y (-1) - Y 1) :
    let f := fun s r => pairTrace16 b hr (X s) (Y r)
    (-4 * (t:ℂ)^2) * pairTrace16 b hr A B =
      f (-1) (-1) - f (-1) 1 - (f 1 (-1) - f 1 1) := by
  intro f
  have h := congrArg₂ (fun u v => pairTrace16 b hr u v) hx hy
  simp only [map_smul,smul_apply,smul_eq_mul,map_sub,sub_apply] at h
  rw [← show (2*I*t)*(2*I*t) = -4*(t:ℂ)^2 by
    rw [← sq,mul_pow,mul_pow,I_sq];ring,mul_assoc]
  exact h.trans (sub_sub_sub_comm _ _ _ _)

end HighDimPolya.Quantitative
end
end
