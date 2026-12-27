/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.SquareLocalization

/-! # Localization of positive square roots by the coordinate cutoff -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {Ω : Set (Ambient d)}
open scoped ComplexConjugate SchwartzMap

open ContinuousLinearMap

variable {L m : ℕ} {h : ℝ} {a : Fin L → Fin d} {ρ : ℝ}
local notation "Rι" => AllRows16 d L
open scoped ComplexOrder

theorem squareRow16_positive (a : Fin L → Fin d) (k j : Fin L) (h : ℝ)
    (s : Square16 L m) (i : Rι) : (squareRow16 a k j h s i).IsPositive := by
  refine (isPositive_iff _).mpr ⟨isSelfAdjoint_iff_isSymmetric.mp
    (squareRow16_selfAdjoint a k j h s i),?_⟩
  intro x
  by_cases hi : i ∈ headRows16 d L
  · rw [L2.inner_def]
    apply integral_nonneg_of_ae
    filter_upwards [squareRow16_coe a k j h s hi x] with ξ hξ
    change 0 ≤ ⟪squareRow16 a k j h s i x ξ,x ξ⟫_ℂ
    rw [hξ,RCLike.inner_apply',map_mul,Complex.conj_ofReal]
    have hn := (squareCut16_mem a k j h s ξ).1
    rw [mul_assoc,mul_comm (conj _),Complex.mul_conj,← Complex.ofReal_mul]
    exact_mod_cast mul_nonneg hn (Complex.normSq_nonneg (x ξ))
  · simp [squareRow16,hi]

theorem squareK16_positive (a : Fin L → Fin d) (k j : Fin L) (h : ℝ) (s : Square16 L m) :
    (squareK16 a k j h s).IsPositive :=
  pairedFiniteBlockDiagonal_isPositive (spaces := PhysicalShiftBlockSpace (retainedRow16 a))
    _ (squareRow16_positive a k j h s)

section
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {K U V : G →L[ℂ] G}

lemma cutoff_sqrt16 (hk : K.IsPositive) (hu : U.IsPositive) (hku : U.comp K = K.comp U) :
    CFC.sqrt U * K = CFC.sqrt (U * K * K) := by
  have h : Commute (CFC.sqrt U) K := by
    rw [CFC.sqrt_eq_cfc]
    exact (show Commute U K from hku).cfc_nnreal NNReal.sqrt
  symm
  apply CFC.sqrt_unique _ (h.mul_nonneg (CFC.sqrt_nonneg U) (nonneg_iff_isPositive.mpr hk))
  rw [h.symm.mul_mul_mul_comm,CFC.sqrt_mul_sqrt_self _ (nonneg_iff_isPositive.mpr hu),mul_assoc]

theorem cutoff_intertwine16 (hk : K.IsPositive) (hu : U.IsPositive) (hv : V.IsPositive)
    (hku : U.comp K = K.comp U) (hvk : V.comp K = K.comp U) :
    (CFC.sqrt V).comp K = K.comp (CFC.sqrt U) := by
  have hkv : V.comp K = K.comp V := by
    have he := congrArg adjoint hvk
    rw [adjoint_comp,adjoint_comp,isSelfAdjoint_iff'.mp hk.isSelfAdjoint,
      isSelfAdjoint_iff'.mp hu.isSelfAdjoint,isSelfAdjoint_iff'.mp hv.isSelfAdjoint] at he
    exact hvk.trans (hku.symm.trans he.symm)
  have h : Commute (CFC.sqrt U) K := by
    rw [CFC.sqrt_eq_cfc]
    exact (show Commute U K from hku).cfc_nnreal NNReal.sqrt
  change CFC.sqrt V * K = K * CFC.sqrt U
  rw [← h.eq,cutoff_sqrt16 hk hv hkv,cutoff_sqrt16 hk hu hku,
    show V * K = U * K from hvk.trans hku.symm]

end
end HighDimPolya.Quantitative
end
end
