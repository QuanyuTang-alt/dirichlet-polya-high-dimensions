/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.PairPolynomial
public import HighDimPolya.Quantitative.SectorResolvent
import Mathlib.Tactic

/-! # Holomorphic diagonal operators on the restricted frequency rows -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Set Filter MeasureTheory
open scoped Topology Real ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {d L : ℕ} {e : Fin L → Fin d} {k j : Fin L} {t h y l r σ : ℝ} {u : PlaneVelocity}
  {i : AllRows16 d L}

open ContinuousLinearMap
/-- Operator-norm continuity of the finite orthogonal direct sum. -/
def pairBlockMap16 {I : Type*} [Fintype I] (E : I → Type*) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] :
    (∀ i, E i →L[ℂ] E i) →L[ℂ] (PiLp 2 E →L[ℂ] PiLp 2 E) := by
  let A : (∀ i, E i →L[ℂ] E i) →ₗ[ℂ] (PiLp 2 E →L[ℂ] PiLp 2 E) :=
    { toFun := pairedFiniteBlockDiagonal
      map_add' := map_add (pairedFiniteBlockDiagonal (blocks := E))
      map_smul' := by
        intro c T
        apply ContinuousLinearMap.ext
        intro x
        apply PiLp.ext
        intro i
        rfl }
  refine LinearMap.mkContinuous (𝕜 := ℂ) (𝕜₂ := ℂ) (σ := RingHom.id ℂ)
    (E := ∀ i, E i →L[ℂ] E i) (F := PiLp 2 E →L[ℂ] PiLp 2 E) A 1 ?_
  intro T
  rw [one_mul]
  apply opNorm_le_bound _ (norm_nonneg _)
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (((T i).le_opNorm (x i)).trans
    (mul_le_mul_of_nonneg_right (norm_le_pi_norm T i) (norm_nonneg _))) 2

namespace PairLine16

local notation "H" => RestrictedRows16 (retainedRow16 e)
variable {P : PairLine16 e k j h u l r} {S : AllRows16 d L → Set (Ambient d)}
  {J : PlaneList L} {q : GridIndex16 d L}

lemma subbox (P : PairLine16 e k j h u l r) :
    Icc l r ×ℂ Icc 0 1 ⊆ directionBox16 :=
  fun _ hz => parameterBox_subset ⟨P.subunit hz.1,hz.2⟩

theorem Directed.extension (hs : P.Directed σ (gridZone16 e J q)) (hσ : |σ| = 1)
    (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d)) (hy : y ∈ levelRange d)
    (he : Function.Injective e) :
    ∃ V : ℂ → (H →L[ℂ] H), DifferentiableOn ℂ V directionBox16 ∧
      (∀ x : ℝ, ∀ hx : x ∈ Icc l r,
        let T := rotationData16 hd ht P.inner_nonneg he (P.param_mem x hx) hy
        V x = gridLocal16 e J T q * gridLocal16 e J T q) ∧
      ∀ z ∈ Icc l r ×ℂ Icc 0 1, RowSector16 (V z) σ (pairGamma16 L h z.im) pairKappa16 := by
  choose Q hQ hQ' using hs.quotient_extension hσ hd ht hy
    (fun i => (gridZone16_open e J q i).measurableSet)
  let E := PhysicalShiftBlockSpace (retainedRow16 e)
  let V := fun (z : ℂ) (i : AllRows16 d L) =>
    boundedMultiplier (localMeasure16 e i) (Q i z)
  have hdV : DifferentiableOn ℂ V directionBox16 := by
    apply differentiableOn_pi.mpr
    intro i z hz
    exact (boundedMultiplierComplexMap (localMeasure16 e i)).differentiableAt.comp_differentiableWithinAt
      z (hQ i z hz)
  refine ⟨fun z => pairedFiniteBlockDiagonal (blocks := E) (V z),?_,?_,?_⟩
  · intro z hz
    exact (pairBlockMap16 E).differentiableAt.comp_differentiableWithinAt z (hdV z hz)
  · intro x hx T
    have hx' : (x:ℂ) ∈ directionBox16 :=
      parameterBox_subset (parameterBox_real (P.subunit hx))
    apply ContinuousLinearMap.ext
    intro v
    apply PiLp.ext
    intro i
    rw [pairedFiniteBlockDiagonal_apply]
    apply Lp.ext
    filter_upwards [boundedMultiplier_coeFn _ (Q i x) (v i),
      gridLocal16_square_coe e J T q v i,hQ' i x hx'] with ξ h₀ h₁ h₂
    unfold V
    rw [h₀,h₁,h₂,P.quotient_real _ hd ht he hy i hx]
  · intro z hz
    have hγ : 0 ≤ pairGamma16 L h z.im :=
      mul_nonneg (mul_nonneg (pairSpeed16_pos (Fin.pos k) P.hmem.1).le hz.2.1) pairKappa16_pos.le
    apply RowSector16.diagonal (E := E) _ hσ hγ pairKappa16_pos
    intro i
    apply RowSector16.multiplier _ _ hσ hγ pairKappa16_pos
    filter_upwards [hQ' i z (P.subbox hz)] with ξ hξ
    rw [hξ]
    exact (hs.quotient_sector hσ hd ht he hy i hz ξ).2

end PairLine16
end HighDimPolya.Quantitative
