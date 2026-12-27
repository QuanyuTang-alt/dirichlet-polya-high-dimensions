/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.GridRowTrace
public import HighDimPolya.Quantitative.GridRowIntegral
import Mathlib.Tactic

/-! # Single resolvent average of the linear window term -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate Topology NNReal
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false



variable {d L : ℕ} {e : Fin L → Fin d} {Ω : Set (Ambient d)}
  [IsFiniteMeasure (volume.restrict Ω)] {δ t y : ℝ}

namespace GridInstance16

variable (G : GridInstance16 e Ω)
  (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
  (hy : y ∈ levelRange d) (he : Function.Injective e)
  (Q : G.GridProbes δ) (hδ : 0 < δ)

theorem gridWindow16_eq_sum (z : Draw d) :
    G.gridWindow16 hd ht hy he hδ z = ∑ i, G.rowWindow16 hd ht hy he Q i z := by
  by_cases hz : ∀ j k, z j k ∈ Icc 0 1
  · simp only [gridWindow16,rowWindow16,dite_eq_left hz,gridWindowAt16]
    let T := gridDraw16 hd ht hy he hz
    have hp : (T.restrictedU (retainedRow16 e)).IsPositive :=
      (rotationData16_weight_positive hd ht (meanSix_mem (hz none)).1 he
        (fun j => meanSix_mem (hz (some j))) hy).1
    let U := fun i => boundedMultiplier _ (T.restrictedSymbol (retainedRow16 e) i)
    have hT : globalRoot16 e T * globalRoot16 e T =
        pairedFiniteBlockDiagonal (blocks := PhysicalShiftBlockSpace (retainedRow16 e)) U :=
      CFC.sqrt_mul_sqrt_self (T.restrictedU (retainedRow16 e)) (nonneg_iff_isPositive.mpr hp)
    have heq : G.S = pairedFiniteBlockDiagonal (blocks := PhysicalShiftBlockSpace (retainedRow16 e))
        (restrictedSRow16 G.P.pos e Ω) :=
      restrictedS16_eq_diagonal G.P.pos e G.P.hs G.P.hf
    rw [heq]
    let R := fun i => rowRes16 (U i) (restrictedSRow16 G.P.pos e Ω i) (G.B i) (width d) δ
    exact windowTrace16_blocks G.P.hρ hδ G.budgetB G.budgetS hT
      (globalRoot16_selfAdjoint e T) (G.gridRoot16 T hδ) Q R
      (fun i => rowRes16_resolves (G.gridRow_resolvent16_mem T hδ i))
  simp only [gridWindow16,rowWindow16,dite_eq_right hz,Finset.sum_const_zero]

include hδ in
theorem rowWindow16_integrable (i : AllRows16 d L) :
    Integrable (G.rowWindow16 hd ht hy he Q i) (drawLaw d) :=
  G.gridRow_integrable16 hd ht hy he hδ i (Q i).L

theorem gridWindow16_integrable :
    Integrable (G.gridWindow16 hd ht hy he hδ) (drawLaw d) := by
  obtain ⟨R⟩ := G.exists_gridProbes hδ
  rw [funext (G.gridWindow16_eq_sum hd ht hy he R hδ)]
  exact integrable_finsetSum _ fun i _ => G.rowWindow16_integrable hd ht hy he R hδ i


variable {K : ℝ} (hK : 0 ≤ K)
  (havg : ∀ {M : ℝ}, 0 ≤ M → ∀ {F : ℝ → ℂ}, VerticalTraceBound F M →
      ‖∫ v, (F (meanSix v)).im ∂blockLaw‖ ≤ K*M)
  (hL : 0 < L) (hLd : L ≤ d)
include hδ hK havg hL hLd

theorem rowWindow16_average (i : AllRows16 d L) :
    (∫ z, G.rowWindow16 hd ht hy he Q i z ∂drawLaw d) ≤
      K * (2880000000 * (L:ℝ)) * (rowCost16 i * G.rBudget i) +
      K * (2880000000 * (L:ℝ)) * (rowCost16 i * G.sBudget i) * δ := by
  obtain ⟨j,neg,m,hm,hline⟩ := singleLine16_exists hL hLd he i
  let _ : NeZero m := ⟨hm.ne'⟩
  have hF := G.rowWindow16_integrable hd ht hy he Q hδ i
  have hn := add_nonneg (G.budgetB i).nonneg (mul_nonneg hδ.le (G.budgetS i).nonneg)
  have hγ := singleRate16_pos G.P.pos hL i
  refine le_trans (le_abs_self _) ?_
  refine integral_draw_of_directedCell j m neg hF ?_
  filter_upwards [ae_draw_mem d] with z hz
  intro b
  obtain ⟨P,hp,hf⟩ := hline z hz b
  obtain ⟨F,hv,heq⟩ := G.rowWindow16_cell hd ht hy he Q hδ hL hz hp hf
  rw [integral_congr_ae heq,integral_neg,abs_neg,← Real.norm_eq_abs]
  exact (havg (mul_nonneg hn (inv_nonneg.mpr hγ.le)) hv).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (singleRate16_inv i) hn) hK).trans_eq
      (by ring))

theorem gridWindow16_average :
    (∫ z, G.gridWindow16 hd ht hy he hδ z ∂drawLaw d) ≤
      K * (2880000000 * (L:ℝ)) *
        (majorantCost16 * (1+(L:ℝ))^3 * scale d^11 * quantumHeatScale Ω) +
      (K * (2880000000 * (L:ℝ)) * ∑ i, rowCost16 i * G.sBudget i) * δ := by
  obtain ⟨R⟩ := G.exists_gridProbes hδ
  rw [funext (G.gridWindow16_eq_sum hd ht hy he R hδ),
    integral_finsetSum _ (fun i _ => G.rowWindow16_integrable hd ht hy he R hδ i)]
  refine (Finset.sum_le_sum fun i _ =>
    G.rowWindow16_average hd ht hy he R hδ hK havg hL hLd i).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (G.P.gridMajorant_trace G.J G.g G.hB)
    (by positivity)) le_rfl

end GridInstance16


/-- The linear term costs one power of the inverse directional speed.  The
regularization error is linear in δ, with a coefficient independent of δ. -/
theorem gridWindowEstimate16 : ∃ A : ℝ, 0 ≤ A ∧ GridWindowEstimate16 A 8 := by
  obtain ⟨K,hK,havg⟩ := verticalTraceBound_average
  have hp := majorantCost16_pos
  refine ⟨K * 2880000000 * majorantCost16 * 8,by positivity,?_⟩
  filter_upwards [retainedDim_bounds] with d hL
  intro hd Ω _ e he G t ht y hy
  let L := retainedDim d
  have hl : 0 < L := by unfold L;omega
  refine ⟨K * (2880000000 * (L:ℝ)) * ∑ i, rowCost16 i * G.sBudget i,
    Eventually.of_forall fun δ hδ => ⟨G.gridWindow16_integrable hd ht hy he hδ,?_⟩⟩
  refine (G.gridWindow16_average hd ht hy he hδ hK havg hl hL.2).trans (add_le_add ?_ le_rfl)
  have h₀ : 1 ≤ (d : ℝ) := by exact_mod_cast G.P.pos
  have h₁ : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  have hq := quantumHeatScale_pos G.P.pos G.P.hs G.P.hp G.P.hf
  calc
    _ ≤ K * (2880000000 * (L:ℝ)) *
        (majorantCost16 * (2*(L:ℝ))^3 * scale d^11 * quantumHeatScale Ω) := by
          have hΛ : 0 ≤ scale d := by unfold scale;positivity
          gcongr
          linarith
    _ = K * 2880000000 * majorantCost16 * 8 * (L:ℝ)^4 * scale d^11 * quantumHeatScale Ω := by
          ring
    _ ≤ K * 2880000000 * majorantCost16 * 8 * ((1+Real.log d)^2)^4 * scale d^11 *
        quantumHeatScale Ω := by
          have hΛ : 0 ≤ scale d := by unfold scale;positivity
          gcongr
          exact retainedDim_le h₀
    _ = _ := by rw [← pow_mul]

end HighDimPolya.Quantitative
end
end
