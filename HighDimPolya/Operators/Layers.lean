/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Frame.Comparison
import Mathlib.Tactic

/-! # Inclusive spectral primitives and count layers -/

/-! ## Inclusive Primitive -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem primitive_indicator {h : ℝ → ℝ} (hi : Integrable h) {δ : ℝ} (hδ : 0<δ)
    (hz : ∀ y,y<δ → h y=0) (x : ℝ) :
    (∫ y,h y*(if y≤x then 1 else 0))=testPrimitive h x := by
  have he : (fun y => h y*(if y≤x then (1:ℝ) else 0))=(Iic x).indicator h := by
    ext y
    simp [Set.indicator]
  have h0 : (∫ y in Iic (0:ℝ),h y)=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    exact hz y (lt_of_le_of_lt hy hδ)
  rw [he,integral_indicator measurableSet_Iic,testPrimitive,
    ← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,h0,sub_zero]

theorem primitive_vanish {h : ℝ → ℝ} (hi : Integrable h) {δ : ℝ} (hδ : 0<δ)
    (hz : ∀ y,y<δ → h y=0) {x : ℝ} (hx : x<δ) :
    testPrimitive h x=0 := by
  rw [← primitive_indicator hi hδ hz]
  apply integral_eq_zero_of_ae
  filter_upwards with y
  split
  · rename_i hy
    rw [hz y (hy.trans_lt hx),zero_mul]
    rfl
  rw [mul_zero]
  rfl

section Compact
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (A : H →L[ℂ] H) (hc : IsCompactOperator A) (hA : IsSelfAdjoint A)

include hc hA
theorem compact_count_antitone {δ y : ℝ} (hδ : 0<δ) (hy : δ≤y) :
    compactInclusiveCount A y≤compactInclusiveCount A δ := by
  rw [compactInclusiveCount,compactInclusiveCount,Nat.card_coe_set_eq,Nat.card_coe_set_eq]
  exact ncard_le_ncard (fun _ hi => hy.trans hi) (compactEigenbasis_threshold_finite A hc hA hδ)

theorem compact_count_primitive {h : ℝ → ℝ} (hi : Integrable h) {δ : ℝ} (hδ : 0<δ)
    (hz : ∀ y,y<δ → h y=0) :
    Integrable (fun y => h y*(compactInclusiveCount A y:ℝ)) ∧
    (∫ y,h y*(compactInclusiveCount A y:ℝ))=
      ∑' i : CompactEigenIndex A,testPrimitive h i.1.re := by
  let S := (compactEigenbasis_threshold_finite A hc hA hδ).toFinset
  let B := fun i : CompactEigenIndex A => fun y : ℝ => h y * if y≤ i.1.re then (1:ℝ) else 0
  have hb (i) : Integrable (B i) := by
    have he : B i=(Iic i.1.re).indicator h := by ext y; simp [B,Set.indicator]
    rw [he]
    exact hi.indicator measurableSet_Iic
  have he : (fun y => h y*(compactInclusiveCount A y:ℝ))=fun y => ∑ i ∈ S,B i y := by
    funext y
    dsimp [B]
    rw [← Finset.mul_sum]
    rcases lt_or_ge y δ with hy|hy
    · rw [hz y hy,zero_mul,zero_mul]
    have ht := compactEigenbasis_threshold_finite A hc hA (hδ.trans_le hy)
    have hf : S.filter (fun i => y≤ i.1.re)=ht.toFinset := by
      ext i
      simp only [Finset.mem_filter,S,Set.Finite.mem_toFinset,mem_ofPred_eq]
      exact and_iff_right_of_imp hy.trans
    rw [compactInclusiveCount,Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card _ ht,
      ← hf,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hb i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hb i),tsum_eq_sum (s:=S)]
  · exact Finset.sum_congr rfl (fun i _ => primitive_indicator hi hδ hz i.1.re)
  intro i hi'
  apply primitive_vanish hi hδ hz
  exact lt_of_not_ge (fun h => hi' ((compactEigenbasis_threshold_finite A hc hA hδ).mem_toFinset.mpr h))

end Compact
end HighDimPolya

end
end

/-! The positive-part trace above a positive threshold as an integral of
inclusive counts. The relevant spectrum is finite even in infinite dimension. -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Module
open scoped Classical InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 190000
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {A : H →L[ℂ] H} {B : G →L[ℂ] G} {y : ℝ}

theorem compact_count_layer (hc : IsCompactOperator A) (hA : IsSelfAdjoint A) (hy : 0<y) :
    (∑' i : CompactEigenIndex A, max (i.1.re-y) 0) =
      ∫ x in Ioi y,(compactInclusiveCount A x:ℝ) := by
  let S := (compactEigenbasis_threshold_finite A hc hA hy).toFinset
  let g := fun i : CompactEigenIndex A => (Ioc y i.1.re).indicator (1 : ℝ → ℝ)
  have hi (i) : Integrable (g i) :=
    (integrableOn_const (measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  have he : (Ioi y).indicator (fun x => (compactInclusiveCount A x:ℝ)) =
      fun x => ∑ i ∈ S,g i x := by
    funext x
    by_cases hx : y<x
    · rw [indicator_of_mem (mem_Ioi.mpr hx)]
      have ht := compactEigenbasis_threshold_finite A hc hA (hy.trans hx)
      have hf : S.filter (fun i => x≤ i.1.re)=ht.toFinset := by
        ext i
        simp only [Finset.mem_filter,S,Set.Finite.mem_toFinset,mem_ofPred_eq]
        exact and_iff_right_of_imp hx.le.trans
      simp only [g,Set.indicator,mem_Ioc,hx,true_and,Pi.one_apply]
      rw [compactInclusiveCount,Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card _ ht,
        ← hf,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    · simp [g,Set.indicator,hx]
  rw [← integral_indicator measurableSet_Ioi,he,integral_finsetSum _ (fun i _ => hi i),
    tsum_eq_sum (s:=S)]
  · apply Finset.sum_congr rfl
    intro i _
    dsimp [g]
    rw [integral_indicator_one measurableSet_Ioc,Real.volume_real_Ioc]
  intro i hi'
  have hl : i.1.re < y := lt_of_not_ge
    (fun h => hi' ((compactEigenbasis_threshold_finite A hc hA hy).mem_toFinset.mpr h))
  exact max_eq_right (sub_nonpos.mpr hl.le)

theorem compact_count_isometry_le (hcA : IsCompactOperator A) (hA : IsSelfAdjoint A)
    (hcB : IsCompactOperator B) (hB : IsSelfAdjoint B) (hy : 0<y)
    (W : H →ₗᵢ[ℂ] G) (h : ∀ u, (⟪B (W u),W u⟫_ℂ).re = (⟪A u,u⟫_ℂ).re) :
    compactInclusiveCount A y ≤ compactInclusiveCount B y := by
  obtain ⟨V,hV,he,hq⟩ := exists_pairedCompactCountAbove_trial true A hcA hA hy
  let Y := V.map W.toLinearMap
  have hu : finrank ℂ V=finrank ℂ Y :=
    (Submodule.equivMapOfInjective W.toLinearMap W.injective V).finrank_eq
  have : FiniteDimensional ℂ Y := Module.Finite.map _ _
  change pairedCompactCountAbove true A y≤pairedCompactCountAbove true B y
  rw [← he,hu]
  apply finrank_le_pairedCompactCountAbove true B hcB hB hy Y
  rintro _ ⟨v,hv,rfl⟩ hn
  change y*‖W v‖^2 ≤ (⟪B (W v),W v⟫_ℂ).re
  rw [W.norm_map,h]
  exact hq v hv (by intro he; subst v; simp at hn)

end HighDimPolya

end
end
