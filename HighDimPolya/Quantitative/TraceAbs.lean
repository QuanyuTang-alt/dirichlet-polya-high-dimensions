/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Resolvent.Trace
public import HighDimPolya.Pairing.Boundary
import Mathlib.Tactic

/-! # Polar decomposition and the extended trace norm -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def traceAbs16 (T : H →L[ℂ] G) := CFC.sqrt ((adjoint T).comp T)

theorem traceAbs16_positive (T : H →L[ℂ] G) : (traceAbs16 T).IsPositive :=
  nonneg_iff_isPositive.mp (CFC.sqrt_nonneg _)

theorem traceAbs16_square (T : H →L[ℂ] G) :
    (traceAbs16 T).comp (traceAbs16 T) = (adjoint T).comp T :=
  CFC.sqrt_mul_sqrt_self _ (nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self T))

theorem traceAbs16_norm (T : H →L[ℂ] G) (x : H) : ‖T x‖ = ‖traceAbs16 T x‖ := by
  have h := congrArg (fun A : H →L[ℂ] H => (⟪A x,x⟫_ℂ).re) (traceAbs16_square T)
  simp only [comp_apply] at h
  have ha := isSelfAdjoint_iff_isSymmetric.mp (traceAbs16_positive T).isSelfAdjoint
  have he : ⟪traceAbs16 T (traceAbs16 T x),x⟫_ℂ = ⟪traceAbs16 T x,traceAbs16 T x⟫_ℂ := ha _ _
  rw [he,adjoint_inner_left,← RCLike.re_eq_complex_re,
    inner_self_eq_norm_sq,inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.symm

theorem traceAbs16_polar (T : H →L[ℂ] G) :
    ∃ U : H →L[ℂ] G, U.comp (traceAbs16 T) = T ∧ (adjoint U).comp T = traceAbs16 T := by
  let X := traceAbs16 T
  let R := X.toLinearMap.range
  let D := R.topologicalClosure
  let e := (Submodule.inclusion R.le_topologicalClosure).comp X.toLinearMap.rangeRestrict
  have hR : DenseRange (Set.inclusion R.le_topologicalClosure) :=
    (denseRange_inclusion_iff _).mpr (by simp)
  have hd : DenseRange ⇑e :=
    hR.comp (Set.rangeFactorization_surjective (f := X.toLinearMap)).denseRange
      (continuous_inclusion _)
  have hn (x : H) : ‖T.toLinearMap x‖ = ‖e x‖ := traceAbs16_norm T x
  let V := T.toLinearMap.extendOfIsometry hd hn
  let I := D.subtypeL
  let U := V.toContinuousLinearMap.comp (adjoint I)
  have hV : (adjoint V.toContinuousLinearMap).comp V.toContinuousLinearMap = 1 :=
    (isometry_iff_adjoint_comp_self _).mp V.isometry
  have hI : (adjoint I).comp I = 1 :=
    (norm_map_iff_adjoint_comp_self _).mp (fun _ => rfl)
  have hVX (x : H) : V.toContinuousLinearMap (e x) = T x :=
    T.toLinearMap.extendOfIsometry_eq hd hn x
  refine ⟨U,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    change V.toContinuousLinearMap (adjoint I (I (e x))) = T x
    rw [← comp_apply (adjoint I),hI]
    exact hVX x
  · apply ContinuousLinearMap.ext
    intro x
    unfold U
    rw [adjoint_comp,adjoint_adjoint,comp_apply,comp_apply,← hVX,← comp_apply
      (adjoint V.toContinuousLinearMap),hV]
    rfl

theorem traceAbs16_adjoint (T U : H →L[ℂ] G)
    (h₁ : U.comp (traceAbs16 T) = T) (h₂ : (adjoint U).comp T = traceAbs16 T) :
    traceAbs16 (adjoint T) = U.comp ((traceAbs16 T).comp (adjoint U)) := by
  have h₃ := congrArg (adjoint (𝕜 := ℂ)) h₁
  rw [adjoint_comp,isSelfAdjoint_iff'.mp (traceAbs16_positive T).isSelfAdjoint] at h₃
  unfold traceAbs16
  apply CFC.sqrt_unique _ (nonneg_iff_isPositive.mpr ((traceAbs16_positive T).conj_adjoint U))
  rw [adjoint_adjoint]
  change (U.comp ((traceAbs16 T).comp (adjoint U))).comp
    (U.comp ((traceAbs16 T).comp (adjoint U))) = _
  rw [← comp_assoc U,h₁,comp_assoc,← comp_assoc (adjoint U),h₂,h₃]

theorem traceAbs16_cross (T : H →L[ℂ] G) (x : H) (y : G) :
    ‖⟪T x,y⟫_ℂ‖ ≤ Real.sqrt ((⟪traceAbs16 T x,x⟫_ℂ).re) *
      Real.sqrt ((⟪traceAbs16 (adjoint T) y,y⟫_ℂ).re) := by
  obtain ⟨U,h₁,h₂⟩ := traceAbs16_polar T
  let X := CFC.sqrt (traceAbs16 T)
  have ha : adjoint X = X :=
    isSelfAdjoint_iff'.mp (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg _)).isSelfAdjoint
  have hs : X.comp X = traceAbs16 T :=
    CFC.sqrt_mul_sqrt_self _ (nonneg_iff_isPositive.mpr (traceAbs16_positive T))
  have he (u v : H) : ⟪traceAbs16 T u,v⟫_ℂ = ⟪X u,X v⟫_ℂ := by
    rw [← adjoint_inner_left,ha,← comp_apply,hs]
  rw [traceAbs16_adjoint T U h₁ h₂,comp_apply,comp_apply,← adjoint_inner_right U,
    show T x = U (traceAbs16 T x) from DFunLike.congr_fun h₁.symm x,
    ← adjoint_inner_right,he,he,he,← RCLike.re_eq_complex_re,
    inner_self_eq_norm_sq,inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  exact norm_inner_le_norm _ _

omit [CompleteSpace H] [CompleteSpace G] in
theorem traceTest16 {κ : Type*} [Fintype κ] (T : H →L[ℂ] G) {u : κ → H} {v : κ → G}
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) :
    (∑ i, ENNReal.ofReal ‖⟪v i,T (u i)⟫_ℂ‖) ≤ extendedTraceNorm T := by
  let e := (Fintype.equivFin κ).symm
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _),← e.sum_comp]
  exact finite_orthonormal_trace_le T (hu.comp _ e.injective) (hv.comp _ e.injective)

theorem traceGram16_eq_energy (L : H →L[ℂ] G) {κ : Type*} (b : HilbertBasis κ ℂ H) :
    extendedTraceNorm ((adjoint L).comp L) = hilbertSchmidtEnergy L b := by
  apply le_antisymm
  · by_cases h : hilbertSchmidtEnergy L b = ⊤
    · rw [h]
      exact le_top
    let I := ContinuousLinearMap.id ℂ H
    let J := ContinuousLinearMap.id ℂ G
    have hj : ‖J‖ ≤ 1 := norm_id_le
    have hi : ‖I‖ ≤ 1 := norm_id_le
    refine (extendedTraceNorm_adjoint_sandwich_contraction L b J I (lt_of_le_of_ne le_top h) hi).trans ?_
    exact (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left ENNReal.toReal_nonneg hj)).trans_eq
      (ENNReal.ofReal_toReal h)
  · rw [hilbertSchmidtEnergy,tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    let u := fun i : s => b i
    have hu : Orthonormal ℂ u := b.orthonormal.comp _ Subtype.val_injective
    rw [← Finset.sum_attach]
    refine le_trans ?_ (traceTest16 ((adjoint L).comp L) hu hu)
    apply Finset.sum_le_sum
    intro i _
    apply ENNReal.ofReal_le_ofReal
    rw [comp_apply,adjoint_inner_right,inner_self_eq_norm_sq_to_K]
    simp [u]

theorem tracePositive16_eq_energy {T : H →L[ℂ] H} (h : T.IsPositive)
    {κ : Type*} (b : HilbertBasis κ ℂ H) :
    extendedTraceNorm T = hilbertSchmidtEnergy (CFC.sqrt T) b := by
  have hs : (CFC.sqrt T).comp (CFC.sqrt T) = T :=
    CFC.sqrt_mul_sqrt_self _ (nonneg_iff_isPositive.mpr h)
  have ha := isSelfAdjoint_iff'.mp (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)).isSelfAdjoint
  rw [← traceGram16_eq_energy,ha,hs]

theorem tracePositive16_eq_diagonal {T : H →L[ℂ] H} (h : T.IsPositive)
    {κ : Type*} (b : HilbertBasis κ ℂ H) :
    extendedTraceNorm T = positiveDiagonalTrace T b := by
  rw [tracePositive16_eq_energy h b,hilbertSchmidtEnergy,positiveDiagonalTrace]
  apply tsum_congr
  intro i
  have hs : (CFC.sqrt T).comp (CFC.sqrt T) = T :=
    CFC.sqrt_mul_sqrt_self _ (nonneg_iff_isPositive.mpr h)
  have ha := isSelfAdjoint_iff'.mp (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)).isSelfAdjoint
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← adjoint_inner_left,ha,← comp_apply,hs]
  rfl

theorem traceAbs16_compact (T : H →L[ℂ] G) (hc : IsCompactOperator T) :
    IsCompactOperator (traceAbs16 T) := by
  obtain ⟨U,_,h⟩ := traceAbs16_polar T
  rw [← h]
  exact hc.clm_comp (adjoint U)

theorem traceAbs16_trace_le (T : H →L[ℂ] G) (hc : IsCompactOperator T) :
    extendedTraceNorm (traceAbs16 T) ≤ extendedTraceNorm T := by
  classical
  let X := traceAbs16 T
  have hp := traceAbs16_positive T
  let b := compactEigenbasis X (traceAbs16_compact T hc) hp.isSelfAdjoint
  obtain ⟨U,h₁,h₂⟩ := traceAbs16_polar T
  rw [tracePositive16_eq_diagonal hp b, positiveDiagonalTrace,tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let S := s.filter (fun i => i.1 ≠ 0)
  have he (i : CompactEigenIndex X) : traceAbs16 T (b i) = i.1 • b i :=
    compactEigenbasis_eigen _ _ _ _
  have hU (i : S) : adjoint U (U (b i)) = b i := by
    have hi : i.val.1 ≠ 0 := (Finset.mem_filter.mp i.property).2
    apply smul_right_injective H hi
    change i.val.1 • adjoint U (U (b i)) = i.val.1 • b i
    rw [← map_smul,← map_smul,← he,← comp_apply U,h₁,← comp_apply,h₂,he]
  let u := fun i : S => b i
  have hu : Orthonormal ℂ u := b.orthonormal.comp _ Subtype.val_injective
  have hv : Orthonormal ℂ (fun i : S => U (b i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [← adjoint_inner_right,hU]
    exact orthonormal_iff_ite.mp hu _ _
  have hsum : ∀ i ∈ s, i ∉ S → ENNReal.ofReal ((⟪traceAbs16 T (b i), b i⟫_ℂ).re) = 0 := by
    intro i hi hn
    have hz : i.1 = 0 := by simpa [S,hi] using hn
    rw [he,hz,zero_smul,inner_zero_left,Complex.zero_re,ENNReal.ofReal_zero]
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hsum,← Finset.sum_attach]
  refine le_trans ?_ (traceTest16 T hu hv)
  apply Finset.sum_le_sum
  intro i _
  apply ENNReal.ofReal_le_ofReal
  rw [← adjoint_inner_right U,← comp_apply,h₂,norm_inner_symm]
  exact Complex.re_le_norm _

end HighDimPolya.Quantitative
end
end
