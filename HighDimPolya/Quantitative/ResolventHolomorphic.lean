/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.ResolventSector
import Mathlib.Tactic

/-! # Holomorphic dependence of the relative resolvent trace on a multiplier

The fixed support of a multiplier path supplies two fixed Hilbert--Schmidt
factors. The remaining operators vary in operator norm. This also gives
joint continuity when the spectral parameter changes.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology Real ENNReal InnerProductSpace lp
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

section
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {ι κ : Type*} (U : H →ₗᵢ[ℂ] G) (W : H →L[ℂ] G)
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    (hW : hilbertSchmidtEnergy W b < ⊤)

/-- The identities obtained on cutting the Fourier inclusion down to
a fixed set that supports the entire holomorphic family. -/
def CutSupports (M : G →L[ℂ] G) : Prop :=
  M.comp W = M.comp U.toContinuousLinearMap ∧
    (adjoint W).comp M = (adjoint U.toContinuousLinearMap).comp M

private lemma cut_off_right {M : G →L[ℂ] G} (h : CutSupports U W M) :
    ((1 - U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)).comp M).comp W =
      compressionOffDiagonal U M := by
  rw [comp_assoc,h.1]
  apply ContinuousLinearMap.ext
  intro v
  simp only [comp_apply,sub_apply,one_apply_eq_self,compressionOffDiagonal]

private lemma cut_off_left {M : G →L[ℂ] G} (h : CutSupports U W M) :
    (adjoint W).comp (M.comp (1 - U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap))) =
      adjoint (compressionOffDiagonal U (adjoint M)) := by
  rw [← comp_assoc,h.2,compressionOffDiagonal_adjoint]
  apply ContinuousLinearMap.ext
  intro v
  simp only [comp_apply,sub_apply,one_apply_eq_self,map_sub]

private def fixedSupportTrace (p : (G →L[ℂ] G) × ℂ) : ℂ :=
  let C := resolvent (isometricCompression U p.1) p.2
  let R := resolvent p.1 p.2
  let N := 1 - U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)
  let X := hsOperatorColumns (adjoint W) c (by
    rw [hilbertSchmidtEnergy_adjoint W b c]
    exact hW)
  let Y := hsOperatorColumns W b hW
  (-hsRectangularTraceMap b c
    (hsColumnsLeftMap c C (hsColumnsRightMap c X (p.1.comp N)))
    (hsColumnsLeftMap b R (hsColumnsRightMap b (hsColumnsLeftMap b (N.comp p.1) Y) C)))

private theorem fixedSupportTrace_eq {M : G →L[ℂ] G} (h : CutSupports U W M)
    {z : ℂ} (hm : z ∈ resolventSet ℂ M)
    (hc : z ∈ resolventSet ℂ (isometricCompression U M)) :
    relativeCompressionResolventTrace U M b z = fixedSupportTrace U W b c hW (M,z) := by
  simp only [fixedSupportTrace,hsRectangularTraceMap_apply,hsRectangularTrace_eq,
    hsColumnsLeftMap_apply,hsColumnsRightMap_apply,columnOperator_leftAction,columnOperator_rightAction,
    columnOperator_hsOperatorColumns,cut_off_right U W h,cut_off_left U W h]
  unfold relativeCompressionResolventTrace
  rw [relativeCompressionResolvent_fixed_HS_factor U M hm hc]
  simp only [neg_apply,inner_neg_right,tsum_neg,comp_assoc]

private theorem resolvent_differentiable {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {A : E → F →L[ℂ] F} {z : E → ℂ} {x : E} (hA : DifferentiableAt ℂ A x)
    (hz : DifferentiableAt ℂ z x) (hr : z x ∈ resolventSet ℂ (A x)) :
    DifferentiableAt ℂ (fun p => resolvent (A p) (z p)) x := by
  have hp : DifferentiableAt ℂ (fun p => algebraMap ℂ (F →L[ℂ] F) (z p)) x := by
    simp only [Algebra.algebraMap_eq_smul_one]
    exact hz.smul (differentiableAt_const _)
  exact (hp.sub hA).inverse hr

private theorem fixedSupportTrace_differentiable {p : (G →L[ℂ] G) × ℂ}
    (hm : p.2 ∈ resolventSet ℂ p.1)
    (hc : p.2 ∈ resolventSet ℂ (isometricCompression U p.1)) :
    DifferentiableAt ℂ (fixedSupportTrace U W b c hW) p := by
  let N := 1 - U.toContinuousLinearMap.comp (adjoint U.toContinuousLinearMap)
  let X := hsOperatorColumns (adjoint W) c (by
    rw [hilbertSchmidtEnergy_adjoint W b c]
    exact hW)
  let Y := hsOperatorColumns W b hW
  have hM : DifferentiableAt ℂ Prod.fst p := differentiableAt_fst
  have hz : DifferentiableAt ℂ Prod.snd p := differentiableAt_snd
  have hA : DifferentiableAt ℂ (fun q => isometricCompression U q.1) p :=
    (isometricCompressionMap U).differentiableAt.comp p hM
  have hR := resolvent_differentiable hM hz hm
  have hC := resolvent_differentiable hA hz hc
  have hN : DifferentiableAt ℂ (fun _ => N) p := differentiableAt_const _
  have hx := ((hsColumnsLeftMap (G := H) c).differentiableAt.comp p hC).clm_apply
    ((hsColumnsRightMap c X).differentiableAt.comp p (hM.clm_comp hN))
  have hy₀ := ((hsColumnsLeftMap (G := G) b).differentiableAt.comp p
    (hN.clm_comp hM)).clm_apply (differentiableAt_const Y)
  have hy := ((hsColumnsLeftMap (G := G) b).differentiableAt.comp p hR).clm_apply
    (((hsColumnsRightMap b).differentiableAt.comp p hy₀).clm_apply hC)
  exact (((hsRectangularTraceMap b c).differentiableAt.comp p hx).clm_apply hy).neg


include c hW in
theorem relative_trace_continuousOn {X : Type*} [TopologicalSpace X] {S : Set X}
    {M : X → G →L[ℂ] G} {z : X → ℂ} (hM : ContinuousOn M S) (hz : ContinuousOn z S)
    (hcut : ∀ x ∈ S, CutSupports U W (M x))
    (hr : ∀ x ∈ S, z x ∈ resolventSet ℂ (M x) ∧
      z x ∈ resolventSet ℂ (isometricCompression U (M x))) :
    ContinuousOn (fun x => relativeCompressionResolventTrace U (M x) b (z x)) S := by
  let p := fun x => (M x,z x)
  have hp : ContinuousOn p S := hM.prodMk hz
  have hh : ContinuousOn (fixedSupportTrace U W b c hW ∘ p) S := by
    intro x hx
    exact (fixedSupportTrace_differentiable U W b c hW (p := p x) (hr x hx).1
      (hr x hx).2).continuousAt.comp_continuousWithinAt (hp x hx)
  exact hh.congr fun x hx => fixedSupportTrace_eq U W b c hW (hcut x hx) (hr x hx).1 (hr x hx).2

include c hW in
theorem relative_trace_differentiableAt {M : ℂ → G →L[ℂ] G} {z : ℂ → ℂ}
    {x : ℂ} (hM : DifferentiableAt ℂ M x) (hz : DifferentiableAt ℂ z x)
    (h : ∀ᶠ w in 𝓝 x, CutSupports U W (M w) ∧ z w ∈ resolventSet ℂ (M w) ∧
      z w ∈ resolventSet ℂ (isometricCompression U (M w))) :
    DifferentiableAt ℂ (fun w => relativeCompressionResolventTrace U (M w) b (z w)) x := by
  have hh := fixedSupportTrace_differentiable U W b c hW (p := (M x,z x))
    h.self_of_nhds.2.1 h.self_of_nhds.2.2
  have hd : DifferentiableAt ℂ (fun w => fixedSupportTrace U W b c hW (M w,z w)) x :=
    DifferentiableAt.comp (g := fixedSupportTrace U W b c hW) x hh (hM.prodMk hz)
  exact hd.congr_of_eventuallyEq
    (h.mono fun w hw => fixedSupportTrace_eq U W b c hW hw.1 hw.2.1 hw.2.2)

end

/-- The cut inclusion is Hilbert--Schmidt. It works simultaneously for
all essentially bounded multipliers supported in the same set. -/
theorem exists_fourier_cut {d : ℕ} {Ω S : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)]
    (hs : MeasurableSet Ω) (hS : MeasurableSet S) (hμ : angularFrequencyMeasure d S < ⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω)) :
    ∃ W : ComplexDomainL2 Ω →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d),
      hilbertSchmidtEnergy W b < ⊤ ∧
      ∀ Q : Lp ℂ ⊤ (angularFrequencyMeasure d),
      (∀ᵐ ξ ∂angularFrequencyMeasure d, ξ ∉ S → Q ξ = 0) →
      CutSupports (domainFourierIsometry hs) W (boundedMultiplier _ Q) := by
  let μ := angularFrequencyMeasure d
  let U := (domainFourierIsometry hs).toContinuousLinearMap
  let χ := S.indicator (fun _ => (1:ℂ))
  have hm (p : ℝ≥0∞) : MemLp χ p μ :=
    memLp_indicator_const p hS.nullMeasurableSet 1 (Or.inr hμ.ne)
  let P := (hm ⊤).toLp χ
  have hP : (P : Ambient d → ℂ) =ᵐ[μ] χ := (hm ⊤).coeFn_toLp
  let L := boundedMultiplier μ P
  have hL : adjoint L = L := by
    have hh : IsSelfAdjoint L := by
      apply boundedMultiplier_isSelfAdjoint_of_real
      filter_upwards [hP] with ξ hξ
      by_cases hx : ξ ∈ S <;> simp [Pi.star_apply,hξ,χ,hx]
    exact isSelfAdjoint_iff'.mp hh
  refine ⟨L.comp U, boundedDomainFourier_energy_lt_top hs P
    (MemLp.ae_eq hP.symm (hm 2)) b,?_⟩
  intro Q hQ
  let M := boundedMultiplier μ Q
  have hr : M.comp L = M := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [boundedMultiplier_coeFn μ Q (L v), boundedMultiplier_coeFn μ Q v,
      boundedMultiplier_coeFn μ P v,hP,hQ] with ξ h1 h2 h3 hp hq
    change boundedMultiplier μ Q (L v) ξ = boundedMultiplier μ Q v ξ
    rw [h1,h2,show L v ξ = _ from h3,hp]
    by_cases hx : ξ ∈ S
    · simp [χ,hx]
    · simp [hq hx]
  have hl : L.comp M = M := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [boundedMultiplier_coeFn μ P (M v), boundedMultiplier_coeFn μ Q v,
      hP,hQ] with ξ h1 h2 hp hq
    change boundedMultiplier μ P (M v) ξ = M v ξ
    rw [h1,show M v ξ = _ from h2,hp]
    by_cases hx : ξ ∈ S
    · simp [χ,hx]
    · simp [hq hx]
  change M.comp (L.comp U) = M.comp U ∧ (adjoint (L.comp U)).comp M = (adjoint U).comp M
  rw [← comp_assoc,hr,adjoint_comp,hL,comp_assoc,hl]
  exact ⟨rfl,rfl⟩

end HighDimPolya.Quantitative
