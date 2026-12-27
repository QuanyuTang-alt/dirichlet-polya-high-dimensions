/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.TraceAbs
import Mathlib.Tactic

/-! # Trace budgets for positive operators and their limits -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate Topology NNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

structure TraceBudget16 (T : H →L[ℂ] H) (r : ℝ) : Prop where
  pos : T.IsPositive
  nonneg : 0 ≤ r
  trace : extendedTraceNorm T ≤ ENNReal.ofReal r

namespace TraceBudget16

variable {T U : H →L[ℂ] H} {r s : ℝ}

theorem zero : TraceBudget16 (0 : H →L[ℂ] H) 0 :=
  ⟨nonneg_iff_isPositive.mp le_rfl,le_rfl,by rw [extendedTraceNorm_zero]; exact bot_le⟩

theorem mono (h : TraceBudget16 T r) (hrs : r ≤ s) : TraceBudget16 T s :=
  ⟨h.pos,h.nonneg.trans hrs,h.trace.trans (ENNReal.ofReal_le_ofReal hrs)⟩

theorem add (h : TraceBudget16 T r) (k : TraceBudget16 U s) : TraceBudget16 (T+U) (r+s) := by
  refine ⟨h.pos.add k.pos,add_nonneg h.nonneg k.nonneg,?_⟩
  rw [ENNReal.ofReal_add h.nonneg k.nonneg]
  exact (extendedTraceNorm_add_le _ _).trans (add_le_add h.trace k.trace)

variable [CompleteSpace H]

theorem smul (h : TraceBudget16 T r) (hs : 0 ≤ s) : TraceBudget16 (s • T) (s*r) := by
  refine ⟨nonneg_iff_isPositive.mp (smul_nonneg hs (nonneg_iff_isPositive.mpr h.pos)),
    mul_nonneg hs h.nonneg,?_⟩
  rw [ENNReal.ofReal_mul hs]
  apply (extendedTraceNorm_le_iff _ _).mpr
  intro n u hu v hv
  refine le_trans ?_ (mul_le_mul_right (finite_orthonormal_trace_le T hu hv |>.trans h.trace)
    (ENNReal.ofReal s))
  rw [← ENNReal.ofReal_mul hs,Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ => by
    change ‖⟪v i,s • T (u i)⟫_ℂ‖ ≤ _
    rw [← Complex.coe_smul,inner_smul_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs])

omit [CompleteSpace H] in
theorem sum {ι : Type*} (a : Finset ι) {f : ι → H →L[ℂ] H} {b : ι → ℝ}
    (h : ∀ i, TraceBudget16 (f i) (b i)) :
    TraceBudget16 (∑ i ∈ a, f i) (∑ i ∈ a, b i) := by
  classical
  induction a using Finset.induction_on with
  | empty => simpa using (zero (H := H))
  | insert i a hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

omit [CompleteSpace H] in
theorem norm_le (h : TraceBudget16 T r) : ‖T‖ ≤ r := by
  apply opNorm_le_of_unit_norm h.nonneg
  intro x hx
  by_cases hz : T x = 0
  · rw [hz,norm_zero]
    exact h.nonneg
  let y := (↑‖T x‖:ℂ)⁻¹ • T x
  have hy : ‖y‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hz
  have ho (u : H) (hu : ‖u‖ = 1) : Orthonormal ℂ (fun _ : Fin 1 => u) :=
    ⟨fun _ => hu,fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  have htest := (ENNReal.ofReal_le_ofReal_iff h.nonneg).mp
    ((finite_orthonormal_trace_le T (ho x hx) (ho y hy)).trans h.trace)
  simp only [Fin.sum_univ_one,y,inner_smul_left,inner_self_eq_norm_sq_to_K,norm_mul,norm_pow,
    RCLike.norm_conj,norm_inv,RCLike.norm_ofReal,abs_norm] at htest
  rwa [Complex.norm_real,norm_norm,sq,inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hz)] at htest

omit [CompleteSpace H] in
theorem finite (h : TraceBudget16 T r) : extendedTraceNorm T < ⊤ :=
  h.trace.trans_lt ENNReal.ofReal_lt_top

omit [CompleteSpace H] in
theorem real_le (h : TraceBudget16 T r) : (extendedTraceNorm T).toReal ≤ r :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top h.trace).trans_eq (ENNReal.toReal_ofReal h.nonneg)

theorem compact (h : TraceBudget16 T r) : IsCompactOperator T := by
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ H
  exact isCompactOperator_of_extendedTraceNorm_finite T b h.finite

theorem sandwich (h : TraceBudget16 T r) (K : G →L[ℂ] H) (hk : ‖K‖ ≤ 1) :
    TraceBudget16 ((adjoint K).comp (T.comp K)) r := by
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ H
  obtain ⟨_,c,_⟩ := exists_hilbertBasis ℂ G
  let X := CFC.sqrt T
  have hs : (adjoint X).comp X = T := by
    rw [isSelfAdjoint_iff'.mp (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)).isSelfAdjoint]
    exact CFC.sqrt_mul_sqrt_self _ (nonneg_iff_isPositive.mpr h.pos)
  have he : (adjoint (X.comp K)).comp (X.comp K) = (adjoint K).comp (T.comp K) := by
    rw [adjoint_comp,comp_assoc,← comp_assoc (adjoint X),hs]
  refine ⟨h.pos.adjoint_conj K,h.nonneg,?_⟩
  rw [← he,traceGram16_eq_energy _ c]
  have hk' : ENNReal.ofReal (‖K‖^2) ≤ 1 := by
    simpa using ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg K) hk 2)
  refine (hilbertSchmidtEnergy_comp_right X K c b).trans ?_
  refine (mul_le_mul' le_rfl hk').trans ?_
  rw [mul_one,← tracePositive16_eq_energy h.pos b]
  exact h.trace

theorem limit {α : Type*} {l : Filter α} [l.NeBot] {f : α → H →L[ℂ] H}
    (hf : Tendsto f l (𝓝 T)) (h : ∀ i, TraceBudget16 (f i) r) :
    TraceBudget16 T r := by
  obtain ⟨i⟩ : Nonempty α := l.nonempty_of_neBot
  refine ⟨nonneg_iff_isPositive.mp ?_,(h i).nonneg,?_⟩
  · exact le_of_tendsto_of_tendsto' tendsto_const_nhds hf
      (fun i => nonneg_iff_isPositive.mpr (h i).pos)
  apply (extendedTraceNorm_le_iff _ _).mpr
  intro n u hu v hv
  let g (A : H →L[ℂ] H) := ENNReal.ofReal (∑ j, ‖⟪v j,A (u j)⟫_ℂ‖)
  have hg : Continuous g := by
    unfold g
    apply ENNReal.continuous_ofReal.comp
    fun_prop
  exact le_of_tendsto ((hg.tendsto T).comp hf)
    (Filter.Eventually.of_forall fun j => (finite_orthonormal_trace_le _ hu hv).trans (h j).trace)

theorem tsum {ι : Type*} {f : ι → H →L[ℂ] H} {b : ι → ℝ}
    (h : ∀ i, TraceBudget16 (f i) (b i))
    (hb : ∀ a : Finset ι, (∑ i ∈ a, b i) ≤ r) :
    Summable f ∧ TraceBudget16 (∑' i, f i) r := by
  have hs : Summable b := summable_of_sum_le (fun i => (h i).nonneg) hb
  have hf := Summable.of_norm_bounded hs (fun i => (h i).norm_le)
  exact ⟨hf,limit hf.hasSum (fun a => (sum a h).mono (hb a))⟩

omit [CompleteSpace H] in
theorem of_trace {T : H →L[ℂ] H} (hp : T.IsPositive) (ht : extendedTraceNorm T < ⊤) :
    TraceBudget16 T (extendedTraceNorm T).toReal :=
  ⟨hp,ENNReal.toReal_nonneg,(ENNReal.ofReal_toReal ht.ne).symm.le⟩

theorem abs (V : H →L[ℂ] G) (ht : extendedTraceNorm V < ⊤) :
    TraceBudget16 (traceAbs16 V) (extendedTraceNorm V).toReal := by
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ H
  have hc := isCompactOperator_of_extendedTraceNorm_finite V b ht
  exact ⟨traceAbs16_positive V,ENNReal.toReal_nonneg,
    (traceAbs16_trace_le V hc).trans_eq (ENNReal.ofReal_toReal ht.ne).symm⟩

end TraceBudget16

end HighDimPolya.Quantitative
end
end
