/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Center.Roots
public import HighDimPolya.Windows.Regularity
import Mathlib.Tactic

/-! # Symbol calculus and averaged counts -/

/-! ## Pencil Symbol -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 240000

abbrev VectorFrequencyL2 (d K : ℕ) :=
  PiLp 2 (fun _ : Fin (K+1) => Lp ℂ 2 (angularFrequencyMeasure d))

def pencilIsometry {d : ℕ} (K : ℕ) {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) :
    VectorDomainL2 Ω (K+1) →ₗᵢ[ℂ] VectorFrequencyL2 d K :=
  finiteDiagonalIsometry (domainFourierIsometry hs)

structure PencilSymbol (d : ℕ) extends IntegrableQuantumSymbol d where
  bounded : ∃ c, ∀ ξ,val ξ≤c

namespace PencilSymbol
variable {d K : ℕ} (q : PencilSymbol d) (R : ℝ) (hR : R≠0) (e : Fin K → Fin d)

theorem mem : MemLp (fun ξ => (q.val ξ:ℂ)) ⊤ (angularFrequencyMeasure d) := by
  obtain ⟨c,h⟩ := q.bounded
  apply memLp_top_of_bound (Complex.measurable_ofReal.comp q.meas).aestronglyMeasurable c
  apply Filter.Eventually.of_forall
  intro ξ
  rw [Function.comp_apply,Complex.norm_real,Real.norm_of_nonneg (q.nonneg ξ)]
  exact h _

def scalar := q.mem.toLp _
def mult := gradientMatrixMultiplier R hR e q.scalar

theorem rep (u : VectorFrequencyL2 d K) :
    ∀ᵐ ξ ∂angularFrequencyMeasure d, finiteLpRepresentative _ (q.mult R hR e u) ξ =
      q.val ξ • (InnerProductSpace.rankOne ℂ (gradientLiftDirection R e ξ)
        (gradientLiftDirection R e ξ) (finiteLpRepresentative _ u ξ)) := by
  filter_upwards [gradientMatrixMultiplier_vector_coeFn R hR e q.scalar u,
    q.mem.coeFn_toLp] with ξ hx hq
  change q.scalar ξ=(q.val ξ:ℂ) at hq
  rw [mult,hx,hq,Complex.coe_smul]

variable {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)] (hs : MeasurableSet Ω)

def compOp := isometricCompression (pencilIsometry K hs) (q.mult R hR e)

theorem gram :
    let A := q.unitFactor Ω R hR e
    q.compOp R hR e hs=(adjoint A).comp A := by
  intro A
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℂ
  intro v
  let U := pencilIsometry K hs
  rw [compOp,isometricCompression_inner,comp_apply,adjoint_inner_right,
    finiteLp_inner_eq_integral,L2.inner_def]
  apply integral_congr_ae
  have hv (k) : ∀ᵐ ξ ∂angularFrequencyMeasure d,U v k ξ=⟪planeWaveVector Ω ξ,v k⟫_ℂ :=
    angularFourierL2_zeroExtend_coeFn hs (v k)
  have hw (k) : ∀ᵐ ξ ∂angularFrequencyMeasure d,U w k ξ=⟪planeWaveVector Ω ξ,w k⟫_ℂ :=
    angularFourierL2_zeroExtend_coeFn hs (w k)
  have hm := ae_all_iff.mpr (fun i => finiteLpMatrix_coeFn _ (gradientMatrixEntryLp R hR e q.scalar)
    (fun ξ => q.scalar ξ • gradientLiftProjector R e ξ)
    (gradientMatrixEntryLp_coeFn R hR e q.scalar) (U w) i)
  filter_upwards [ae_all_iff.mpr hv,ae_all_iff.mpr hw,hm,q.mem.coeFn_toLp,
    q.unitFactor_coeFn Ω R hR e v,q.unitFactor_coeFn Ω R hR e w] with ξ h₁ h₂ h₃ hq h₄ h₅
  change q.scalar ξ=(q.val ξ:ℂ) at hq
  change ⟪finiteLpRepresentative _ (U v) ξ,finiteLpRepresentative _
    (finiteMatrixOperator (fun i j => boundedMultiplier _ (gradientMatrixEntryLp R hR e q.scalar i j))
      (U w)) ξ⟫_ℂ=_
  simp only [PiLp.inner_apply,finiteLpRepresentative_apply,h₃,h₁,h₂,A,h₄,h₅,hq,
    Matrix.smul_apply,smul_eq_mul,gradientLiftProjector,vectorOuterMatrix,partitionAmplitude]
  exact quantum_projector_inner (fun k => gradientLiftDirection R e ξ k)
    (fun k => ⟪planeWaveVector Ω ξ,v k⟫_ℂ) (fun k => ⟪planeWaveVector Ω ξ,w k⟫_ℂ) (q.nonneg ξ)

theorem compact : IsCompactOperator (q.compOp R hR e hs) := by
  rw [q.gram]
  exact (q.unitFactor_compact Ω R hR e).clm_comp (adjoint (q.unitFactor Ω R hR e))

theorem positive : (q.compOp R hR e hs).IsPositive := by
  rw [q.gram]
  exact isPositive_adjoint_comp_self _

theorem rayleigh (v : VectorDomainL2 Ω (K+1)) :
    (⟪q.compOp R hR e hs v,v⟫_ℂ).re=‖q.unitFactor Ω R hR e v‖^2 := by
  rw [q.gram,comp_apply,adjoint_inner_left,← RCLike.re_eq_complex_re,inner_self_eq_norm_sq]

theorem trace {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (VectorDomainL2 Ω (K+1))) :
    hilbertSchmidtEnergy (q.unitFactor Ω R hR e) b=
      ENNReal.ofReal (realVolume Ω * ∫ ξ,q.val ξ ∂angularFrequencyMeasure d) := by
  rw [IntegrableQuantumSymbol.unitFactor,rankOneMultiplierFactor_energy,
    realVolume,domainVolume,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal
      (by simpa using (measure_lt_top (volume.restrict Ω) Set.univ).ne),
    ofReal_integral_eq_lintegral_ofReal q.integrable (Filter.Eventually.of_forall q.nonneg)]
  simp

end PencilSymbol
end HighDimPolya

end
end

/-! ## Pencil Integration -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000

section
variable {X : Type*} [MeasurableSpace X] {N : ℕ} (μ : Measure X)
local notation "𝓔" => PiLp 2 (fun _ : Fin N => Lp ℂ 2 μ)
local notation "π₀" => finiteLpRepresentative μ

lemma pencil_rep_sub (u w : 𝓔) (s : ℝ) :
    ∀ᵐ x ∂μ, π₀ (u-s • w) x = π₀ u x-s • π₀ w x := by
  simp only [← Complex.coe_smul]
  filter_upwards [finiteLpRepresentative_sub μ u ((s:ℂ) • w),
    finiteLpRepresentative_smul μ (s:ℂ) w] with x hx hy
  rw [hx,hy]

lemma pencil_rep_add (u w : 𝓔) (s : ℝ) :
    ∀ᵐ x ∂μ, π₀ (s • w+u) x = s • π₀ w x+π₀ u x := by
  simpa only [neg_smul,sub_neg_eq_add,add_comm] using pencil_rep_sub μ u w (-s)

lemma pencil_integrate (u w r z : 𝓔) (l m L : ℝ)
    (h : ∀ᵐ x ∂μ, ‖π₀ z x-l • π₀ u x‖^2 ≤ L * ‖π₀ r x‖^2 ∧
      |(⟪π₀ z x,π₀ w x⟫_ℂ).re-l*(⟪π₀ u x,π₀ w x⟫_ℂ).re-
        m*(⟪π₀ u x,π₀ r x⟫_ℂ).re| ≤ L * ‖π₀ r x‖^2) :
    ‖z-l • u‖^2 ≤ L * ‖r‖^2 ∧
      |(⟪z,w⟫_ℂ).re-l*(⟪u,w⟫_ℂ).re-m*(⟪u,r⟫_ℂ).re| ≤ L * ‖r‖^2 := by
  have hr := (finiteLpRepresentative_norm_sq_integrable μ r).const_mul L
  rw [finiteLp_norm_sq_eq_integral μ r,← integral_const_mul]
  constructor
  · rw [finiteLp_norm_sq_eq_integral]
    apply integral_mono_ae (finiteLpRepresentative_norm_sq_integrable _ _) hr
    filter_upwards [h,pencil_rep_sub μ z u l] with x hx he
    rw [he]
    exact hx.1
  have h₁ := (finiteLp_inner_integrable μ z w).re
  have h₂ := (finiteLp_inner_integrable μ u w).re.const_mul l
  have h₃ := (finiteLp_inner_integrable μ u r).re.const_mul m
  have hi := (h₁.sub h₂).sub h₃
  rw [← Real.norm_eq_abs,← RCLike.re_eq_complex_re,finiteLp_inner_eq_integral,finiteLp_inner_eq_integral,
    finiteLp_inner_eq_integral,← integral_re (finiteLp_inner_integrable _ _ _),
    ← integral_re (finiteLp_inner_integrable _ _ _),← integral_re (finiteLp_inner_integrable _ _ _),
    ← integral_const_mul,← integral_const_mul,← integral_sub h₁ h₂]
  erw [← integral_sub (h₁.sub h₂) h₃]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hi.norm hr ?_)
  filter_upwards [h] with x hx
  exact (Real.norm_eq_abs _).trans_le hx.2
end

namespace PencilRule
variable {d K : ℕ} (R : ℝ) (hR : R≠0) (e : Fin K → Fin d)
  {a L : ℝ} {f v : ℝ → ℝ} (D : PencilRule a L f v)
  (g h b : PencilSymbol d) (he : ∀ ξ,b.val ξ=f (g.val ξ/(a+h.val ξ)))

include D he
theorem integrated (u : VectorFrequencyL2 d K) (s : ℝ) (hs : 0≤ s) (hsa : s≤a⁻¹) :
    let w := a • u + h.mult R hR e u
    let r := g.mult R hR e u-s • w
    let z := b.mult R hR e u
    ‖z-f s • u‖^2 ≤ L * ‖r‖^2 ∧
      |(⟪z,w⟫_ℂ).re-f s*(⟪u,w⟫_ℂ).re-v s*(⟪u,r⟫_ℂ).re| ≤ L * ‖r‖^2 := by
  intro w r z
  apply pencil_integrate (angularFrequencyMeasure d) u w r z (f s) (v s)
  filter_upwards [pencil_rep_sub _ (g.mult R hR e u) w s,
    pencil_rep_add _ (h.mult R hR e u) u a, g.rep R hR e u, h.rep R hR e u, b.rep R hR e u]
    with ξ hr hw hg hh hb
  dsimp only [r,z]
  rw [hr]
  dsimp only [w]
  rw [hw,hg,hh,hb,he]
  have hu : ‖gradientLiftDirection R e ξ‖=1 := by
    nlinarith only [gradientLiftDirection_norm_sq R hR e ξ,norm_nonneg (gradientLiftDirection R e ξ)]
  exact D.fiber (g.nonneg ξ) (h.nonneg ξ) hs hsa _ _ (rankOne_orthogonal_complement _ _ hu)

theorem taylor : PencilTaylor (h.mult R hR e) (g.mult R hR e) (b.mult R hR e) a L f v :=
  ⟨D.nonneg,fun u s hs ha => (D.integrated R hR e g h b he u s hs ha).1,
    fun u s hs ha => (D.integrated R hR e g h b he u s hs ha).2⟩

end PencilRule
end HighDimPolya

end
end

/-! ## Pencil Law -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped Classical InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

structure PencilLaw (ν : Measure ℝ) where
  scale : ℝ → ℝ
  meas : Measurable scale
  cap : ℝ
  pos : 0<cap
  range : ∀ᵐ x ∂ν, 0<scale x ∧ scale x≤cap

namespace PencilLaw
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] (P : PencilLaw ν)

def event (s x : ℝ) : ℝ := if 1≤P.scale x*s then 1 else 0
def test (s : ℝ) := ∫ x,P.event s x ∂ν

omit [IsProbabilityMeasure ν] in
theorem event_bounds (s x : ℝ) : 0≤P.event s x ∧ P.event s x≤1 := by
  unfold event
  split <;> norm_num

theorem event_integrable (s : ℝ) : Integrable (P.event s) ν := by
  have hm : Measurable (P.event s) :=
    measurable_const.ite (measurableSet_le measurable_const (P.meas.mul_const s)) measurable_const
  exact (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall
    fun x => (Real.norm_of_nonneg (P.event_bounds s x).1).trans_le (P.event_bounds s x).2)

theorem bounds (s : ℝ) : 0≤P.test s ∧ P.test s≤1 := by
  refine ⟨integral_nonneg fun x => (P.event_bounds s x).1,?_⟩
  simpa [test] using integral_mono (P.event_integrable s) (integrable_const (1:ℝ))
    (fun x => (P.event_bounds s x).2)

omit [IsProbabilityMeasure ν] in
theorem event_iff {s x : ℝ} (hx : 0<P.scale x) : 1≤P.scale x*s ↔ (P.scale x)⁻¹≤ s := by
  rw [inv_le_iff_one_le_mul₀ hx,mul_comm]

omit [IsProbabilityMeasure ν] in
theorem vanish {s : ℝ} (hs : s<P.cap⁻¹) : P.test s=0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [P.range] with x hx
  rw [event,ite_eq_right]
  · rfl
  intro h
  exact hs.not_ge ((inv_anti₀ hx.1 hx.2).trans ((P.event_iff hx.1).mp h))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T B : H →L[ℂ] H} {a : ℝ} (D : PencilSpectrum T B a)

theorem quantum {Q : ℝ → ℝ}
    (hQ : ∀ᵐ x ∂ν, Q x=↑(compactInclusiveCount D.op (P.scale x)⁻¹)) :
    Integrable Q ν ∧ HasSum (fun i => P.test (D.value i)) (∫ x,Q x ∂ν) := by
  have hS : {i : D.Index | P.cap⁻¹≤D.value i}.Finite :=
    compactEigenbasis_threshold_finite _ D.compact D.positive.isSelfAdjoint (inv_pos.mpr P.pos)
  let S := hS.toFinset
  have he : Q =ᵐ[ν] fun x => ∑ i ∈ S,P.event (D.value i) x := by
    filter_upwards [P.range,hQ] with x hx hq
    have ht : {i : D.Index | (P.scale x)⁻¹≤D.value i}.Finite :=
      compactEigenbasis_threshold_finite _ D.compact D.positive.isSelfAdjoint (inv_pos.mpr hx.1)
    have hf : S.filter (fun i => 1≤P.scale x*D.value i)=ht.toFinset := by
      ext i
      simp only [S,Finset.mem_filter,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,P.event_iff hx.1]
      exact and_iff_right_of_imp (fun h => (inv_anti₀ hx.1 hx.2).trans h)
    rw [hq]
    change (Nat.card {i : D.Index | (P.scale x)⁻¹≤D.value i}:ℝ)=_
    rw [Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card _ ht,← hf]
    simp only [event,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  refine ⟨(integrable_finsetSum S fun i _ => P.event_integrable (D.value i)).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_finsetSum S (fun i _ => P.event_integrable (D.value i))]
  apply hasSum_sum_of_ne_finset_zero (s:=S)
  intro i hi
  exact P.vanish (lt_of_not_ge fun h => hi (hS.mem_toFinset.mpr h))

end PencilLaw
end HighDimPolya

end
end

/-! ## Pencil Classical -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

namespace PencilLaw
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] (P : PencilLaw ν)
  {d : ℕ} (g h : PencilSymbol d) {a : ℝ} (ha : 0<a)

def phase (a : ℝ) (p : ℝ × Ambient d) := P.event (g.val p.2/(a+h.val p.2)) p.1

omit [IsProbabilityMeasure ν] in
theorem measurable_phase (a : ℝ) : Measurable (P.phase g h a) :=
  measurable_const.ite (measurableSet_le measurable_const ((P.meas.comp measurable_fst).mul
    ((g.meas.comp measurable_snd).div (measurable_const.add (h.meas.comp measurable_snd)))))
    measurable_const

omit [IsProbabilityMeasure ν] in
theorem phase_iff (x : ℝ) (ξ : Ambient d) (a : ℝ) (ha : 0<a) :
    1≤P.scale x*(g.val ξ/(a+h.val ξ)) ↔ a≤P.scale x*g.val ξ-h.val ξ := by
  rw [← mul_div_assoc,le_div_iff₀ (add_pos_of_pos_of_nonneg ha (h.nonneg ξ)),one_mul,le_sub_iff_add_le]

include ha in
theorem integrable_phase :
    Integrable (P.phase g h a) (ν.prod (angularFrequencyMeasure d)) := by
  apply ((g.integrable.const_mul P.cap).div_const a |>.comp_snd ν).mono'
    (P.measurable_phase g h a).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae P.range] with p hp
  unfold phase event
  change _ ≤ P.cap*g.val p.2/a
  split
  · rename_i hh
    rw [norm_one,le_div_iff₀ ha,one_mul]
    have hm := (P.phase_iff g h p.1 p.2 a ha).mp hh
    exact hm.trans ((sub_le_self _ (h.nonneg p.2)).trans (mul_le_mul_of_nonneg_right hp.2 (g.nonneg p.2)))
  rw [norm_zero]
  exact div_nonneg (mul_nonneg P.pos.le (g.nonneg p.2)) ha.le

def symbol (ha : 0<a) : PencilSymbol d where
  val ξ := P.test (g.val ξ/(a+h.val ξ))
  meas := (P.measurable_phase g h a).stronglyMeasurable.integral_prod_left' |>.measurable
  nonneg _ξ := (P.bounds _).1
  integrable := (P.integrable_phase g h ha).integral_prod_right
  bounded := ⟨1,fun _ξ => (P.bounds _).2⟩

include ha in
theorem classical (Ω : Set (Ambient d)) (q : ℝ → IntegrableQuantumSymbol d)
    (he : ∀ᵐ x ∂ν, ∀ ξ,(q x).val ξ=P.scale x*g.val ξ-h.val ξ) :
    Integrable (fun x => (q x).freeCount Ω (fun _ => 1) a) ν ∧
    (∫ x,(q x).freeCount Ω (fun _ => 1) a ∂ν)=
      realVolume Ω * ∫ ξ,(P.symbol g h ha).val ξ ∂angularFrequencyMeasure d := by
  have hi := P.integrable_phase g h ha
  have hq : (fun x => (q x).freeCount Ω (fun _ => 1) a) =ᵐ[ν]
      fun x => realVolume Ω * ∫ ξ,P.phase g h a (x,ξ) ∂angularFrequencyMeasure d := by
    filter_upwards [he] with x hx
    unfold IntegrableQuantumSymbol.freeCount
    congr 1
    apply integral_congr_ae
    filter_upwards with ξ
    simp only [IntegrableQuantumSymbol.freeIndicator,hx,one_pow,mul_one,phase,event,P.phase_iff g h x ξ a ha]
  refine ⟨(hi.integral_prod_left.const_mul (realVolume Ω)).congr hq.symm,?_⟩
  rw [integral_congr_ae hq,integral_const_mul,integral_integral_swap
    (f:=fun x ξ => P.phase g h a (x,ξ)) hi]
  rfl

end PencilLaw
end HighDimPolya

end
end

/-! ## Pencil Average -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000

variable {d K : ℕ} (R : ℝ) (hR : R≠0) (e : Fin K → Fin d)
  {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)] (hs : MeasurableSet Ω)

theorem pencil_factor_identity (g h q : IntegrableQuantumSymbol d) {s : ℝ}
    (he : ∀ ξ,q.val ξ=s*g.val ξ-h.val ξ) (u : VectorDomainL2 Ω (K+1)) :
    ‖q.unitFactor Ω R hR e u‖^2 =
      s * ‖g.unitFactor Ω R hR e u‖^2 - ‖h.unitFactor Ω R hR e u‖^2 := by
  have hi (b : IntegrableQuantumSymbol d) : Integrable
      (fun ξ => ‖b.unitFactor Ω R hR e u ξ‖^2) (angularFrequencyMeasure d) :=
    (Lp.memLp _).integrable_norm_pow (by decide : (2:ℕ)≠0)
  rw [sq_norm_L2_eq_integral,sq_norm_L2_eq_integral,sq_norm_L2_eq_integral,← integral_const_mul,
    ← integral_sub ((hi g).const_mul s) (hi h)]
  apply integral_congr_ae
  filter_upwards [q.unitFactor_coeFn Ω R hR e u,g.unitFactor_coeFn Ω R hR e u,
    h.unitFactor_coeFn Ω R hR e u] with ξ hq hg hh
  simp only [hq,hg,hh,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (q.nonneg ξ),Real.sq_sqrt (g.nonneg ξ),Real.sq_sqrt (h.nonneg ξ)]
  rw [he]
  ring

def PencilSymbol.offBound (q : PencilSymbol d) (X : ℝ) : Prop :=
  ∀ {ι : Type} (b : HilbertBasis ι ℂ (VectorDomainL2 Ω (K+1))),
    hilbertSchmidtEnergy (compressionOffDiagonal (pencilIsometry K hs) (q.mult R hR e)) b ≤
      ENNReal.ofReal X

namespace PencilLaw
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] (P : PencilLaw ν)

theorem average (g h : PencilSymbol d) (q : ℝ → IntegrableQuantumSymbol d)
    (he : ∀ᵐ x ∂ν, ∀ ξ,(q x).val ξ=P.scale x*g.val ξ-h.val ξ)
    (hg : ∀ ξ,g.val ξ≤1) {a L X : ℝ} (ha : 0<a) {v : ℝ → ℝ}
    (ht : PencilRule a L P.test v)
    (hx : 0≤X) (hB : g.offBound R hR e hs X) (hT : h.offBound R hR e hs X) :
    |∫ x,(q x).unitRelative Ω R hR e a ∂ν| ≤ pencilColumnBound a L*(2*(X*a⁻¹)) := by
  have hc (u : VectorDomainL2 Ω (K+1)) :
      (⟪g.compOp R hR e hs u,u⟫_ℂ).re≤‖u‖^2 := by
    rw [g.rayleigh]
    simpa only [one_mul] using g.unitFactor_bound hs R hR e hg u
  obtain ⟨D⟩ := PencilSpectrum.exists_spectrum (h.positive R hR e hs) (g.positive R hR e hs)
    (g.compact R hR e hs) ha hc
  have heq : ∀ᵐ x ∂ν,(q x).unitCount Ω R hR e a =
      ↑(compactInclusiveCount D.op (P.scale x)⁻¹) := by
    filter_upwards [he,P.range] with x hq hr
    let A := (q x).unitFactor Ω R hR e
    have hA : IsCompactOperator ((adjoint A).comp A) :=
      ((q x).unitFactor_compact Ω R hR e).clm_comp (adjoint A)
    apply congrArg Nat.cast
    apply D.count hA (isPositive_adjoint_comp_self A).isSelfAdjoint hr.1
    intro u
    rw [comp_apply,adjoint_inner_left,← RCLike.re_eq_complex_re,inner_self_eq_norm_sq]
    change ‖A u‖^2 = _ * (⟪g.compOp R hR e hs u,u⟫_ℂ).re-(⟪h.compOp R hR e hs u,u⟫_ℂ).re
    rw [g.rayleigh,h.rayleigh]
    exact pencil_factor_identity R hR e _ _ _ hq u
  obtain ⟨hi,hQ⟩ := P.quantum D heq
  obtain ⟨hj,hF⟩ := P.classical g h ha Ω q he
  rw [show (fun x => (q x).unitRelative Ω R hR e a) = (fun x =>
    (q x).unitCount Ω R hR e a - (q x).freeCount Ω (fun _ => 1) a) from rfl,
    integral_sub hi hj,hF]
  let b := P.symbol g h ha
  let : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞)≠⊤) := ⟨by norm_num⟩
  let : Countable D.Index := hilbertBasis_countable_of_separable D.basis
  have hr : 0≤realVolume Ω * ∫ ξ,b.val ξ ∂angularFrequencyMeasure d :=
    mul_nonneg ENNReal.toReal_nonneg (integral_nonneg b.nonneg)
  refine pencil_trace_bound (U:=pencilIsometry K hs) (T:=h.mult R hR e) (B:=g.mult R hR e)
    D (ht.taylor R hR e g h b (fun _ => rfl)) _ hr (b.trace R hR e D.basis)
    ?_ hx (hB D.basis) (hT D.basis) hQ
  intro u w
  change ⟪_,(pencilIsometry K hs).toContinuousLinearMap w⟫_ℂ=_
  rw [← adjoint_inner_left]
  change ⟪b.compOp R hR e hs u,w⟫_ℂ=_
  rw [b.gram,comp_apply,adjoint_inner_left]

end PencilLaw
end HighDimPolya

end
end
