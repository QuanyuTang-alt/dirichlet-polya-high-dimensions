/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Operators.Layers
public import HighDimPolya.Windows.Oscillation
import Mathlib.Tactic

/-! # Averaged primitives and rotation invariance -/

/-! ## Relative Primitive -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000

variable {d K : ℕ}

theorem free_count_primitive (q : IntegrableQuantumSymbol d)
    {h : ℝ → ℝ} (hm : Measurable h) (hi : Integrable h) {δ : ℝ} (hδ : 0<δ)
    (hz : ∀ y,y<δ → h y=0) :
    let F := fun (y : ℝ) (ξ : Ambient d) => {η | y≤q.val η}.indicator (fun _ => (1:ℝ)) ξ
    Integrable (fun y => h y*(∫ ξ,F y ξ ∂angularFrequencyMeasure d)) ∧
    (∫ y,h y*(∫ ξ,F y ξ ∂angularFrequencyMeasure d))=
      ∫ ξ,testPrimitive h (q.val ξ) ∂angularFrequencyMeasure d := by
  intro F
  let g := fun y ξ => h y*F y ξ
  have hg : Integrable (Function.uncurry g) (volume.prod (angularFrequencyMeasure d)) := by
    have he : Function.uncurry g = fun p : ℝ × Ambient d =>
        h p.1*(if p.1≤q.val p.2 then 1 else 0) := rfl
    rw [he]
    apply (hi.norm.mul_prod (q.integrable.div_const δ)).mono'
      ((hm.comp measurable_fst).mul (measurable_const.ite
        (measurableSet_le measurable_fst (q.meas.comp measurable_snd)) measurable_const)).aestronglyMeasurable
    filter_upwards with p
    simp only [Pi.mul_apply,Function.comp_apply,norm_mul]
    rcases lt_or_ge p.1 δ with hp|hp
    · simp [hz _ hp]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    split
    · rename_i hy
      rw [norm_one,le_div_iff₀ hδ,one_mul]
      exact hp.trans hy
    rw [norm_zero]
    exact div_nonneg (q.nonneg _) hδ.le
  have hleft : (fun y => h y*(∫ ξ,F y ξ ∂angularFrequencyMeasure d))=
      fun y => ∫ ξ,g y ξ ∂angularFrequencyMeasure d :=
    funext fun y => (integral_const_mul (h y) (F y)).symm
  rw [hleft]
  refine ⟨hg.integral_prod_left,?_⟩
  rw [integral_integral_swap (f:=g) hg]
  apply integral_congr_ae
  filter_upwards with ξ
  exact primitive_indicator hi hδ hz (q.val ξ)

namespace QuantumFrame
variable (F : QuantumFrame d K) (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]

def primitiveTrace (p : Ambient d × ℝ) (h : ℝ → ℝ) :=
  actualLiftedRelativeTrace Ω ((d:ℝ)/2) F.t F.R F.radius_ne F.e F.he F.hscale
    (boundedFrequency F.width p.1) (testPrimitive h)

theorem relative_primitive (p : Ambient d × ℝ)
    {h : ℝ → ℝ} (hm : Measurable h) (hi : Integrable h) {δ : ℝ} (hδ : 0<δ)
    (hz : ∀ y,y<δ → h y=0) :
    (∫ y,h y*(F.trial.sym p).unitRelative Ω F.R F.radius_ne F.e (max δ y))=
      F.primitiveTrace Ω p h := by
  let E := (d:ℝ)/2
  let r := boundedFrequency F.width p.1
  let A := shiftedTrialScalarCompression Ω E F.t F.R F.radius_ne F.e F.he F.hscale r
  let Q := trialQuantumSymbol E F.t F.R F.hscale F.e F.he r
  let B := fun y => ∫ ξ,{η | y≤Q.val η}.indicator (fun _ => (1:ℝ)) ξ ∂angularFrequencyMeasure d
  obtain ⟨hc,hc'⟩ := compact_count_primitive A
    (shiftedTrialScalarCompression_compact Ω _ _ _ _ _ _ _ _)
    (shiftedTrialScalarCompression_positive Ω _ _ _ _ _ _ _ _).isSelfAdjoint hi hδ hz
  obtain ⟨hf,hf'⟩ := free_count_primitive Q hm hi hδ hz
  have he (y : ℝ) :
      h y*(F.trial.sym p).unitRelative Ω F.R F.radius_ne F.e (max δ y)=
      h y*(compactInclusiveCount A y:ℝ)-realVolume Ω*(h y*B y) := by
    rcases lt_or_ge y δ with hy|hy
    · simp [hz _ hy]
    rw [max_eq_right hy]
    change h y*Q.unitRelative Ω F.R F.radius_ne F.e y=_
    rw [trialQuantum_unitRelative _ _ _ _ _ _ _ (hδ.trans_le hy)]
    change h y*((compactInclusiveCount A y:ℝ)-realVolume Ω*B y)=_
    ring
  simp_rw [he]
  rw [integral_sub hc (hf.const_mul (realVolume Ω)),hc',integral_const_mul,hf']
  rfl

end QuantumFrame
end HighDimPolya

end
end

/-! ## Relative Fubini -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set ContinuousLinearMap
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 250000

variable {d K : ℕ}

theorem IntegrableQuantumSymbol.unitRelative_abs (q g : IntegrableQuantumSymbol d)
    (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]
    (R : ℝ) (hR : R≠0) (e : Fin K → Fin d)
    {δ y : ℝ} (hδ : 0<δ) (hy : δ≤y) (hg : ∀ ξ,q.val ξ≤g.val ξ) :
    |q.unitRelative Ω R hR e y|≤g.unitCount Ω R hR e δ+g.freeCount Ω (fun _ => 1) δ := by
  have hn : 0≤q.freeCount Ω (fun _ => 1) y :=
    mul_nonneg ENNReal.toReal_nonneg (integral_nonneg (fun ξ => by
      unfold freeIndicator; split <;> norm_num))
  unfold unitRelative
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (show 0≤q.unitCount Ω R hR e y from Nat.cast_nonneg _),abs_of_nonneg hn]
  apply add_le_add
  · apply (q.unitCount_mono Ω R hR e g hg (hδ.trans_le hy)).trans
    let A := g.unitFactor Ω R hR e
    exact Nat.cast_le.mpr (compact_count_antitone ((adjoint A).comp A)
      ((g.unitFactor_compact Ω R hR e).clm_comp (adjoint A)) (isPositive_adjoint_comp_self _).isSelfAdjoint hδ hy)
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  apply integral_mono (q.freeIndicator_integrable _ measurable_const (by intro ξ; norm_num) (hδ.trans_le hy))
    (g.freeIndicator_integrable _ measurable_const (by intro ξ; norm_num) hδ)
  intro ξ
  simp only [freeIndicator,one_pow,mul_one]
  split_ifs <;> norm_num
  linarith [hg ξ]

namespace QuantumParameterFamily
variable {P : Type*} [TopologicalSpace P] [FirstCountableTopology P] [SecondCountableTopology P]
  [MeasurableSpace P] [OpensMeasurableSpace P] (G : QuantumParameterFamily d P)
  (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]
  (R : ℝ) (hR : R≠0) (e : Fin K → Fin d)

omit [SecondCountableTopology P] in
theorem measurable_clamped_count {δ : ℝ} (hδ : 0<δ) :
    Measurable (fun p : P × ℝ => (G.sym p.1).unitCount Ω R hR e (max δ p.2)) := by
  let A := fun p : P × ℝ => (G.sym p.1).unitFactor Ω R hR e
  have hc : Continuous A := (G.continuous_unitFactor Ω R hR e).comp continuous_fst
  have hm := measurable_pairedCompactCountAbove_of_continuous true
    (fun p => (adjoint (A p)).comp (A p)) (fun p => max δ p.2)
    ((adjoint.continuous.comp hc).clm_comp hc) (continuous_const.max continuous_snd)
    (fun p => ((G.sym p.1).unitFactor_compact Ω R hR e).clm_comp (adjoint (A p)))
    (fun p => (isPositive_adjoint_comp_self (A p)).isSelfAdjoint) (fun _ => hδ.trans_le (le_max_left _ _))
  exact (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hm

omit [FirstCountableTopology P] [SecondCountableTopology P] [OpensMeasurableSpace P] [IsFiniteMeasure (volume.restrict Ω)] in
theorem measurable_clamped_free (δ : ℝ) :
    Measurable (fun p : P × ℝ => (G.sym p.1).freeCount Ω (fun _ => 1) (max δ p.2)) := by
  let f := fun x : (P × ℝ) × Ambient d =>
    (G.sym x.1.1).freeIndicator (fun _ => 1) (max δ x.1.2) x.2
  have hm : Measurable f := by
    unfold f IntegrableQuantumSymbol.freeIndicator
    simp only [one_pow,mul_one]
    exact measurable_const.ite (measurableSet_le (measurable_const.max (measurable_snd.comp measurable_fst))
      (G.joint.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))) measurable_const
  exact measurable_const.mul
    (hm.stronglyMeasurable.integral_prod_right' (ν:=angularFrequencyMeasure d)).measurable

omit [SecondCountableTopology P] in
theorem integrable_clamped_relative (ν : Measure P) [IsFiniteMeasure ν]
    {h : ℝ → ℝ} (hm : Measurable h) (hi : Integrable h) {δ : ℝ} (hδ : 0<δ) :
    Integrable (fun p : P × ℝ => h p.2*(G.sym p.1).unitRelative Ω R hR e (max δ p.2))
      (ν.prod volume) := by
  let C := G.bound.unitCount Ω R hR e δ+G.bound.freeCount Ω (fun _ => 1) δ
  have hmeas := (hm.comp measurable_snd).mul ((G.measurable_clamped_count Ω R hR e hδ).sub
    (G.measurable_clamped_free Ω δ))
  refine ((hi.norm.mul_const C).comp_snd ν).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with p
  simp only [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.norm_eq_abs]
  exact (G.sym p.1).unitRelative_abs G.bound Ω R hR e hδ (le_max_left _ _) (G.le p.1)

end QuantumParameterFamily
end HighDimPolya

end
end

/-! ## Quantum Primitive -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace QuantumFrame
variable {d K : ℕ} (F : QuantumFrame d K)
  (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]

/-- Integration of the averaged inclusive relative count.
Only a positive lower bound on the support of the test is needed. -/
theorem full_primitive {h : ℝ → ℝ} (hm : Measurable h) (hi : Integrable h)
    {δ : ℝ} (hδ : 0<δ) (hz : ∀ y,y<δ → h y=0) :
    Integrable (fun y => h y*F.full Ω y) ∧
    Integrable (fun p => F.primitiveTrace Ω p h) F.law ∧
    (∫ y,h y*F.full Ω y)=∫ p,F.primitiveTrace Ω p h ∂F.law := by
  let g := fun (p : Ambient d × ℝ) (y : ℝ) =>
    h y*(F.trial.sym p).unitRelative Ω F.R F.radius_ne F.e (max δ y)
  have hg : Integrable (Function.uncurry g) (F.law.prod volume) :=
    F.trial.integrable_clamped_relative Ω F.R F.radius_ne F.e F.law hm hi hδ
  have h₁ : (fun y => h y*F.full Ω y)=fun y => ∫ p,g p y ∂F.law := by
    funext y
    unfold g full
    rw [integral_const_mul]
    rcases lt_or_ge y δ with hy|hy
    · simp [hz y hy]
    rw [max_eq_right hy]
  have h₂ : (fun p => F.primitiveTrace Ω p h)=fun p => ∫ y,g p y :=
    funext fun p => (F.relative_primitive Ω p hm hi hδ hz).symm
  rw [h₁,h₂]
  exact ⟨hg.integral_prod_right,hg.integral_prod_left,(integral_integral_swap (f:=g) hg).symm⟩

end QuantumFrame
end HighDimPolya

end
end

/-! ## Oscillation Primitive -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace ENNReal NNReal SchwartzMap ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 230000

theorem lifted_trace_cost_tendsto (t : ℝ) (L : ℝ≥0) (B : ℝ) (f : 𝓢(ℝ,ℂ)) :
    Tendsto (fun K => liftedSmoothTraceCoefficient t K L B+
      scalarReplacementTraceCoefficient t K f L) atTop (𝓝 0) := by
  have h (C : ℝ) : Tendsto (fun K : ℕ => C/(K:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun K : ℕ => liftedDifferenceEnergyConstant t/(K:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2≠0)).comp tendsto_natCast_atTop_atTop)
  have hh := ((h (B*liftedLinearTraceConstant t)).add
    (h₂.sqrt.const_mul (Real.sqrt (9*(L:ℝ)^2*liftedInterpolationTranslationConstant t)))).add
      (h₂.const_mul ((L:ℝ)/2))
  have hs := ((h (liftedDuhamelTraceConstant t)).sqrt.mul_const (schwartzDuhamelMoment f)).add
    ((h (liftedOffDiagonalTraceConstant t)).sqrt.mul_const (L:ℝ))
  simpa only [Real.sqrt_zero,mul_zero,zero_mul,add_zero,liftedSmoothTraceCoefficient,
    scalarReplacementTraceCoefficient] using hh.add hs

def radialTest (h : ℝ → ℝ) {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) :=
  ∫ y in Ioi (0:ℝ),radialDp hs y*deriv h y

theorem eventually_primitive_slice (h : ℝ → ℝ) (hc : HasCompactSupport h) (hh : ContDiff ℝ ∞ h)
    {δ : ℝ} (hδ : 0<δ) (hz : ∀ y,y<δ → h y=0)
    (t : ℝ) {η : ℝ} (hη : 0<η) :
    ∀ᶠ K : ℕ in atTop,∀ᶠ d : ℕ in atTop,∀ (F : QuantumFrame d K)
      {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)]
      (hs : MeasurableSet Ω),0<volume Ω → volume Ω<⊤ →
      ∀ {L C ε : ℝ},UniformOscillation F Ω t δ L C ε →
      ∀ p, |F.primitiveTrace Ω p h+Real.exp t*quantumHeatScale Ω*radialTest h hs|≤
        η*quantumHeatScale Ω := by
  obtain ⟨A,B,d₀,_,_,_,_,ht⟩ := actual_lifted_primitive_trace_uniform h hc hh hδ
    (fun x hx => hz x ((le_abs_self x).trans_lt hx)) |t| (abs_nonneg t) (half_pos hη)
  have hl := lifted_trace_cost_tendsto t A B (realCompactSchwartzTest h hc hh)
  filter_upwards [hl.eventually_lt_const (half_pos hη)] with K hk
  filter_upwards [eventually_ge_atTop d₀,eventually_ge_atTop (K+1)] with d hd hkd
  obtain ⟨n,hn,rfl⟩ : ∃ n,0<n ∧ d=n+K := ⟨d-K,by omega,by omega⟩
  intro F Ω inst hs hp hf L C ε H p
  have hscale : 2≤F.R^2*profileRatio t := H.time ▸ F.hscale
  have hdim : 4*K*(K+2)≤n+K := by nlinarith only [H.dimension]
  have hq := ht hn F.hK hd t F.R F.lift_sq F.radius_ne H.scale.trace hscale hdim F.e F.he
    (boundedFrequency F.width p.1) (H.shift _ (boundedFrequency_mem F.width F.hw p.1))
    hs hp hf ⟨neg_abs_le t,le_abs_self t⟩
  have hc' : η/2+liftedSmoothTraceCoefficient t K A B+
      scalarReplacementTraceCoefficient t K (realCompactSchwartzTest h hc hh) A≤η := by
    linarith only [hk]
  have hn' := quantumHeatScale_pos F.hd hs hp hf
  rw [quantumHeatScale_eq] at hn' ⊢
  unfold QuantumFrame.primitiveTrace radialTest
  cases H.time
  exact hq.trans (mul_le_mul_of_nonneg_right hc' hn'.le)

end HighDimPolya

end
end

/-! Invariance under rotations of the scalar layer functional. The isometry
acts on both the domain and the frequency variable. Counts are compared
before the positive parts are integrated, so no choice of eigenbasis matters. -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

variable {d : ℕ} {Ω Ω' : Set (Ambient d)} (U : Ambient d ≃ₗᵢ[ℝ] Ambient d)

def domainRotation (hs : MeasurableSet Ω) :
    ComplexDomainL2 Ω →ₗᵢ[ℂ] ComplexDomainL2 (U ⁻¹' Ω) :=
  Lp.compMeasurePreservingₗᵢ ℂ U (U.measurePreserving.restrict_preimage hs)

lemma domainRotation_wave (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] [IsFiniteMeasure (volume.restrict (U ⁻¹' Ω))]
    (ξ : Ambient d) :
    domainRotation U hs (planeWaveVector Ω (U ξ)) = planeWaveVector (U ⁻¹' Ω) ξ := by
  have hm := U.measurePreserving.restrict_preimage hs
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ hm).trans ?_
  filter_upwards [hm.quasiMeasurePreserving.ae (planeWaveVector_coeFn Ω (U ξ)),
    planeWaveVector_coeFn (U ⁻¹' Ω) ξ] with x hx hx'
  rw [Function.comp_apply,hx,hx',planeWave,planeWave,U.inner_map_map]

lemma radial_wave_quadratic (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (u : ComplexDomainL2 Ω) :
    (⟪domainMultiplierCompression hs (radialSymbolTop d) u,u⟫_ℂ).re =
      ∫ ξ,radialSymbol d ξ * ‖⟪planeWaveVector Ω ξ,u⟫_ℂ‖^2 ∂angularFrequencyMeasure d := by
  rw [← positiveMultiplierCompression_eq_domainMultiplierCompression hs (radialSymbol d)
    (radialSymbol_continuous d) (fun ξ => (radialSymbol_pos d ξ).le)
    (integrable_radialSymbol d) (radialSymbolTop d) (radialSymbolTop_coeFn d),
    positiveMultiplierCompression_quadratic hs]
  apply integral_congr_ae
  filter_upwards [angularFourierL2_zeroExtend_coeFn hs u] with ξ h
  rw [h]

lemma radial_wave_preimage (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] [IsFiniteMeasure (volume.restrict (U ⁻¹' Ω))]
    (u : ComplexDomainL2 Ω) :
    (⟪domainMultiplierCompression (hs.preimage U.continuous.measurable) (radialSymbolTop d)
      (domainRotation U hs u),domainRotation U hs u⟫_ℂ).re =
      (⟪domainMultiplierCompression hs (radialSymbolTop d) u,u⟫_ℂ).re := by
  have hm : MeasurePreserving U (angularFrequencyMeasure d) (angularFrequencyMeasure d) :=
    U.measurePreserving.smul_measure _
  rw [radial_wave_quadratic,radial_wave_quadratic,
    ← hm.integral_comp U.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun ξ => radialSymbol d ξ * ‖⟪planeWaveVector Ω ξ,u⟫_ℂ‖^2)]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [← domainRotation_wave U hs ξ,LinearIsometry.inner_map_map]
  simp only [radialSymbol,U.norm_map]

theorem radial_count_isometry_le (hs : MeasurableSet Ω) (hs' : MeasurableSet Ω')
    (hf : volume Ω < ⊤) (h : Ω' = U ⁻¹' Ω) {y : ℝ} (hy : 0 < y) :
    compactInclusiveCount (domainMultiplierCompression hs (radialSymbolTop d)) y ≤
      compactInclusiveCount (domainMultiplierCompression hs' (radialSymbolTop d)) y := by
  subst Ω'
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let : IsFiniteMeasure (volume.restrict (U ⁻¹' Ω)) :=
    ⟨by simpa [ambientIsometry_volume_preimage U hs] using hf⟩
  exact compact_count_isometry_le (radial_compression_isCompactOperator hs)
    (radial_compression_isSelfAdjoint hs) (radial_compression_isCompactOperator hs')
    (radial_compression_isSelfAdjoint hs') hy (domainRotation U hs) (radial_wave_preimage U hs)

theorem radialDp_preimage (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) {y : ℝ} (hy : 0 < y) :
    radialDp (hs.preimage U.continuous.measurable) y = radialDp hs y := by
  have hs' := hs.preimage U.continuous.measurable
  have hf' : volume (U ⁻¹' Ω) < ⊤ := by rwa [ambientIsometry_volume_preimage U hs]
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let : IsFiniteMeasure (volume.restrict (U ⁻¹' Ω)) := ⟨by simpa using hf'⟩
  have hv : realVolume (U ⁻¹' Ω) = realVolume Ω := by
    simp only [realVolume,domainVolume,ambientIsometry_volume_preimage U hs]
  have hsum : (∑' i : RadialEigenIndex hs',max (i.1.re-y) 0) =
      ∑' i : RadialEigenIndex hs,max (i.1.re-y) 0 := by
    unfold RadialEigenIndex
    rw [compact_count_layer (radial_compression_isCompactOperator hs')
      (radial_compression_isSelfAdjoint hs') hy,
      compact_count_layer (radial_compression_isCompactOperator hs)
      (radial_compression_isSelfAdjoint hs) hy]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := hy.trans hx
    have ha : Ω = U.symm ⁻¹' U ⁻¹' Ω := by ext z; simp
    exact congrArg Nat.cast (le_antisymm (radial_count_isometry_le U.symm hs' hs hf' ha hx')
      (radial_count_isometry_le U hs hs' hf rfl hx'))
  unfold radialDp radialPositivePartLoss weylTerm
  rw [hsum,hv,ambientIsometry_heatDeficit_preimage U hs]

theorem radialTest_preimage (h : ℝ → ℝ) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    radialTest h (hs.preimage U.continuous.measurable) = radialTest h hs := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [radialDp_preimage U hs hf hy]

end HighDimPolya

end
end
