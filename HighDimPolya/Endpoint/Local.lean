/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Endpoint.TestTrace
public import HighDimPolya.Forms.Similarity
import Mathlib.Tactic

/-! # Reduction to normalized energy and local tests -/

/-! ## Oscillation Test -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace ENNReal NNReal ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 240000

theorem eventually_primitive_full (h : ℝ → ℝ) (hc : HasCompactSupport h) (hh : ContDiff ℝ ∞ h)
    {δ : ℝ} (hδ : 0<δ) (hz : ∀ y,y<δ → h y=0)
    (t : ℝ) {η : ℝ} (hη : 0<η) :
    ∀ᶠ K : ℕ in atTop,∀ᶠ d : ℕ in atTop,∀ (F : QuantumFrame d K)
      {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)]
      (hs : MeasurableSet Ω),0<volume Ω → volume Ω<⊤ →
      ∀ {L C ε : ℝ},UniformOscillation F Ω t δ L C ε →
      |(∫ y,h y*F.full Ω y)+Real.exp t*quantumHeatScale Ω*radialTest h hs|≤
        η*quantumHeatScale Ω := by
  filter_upwards [eventually_primitive_slice h hc hh hδ hz t hη] with K hK
  filter_upwards [hK] with d hd
  intro F Ω inst hs hp hf L C ε H
  obtain ⟨_,hi,he⟩ := F.full_primitive Ω hh.continuous.measurable
    (hh.continuous.integrable_of_hasCompactSupport hc) hδ hz
  let B := Real.exp t*quantumHeatScale Ω*radialTest h hs
  have hh' : ∀ᵐ p ∂F.law, ‖F.primitiveTrace Ω p h+B‖≤η*quantumHeatScale Ω :=
    Filter.Eventually.of_forall fun p => (Real.norm_eq_abs _).trans_le (hd F hs hp hf H p)
  have hq := norm_integral_le_of_norm_le_const hh'
  rw [integral_add hi (integrable_const B),integral_const,probReal_univ,one_smul,
    Real.norm_eq_abs,mul_one] at hq
  rw [he]
  exact hq

variable {d K : ℕ} {F : QuantumFrame d K} {Ω : Set (Ambient d)}
    [IsFiniteMeasure (volume.restrict Ω)] {t δ L C ε : ℝ}

def CountingFailure {d : ℕ} (c : ℝ) {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (hf : volume Ω<⊤) : Prop :=
  -c*quantumHeatScale Ω < (realDirichletCount ho hf ((d:ℝ)/2):ℝ)-weylTerm Ω ((d:ℝ)/2)

theorem UniformOscillation.test_bound (H : UniformOscillation F Ω t δ L C ε)
    (ho : IsOpen Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    {c : ℝ} (hbad : CountingFailure c ho hf)
    (ht : profile t∈Icc δ L) (hδ : 0<δ)
    (h : ℝ → ℝ) (hc : HasCompactSupport h) (hh : ContDiff ℝ ∞ h) (hn : ∀ y,0≤h y)
    (hnear : ∀ y,h y≠0 → y∈Icc δ L ∧ C*|profile t-y|≤ε)
    {η : ℝ} (he : |(∫ y,h y*F.full Ω y)+Real.exp t*quantumHeatScale Ω*radialTest h ho.measurableSet|≤
        (Real.exp t*η)*quantumHeatScale Ω) :
    radialTest h ho.measurableSet ≤ (c+2*ε)*Real.exp (-t)*(∫ y,h y)+η := by
  have hi : Integrable h := hh.continuous.integrable_of_hasCompactSupport hc
  have hz (y) (hy : y<δ) : h y=0 := by
    by_contra hn
    exact hy.not_ge (hnear y hn).1.1
  have hQ := quantumHeatScale_pos F.hd ho.measurableSet hp hf
  have htrial : -c*quantumHeatScale Ω < F.full Ω (profile t) := by
    rw [← H.time]
    exact lt_of_lt_of_le hbad (F.full_trial ho hf)
  have hb : (∫ y,h y)*(-(c+2*ε)*quantumHeatScale Ω)≤∫ y,h y*F.full Ω y := by
    rw [← integral_mul_const]
    apply integral_mono (hi.mul_const _) (F.full_primitive Ω hh.continuous.measurable hi hδ hz).1
    intro y
    by_cases h0 : h y=0
    · simp [h0]
    apply mul_le_mul_of_nonneg_left _ (hn y)
    obtain ⟨hy,hy'⟩ := hnear y h0
    have hx := (le_abs_self _).trans (H.oscillation _ ht _ hy)
    linarith only [hx,htrial,mul_le_mul_of_nonneg_right hy' hQ.le]
  apply (mul_le_mul_iff_of_pos_left (mul_pos (Real.exp_pos t) hQ)).mp
  rw [Real.exp_neg]
  have heq : Real.exp t*quantumHeatScale Ω*((c+2*ε)*(Real.exp t)⁻¹*(∫ y,h y)+η)=
      (c+2*ε)*(∫ y,h y)*quantumHeatScale Ω + Real.exp t*η*quantumHeatScale Ω := by
    field_simp
  rw [heq]
  linarith only [hb,(abs_le.mp he).2]

end HighDimPolya

end
end

/-! ## Counting Dilation -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

variable {d : ℕ} {Ω : Set (Ambient d)} {c : ℝ}

lemma CountingFailure.permute (U : Ambient d ≃ₗᵢ[ℝ] Ambient d) (σ : Equiv.Perm (Fin d))
    (h : ∀ i, U (coordinate i) = coordinate (σ i))
    {ho : IsOpen Ω} {hf : volume Ω < ⊤} (hf' : volume (U ⁻¹' Ω) < ⊤)
    (hbad : CountingFailure c ho hf) : CountingFailure c (ho.preimage U.continuous) hf' := by
  have hw : weylTerm (U ⁻¹' Ω) ((d:ℝ)/2) = weylTerm Ω ((d:ℝ)/2) := by
    rw [weylTerm,weylTerm,realVolume,domainVolume,ambientIsometry_volume_preimage U ho.measurableSet]
    rfl
  unfold CountingFailure at *
  rw [quantumHeatScale_eq,hw,ambientIsometry_heatDeficit_preimage U ho.measurableSet,
    ← quantumHeatScale_eq]
  exact hbad.trans_le (sub_le_sub (Nat.cast_le.mpr
    (AxisSimilarity.count_permute U σ h ho hf hf' ((d:ℝ)/2))) le_rfl)

/-- Reduction from arbitrary positive energy to the normalized threshold d/2.
The dimension and both quantifiers over finite-volume domains are unchanged. -/
theorem counting_of_normalized (hd : 0 < d)
    (h : ∀ Ω : Set (Ambient d), ∀ ho : IsOpen Ω,
      0 < volume Ω → ∀ hf : volume Ω < ⊤, ¬ CountingFailure c ho hf)
    (ho : IsOpen Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤) {E : ℝ} (he : 0 < E) :
    (realDirichletCount ho hf E : ℝ) ≤ (1 - c * heatDeficit Ω E) * weylTerm Ω E := by
  let b := Real.sqrt (((d:ℝ)/2)/E)
  have hb : 0 < b := by unfold b; positivity
  let A := AxisSimilarity.dilation d hb
  have hs : b^2 * E = (d:ℝ)/2 := by
    rw [show b^2 = ((d:ℝ)/2)/E from Real.sq_sqrt (by positivity),div_mul_cancel₀ _ he.ne']
  have hv := A.volume_preimage ho.measurableSet
  have hp' : 0 < volume (A.P ⁻¹' Ω) := hv.symm ▸ ENNReal.mul_pos A.hk.ne' hp.ne'
  have hf' : volume (A.P ⁻¹' Ω) < ⊤ := hv.symm ▸ ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr A.hfin) hf
  have hh := h _ (ho.preimage A.P.continuous) hp' hf'
  unfold CountingFailure at hh
  rw [not_lt,quantumHeatScale_eq,← hs] at hh
  have hw : weylTerm (A.P ⁻¹' Ω) (b^2*E) = weylTerm Ω E :=
    AxisSimilarity.dilation_weyl hb ho.measurableSet he
  have ha : heatDeficit (A.P ⁻¹' Ω) (b^2*E) = heatDeficit Ω E :=
    AxisSimilarity.dilation_deficit hd hb ho.measurableSet he
  rw [hw,ha] at hh
  have hl : (realDirichletCount ho hf E : ℝ) ≤
      (realDirichletCount (ho.preimage A.P.continuous) hf' (b^2*E) : ℝ) :=
    Nat.cast_le.mpr (A.count_le ho hf hf' E)
  linarith only [hh,hl]

end HighDimPolya

end
end

/-! Local scalar tests under failure of the normalized counting estimate.
The coefficient a is chosen strictly above c and below one. It absorbs both
the tolerance in the oscillation estimate and the variation of the weight. -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 210000

lemma profileWeight_continuousAt {y : ℝ} (hy : 0 < y) : ContinuousAt profileWeight y := by
  have he : Real.exp (4*y) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).ne'
  unfold profileWeight profileInverse
  exact ((((continuousAt_const.mul continuousAt_id).rexp.sub
    continuousAt_const).log he).div_const 4).neg.rexp

lemma integrable_test_weight {h : ℝ → ℝ} (hc : HasCompactSupport h) (hh : Continuous h)
    {δ : ℝ} (hδ : 0 < δ) (hz : ∀ y,y < δ → h y = 0) :
    Integrable (fun y => h y * profileWeight y) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ (hc.mul_right (f':=profileWeight))
  apply continuous_iff_continuousAt.mpr
  intro y
  rcases lt_or_ge y δ with hy|hy
  · refine (continuousAt_const (y:= (0:ℝ))).congr ?_
    filter_upwards [eventually_lt_nhds hy] with z hz'
    rw [hz z hz',zero_mul]
  exact hh.continuousAt.mul (profileWeight_continuousAt (hδ.trans_le hy))

lemma integrable_test_deriv {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)]
    {h : ℝ → ℝ} (hc : HasCompactSupport h) (hh : ContDiff ℝ ∞ h) :
    IntegrableOn (fun y => radialDp hs y * deriv h y) (Ioi (0:ℝ)) := by
  have hdc := hh.continuous_deriv (by simp)
  obtain ⟨C,hC⟩ := hc.deriv.exists_bound_of_continuous hdc
  exact Integrable.mul_bdd (integrableOn_radialDp hs) hdc.aestronglyMeasurable (.of_forall hC)

structure TestEstimate (c a : ℝ) (h : ℝ → ℝ) : Prop where
  integrable : Integrable (fun y => h y * profileWeight y)
  bound : ∀ η : ℝ, 0 < η → ∀ᶠ d : ℕ in atTop, ∀ Ω : Set (Ambient d), ∀ ho : IsOpen Ω,
    0 < volume Ω → ∀ hf : volume Ω < ⊤, CountingFailure c ho hf →
      radialTest h ho.measurableSet ≤ a * (∫ y,h y * profileWeight y) + η

variable {c a : ℝ}

lemma TestEstimate.zero : TestEstimate c a 0 := by
  constructor
  · simp
  intro η hη
  filter_upwards with d
  intro Ω ho hp hf hbad
  simpa [radialTest] using hη.le

lemma TestEstimate.add {g h : ℝ → ℝ} (G : TestEstimate c a g) (H : TestEstimate c a h)
    (gc : HasCompactSupport g) (gd : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport h) (hd : ContDiff ℝ ∞ h) : TestEstimate c a (g+h) := by
  constructor
  · simp only [Pi.add_apply,add_mul]
    exact G.integrable.add H.integrable
  intro η hη
  filter_upwards [G.bound _ (half_pos hη),H.bound _ (half_pos hη)] with d hg hh
  intro Ω ho hp hf hbad
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  have hder (y : ℝ) : deriv (g+h) y = deriv g y + deriv h y :=
    deriv_add (gd.differentiable (by simp) y) (hd.differentiable (by simp) y)
  have he : radialTest (g+h) ho.measurableSet =
      radialTest g ho.measurableSet + radialTest h ho.measurableSet := by
    unfold radialTest
    simp_rw [hder,mul_add]
    rw [integral_add (integrable_test_deriv _ gc gd) (integrable_test_deriv _ hc hd)]
  simp only [he,Pi.add_apply,add_mul,integral_add G.integrable H.integrable]
  linarith only [hg Ω ho hp hf hbad,hh Ω ho hp hf hbad]

/-- A fixed neighborhood works for every smooth test supported there.
The test is chosen before the auxiliary axis count and dimension thresholds. -/
theorem exists_local_testEstimate (hca : c < a) {x : ℝ} (hx : 0 < x) :
    ∃ r : ℝ,0 < r ∧ ∀ h : ℝ → ℝ, HasCompactSupport h → ContDiff ℝ ∞ h →
      (∀ y,0 ≤ h y) → Function.support h ⊆ ball x r → TestEstimate c a h := by
  let t := profileInverse x
  let δ := x/2
  let L := x+1
  let ε := (a-c)/4
  have hε : 0 < ε := by unfold ε; linarith
  have hδ : 0 < δ := half_pos hx
  have ht : profile t = x := profile_profileInverse hx
  have hdx : δ < x := half_lt_self hx
  have hxl : x < L := by unfold L; linarith
  obtain ⟨C,hC,hK⟩ := exists_uniform_oscillation t hδ L hε
  have hi : (c+2*ε)*Real.exp (-t) < a*profileWeight x :=
    mul_lt_mul_of_pos_right (by unfold ε; linarith) (profileWeight_pos x)
  have hcont : ContinuousAt (fun y => C*|profile t-y|) x :=
    continuousAt_const.mul (continuousAt_const.sub continuousAt_id).abs
  have hv : {y | y∈Icc δ L ∧ C*|profile t-y|≤ε ∧
      (c+2*ε)*Real.exp (-t) ≤ a*profileWeight y} ∈ 𝓝 x := by
    filter_upwards [lt_mem_nhds hdx,eventually_lt_nhds hxl,
      hcont.eventually_lt continuousAt_const (by simpa [ht] using hε),
      continuousAt_const.eventually_lt (continuousAt_const.mul (profileWeight_continuousAt hx)) hi]
      with y h1 h2 h3 h4
    exact ⟨⟨h1.le,h2.le⟩,h3.le,h4.le⟩
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨r,hr,?_⟩
  intro h hc hh hn hs
  have hnear (y : ℝ) (hy : h y≠0) : y∈Icc δ L ∧ C*|profile t-y|≤ε :=
    ⟨(hr' (hs hy)).1,(hr' (hs hy)).2.1⟩
  have hz (y : ℝ) (hy : y<δ) : h y=0 := by
    by_contra h'
    exact hy.not_ge (hnear y h').1.1
  have hw := integrable_test_weight hc hh.continuous hδ hz
  refine ⟨hw,?_⟩
  have hweight : (c+2*ε)*Real.exp (-t)*(∫ y,h y) ≤ a * (∫ y,h y * profileWeight y) := by
    rw [← integral_const_mul,← integral_const_mul]
    apply integral_mono ((hh.continuous.integrable_of_hasCompactSupport hc).const_mul _)
      (hw.const_mul a)
    intro y
    by_cases hy : h y=0
    · simp [hy]
    simpa only [mul_assoc,mul_comm (profileWeight y) (h y)] using
      mul_le_mul_of_nonneg_right (hr' (hs hy)).2.2 (hn y)
  intro η hη
  obtain ⟨K,hU,hT⟩ := (hK.and (eventually_primitive_full h hc hh hδ hz t
    (mul_pos (Real.exp_pos t) hη))).exists
  filter_upwards [hU,hT] with d hU' hT'
  intro Ω ho hp hf hbad
  obtain ⟨U,F,⟨σ,hσ⟩,H⟩ := hU' Ω ho.measurableSet hp hf
  have hv := ambientIsometry_volume_preimage U ho.measurableSet
  have hp' : 0 < volume (U ⁻¹' Ω) := hv.symm ▸ hp
  have hf' : volume (U ⁻¹' Ω) < ⊤ := hv.symm ▸ hf
  let : IsFiniteMeasure (volume.restrict (U ⁻¹' Ω)) := ⟨by simpa using hf'⟩
  have hb := hbad.permute U σ hσ hf'
  have hL := H.test_bound (ho.preimage U.continuous) hp' hf' hb
    (ht.symm ▸ show x ∈ Icc δ L from ⟨hdx.le,hxl.le⟩) hδ h hc hh hn hnear
    (hT' F (ho.preimage U.continuous).measurableSet hp' hf' H)
  rw [← radialTest_preimage U h ho.measurableSet hf]
  exact hL.trans (add_le_add_left hweight _)

end HighDimPolya

end
end
