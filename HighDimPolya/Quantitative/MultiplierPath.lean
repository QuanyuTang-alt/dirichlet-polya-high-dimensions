/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.ResolventHolomorphic
import Mathlib.Tactic

/-! # From a continued sectorial symbol to a bound for individual counts -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology Real ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

def parameterBox : Set ℂ := Icc 0 1 ×ℂ Icc 0 1

def parameterInterior : Set ℂ := Ioo 0 1 ×ℂ Ioo 0 1

lemma parameterBox_real {x : ℝ} (hx : x ∈ Icc 0 1) : (x:ℂ) ∈ parameterBox :=
  ⟨hx,by simp⟩

lemma parameterBox_mem {z : ℂ} (hz : z ∈ parameterInterior) : parameterBox ∈ 𝓝 z :=
  Filter.mem_of_superset ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hz)
    (fun _ hw => ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩)

/-- Data about the continued symbol alone. The estimates on the two
resolvents and holomorphy of their trace difference follow from these data. -/
structure SectorialSymbol {d : ℕ} (g : ℝ → Ambient d → ℝ) (β : ℝ) where
  Q : ℂ → Lp ℂ ⊤ (angularFrequencyMeasure d)
  real : ∀ x ∈ Icc (0:ℝ) 1, (Q x : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
    fun ξ => (g x ξ : ℂ)
  support : Set (Ambient d)
  measurable : MeasurableSet support
  finite : angularFrequencyMeasure d support < ⊤
  vanishes : ∀ z ∈ parameterBox, ∀ᵐ ξ ∂angularFrequencyMeasure d, ξ ∉ support → Q z ξ = 0
  cont : ContinuousOn Q parameterBox
  diff : ∀ z ∈ parameterInterior, DifferentiableAt ℂ Q z
  pos : 0 < β
  small : β ≤ 1
  sector : ∀ z ∈ parameterBox, ∀ᵐ ξ ∂angularFrequencyMeasure d,
    sectorWeight (β*z.im) (Q z ξ) ≤ 0

namespace SectorialSymbol
variable {d : ℕ} {g : ℝ → Ambient d → ℝ} {β : ℝ} (D : SectorialSymbol g β)

theorem mem2 {z : ℂ} (hz : z ∈ parameterBox) :
    MemLp (D.Q z : Ambient d → ℂ) 2 (angularFrequencyMeasure d) := by
  let μ := angularFrequencyMeasure d
  let μ' := μ.restrict D.support
  have : IsFiniteMeasure μ' := ⟨by simpa [μ',μ] using D.finite⟩
  have hp := (Lp.memLp (D.Q z)).restrict D.support
  have hi : MemLp (D.Q z : Ambient d → ℂ) 2 μ' := hp.mono_exponent le_top
  have he : D.support.indicator (D.Q z : Ambient d → ℂ) =ᵐ[μ] (D.Q z : Ambient d → ℂ) := by
    filter_upwards [D.vanishes z hz] with ξ hξ
    by_cases hx : ξ ∈ D.support
    · simp [hx]
    · simp [hx,hξ hx]
  exact MemLp.ae_eq he ((memLp_indicator_iff_restrict D.measurable.nullMeasurableSet).mpr hi)

include D in
theorem rate_mem {z : ℂ} (hz : z ∈ parameterBox) : β*z.im ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg D.pos.le hz.2.1, (mul_le_of_le_one_right D.pos.le hz.2.2).trans D.small⟩

include D in
theorem separation {ε l s : ℝ} (he : ε ≤ l) (hs : 3*l ≤ s)
    {z : ℂ} (hz : z ∈ parameterBox) :
    β*l*z.im ≤ sectorWeight (β*z.im) (poissonPoint ε s)/2 := by
  simp only [sectorWeight,poissonPoint_re,poissonPoint_im]
  linarith only [mul_nonneg (D.rate_mem hz).1 (show 0 ≤ s-ε-2*l by linarith),sq_nonneg ε]

variable {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)]
    (hs : MeasurableSet Ω)
    {ι κ : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include b in
theorem resolvents {ε l s : ℝ} (hl : 0 < l) (he : ε ∈ Ioc 0 l) (h : 3*l ≤ s)
    {z : ℂ} (hz : z ∈ parameterBox) :
    poissonPoint ε s ∈ resolventSet ℂ (boundedMultiplier _ (D.Q z)) ∧
    poissonPoint ε s ∈ resolventSet ℂ (domainMultiplierCompression hs (D.Q z)) := by
  have hpos : 0 < sectorWeight (β*z.im) (poissonPoint ε s) := by
    rw [sectorWeight,poissonPoint_re,poissonPoint_im]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (D.rate_mem hz).1
      (by linarith [he.2])) (sq_pos_of_pos he.1)
  have ht := multiplier_sector_resolvent hs _ (D.mem2 hz) b (D.rate_mem hz) (D.sector z hz) hpos
  exact ⟨ht.1,ht.2.1⟩

def trace (ε : ℝ) (z : ℂ) (s : ℝ) :=
  relativeCompressionResolventTrace (domainFourierIsometry hs)
    (boundedMultiplier _ (D.Q z)) b (poissonPoint ε s)

include c in
theorem trace_continuousOn {X : Type*} [TopologicalSpace X] {T : Set X}
    {l ε : ℝ} (hl : 0 < l) (he : ε ∈ Ioc 0 l)
    {z : X → ℂ} {s : X → ℝ} (hz : ContinuousOn z T) (hw : ContinuousOn s T)
    (hbox : MapsTo z T parameterBox) (hs' : ∀ x ∈ T, 3*l ≤ s x) :
    ContinuousOn (fun x => D.trace hs b ε (z x) (s x)) T := by
  obtain ⟨W,hW,hcut⟩ := exists_fourier_cut hs D.measurable D.finite b
  have hM : ContinuousOn (fun x => boundedMultiplier _ (D.Q (z x))) T :=
    (boundedMultiplierComplexMap _).continuous.comp_continuousOn (D.cont.comp hz hbox)
  have hc : Continuous (poissonPoint ε) := by unfold poissonPoint; fun_prop
  exact relative_trace_continuousOn (domainFourierIsometry hs) W b c hW hM
    (hc.comp_continuousOn hw) (fun x hx => hcut _ (D.vanishes _ (hbox hx)))
    (fun x hx => D.resolvents hs b hl he (hs' x hx) (hbox hx))

include c in
theorem trace_diff {l ε s : ℝ} (hl : 0 < l) (he : ε ∈ Ioc 0 l) (hw : 3*l ≤ s)
    {z : ℂ} (hz : z ∈ parameterInterior) :
    DifferentiableAt ℂ (fun w => D.trace hs b ε w s) z := by
  obtain ⟨W,hW,hcut⟩ := exists_fourier_cut hs D.measurable D.finite b
  have hM : DifferentiableAt ℂ (fun w => boundedMultiplier _ (D.Q w)) z :=
    (boundedMultiplierComplexMap _).differentiableAt.comp z (D.diff z hz)
  refine relative_trace_differentiableAt (domainFourierIsometry hs) W b c hW hM
    (differentiableAt_const (poissonPoint ε s)) ?_
  filter_upwards [parameterBox_mem hz] with w hw'
  exact ⟨hcut _ (D.vanishes w hw'),D.resolvents hs b hl he hw hw'⟩

theorem trace_vertical {l ε s B : ℝ} (hl : 0 < l) (he : ε ∈ Ioc 0 l) (hw : 3*l ≤ s)
    (hB : 0 ≤ B) (hcomm : ∀ z ∈ parameterBox, hilbertSchmidtEnergy
      (fourierMultiplierCommutator hs (D.Q z)) c ≤ ENNReal.ofReal B) :
    VerticalTraceBound (fun x : ℝ => D.trace hs b ε x s) ((β*l)⁻¹^3 * B) := by
  refine ⟨1,zero_lt_one,le_rfl,fun w => D.trace hs b ε w s, fun _ _ => rfl, ?_,?_,?_⟩
  · exact D.trace_continuousOn hs b c hl he continuousOn_id continuousOn_const
      (fun _ hx => hx) (fun _ _ => hw)
  · exact fun _ hz => D.trace_diff hs b c hl he hw hz
  intro z hz
  have h : z ∈ parameterBox := ⟨hz.1,Ioc_subset_Icc_self hz.2⟩
  rw [one_pow,one_mul]
  exact multiplier_sector_trace hs _ (D.mem2 h) b c (D.rate_mem h) (D.sector z h)
    hz.2.1 (mul_pos D.pos hl) (D.separation he.2 hw h) hB (hcomm z h)


include D in
theorem integral_bound (h₁ : ∀ x, Integrable (g x) (angularFrequencyMeasure d)) :
    ∃ A : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∫ ξ, g x ξ ∂angularFrequencyMeasure d ≤ A := by
  obtain ⟨C,hC⟩ := (show IsCompact parameterBox from
    isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn D.cont
  refine ⟨∫ ξ, D.support.indicator (fun _ => C) ξ ∂angularFrequencyMeasure d, ?_⟩
  intro x hx
  have hz := parameterBox_real hx
  have hq : ∀ᵐ ξ ∂angularFrequencyMeasure d, ‖D.Q x ξ‖ ≤ ‖D.Q x‖ := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup (D.Q x : Ambient d → ℂ)
      (angularFrequencyMeasure d)] with ξ hξ
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable (D.Q x)), ← Lp.eNorm_def] at hξ
    simpa only [toReal_eNorm] using ENNReal.toReal_mono eNorm_ne_top hξ
  refine integral_mono_ae (h₁ x)
    ((integrable_indicator_iff D.measurable).mpr (integrableOn_const D.finite.ne)) ?_
  filter_upwards [D.real x hx, D.vanishes _ hz, hq] with ξ hξ hv hq'
  by_cases he : ξ ∈ D.support
  · rw [indicator_of_mem he]
    rw [hξ, Complex.norm_real, Real.norm_eq_abs] at hq'
    exact (le_abs_self _).trans (hq'.trans (hC _ hz))
  · rw [indicator_of_notMem he]
    exact (Complex.ofReal_eq_zero.mp (hξ.symm.trans (hv he))).le

end SectorialSymbol

/-- Single-patch estimate after averaging. The coefficient β measures
the sector opening and B bounds the squared commutator norm. -/
theorem sectorial_count_average :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {d : ℕ} {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)]
        (hs : MeasurableSet Ω) {g : ℝ → Ambient d → ℝ} {β : ℝ}
        (D : SectorialSymbol g β) (hg : ∀ x, Continuous (g x))
        (h₀ : ∀ x ξ, 0 ≤ g x ξ) (h₁ : ∀ x, Integrable (g x) (angularFrequencyMeasure d))
        {ι κ : Type*} [Countable ι] [Countable κ]
        (_b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
        (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
        {B l y y' : ℝ}, 0 < l → 3*l ≤ y → y ≤ y' → 0 ≤ B →
      (∀ z ∈ parameterBox, hilbertSchmidtEnergy (fourierMultiplierCommutator hs (D.Q z)) c
        ≤ ENNReal.ofReal B) →
      |∫ v, countErrorDifference (Ω := Ω) g hg h₀ h₁ y y' (meanSix v) ∂blockLaw| ≤
        K * ((β*l)⁻¹^3 * B) * (y' - y) := by
  obtain ⟨K,hK,h⟩ := individual_count_average
  refine ⟨K,hK,?_⟩
  intro d Ω _ hs g β D hg h₀ h₁ ι κ _ _ b c B l y y' hl hy hy' hB hcomm
  obtain ⟨A,hA⟩ := D.integral_bound h₁
  have hβ := D.pos
  refine h hs g hg h₀ h₁ (fun x => D.Q x) b c (A := realVolume Ω * A)
    hl hy hy' (by positivity) (fun x hx => mul_le_mul_of_nonneg_left (hA x hx)
      (show 0 ≤ realVolume Ω from ENNReal.toReal_nonneg)) D.real
      (fun _ hx => D.mem2 (parameterBox_real hx)) ?_ ?_
  · intro ε he
    have hz : Continuous (fun u : ℝ × ℝ => (u.1:ℂ)) :=
      Complex.continuous_ofReal.comp continuous_fst
    exact D.trace_continuousOn hs b c hl he hz.continuousOn continuous_snd.continuousOn
      (fun _ hx => parameterBox_real hx.1) (fun _ hx => hy.trans hx.2.1)
  · intro ε he s hs'
    exact D.trace_vertical hs b c hl he (hy.trans hs'.1.le) hB hcomm

end HighDimPolya.Quantitative
