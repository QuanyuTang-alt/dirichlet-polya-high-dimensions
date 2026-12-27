/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.ResolventCount
public import HighDimPolya.Quantitative.BoundaryAverage
import Mathlib.Tactic

/-! # Averaging the individual counting errors via a holomorphic trace -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Set Filter MeasureTheory
open scoped Topology Real ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The boundary-value hypotheses only concern one parameter. In particular,
the growth bound is uniform as the Poisson height tends to zero. -/
def VerticalTraceBound (F : ℝ → ℂ) (M : ℝ) : Prop :=
  ∃ H : ℝ, 0 < H ∧ H ≤ 1 ∧ ∃ G : ℂ → ℂ,
    (∀ x ∈ Icc (0 : ℝ) 1, F x = G x) ∧
    ContinuousOn G (Icc 0 1 ×ℂ Icc 0 H) ∧
    (∀ z ∈ Ioo 0 1 ×ℂ Ioo 0 H, DifferentiableAt ℂ G z) ∧
    (∀ z ∈ Icc 0 1 ×ℂ Ioc 0 H, z.im^3 * ‖G z‖ ≤ H^3*M)

def blockCube : Set UniformBlock := {v | ∀ i, v i ∈ Icc 0 1}

lemma blockCube_compact : IsCompact blockCube := isCompact_pi_infinite fun _ => isCompact_Icc

theorem verticalTraceBound_average :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {M : ℝ}, 0 ≤ M → ∀ {F : ℝ → ℂ}, VerticalTraceBound F M →
      ‖∫ v, (F (meanSix v)).im ∂blockLaw‖ ≤ K*M := by
  obtain ⟨K,hK,h⟩ := meanSix_boundary_average
  refine ⟨K,hK,?_⟩
  rintro M hM F ⟨H,hH,hH',G,he,hc,hd,hm⟩
  have hcont : ContinuousOn (fun v => G (meanSix v)) blockCube :=
    hc.comp (Complex.continuous_ofReal.comp meanSix_continuous).continuousOn (fun v hv =>
      ⟨by simpa using meanSix_mem hv, by simp [hH.le]⟩)
  have hi : Integrable (fun v => G (meanSix v)) blockLaw := by
    rw [← Measure.restrict_eq_self_of_ae_mem
      (show ∀ᵐ v ∂blockLaw, v ∈ blockCube from ae_block_mem)]
    exact hcont.integrableOn_compact blockCube_compact
  have heq : (∫ v, (F (meanSix v)).im ∂blockLaw) =
      (∫ v, G (meanSix v) ∂blockLaw).im := by
    refine Eq.trans ?_ (integral_im hi)
    apply integral_congr_ae
    filter_upwards [ae_block_mem] with v hv
    rw [he _ (meanSix_mem hv)]
    rfl
  rw [heq, Real.norm_eq_abs]
  exact (Complex.abs_im_le_norm _).trans (h hH hH' hM G hc hd hm)

theorem integrated_verticalTraceBound_average :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {M y y' : ℝ}, 0 ≤ M → y ≤ y' →
      ∀ {F : ℝ → ℝ → ℂ}, ContinuousOn (Function.uncurry F) (Icc 0 1 ×ˢ Icc y y') →
      (∀ s ∈ Ioc y y', VerticalTraceBound (fun x => F x s) M) →
      Integrable (fun v => ∫ s in Ioc y y', (F (meanSix v) s).im) blockLaw ∧
      ‖∫ v, ∫ s in Ioc y y', (F (meanSix v) s).im ∂volume ∂blockLaw‖ ≤ K*M*(y'-y) := by
  obtain ⟨K,hK,h⟩ := verticalTraceBound_average
  refine ⟨K,hK,?_⟩
  intro M y y' hM hy F hC hF
  let p := fun v s => (F (meanSix v) s).im
  have ht : Continuous (fun u : UniformBlock × ℝ => (meanSix u.1,u.2)) :=
    (meanSix_continuous.comp continuous_fst).prodMk continuous_snd
  have hm : MapsTo (fun u : UniformBlock × ℝ => (meanSix u.1,u.2))
      (blockCube ×ˢ Icc y y') (Icc 0 1 ×ˢ Icc y y') :=
    fun _ hu => ⟨meanSix_mem hu.1, hu.2⟩
  have hc : ContinuousOn (Function.uncurry p) (blockCube ×ˢ Icc y y') := by
    have hh := Complex.continuous_im.comp_continuousOn (hC.comp ht.continuousOn hm)
    exact hh
  have hi : Integrable (Function.uncurry p) (blockLaw.prod (volume.restrict (Ioc y y'))) := by
    rw [← Measure.restrict_eq_self_of_ae_mem
      (show ∀ᵐ v ∂blockLaw, v ∈ blockCube from ae_block_mem), Measure.prod_restrict]
    exact (hc.integrableOn_compact (blockCube_compact.prod isCompact_Icc)).mono_set
      (prod_mono Subset.rfl Ioc_subset_Icc_self)
  refine ⟨hi.integral_prod_left, ?_⟩
  change ‖∫ v, ∫ s in Ioc y y', p v s ∂volume ∂blockLaw‖ ≤ _
  rw [integral_integral_swap hi]
  have hh := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := fun s => ∫ v, p v s ∂blockLaw) (C := K*M) (measure_Ioc_lt_top (a := y) (b := y'))
    (fun s hs => h (F := fun x => F x s) hM (hF s hs))
  rw [Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hy)] at hh
  exact hh

section
variable {d : ℕ} {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)]
    (hs : MeasurableSet Ω)
    (g : ℝ → Ambient d → ℝ) (hg : ∀ x, Continuous (g x))
    (h₀ : ∀ x ξ, 0 ≤ g x ξ) (h₁ : ∀ x, Integrable (g x) (angularFrequencyMeasure d))
    (Q : ℝ → Lp ℂ ⊤ (angularFrequencyMeasure d))
    {ι κ : Type*} [Countable ι] [Countable κ]
    (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

def individualTrace (ε x s : ℝ) :=
  relativeCompressionResolventTrace (domainFourierIsometry hs)
    (boundedMultiplier _ (Q x)) b (poissonPoint ε s)

def countErrorDifference (y y' x : ℝ) :=
  countError Ω (g x) (hg x) (h₀ x) (h₁ x) y' - countError Ω (g x) (hg x) (h₀ x) (h₁ x) y

def poissonErrorDifference (y y' ε x : ℝ) :=
  poissonError Ω (g x) (hg x) (h₀ x) (h₁ x) ε y' -
    poissonError Ω (g x) (hg x) (h₀ x) (h₁ x) ε y

include c in
theorem individualTrace_eq
    (hQ : ∀ x ∈ Icc (0:ℝ) 1, (Q x : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (g x ξ : ℂ))
    (h₂ : ∀ x ∈ Icc (0:ℝ) 1, MemLp (Q x : Ambient d → ℂ) 2 (angularFrequencyMeasure d))
    {l ε y y' : ℝ} (hl : 0 < l) (hy : 3*l ≤ y) (hy' : y ≤ y') (he : 0 < ε) (he' : ε ≤ l) :
    (fun v => poissonErrorDifference (Ω := Ω) g hg h₀ h₁ y y' ε (meanSix v)) =ᵐ[blockLaw]
      fun v => ∫ s in Ioc y y', (individualTrace hs Q b ε (meanSix v) s).im := by
  filter_upwards [ae_block_mem] with v hv
  have hx := meanSix_mem hv
  exact poissonError_difference hs (g _) (hg _) (h₀ _) (h₁ _) (Q _)
    (hQ _ hx) (h₂ _ hx) b c hl hy hy' he he'

theorem individualTrace_limit {A l y y' : ℝ} (hl : 0 < l) (hy : 3*l ≤ y) (hy' : y ≤ y')
    (hA : ∀ x ∈ Icc (0:ℝ) 1, realVolume Ω * (∫ ξ, g x ξ ∂angularFrequencyMeasure d) ≤ A)
    (hi : ∀ᶠ ε in 𝓝[>] 0,
      Integrable (fun v => poissonErrorDifference (Ω := Ω) g hg h₀ h₁ y y' ε (meanSix v)) blockLaw) :
    Tendsto (fun ε => ∫ v, poissonErrorDifference (Ω := Ω) g hg h₀ h₁ y y' ε (meanSix v) ∂blockLaw)
      (𝓝[>] 0) (𝓝 (π * ∫ v, countErrorDifference (Ω := Ω) g hg h₀ h₁ y y' (meanSix v) ∂blockLaw)) := by
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * (2*(π/l)*A))
    (hi.mono fun _ h => h.aestronglyMeasurable) ?_ (integrable_const _) ?_
  · filter_upwards [Ioo_mem_nhdsGT hl] with ε he
    filter_upwards [ae_block_mem] with v hv
    have hb (s : ℝ) (hs : 3*l ≤ s) :
        ‖poissonError Ω (g (meanSix v)) (hg _) (h₀ _) (h₁ _) ε s‖ ≤ 2*(π/l)*A :=
      (poissonError_bound Ω _ _ _ _ hl hs he.1 he.2.le).trans
        (mul_le_mul_of_nonneg_left (hA _ (meanSix_mem hv)) (by positivity))
    rw [poissonErrorDifference,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hb _ (hy.trans hy')) (hb _ hy))
  · filter_upwards with v
    have hh (s : ℝ) (hs : 3*l ≤ s) :=
      poissonError_tendsto Ω (g (meanSix v)) (hg _) (h₀ _) (h₁ _) (y := s) (by linarith)
    rw [countErrorDifference,mul_sub]
    exact (hh y' (hy.trans hy')).sub (hh y hy)
end


/-- Uniform cubic control of the continued trace implies the individual
count estimate. The constant is independent of dimension, measure, symbol,
and the two positive levels. -/
theorem individual_count_average :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {d : ℕ} {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)]
        (hs : MeasurableSet Ω)
        (g : ℝ → Ambient d → ℝ) (hg : ∀ x, Continuous (g x))
        (h₀ : ∀ x ξ, 0 ≤ g x ξ) (h₁ : ∀ x, Integrable (g x) (angularFrequencyMeasure d))
        (Q : ℝ → Lp ℂ ⊤ (angularFrequencyMeasure d))
        {ι κ : Type*} [Countable ι] [Countable κ]
        (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
        (_c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
        {A M l y y' : ℝ},
      0 < l → 3*l ≤ y → y ≤ y' → 0 ≤ M →
      (∀ x ∈ Icc (0:ℝ) 1, realVolume Ω * (∫ ξ, g x ξ ∂angularFrequencyMeasure d) ≤ A) →
      (∀ x ∈ Icc (0:ℝ) 1, (Q x : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
        fun ξ => (g x ξ : ℂ)) →
      (∀ x ∈ Icc (0:ℝ) 1, MemLp (Q x : Ambient d → ℂ) 2 (angularFrequencyMeasure d)) →
      (∀ ε ∈ Ioc 0 l, ContinuousOn (Function.uncurry (individualTrace hs Q b ε))
        (Icc 0 1 ×ˢ Icc y y')) →
      (∀ ε ∈ Ioc 0 l, ∀ s ∈ Ioc y y',
        VerticalTraceBound (fun x => individualTrace hs Q b ε x s) M) →
      |∫ v, countErrorDifference (Ω := Ω) g hg h₀ h₁ y y' (meanSix v) ∂blockLaw| ≤
        K * M * (y' - y) := by
  obtain ⟨K,hK,h⟩ := integrated_verticalTraceBound_average
  refine ⟨K,hK,?_⟩
  intro d Ω _ hs g hg h₀ h₁ Q ι κ _ _ b c A M l y y' hl hy hy' hM hA hQ h₂ hc hm
  let p := fun ε v => poissonErrorDifference (Ω := Ω) g hg h₀ h₁ y y' ε (meanSix v)
  have hh : ∀ᶠ ε in 𝓝[>] (0:ℝ), Integrable (p ε) blockLaw ∧
      ‖∫ v, p ε v ∂blockLaw‖ ≤ K*M*(y'-y) := by
    filter_upwards [Ioo_mem_nhdsGT hl] with ε he
    have hε : ε ∈ Ioc 0 l := Ioo_subset_Ioc_self he
    have heq := individualTrace_eq hs g hg h₀ h₁ Q b c hQ h₂ hl hy hy' he.1 he.2.le
    have hh := h hM hy' (hc ε hε) (hm ε hε)
    exact ⟨hh.1.congr heq.symm, (congrArg norm (integral_congr_ae heq)).trans_le hh.2⟩
  have ht := individualTrace_limit g hg h₀ h₁ hl hy hy' hA (hh.mono fun _ he => he.1)
  have hb := le_of_tendsto ht.norm (hh.mono fun _ he => he.2)
  rw [norm_mul, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs] at hb
  exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three] : 1 ≤ π)).trans hb

end HighDimPolya.Quantitative
