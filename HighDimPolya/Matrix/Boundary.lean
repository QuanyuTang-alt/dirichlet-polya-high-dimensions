/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Matrix.Fredholm
import Mathlib.Tactic

/-! # Boundary counts and trace singularities -/

/-! ## Logarithmic singularities of the original quantum trace

A suitable section is actually selected. Its isolated analytic
zeros and the holomorphic remainder give the original trace
exponential an analytic local factor. The integer is a vanishing
order; no identification with spectral multiplicity is made.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter Metric
open scoped Topology InnerProductSpace lp
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
theorem quantumPrincipalLogTrace_exp_analytic_factor {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {x : ℝ} (hx : (x:ℂ) ∈ primaryStrip n) :
    ∃ m : ℕ,∃ g : ℂ → ℂ,AnalyticAt ℂ g (x:ℂ) ∧ g (x:ℂ)≠0 ∧
      (∀ᶠ z in 𝓝 (x:ℂ),0<z.im →
        Complex.exp (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a z)=
          (z-(x:ℂ))^m * g z) ∧
      (¬IsUnit (1-(a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) (x:ℂ)) → 0 < m) := by
  obtain ⟨F,δ,hδ,hstrip,hr,hhol,hzero⟩ :=
    D.exists_localQuantumDeterminant hs b c hl ha (γ:ℂ) hx
  obtain ⟨m,g,hg,hg₀,hfactor,hlog,hc,hm⟩ :=
    D.localQuantumDeterminant_log_factor hs b c hl ha γ hγ x F hδ hstrip hr
  have hR : AnalyticAt ℂ (D.localQuantumRemainderLogTrace hs b c hl (γ:ℂ) a (x:ℂ) F)
      (x:ℂ) :=
    (D.localQuantumRemainderLogTrace_holomorphic hs b c hl (γ:ℂ) a (x:ℂ) F
      isOpen_ball hstrip hr).analyticAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
  let f (z : ℂ) := Complex.exp (D.localQuantumRemainderLogTrace hs b c hl (γ:ℂ) a (x:ℂ) F z)*g z
  have hf : AnalyticAt ℂ f (x:ℂ) := hR.cexp.mul hg
  have hf₀ : f (x:ℂ)≠0 := mul_ne_zero (Complex.exp_ne_zero _) hg₀
  refine ⟨m,f,hf,hf₀,?_,hm⟩
  have hb : ∀ᶠ z : ℂ in 𝓝 (x:ℂ),z ∈ ball (x:ℂ) δ :=
    isOpen_ball.mem_nhds (mem_ball_self hδ)
  filter_upwards [hfactor,hb] with z he hball hu
  rw [D.quantumPrincipalLogTrace_exp_local_factor hs b c hl ha γ hγ
    (x:ℂ) F ⟨hstrip hball,hu⟩ (hr z hball),he]
  dsimp only [f]
  ring

include c in
theorem quantumPrincipalLogTrace_log_singularity {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {x : ℝ} (hx : (x:ℂ) ∈ primaryStrip n) :
    ∃ m : ℕ,∃ g : ℂ → ℂ,AnalyticAt ℂ g (x:ℂ) ∧ g (x:ℂ)≠0 ∧
      (∀ᶠ z in 𝓝 (x:ℂ),0<z.im →
        (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a z).re=
          (m:ℝ)*Real.log ‖z-(x:ℂ)‖+Real.log ‖g z‖) ∧
      ContinuousAt (fun z => Real.log ‖g z‖) (x:ℂ) ∧
      (¬IsUnit (1-(a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) (x:ℂ)) → 0 < m) := by
  obtain ⟨m,g,hg,hg₀,hfactor,hm⟩ :=
    D.quantumPrincipalLogTrace_exp_analytic_factor hs b c hl ha γ hγ hx
  have hgn : ∀ᶠ z in 𝓝 (x:ℂ),g z≠0 :=
    hg.continuousAt.eventually (isOpen_compl_singleton.mem_nhds hg₀)
  have hc : ContinuousAt (fun z : ℂ => Real.log ‖g z‖) (x:ℂ) :=
    ContinuousAt.comp (f := fun z : ℂ => ‖g z‖)
      (Real.continuousAt_log (norm_ne_zero_iff.mpr hg₀)) hg.continuousAt.norm
  refine ⟨m,g,hg,hg₀,?_,hc,hm⟩
  filter_upwards [hfactor,hgn] with z he hgz hu
  have hz : z-(x:ℂ)≠0 := by
    intro hz
    have hz' := sub_eq_zero.mp hz
    have hi := congrArg Complex.im hz'
    simp only [Complex.ofReal_im] at hi
    linarith
  rw [← Real.log_exp (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a z).re,
    ← Complex.norm_exp,he hu,norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (pow_ne_zero m hz)) (norm_ne_zero_iff.mpr hgz),
    norm_pow,Real.log_pow]

include c in
/-- The bound concerns the trace, on an upper approach to any
real point of the strip; the remainder is bounded independently of
the approaching parameter. -/
theorem quantumPrincipalLogTrace_log_singularity_bounded {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {x : ℝ} (hx : (x:ℂ) ∈ primaryStrip n) :
    ∃ m : ℕ,∃ C : ℝ,0<C ∧
      (∀ᶠ z in 𝓝 (x:ℂ),0<z.im →
        |(D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a z).re-
          (m:ℝ)*Real.log ‖z-(x:ℂ)‖|≤C) ∧
      (¬IsUnit (1-(a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) (x:ℂ)) → 0 < m) := by
  obtain ⟨m,g,hg,hg₀,hfactor,hc,hm⟩ :=
    D.quantumPrincipalLogTrace_log_singularity hs b c hl ha γ hγ hx
  have hb : ∀ᶠ z in 𝓝 (x:ℂ),|Real.log ‖g z‖| < |Real.log ‖g (x:ℂ)‖|+1 := by
    simpa only [Real.norm_eq_abs] using hc.norm.eventually
      (gt_mem_nhds (lt_add_one ‖Real.log ‖g (x:ℂ)‖‖))
  refine ⟨m,|Real.log ‖g (x:ℂ)‖|+1,by positivity,?_,hm⟩
  filter_upwards [hfactor,hb] with z he hz hu
  rw [he hu,add_sub_cancel_left]
  exact hz.le

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## The local branch of the original quantum logarithmic trace

The exponential identity is not treated as a logarithm identity.
Continuity on a connected upper half ball first fixes the integer
period. This gives a genuine complex logarithmic singularity and
controls its imaginary part, without a nonnormal spectral premise.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter Metric
open scoped Topology InnerProductSpace lp
set_option backward.isDefEq.respectTransparency false

lemma continuous_exp_difference_constant {S : Set ℂ} (hS : IsPreconnected S)
    {f g : ℂ → ℂ} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (he : ∀ z ∈ S, Complex.exp (f z) = Complex.exp (g z))
    {z w : ℂ} (hz : z ∈ S) (hw : w ∈ S) :
    f z-g z=f w-g w := by
  let T := AddSubgroup.zmultiples (2*(Real.pi:ℂ)*Complex.I)
  have hT : IsDiscrete (T : Set ℂ) := by
    apply isDiscrete_iff_discreteTopology.mpr
    change DiscreteTopology (AddSubgroup.zmultiples (2*(Real.pi:ℂ)*Complex.I))
    exact NormedSpace.discreteTopology_zmultiples _
  have hm : MapsTo (fun z => f z-g z) S (T : Set ℂ) := by
    intro z hz
    obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (he z hz)
    apply AddSubgroup.mem_zmultiples_iff.mpr
    refine ⟨k,?_⟩
    change k • (2*(Real.pi:ℂ)*Complex.I)=f z-g z
    rw [hk]
    simp only [zsmul_eq_mul]
    ring
  exact hS.constant_of_mapsTo hT (hf.sub hg) hm hz hw

lemma convex_upperHalfPlane : Convex ℝ {z : ℂ | 0<z.im} := by
  intro z hz w hw a b ha hb hab
  change 0<(a • z+b • w).im
  simp only [Complex.add_im,Complex.real_smul,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  change 0<z.im at hz
  change 0<w.im at hw
  by_cases ha₀ : a=0
  · have hb₁ : b=1 := by linarith
    simpa only [ha₀,hb₁,zero_mul,one_mul,zero_add] using hw
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (lt_of_le_of_ne ha (Ne.symm ha₀)) hz) (mul_nonneg hb hw.le)

/-- The period is fixed before taking a logarithm. The resulting
continuous remainder includes that fixed period and the logarithm
of the nonzero factor at the real center. -/
theorem complex_log_local_factor_branch
    (f g : ℂ → ℂ) (x : ℝ) (m : ℕ)
    (hf : ∀ᶠ z in 𝓝 (x:ℂ), 0<z.im → ContinuousAt f z)
    (hg : AnalyticAt ℂ g (x:ℂ)) (hg₀ : g (x:ℂ)≠0)
    (he : ∀ᶠ z in 𝓝 (x:ℂ), 0<z.im →
      Complex.exp (f z)=(z-(x:ℂ))^m*g z) :
    ∃ h : ℂ → ℂ, ContinuousAt h (x:ℂ) ∧
      (∀ᶠ z in 𝓝 (x:ℂ), 0<z.im →
        f z=(m:ℂ)*Complex.log (z-(x:ℂ))+h z) := by
  let q (z : ℂ) := g z/g (x:ℂ)
  have hq₀ : q (x:ℂ)=1 := div_self hg₀
  have hqc : ContinuousAt q (x:ℂ) := hg.continuousAt.div_const _
  have hqslit : ∀ᶠ z in 𝓝 (x:ℂ),q z ∈ Complex.slitPlane :=
    hqc.eventually (Complex.isOpen_slitPlane.mem_nhds (by rw [hq₀]; simp))
  have hgn : ∀ᶠ z in 𝓝 (x:ℂ),g z≠0 :=
    hg.continuousAt.eventually (isOpen_compl_singleton.mem_nhds hg₀)
  let L (z : ℂ) := (m:ℂ)*Complex.log (z-(x:ℂ))+
    Complex.log (q z)+Complex.log (g (x:ℂ))
  have hcL : ∀ᶠ z in 𝓝 (x:ℂ), 0<z.im → ContinuousAt L z := by
    filter_upwards [hqslit,hg.eventually_continuousAt] with z hz hgz hu
    have hzs : z-(x:ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hu.ne'))
    exact ((continuous_const.continuousAt.mul
      ((continuous_id.sub continuous_const).continuousAt.clog hzs)).add
        ((hgz.div_const _).clog hz)).add continuous_const.continuousAt
  have hEL : ∀ᶠ z in 𝓝 (x:ℂ),0<z.im →
      Complex.exp (f z)=Complex.exp (L z) := by
    filter_upwards [he,hqslit,hgn] with z hz hqz hgz hu
    have hzne : z-(x:ℂ)≠0 := by
      intro h
      have hi := congrArg Complex.im (sub_eq_zero.mp h)
      simp only [Complex.ofReal_im] at hi
      linarith
    dsimp only [L]
    rw [hz hu,Complex.exp_add,Complex.exp_add,Complex.exp_natCast_mul,
      Complex.exp_log hzne,Complex.exp_log (Complex.slitPlane_ne_zero hqz),
      Complex.exp_log hg₀,mul_assoc]
    dsimp only [q]
    rw [div_mul_cancel₀ _ hg₀]
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hf.and (hcL.and hEL))
  let S : Set ℂ := ball (x:ℂ) r ∩ {z : ℂ | 0<z.im}
  let w : ℂ := (x:ℂ)+(r/2:ℝ)*Complex.I
  have hw : w ∈ S := by
    constructor
    · rw [mem_ball_iff_norm]
      dsimp only [w]
      rw [add_sub_cancel_left,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg (by positivity),Complex.norm_I,mul_one]
      linarith
    · change 0<w.im
      dsimp only [w]
      simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,
        Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,
        add_zero,zero_add]
      positivity
  have hS : IsPreconnected S :=
    ((convex_ball (x:ℂ) r).inter convex_upperHalfPlane).isPreconnected
  have hfc : ContinuousOn f S := fun z hz =>
    ((hball hz.1).1 hz.2).continuousWithinAt
  have hLc : ContinuousOn L S := fun z hz =>
    ((hball hz.1).2.1 hz.2).continuousWithinAt
  let h (z : ℂ) := Complex.log (q z)+Complex.log (g (x:ℂ))+(f w-L w)
  refine ⟨h,?_,?_⟩
  · exact ((hqc.clog (by rw [hq₀]; simp)).add
      continuous_const.continuousAt).add continuous_const.continuousAt
  · filter_upwards [ball_mem_nhds (x:ℂ) hr] with z hz hu
    have hfix := continuous_exp_difference_constant hS hfc hLc
      (fun z hz => (hball hz.1).2.2 hz.2) ⟨hz,hu⟩ hw
    calc
      f z = L z+(f w-L w) := by linear_combination hfix
      _ = _ := by dsimp only [L,h]; ring

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
lemma quantumPrincipalLogTrace_upper_continuous_near_real {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {x : ℝ} (hx : (x:ℂ) ∈ primaryStrip n) :
    ∀ᶠ z in 𝓝 (x:ℂ),0<z.im →
      ContinuousAt (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a) z := by
  filter_upwards [(primaryStrip_isOpen n).mem_nhds hx] with z hz hu
  exact ((D.quantumPrincipalLogTrace_upper_holomorphic hs b c hl ha γ hγ).continuousOn
    z ⟨hz,hu⟩).continuousAt ((primaryUpperStrip_isOpen n).mem_nhds ⟨hz,hu⟩)

include c in
/-- The integer is the vanishing order of a local analytic function.
This step only uses that order. -/
theorem quantumPrincipalLogTrace_complex_log_singularity {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {x : ℝ} (hx : (x:ℂ) ∈ primaryStrip n) :
    ∃ m : ℕ,∃ h : ℂ → ℂ,ContinuousAt h (x:ℂ) ∧
      (∀ᶠ z in 𝓝 (x:ℂ),0<z.im →
        D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a z=
          (m:ℂ)*Complex.log (z-(x:ℂ))+h z) ∧
      (¬IsUnit (1-(a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) (x:ℂ)) → 0 < m) := by
  obtain ⟨m,g,hg,hg₀,he,hm⟩ :=
    D.quantumPrincipalLogTrace_exp_analytic_factor hs b c hl ha γ hγ hx
  obtain ⟨h,hc,hh⟩ := complex_log_local_factor_branch
    (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a) g x m
    (D.quantumPrincipalLogTrace_upper_continuous_near_real hs b c hl ha γ hγ hx)
    hg hg₀ he
  exact ⟨m,h,hc,hh,hm⟩

include c in
/-- A bound for the trace, including approaches to singular
real parameters. It follows from the fixed branch, not exp(trace)
alone or an assumed bound on nonnormal eigenvalue sums. -/
theorem quantumPrincipalLogTrace_im_locally_bounded {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {x : ℝ} (hx : (x:ℂ) ∈ primaryStrip n) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ z in 𝓝 (x:ℂ),0<z.im →
      |(D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a z).im|≤C := by
  obtain ⟨m,h,hc,he,hm⟩ :=
    D.quantumPrincipalLogTrace_complex_log_singularity hs b c hl ha γ hγ hx
  have hcim : ContinuousAt (fun z => (h z).im) (x:ℂ) :=
    Complex.continuous_im.continuousAt.comp hc
  have hb : ∀ᶠ z in 𝓝 (x:ℂ),|(h z).im| < |(h (x:ℂ)).im|+1 :=
    hcim.abs.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨(m:ℝ)*Real.pi+|(h (x:ℂ)).im|+1,by positivity,?_⟩
  filter_upwards [he,hb] with z hz hbz hu
  rw [hz hu]
  simp only [Complex.add_im,Complex.mul_im,Complex.natCast_re,
    Complex.natCast_im,zero_mul,add_zero,Complex.log_im]
  have ht := abs_add_le ((m:ℝ)*Complex.arg (z-(x:ℂ))) (h z).im
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m)] at ht
  have hmπ := mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi (z-(x:ℂ)))
    (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  linarith

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## The original quantum trace has a limit at regular real points

The local determinant is nonzero at a regular real parameter.
The connected-branch theorem then gives a continuous extension of
the original trace from above. This proves existence of its
boundary value; it does not identify that value with a spectral count.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter Metric
open scoped Topology InnerProductSpace lp
set_option backward.isDefEq.respectTransparency false

lemma upperHalfPlane_nhds_neBot (x : ℝ) :
    NeBot (𝓝[{z : ℂ | 0<z.im}] (x:ℂ)) := by
  apply nhdsWithin_neBot.mpr
  intro T hT
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hT
  let w : ℂ := (x:ℂ)+(r/2:ℝ)*Complex.I
  have hw : w ∈ ball (x:ℂ) r := by
    rw [mem_ball_iff_norm]
    dsimp only [w]
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (by positivity),Complex.norm_I,mul_one]
    linarith
  refine ⟨w,hball hw,?_⟩
  change 0<w.im
  dsimp only [w]
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,
    Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add]
  positivity

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
theorem quantumPrincipalLogTrace_exp_regular_factor {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {x : ℝ} (hx : (x:ℂ) ∈ primaryStrip n)
    (hunit : IsUnit (1-(a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) (x:ℂ))) :
    ∃ g : ℂ → ℂ,AnalyticAt ℂ g (x:ℂ) ∧ g (x:ℂ)≠0 ∧
      (∀ᶠ z in 𝓝 (x:ℂ),0<z.im →
        Complex.exp (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a z)=g z) := by
  obtain ⟨F,δ,hδ,hstrip,hr,hhol,hzero⟩ :=
    D.exists_localQuantumDeterminant hs b c hl ha (γ:ℂ) hx
  have hR : AnalyticAt ℂ (D.localQuantumRemainderLogTrace hs b c hl (γ:ℂ) a (x:ℂ) F)
      (x:ℂ) :=
    (D.localQuantumRemainderLogTrace_holomorphic hs b c hl (γ:ℂ) a (x:ℂ) F
      isOpen_ball hstrip hr).analyticAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
  have hD := hhol.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
  have hD₀ := (D.localQuantumDeterminant_ne_zero_iff hs b c hl (γ:ℂ) a (x:ℂ) F
    (x:ℂ) (hr _ (mem_ball_self hδ))).mpr hunit
  let g (z : ℂ) := Complex.exp
      (D.localQuantumRemainderLogTrace hs b c hl (γ:ℂ) a (x:ℂ) F z)*
    D.localQuantumDeterminant hs b c hl (γ:ℂ) a (x:ℂ) F z
  refine ⟨g,hR.cexp.mul hD,mul_ne_zero (Complex.exp_ne_zero _) hD₀,?_⟩
  filter_upwards [ball_mem_nhds (x:ℂ) hδ] with z hz hu
  exact D.quantumPrincipalLogTrace_exp_local_factor hs b c hl ha γ hγ
    (x:ℂ) F ⟨hstrip hz,hu⟩ (hr z hz)

include c in
/-- An extension is exhibited only through equality with the actual
trace above the line. It is not substituted for that trace. -/
theorem quantumPrincipalLogTrace_regular_continuous_extension {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {x : ℝ} (hx : (x:ℂ) ∈ primaryStrip n)
    (hunit : IsUnit (1-(a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) (x:ℂ))) :
    ∃ h : ℂ → ℂ,ContinuousAt h (x:ℂ) ∧
      (∀ᶠ z in 𝓝 (x:ℂ),0<z.im →
        D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a z=h z) := by
  obtain ⟨g,hg,hg₀,he⟩ :=
    D.quantumPrincipalLogTrace_exp_regular_factor hs b c hl ha γ hγ hx hunit
  have he₀ : ∀ᶠ z in 𝓝 (x:ℂ),0<z.im →
      Complex.exp (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a z)=
        (z-(x:ℂ))^0*g z := by
    simpa only [pow_zero,one_mul] using he
  obtain ⟨h,hc,hh⟩ := complex_log_local_factor_branch
    (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a) g x 0
    (D.quantumPrincipalLogTrace_upper_continuous_near_real hs b c hl ha γ hγ hx)
    hg hg₀ he₀
  exact ⟨h,hc,by simpa only [Nat.cast_zero,zero_mul,zero_add] using hh⟩

include c in
/-- The upper boundary value exists at every regular real
point. Its nonnegativity comes from the verified principal roots
limit. No equality with pi times a count is claimed. -/
theorem quantumPrincipalLogTrace_regular_boundary_limit {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {x : ℝ} (hx : (x:ℂ) ∈ primaryStrip n)
    (hunit : IsUnit (1-(a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) (x:ℂ))) :
    ∃ B : ℂ,0≤B.im ∧
      Tendsto (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a)
        (𝓝[{z : ℂ | 0<z.im}] (x:ℂ)) (𝓝 B) := by
  obtain ⟨h,hc,he⟩ :=
    D.quantumPrincipalLogTrace_regular_continuous_extension hs b c hl ha γ hγ hx hunit
  have he' : D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a
      =ᶠ[𝓝[{z : ℂ | 0<z.im}] (x:ℂ)] h := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hu
    exact hz hu
  have ht : Tendsto (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a)
      (𝓝[{z : ℂ | 0<z.im}] (x:ℂ)) (𝓝 (h (x:ℂ))) :=
    (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' he'.symm
  refine ⟨h (x:ℂ),?_,ht⟩
  have htim : Tendsto (fun z => (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a z).im)
      (𝓝[{z : ℂ | 0<z.im}] (x:ℂ)) (𝓝 (h (x:ℂ)).im) :=
    Complex.continuous_im.tendsto _ |>.comp ht
  let := upperHalfPlane_nhds_neBot x
  apply ge_of_tendsto htim
  have hsnear : ∀ᶠ z : ℂ in 𝓝 (x:ℂ),z ∈ primaryStrip n :=
    (primaryStrip_isOpen n).mem_nhds hx
  filter_upwards [hsnear.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hz hu
  exact D.quantumPrincipalLogTrace_im_nonneg hs b c hl ha γ hγ ⟨hz,hu⟩

include c in
/-- Finite real singularities make the proved boundary-limit
existence an almost-everywhere assertion on the slice. -/
theorem quantumPrincipalLogTrace_ae_boundary_limit {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {x₀ x₁ : ℝ} (hx₀ : -(1/1000:ℝ)<x₀) (hx₁ : x₁<(1/1000:ℝ)) :
    ∀ᵐ x : ℝ ∂volume,x ∈ Icc x₀ x₁ → ∃ B : ℂ,0≤B.im ∧
      Tendsto (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a)
        (𝓝[{z : ℂ | 0<z.im}] (x:ℂ)) (𝓝 B) := by
  have hstrip (x : ℝ) (hx : x ∈ Icc x₀ x₁) : (x:ℂ) ∈ primaryStrip n :=
    ⟨by simpa using abs_lt.mpr ⟨hx₀.trans_le hx.1,hx.2.trans_lt hx₁⟩,
      by simpa using primaryStripHeight_pos n⟩
  filter_upwards [D.correctedCompression_real_ae_regular_on_compact hs b c
    hl ha γ hγ isCompact_Icc hstrip] with x hx hxt
  exact D.quantumPrincipalLogTrace_regular_boundary_limit hs b c hl ha γ hγ
    (hstrip x hxt) (hx hxt)

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Original quantum boundary count with full spectral multiplicity

The trace is the original principal ray trace above the real line.
Its boundary value is obtained from the bent logarithm, with
all eigenspaces and the kernel retained. Endpoint regularity is proved
almost everywhere on every frozen compact real slice.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology InnerProductSpace lp
set_option backward.isDefEq.respectTransparency false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem compactStrictCount_eq_inclusive_of_unit (A : H →L[ℂ] H)
    (hcA : IsCompactOperator A) (hA : IsSelfAdjoint A)
    {a : ℝ} (ha : 0 < a) (hu : IsUnit (1-(a:ℂ)⁻¹ • A)) :
    compactStrictCount A a=compactInclusiveCount A a := by
  have hreg : BentLogRegular ((a:ℂ)⁻¹ • A) := by
    apply bentLogRegular_of_selfAdjoint _ _ hu
    have hs : IsSelfAdjoint (a:ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv]
      exact isSelfAdjoint_iff.mpr (Complex.conj_ofReal _)
    exact hs.smul hA
  have hne (i : CompactEigenIndex A) : i.1.re≠a := by
    have hv : ((a:ℂ)⁻¹ • A) (compactEigenbasis A hcA hA i)=
        ((a:ℂ)⁻¹*i.1) • compactEigenbasis A hcA hA i := by
      rw [smul_apply,compactEigenbasis_eigen,smul_smul]
    have hn := bentLogRegular_eigenvalue_ne_one _ hreg
      ((compactEigenbasis A hcA hA).orthonormal.ne_zero i) hv
    intro he
    apply hn
    have hi : i.1=(i.1.re:ℂ) :=
      (Complex.conj_eq_iff_re.mp (compactEigenbasis_conj A hcA hA i)).symm
    rw [hi,he,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne')]
  have hs : {i : CompactEigenIndex A | a < i.1.re}=
      {i : CompactEigenIndex A | a ≤ i.1.re} := by
    ext i
    change (a < i.1.re ↔ a ≤ i.1.re)
    exact ⟨fun h => h.le,fun h => lt_of_le_of_ne h (Ne.symm (hne i))⟩
  unfold compactStrictCount compactInclusiveCount
  rw [hs]

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
theorem quantumPrincipalLogTrace_regular_tendsto_bentTrace {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {x : ℝ} (hx : (x:ℂ) ∈ primaryStrip n)
    (hu : IsUnit (1-(a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) (x:ℂ))) :
    Tendsto (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a)
      (𝓝[{z : ℂ | 0 < z.im}] (x:ℂ))
      (𝓝 (∑' i,⟪b i,bentOperatorLog
        ((a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) (x:ℂ)) (b i)⟫_ℂ)) := by
  have ht : Tendsto (fun z : ℂ => ∑' i,⟪b i,bentOperatorLog
      ((a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) z) (b i)⟫_ℂ)
      (𝓝[{z : ℂ | 0 < z.im}] (x:ℂ))
      (𝓝 (∑' i,⟪b i,bentOperatorLog
        ((a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) (x:ℂ)) (b i)⟫_ℂ)) :=
    (D.correctedCompression_bentTrace_regular_tendsto
    hs b c hl ha γ hx hu).mono_left nhdsWithin_le_nhds
  apply ht.congr'
  have hnear : ∀ᶠ z : ℂ in 𝓝 (x:ℂ),z ∈ primaryStrip n :=
    (primaryStrip_isOpen n).mem_nhds hx
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hzi
  exact (D.quantumPrincipalLogTrace_eq_bentTrace hs b c hl ha γ hγ ⟨hz,hzi⟩).symm

include c in
/-- The original trace has imaginary boundary value pi times the full
inclusive count at each regular point. -/
theorem quantumPrincipalLogTrace_im_regular_count_limit {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {x : ℝ} (hx : (x:ℂ) ∈ primaryStrip n)
    (hu : IsUnit (1-(a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) (x:ℂ))) :
    Tendsto (fun z : ℂ => (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a z).im)
      (𝓝[{z : ℂ | 0 < z.im}] (x:ℂ))
      (𝓝 (Real.pi*(compactInclusiveCount
        (D.correctedCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ))) := by
  have ht := (Complex.continuous_im.tendsto _).comp
    (D.quantumPrincipalLogTrace_regular_tendsto_bentTrace hs b c hl ha γ hγ hx hu)
  rw [D.correctedCompression_bentTrace_im_count hs b c hl ha γ hx hu,
    compactStrictCount_eq_inclusive_of_unit _
      (D.correctedCompression_isCompact hs b hl (γ:ℂ) (x:ℂ))
      (D.correctedCompression_real_isSelfAdjoint hs hl γ hx) ha hu] at ht
  exact ht

include c in
theorem quantumPrincipalLogTrace_im_vertical_count_limit {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {x : ℝ} (hx : (x:ℂ) ∈ primaryStrip n)
    (hu : IsUnit (1-(a:ℂ)⁻¹ • D.correctedCompression hs hl (γ:ℂ) (x:ℂ))) :
    Tendsto (fun u : ℝ =>
      (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).im)
      (𝓝[>] (0:ℝ))
      (𝓝 (Real.pi*(compactInclusiveCount
        (D.correctedCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ))) := by
  have hp : Tendsto (fun u : ℝ => (x:ℂ)+u*Complex.I)
      (𝓝[>] (0:ℝ)) (𝓝[{z : ℂ | 0 < z.im}] (x:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [Complex.ofReal_zero,zero_mul,add_zero] using
        (((Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds).mul_const
          Complex.I).const_add (x:ℂ)
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := (0:ℝ))] with u hu
      simpa using hu
  exact (D.quantumPrincipalLogTrace_im_regular_count_limit hs b c hl ha γ hγ hx hu).comp hp

include c in
/-- No regularity premise remains in the almost-everywhere
boundary count on a frozen compact slice. -/
theorem quantumPrincipalLogTrace_im_ae_count_limit {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {x₀ x₁ : ℝ} (hx₀ : -(1/1000:ℝ) < x₀) (hx₁ : x₁ < (1/1000:ℝ)) :
    ∀ᵐ x : ℝ ∂volume,x ∈ Icc x₀ x₁ →
      Tendsto (fun u : ℝ =>
        (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).im)
        (𝓝[>] (0:ℝ)) (𝓝 (Real.pi*(compactInclusiveCount
          (D.correctedCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ))) := by
  have hstrip (x : ℝ) (hx : x ∈ Icc x₀ x₁) : (x:ℂ) ∈ primaryStrip n :=
    ⟨by simpa using abs_lt.mpr ⟨hx₀.trans_le hx.1,hx.2.trans_lt hx₁⟩,
      by simpa using primaryStripHeight_pos n⟩
  filter_upwards [D.correctedCompression_real_ae_regular_on_compact hs b c
    hl ha γ hγ isCompact_Icc hstrip] with x hx hxt
  exact D.quantumPrincipalLogTrace_im_vertical_count_limit hs b c hl ha γ hγ
    (hstrip x hxt) (hx hxt)

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Vector boundary count with full spectral multiplicity -/
@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology InnerProductSpace lp
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

omit [IsFiniteMeasure (volume.restrict Ω)] in
theorem correctedMatrixCompression_bentLogRegular_real {l a : ℝ}
    (hl : 0<l) (γ : ℝ) {x : ℝ} (hx : (x:ℂ)∈primaryStrip m)
    (hu : IsUnit (1-(a:ℂ)⁻¹ • D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ))) :
    BentLogRegular ((a:ℂ)⁻¹ • D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) := by
  apply bentLogRegular_of_selfAdjoint _ _ hu
  have hscalar : IsSelfAdjoint (a:ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact isSelfAdjoint_iff.mpr (Complex.conj_ofReal _)
  exact hscalar.smul (D.correctedMatrixCompression_real_isSelfAdjoint hs hl γ hx)

include c in
omit [Countable κ] in
theorem correctedMatrixCompression_bentTrace_regular_tendsto {l a : ℝ}
    (hl : 0<l) (γ : ℝ) {x : ℝ} (hx : (x:ℂ)∈primaryStrip m)
    (hu : IsUnit (1-(a:ℂ)⁻¹ • D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ))) :
    Tendsto (fun z : ℂ => ∑' i,⟪finiteHilbertBasis b i,
        bentOperatorLog ((a:ℂ)⁻¹ • D.correctedMatrixCompression hs hl (γ:ℂ) z)
          (finiteHilbertBasis b i)⟫_ℂ)
      (𝓝 (x:ℂ)) (𝓝 (∑' i,⟪finiteHilbertBasis b i,
        bentOperatorLog ((a:ℂ)⁻¹ • D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ))
          (finiteHilbertBasis b i)⟫_ℂ)) := by
  let B := finiteHilbertBasis (N := K+1) b
  let Cb := finiteHilbertBasis (N := K+1) c
  have hreg := D.correctedMatrixCompression_bentLogRegular_real hs hl γ hx hu
  have hA := (D.correctedMatrixCompression_holomorphic hs hl (γ:ℂ)).continuousOn.continuousAt
    ((primaryStrip_isOpen m).mem_nhds hx)
  have hy := (D.fixedMatrixTraceRight_holomorphic b hl (γ:ℂ)).continuousOn.continuousAt
    ((primaryStrip_isOpen m).mem_nhds hx)
  have ht := bentHSRight_tendsto_with_columns B a hy.tendsto hA.tendsto hreg
  have hT := ((hsRectangularTraceMap B Cb (D.fixedMatrixTraceLeft b c)).continuous.tendsto
    (bentHSRight B (D.fixedMatrixTraceRight b hl (γ:ℂ) (x:ℂ))
      (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) a)).comp ht
  rw [(bentOperatorLog_trace_HS_identity B Cb _ _ _ _
    (D.correctedMatrixCompression_fixed_HS_factor hs b c hl (γ:ℂ) (x:ℂ)) hreg).2]
  apply hT.congr'
  filter_upwards [bentLogRegular_eventually (hA.tendsto.const_smul (a:ℂ)⁻¹) hreg] with z hz
  exact (bentOperatorLog_trace_HS_identity B Cb _ _ _ _
    (D.correctedMatrixCompression_fixed_HS_factor hs b c hl (γ:ℂ) z) hz).2.symm

include c in
omit [Countable κ] in
theorem matrixQuantumPrincipalLogTrace_regular_tendsto {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {x : ℝ} (hx : (x:ℂ)∈primaryStrip m)
    (hu : IsUnit (1-(a:ℂ)⁻¹ • D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ))) :
    Tendsto (D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a)
      (𝓝[{z : ℂ | 0<z.im}] (x:ℂ))
      (𝓝 (∑' i,⟪finiteHilbertBasis b i,
        bentOperatorLog ((a:ℂ)⁻¹ • D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ))
          (finiteHilbertBasis b i)⟫_ℂ)) := by
  have ht := (D.correctedMatrixCompression_bentTrace_regular_tendsto hs b c hl γ hx hu).mono_left
    (show 𝓝[{z : ℂ | 0<z.im}] (x:ℂ)≤𝓝 (x:ℂ) from nhdsWithin_le_nhds)
  apply ht.congr'
  have hnear : ∀ᶠ z : ℂ in 𝓝 (x:ℂ),z∈primaryStrip m := (primaryStrip_isOpen m).mem_nhds hx
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hzi
  exact (D.matrixQuantumPrincipalLogTrace_eq_bentTrace hs b c hl ha γ hγ ⟨hz,hzi⟩).symm

include c in
omit [Countable κ] in
theorem matrixQuantumPrincipalLogTrace_im_regular_count_limit {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {x : ℝ} (hx : (x:ℂ)∈primaryStrip m)
    (hu : IsUnit (1-(a:ℂ)⁻¹ • D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ))) :
    Tendsto (fun z : ℂ => (D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a z).im)
      (𝓝[{z : ℂ | 0<z.im}] (x:ℂ))
      (𝓝 (Real.pi*(compactInclusiveCount
        (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ))) := by
  have ht := (Complex.continuous_im.tendsto _).comp
    (D.matrixQuantumPrincipalLogTrace_regular_tendsto hs b c hl ha γ hγ hx hu)
  have hcompact := D.correctedMatrixCompression_isCompact hs b hl (γ:ℂ) (x:ℂ)
  have hself := D.correctedMatrixCompression_real_isSelfAdjoint hs hl γ hx
  rw [bentOperatorLog_compact_trace_im (finiteHilbertBasis b) (finiteHilbertBasis c)
      _ _ _ (D.correctedMatrixCompression_fixed_HS_factor hs b c hl (γ:ℂ) (x:ℂ))
      hcompact hself ha hu,
    compactStrictCount_eq_inclusive_of_unit _ hcompact hself ha hu] at ht
  exact ht

include c in
omit [Countable κ] in
theorem matrixQuantumPrincipalLogTrace_im_vertical_count_limit {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {x : ℝ} (hx : (x:ℂ)∈primaryStrip m)
    (hu : IsUnit (1-(a:ℂ)⁻¹ • D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ))) :
    Tendsto (fun u : ℝ =>
      (D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).im)
      (𝓝[>] (0:ℝ))
      (𝓝 (Real.pi*(compactInclusiveCount
        (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ))) := by
  have hp : Tendsto (fun u : ℝ => (x:ℂ)+u*Complex.I)
      (𝓝[>] (0:ℝ)) (𝓝[{z : ℂ | 0<z.im}] (x:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [Complex.ofReal_zero,zero_mul,add_zero] using
        (((Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds).mul_const
          Complex.I).const_add (x:ℂ)
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := (0:ℝ))] with u hu
      simpa using hu
  exact (D.matrixQuantumPrincipalLogTrace_im_regular_count_limit hs b c hl ha γ hγ hx hu).comp hp

include b c in
omit [Countable κ] in
theorem correctedMatrixCompression_real_regular_codiscreteWithin {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {T : Set ℝ} (hT : ∀ x∈T,(x:ℂ)∈primaryStrip m) :
    {x : ℝ | IsUnit (1-(a:ℂ)⁻¹ • D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ))}
      ∈codiscreteWithin T := by
  apply hsAnalyticFamily_real_regular_codiscreteWithin (finiteHilbertBasis b) (finiteHilbertBasis c)
    (D.fixedMatrixTraceLeft b c) (D.fixedMatrixTraceRight b hl (γ:ℂ))
    (D.correctedMatrixCompression hs hl (γ:ℂ)) ha (primaryStrip_isOpen m)
    (D.correctedMatrixCompression_holomorphic hs hl (γ:ℂ))
    (fun z _ => D.correctedMatrixCompression_fixed_HS_factor hs b c hl (γ:ℂ) z) _ hT
  intro z hz hu
  simpa only [logRayDenominator,Complex.ofReal_one,one_smul] using
    D.correctedMatrixCompression_logRayRegular_upper hs b hl ha γ hγ ⟨hz,hu⟩ 1 (by simp)

include c in
omit [Countable κ] in
theorem matrixQuantumPrincipalLogTrace_im_ae_count_limit {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {T : Set ℝ} (hTc : IsCompact T) (hT : ∀ x∈T,(x:ℂ)∈primaryStrip m) :
    ∀ᵐ x : ℝ ∂volume,x∈T →
      Tendsto (fun u : ℝ =>
        (D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).im)
        (𝓝[>] (0:ℝ)) (𝓝 (Real.pi*(compactInclusiveCount
          (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ))) := by
  have hf := hTc.finite_sdiff_of_mem_codiscreteWithin
    (D.correctedMatrixCompression_real_regular_codiscreteWithin hs b c hl ha γ hγ hT)
  have hnull := hf.countable.ae_notMem volume
  filter_upwards [hnull] with x hx hTx
  have hu : IsUnit (1-(a:ℂ)⁻¹ • D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) :=
    not_not.mp (fun hn => hx ⟨hTx,hn⟩)
  exact D.matrixQuantumPrincipalLogTrace_im_vertical_count_limit hs b c hl ha γ hγ (hT x hTx) hu

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## The full HS trace exponential and its local Fredholm determinant

Finite sections of the same fixed HS factors converge to the full
operator and its actual small remainder. The finite determinant
multiplication is passed to the limit, without a normality premise.
-/
@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology InnerProductSpace lp
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {H G ι κ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
  (x : ℓ²(κ,H)) (y : ℂ → ℓ²(ι,G)) (A : ℂ → H →L[ℂ] H)
local instance hsLocalTraceDecidableEq : DecidableEq κ := Classical.decEq κ

omit [CompleteSpace H] in
lemma hsCoefficientMatrix_smul_right (v : ℓ²(ι,G)) (s : ℂ) (F : Finset κ) :
    finiteHSCoefficientMatrix b c x (s • v) F=
      s • finiteHSCoefficientMatrix b c x v F := by
  rw [← finiteHSCoefficientMatrix_toMatrix,finiteHSInput_smul,
    LinearMap.smul_comp,map_smul,finiteHSCoefficientMatrix_toMatrix]

def hsLocalRight (a : ℝ) (z₀ : ℂ) (F : Finset κ) (z : ℂ) : ℓ²(ι,G) :=
  (a:ℂ)⁻¹ • finiteHSRemainderRight b c (y z) (y z₀) F

theorem hsLocalRemainder_fixed_factor (a : ℝ) (z₀ : ℂ) (F : Finset κ) (z : ℂ)
    (hfactor : A z=(columnOperator c x).comp (columnOperator b (y z))) :
    hsLocalRemainder b c x y A a z₀ F z=
      (columnOperator c x).comp (columnOperator b (hsLocalRight b c y a z₀ F z)) := by
  rw [hsLocalRemainder,hfactor,finiteHSRemainder_factor,
    hsLocalRight,map_smul,comp_smul]

def hsLocalLogTrace (a : ℝ) (z₀ : ℂ) (F : Finset κ) (z : ℂ) : ℂ :=
  ∑' i,⟪b i,principalRayLog (hsLocalRemainder b c x y A a z₀ F z) (b i)⟫_ℂ

theorem hsLocalLogTrace_holomorphic (a : ℝ) (z₀ : ℂ) (F : Finset κ)
    {U : Set ℂ} (hU : IsOpen U) (hy : DifferentiableOn ℂ y U)
    (hA : DifferentiableOn ℂ A U)
    (hfactor : ∀ z∈U,A z=(columnOperator c x).comp (columnOperator b (y z)))
    (hr : ∀ z∈U,‖hsLocalRemainder b c x y A a z₀ F z‖<1) :
    DifferentiableOn ℂ (hsLocalLogTrace b c x y A a z₀ F) U := by
  have hR : DifferentiableOn ℂ (hsLocalRemainder b c x y A a z₀ F) U :=
    (hA.sub (differentiableOn_const _)).const_smul (a:ℂ)⁻¹
  have hY : DifferentiableOn ℂ (hsLocalRight b c y a z₀ F) U :=
    (hy.sub (differentiableOn_const _)).const_smul (a:ℂ)⁻¹
  change DifferentiableOn ℂ (fun z => ∑' i,⟪b i,
    principalRayLog (hsLocalRemainder b c x y A a z₀ F z) (b i)⟫_ℂ) U
  simpa only [Complex.ofReal_one,inv_one,one_smul] using
    principalRayLogTrace_holomorphic_of_fixed_HS b c x
      (hsLocalRight b c y a z₀ F) (hsLocalRemainder b c x y A a z₀ F) 1 hU hY hR
      (fun z hz => hsLocalRemainder_fixed_factor b c x y A a z₀ F z (hfactor z hz))
      (fun z hz => by simpa using logRayRegular_of_norm_lt_one _ (hr z hz))

def hsFiniteLocalMatrix (a : ℝ) (z₀ : ℂ) (F J : Finset κ) (z : ℂ) : Matrix F F ℂ :=
  (a:ℂ)⁻¹ • LinearMap.toMatrix' ((finiteHSInput b c (y z₀) F).comp
    ((Ring.inverse (1-finiteHSCompression b c x
      (hsLocalRight b c y a z₀ F z) J)).toLinearMap.comp (finiteHSOutput x F)))

theorem hsFiniteLocalMatrix_tendsto (a : ℝ) (z₀ : ℂ) (F : Finset κ) (z : ℂ)
    (hfactor : A z=(columnOperator c x).comp (columnOperator b (y z)))
    (hr : ‖hsLocalRemainder b c x y A a z₀ F z‖<1) :
    Tendsto (fun J => hsFiniteLocalMatrix b c x y a z₀ F J z) atTop
      (𝓝 (hsLocalMatrix b c x y A a z₀ F z)) := by
  have ht := finiteHSCompression_tendsto b c x (hsLocalRight b c y a z₀ F z)
  rw [← hsLocalRemainder_fixed_factor b c x y A a z₀ F z hfactor] at ht
  have hu := isUnit_one_sub_of_norm_lt_one hr
  have hi : ContinuousAt Ring.inverse (1-hsLocalRemainder b c x y A a z₀ F z) := by
    rw [← hu.unit_spec]
    exact NormedRing.inverse_continuousAt _
  have hI := hi.tendsto.comp (tendsto_const_nhds.sub ht)
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have hv := (isBoundedBilinearMap_apply (𝕜 := ℂ) (F := H)).continuous.tendsto
    (Ring.inverse (1-hsLocalRemainder b c x y A a z₀ F z),x j)
      |>.comp (hI.prodMk_nhds (tendsto_const_nhds (x := x j)))
  have hc := (columnOperator b (y z₀)).continuous.tendsto _ |>.comp hv
  have he := (innerSL ℂ (c i)).continuous.tendsto _ |>.comp hc
  convert he.const_mul (a:ℂ)⁻¹ using 1 <;>
    simp only [hsFiniteLocalMatrix,hsLocalMatrix,Matrix.smul_apply,smul_eq_mul,
      LinearMap.toMatrix'_apply,LinearMap.comp_apply,finiteHSOutput_single]
  <;> rfl

theorem hsTraceExp_local_factor (a : ℝ) (z₀ : ℂ) (F : Finset κ) (z : ℂ)
    (hfactor : A z=(columnOperator c x).comp (columnOperator b (y z)))
    (hreg : LogRayRegular ((a:ℂ)⁻¹ • A z))
    (hr : ‖hsLocalRemainder b c x y A a z₀ F z‖<1) :
    Complex.exp (∑' i,⟪b i,principalRayLog ((a:ℂ)⁻¹ • A z) (b i)⟫_ℂ)=
      Complex.exp (hsLocalLogTrace b c x y A a z₀ F z)*
        hsLocalDeterminant b c x y A a z₀ F z := by
  have hR := hsLocalRemainder_fixed_factor b c x y A a z₀ F z hfactor
  have ht := finiteHSCompression_tendsto b c x (hsLocalRight b c y a z₀ F z)
  rw [← hR] at ht
  have hreg' : LogRayRegular ((columnOperator c x).comp
      (columnOperator b ((a:ℂ)⁻¹ • y z))) := by
    rw [map_smul,comp_smul,← hfactor]
    exact hreg
  have hq := finiteHSDeterminant_tendsto_traceExp b c x ((a:ℂ)⁻¹ • y z) hreg'
  simp only [map_smul,comp_smul,← hfactor,hsCoefficientMatrix_smul_right] at hq
  have hrem := finiteHSDeterminant_tendsto_traceExp b c x (hsLocalRight b c y a z₀ F z)
    (by rw [← hR]; exact logRayRegular_of_norm_lt_one _ hr)
  rw [← hR] at hrem
  change Tendsto _ _ (𝓝 (Complex.exp (hsLocalLogTrace b c x y A a z₀ F z))) at hrem
  have hd := continuous_id.matrix_det.tendsto
    (1-hsLocalMatrix b c x y A a z₀ F z) |>.comp
      (tendsto_const_nhds.sub
        (hsFiniteLocalMatrix_tendsto b c x y A a z₀ F z hfactor hr))
  have he : (fun J : Finset κ => Matrix.det (1-(a:ℂ)⁻¹ •
      finiteHSCoefficientMatrix b c x (y z) J))=ᶠ[atTop]
      (fun J => Matrix.det (1-finiteHSCoefficientMatrix b c x
        (hsLocalRight b c y a z₀ F z) J)*
          Matrix.det (1-hsFiniteLocalMatrix b c x y a z₀ F J z)) := by
    filter_upwards [ht.norm.eventually (gt_mem_nhds hr),eventually_ge_atTop F]
      with J hJ hFJ
    exact finiteHSDeterminant_local_factor b c x (y z) (y z₀) F J hFJ
      (a:ℂ)⁻¹ (isUnit_one_sub_of_norm_lt_one hJ)
  exact tendsto_nhds_unique (hq.congr' he) (hrem.mul hd)

end HighDimPolya

end
end

/-! ## HS trace branches at real singular parameters

The analytic zero order is retained as a local order, and is not
identified with a full operator eigenvalue multiplicity.
-/
@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter Metric
open scoped Topology InnerProductSpace lp
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {H G ι κ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
  (x : ℓ²(κ,H)) (y : ℂ → ℓ²(ι,G)) (A : ℂ → H →L[ℂ] H)

def hsFamilyLogTrace (a : ℝ) (z : ℂ) : ℂ :=
  ∑' i,⟪b i,principalRayLog ((a:ℂ)⁻¹ • A z) (b i)⟫_ℂ

theorem hsFamilyLogTrace_exp_analytic_factor {a : ℝ} (ha : 0<a)
    {U : Set ℂ} (hU : IsOpen U) (hy : DifferentiableOn ℂ y U)
    (hA : DifferentiableOn ℂ A U)
    (hfactor : ∀ z∈U,A z=(columnOperator c x).comp (columnOperator b (y z)))
    (hreg : ∀ z∈U,0<z.im → LogRayRegular ((a:ℂ)⁻¹ • A z))
    {s : ℝ} (hs : (s:ℂ)∈U) :
    ∃ m : ℕ,∃ g : ℂ → ℂ,AnalyticAt ℂ g (s:ℂ) ∧ g (s:ℂ)≠0 ∧
      (∀ᶠ z in 𝓝 (s:ℂ),0<z.im →
        Complex.exp (hsFamilyLogTrace b A a z)=(z-(s:ℂ))^m*g z) ∧
      (¬IsUnit (1-(a:ℂ)⁻¹ • A (s:ℂ)) → 0 < m) := by
  obtain ⟨F,δ,hδ,hsub,hr,hhol,hzero⟩ := exists_hsLocalDeterminant b c x y A ha hU hA hfactor hs
  have hnot : ¬∀ᶠ z in 𝓝 (s:ℂ),hsLocalDeterminant b c x y A a (s:ℂ) F z=0 := by
    intro hz
    have hN := inter_mem hz (isOpen_ball.mem_nhds (mem_ball_self hδ))
    obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhds_iff.mp hN
    let w : ℂ := (s:ℂ)+(ε/2:ℝ)*Complex.I
    have hw : w∈ball (s:ℂ) ε := by
      rw [mem_ball_iff_norm]
      dsimp only [w]
      rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
        Complex.norm_I,mul_one]
      linarith
    have hu : 0<w.im := by dsimp only [w]; simp; positivity
    have hb := (hεsub hw).2
    have he := hsTraceExp_local_factor b c x y A a (s:ℂ) F w (hfactor w (hsub hb))
      (hreg w (hsub hb) hu) (hr w hb)
    rw [(hεsub hw).1,mul_zero] at he
    exact Complex.exp_ne_zero _ he
  have han := hhol.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
  obtain ⟨m,g,hg,hg₀,hf⟩ := han.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnot
  simp only [smul_eq_mul] at hf
  have hR : AnalyticAt ℂ (hsLocalLogTrace b c x y A a (s:ℂ) F) (s:ℂ) :=
    (hsLocalLogTrace_holomorphic b c x y A a (s:ℂ) F isOpen_ball
      (hy.mono hsub) (hA.mono hsub) (fun z hz => hfactor z (hsub hz)) hr).analyticAt
        (isOpen_ball.mem_nhds (mem_ball_self hδ))
  let q (z : ℂ) := Complex.exp (hsLocalLogTrace b c x y A a (s:ℂ) F z)*g z
  refine ⟨m,q,hR.cexp.mul hg,mul_ne_zero (Complex.exp_ne_zero _) hg₀,?_,?_⟩
  · filter_upwards [hf,ball_mem_nhds (s:ℂ) hδ] with z hz hb hu
    rw [hsFamilyLogTrace,hsTraceExp_local_factor b c x y A a (s:ℂ) F z
      (hfactor z (hsub hb)) (hreg z (hsub hb) hu) (hr z hb),hz]
    dsimp only [q]
    ring
  · intro hnu
    apply Nat.pos_of_ne_zero
    intro hm
    have hd : hsLocalDeterminant b c x y A a (s:ℂ) F (s:ℂ)=0 := by
      by_contra hn
      exact hnu ((hzero _ (mem_ball_self hδ)).mp hn)
    have he := Filter.EventuallyEq.eq_of_nhds hf
    simp only [hm,pow_zero,one_mul,hd] at he
    exact hg₀ he.symm

theorem hsFamilyLogTrace_complex_log_singularity {a : ℝ} (ha : 0<a)
    {U : Set ℂ} (hU : IsOpen U) (hy : DifferentiableOn ℂ y U)
    (hA : DifferentiableOn ℂ A U)
    (hfactor : ∀ z∈U,A z=(columnOperator c x).comp (columnOperator b (y z)))
    (hreg : ∀ z∈U,0<z.im → LogRayRegular ((a:ℂ)⁻¹ • A z))
    {s : ℝ} (hs : (s:ℂ)∈U) :
    ∃ m : ℕ,∃ h : ℂ → ℂ,ContinuousAt h (s:ℂ) ∧
      (∀ᶠ z in 𝓝 (s:ℂ),0<z.im →
        hsFamilyLogTrace b A a z=(m:ℂ)*Complex.log (z-(s:ℂ))+h z) ∧
      (¬IsUnit (1-(a:ℂ)⁻¹ • A (s:ℂ)) → 0 < m) := by
  obtain ⟨m,g,hg,hg₀,he,hm⟩ := hsFamilyLogTrace_exp_analytic_factor b c x y A ha hU hy hA
    hfactor hreg hs
  let S : Set ℂ := U∩{z : ℂ | 0<z.im}
  have hS : IsOpen S := hU.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hlog : DifferentiableOn ℂ (hsFamilyLogTrace b A a) S := by
    exact principalRayLogTrace_holomorphic_of_fixed_HS b c x y A a hS
      (hy.mono inter_subset_left) (hA.mono inter_subset_left)
      (fun z hz => hfactor z hz.1) (fun z hz => hreg z hz.1 hz.2)
  have hc : ∀ᶠ z in 𝓝 (s:ℂ),0<z.im → ContinuousAt (hsFamilyLogTrace b A a) z := by
    filter_upwards [hU.mem_nhds hs] with z hz hu
    exact (hlog.continuousOn z ⟨hz,hu⟩).continuousAt (hS.mem_nhds ⟨hz,hu⟩)
  obtain ⟨h,hh,hbranch⟩ := complex_log_local_factor_branch (hsFamilyLogTrace b A a) g s m
    hc hg hg₀ he
  exact ⟨m,h,hh,hbranch,hm⟩

end HighDimPolya

end
end

/-! ## The matrix trace near real singularities

The matrix compression and its fixed Hilbert–Schmidt factors enter the
local Fredholm argument. We fix the branch before bounding the real and
imaginary parts. The order here refers to a local analytic zero.
-/
@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology InnerProductSpace lp
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
omit [Countable κ] in
theorem matrixQuantumPrincipalLogTrace_exp_analytic_factor {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {s : ℝ} (hs' : (s:ℂ)∈primaryStrip n) :
    ∃ m : ℕ,∃ g : ℂ → ℂ,AnalyticAt ℂ g (s:ℂ) ∧ g (s:ℂ)≠0 ∧
      (∀ᶠ z in 𝓝 (s:ℂ),0<z.im →
        Complex.exp (D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a z)=
          (z-(s:ℂ))^m*g z) ∧
      (¬IsUnit (1-(a:ℂ)⁻¹ • D.correctedMatrixCompression hs hl (γ:ℂ) (s:ℂ)) →
        0 < m) := by
  exact hsFamilyLogTrace_exp_analytic_factor (finiteHilbertBasis b) (finiteHilbertBasis c)
    (D.fixedMatrixTraceLeft b c) (D.fixedMatrixTraceRight b hl (γ:ℂ))
    (D.correctedMatrixCompression hs hl (γ:ℂ)) ha (primaryStrip_isOpen n)
    (D.fixedMatrixTraceRight_holomorphic b hl (γ:ℂ))
    (D.correctedMatrixCompression_holomorphic hs hl (γ:ℂ))
    (fun z _ => D.correctedMatrixCompression_fixed_HS_factor hs b c hl (γ:ℂ) z)
    (fun z hz hu => D.correctedMatrixCompression_logRayRegular_upper hs b hl ha γ hγ ⟨hz,hu⟩)
    hs'

include c in
omit [Countable κ] in
theorem matrixQuantumPrincipalLogTrace_complex_log_singularity {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {s : ℝ} (hs' : (s:ℂ)∈primaryStrip n) :
    ∃ m : ℕ,∃ h : ℂ → ℂ,ContinuousAt h (s:ℂ) ∧
      (∀ᶠ z in 𝓝 (s:ℂ),0<z.im →
        D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a z=
          (m:ℂ)*Complex.log (z-(s:ℂ))+h z) ∧
      (¬IsUnit (1-(a:ℂ)⁻¹ • D.correctedMatrixCompression hs hl (γ:ℂ) (s:ℂ)) →
        0 < m) := by
  exact hsFamilyLogTrace_complex_log_singularity (finiteHilbertBasis b) (finiteHilbertBasis c)
    (D.fixedMatrixTraceLeft b c) (D.fixedMatrixTraceRight b hl (γ:ℂ))
    (D.correctedMatrixCompression hs hl (γ:ℂ)) ha (primaryStrip_isOpen n)
    (D.fixedMatrixTraceRight_holomorphic b hl (γ:ℂ))
    (D.correctedMatrixCompression_holomorphic hs hl (γ:ℂ))
    (fun z _ => D.correctedMatrixCompression_fixed_HS_factor hs b c hl (γ:ℂ) z)
    (fun z hz hu => D.correctedMatrixCompression_logRayRegular_upper hs b hl ha γ hγ ⟨hz,hu⟩)
    hs'

include c in
omit [Countable κ] in
theorem matrixQuantumPrincipalLogTrace_re_log_singularity_bounded {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {s : ℝ} (hs' : (s:ℂ)∈primaryStrip n) :
    ∃ m : ℕ,∃ C : ℝ,0<C ∧
      (∀ᶠ z in 𝓝 (s:ℂ),0<z.im →
        |(D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a z).re-
          (m:ℝ)*Real.log ‖z-(s:ℂ)‖|≤C) ∧
      (¬IsUnit (1-(a:ℂ)⁻¹ • D.correctedMatrixCompression hs hl (γ:ℂ) (s:ℂ)) →
        0 < m) := by
  obtain ⟨m,h,hc,he,hm⟩ :=
    D.matrixQuantumPrincipalLogTrace_complex_log_singularity hs b c hl ha γ hγ hs'
  have hc' : ContinuousAt (fun z => |(h z).re|) (s:ℂ) :=
    (Complex.continuous_re.continuousAt.comp hc).abs
  have hb := hc'.eventually (gt_mem_nhds (lt_add_one |(h (s:ℂ)).re|))
  refine ⟨m,|(h (s:ℂ)).re|+1,by positivity,?_,hm⟩
  filter_upwards [he,hb] with z hz hbz hu
  rw [hz hu]
  simpa only [Complex.add_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero,Complex.log_re,add_sub_cancel_left] using hbz.le

include c in
omit [Countable κ] in
theorem matrixQuantumPrincipalLogTrace_im_locally_bounded {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {s : ℝ} (hs' : (s:ℂ)∈primaryStrip n) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ z in 𝓝 (s:ℂ),0<z.im →
      |(D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a z).im|≤C := by
  obtain ⟨m,h,hc,he,hm⟩ :=
    D.matrixQuantumPrincipalLogTrace_complex_log_singularity hs b c hl ha γ hγ hs'
  have hc' : ContinuousAt (fun z => |(h z).im|) (s:ℂ) :=
    (Complex.continuous_im.continuousAt.comp hc).abs
  have hb := hc'.eventually (gt_mem_nhds (lt_add_one |(h (s:ℂ)).im|))
  refine ⟨(m:ℝ)*Real.pi+|(h (s:ℂ)).im|+1,by positivity,?_⟩
  filter_upwards [he,hb] with z hz hbz hu
  rw [hz hu]
  simp only [Complex.add_im,Complex.mul_im,Complex.natCast_re,
    Complex.natCast_im,zero_mul,add_zero,Complex.log_im]
  have ht := abs_add_le ((m:ℝ)*Complex.arg (z-(s:ℂ))) (h z).im
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m)] at ht
  have hπ := mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi (z-(s:ℂ)))
    (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  linarith

end PrimaryProfileData
end HighDimPolya

end
end
