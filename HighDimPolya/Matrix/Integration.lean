/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Matrix.Boundary
import Mathlib.Tactic

/-! # Classical terms and integral boundary formulas -/

/-! ## Uniform real-trace integration on a fixed real slice

The local singularities of the original quantum trace are consumed
in a finite cover. Their real logarithms have an integrable majorant
independent of the positive approaching height. The constants may
depend on the fixed slice and data; no boundary multiplicity is asserted.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter Metric
open scoped Topology
set_option backward.isDefEq.respectTransparency false

lemma abs_log_upper_approach_le {x y u : ℝ} (hxy : x ≠ y)
    (hn : ‖(x:ℂ)+u*Complex.I-(y:ℂ)‖ ≤ 1) :
    |Real.log ‖(x:ℂ)+u*Complex.I-(y:ℂ)‖| ≤ |Real.log (x-y)| := by
  have hx : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have hr : |x-y| ≤ ‖(x:ℂ)+u*Complex.I-(y:ℂ)‖ := by
    simpa using Complex.abs_re_le_norm ((x:ℂ)+u*Complex.I-(y:ℂ))
  have hp := hx.trans_le hr
  rw [← Real.log_abs (x-y),abs_of_nonpos (Real.log_nonpos hp.le hn),
    abs_of_nonpos (Real.log_nonpos hx.le (hr.trans hn))]
  exact neg_le_neg (Real.log_le_log hx hr)

lemma integrableOn_shifted_abs_log {x₀ x₁ : ℝ} (hxx : x₀ ≤ x₁) (y : ℝ) :
    IntegrableOn (fun x : ℝ => |Real.log (x-y)|) (Icc x₀ x₁) volume := by
  have hi : IntervalIntegrable (fun x : ℝ => Real.log (x-y)) volume x₀ x₁ := by
    simpa using (intervalIntegral.intervalIntegrable_log'
      (a := x₀-y) (b := x₁-y)).comp_sub_right y
  have ha := (intervalIntegrable_iff_integrableOn_Icc_of_le hxx).mp hi
  change Integrable _ (volume.restrict (Icc x₀ x₁))
  simpa only [Real.norm_eq_abs] using ha.norm

/-- Finite localization, used below for the trace. The
exceptional real points are the finitely many selected centers and
have zero Lebesgue measure. This gives one majorant for all heights. -/
theorem local_log_singularities_uniform_integrable_majorant
    (f : ℂ → ℝ) {x₀ x₁ : ℝ} (hxx : x₀ ≤ x₁)
    (hlocal : ∀ x ∈ Icc x₀ x₁, ∃ m : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ z in 𝓝 (x:ℂ), 0 < z.im →
        |f z-(m:ℝ)*Real.log ‖z-(x:ℂ)‖| ≤ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℝ → ℝ,
      IntegrableOn B (Icc x₀ x₁) volume ∧ (∀ x, 0 ≤ B x) ∧
      (∀ᵐ x : ℝ ∂volume, x ∈ Icc x₀ x₁ → ∀ u : ℝ,
        0 < u → u < δ → |f ((x:ℂ)+u*Complex.I)| ≤ B x) := by
  classical
  let S : Set ℂ := Complex.ofReal '' Icc x₀ x₁
  have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hsreal (z : S) : (z.1.re:ℂ) = z.1 := by
    obtain ⟨x,hx,he⟩ := z.property
    rw [← he]
    rfl
  have hsmem (z : S) : z.1.re ∈ Icc x₀ x₁ := by
    obtain ⟨x,hx,he⟩ := z.property
    simpa [← he] using hx
  have hballs (z : S) : ∃ m : ℕ, ∃ C r : ℝ,
      0 < C ∧ 0 < r ∧ r ≤ 1 ∧
      ∀ w ∈ ball z.1 r, 0 < w.im →
        |f w-(m:ℝ)*Real.log ‖w-z.1‖| ≤ C := by
    obtain ⟨m,C,hC,hb⟩ := hlocal z.1.re (hsmem z)
    rw [hsreal z] at hb
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hb
    refine ⟨m,C,min r 1,hC,lt_min hr (by norm_num),min_le_right _ _,?_⟩
    intro w hw
    exact hsub ((ball_subset_ball (min_le_left _ _)) hw)
  choose m C r hC hr hr₁ hb using hballs
  obtain ⟨F,hF⟩ := hS.elim_nhds_subcover_nhdsSet'
    (fun z hz => ball z (r ⟨z,hz⟩))
    (fun z hz => ball_mem_nhds z (hr ⟨z,hz⟩))
  let U : Set ℂ := ⋃ z ∈ F, ball z.1 (r z)
  have hU : IsOpen U := isOpen_biUnion (fun z hz => isOpen_ball)
  obtain ⟨δ,hδ,hsub⟩ := hS.exists_thickening_subset_open hU
    (subset_of_mem_nhdsSet hF)
  let B (x : ℝ) := ∑ z ∈ F, ((m z:ℝ)*|Real.log (x-z.1.re)|+C z)
  have hBn (x : ℝ) : 0 ≤ B x := by
    apply Finset.sum_nonneg
    intro z hz
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (hC z).le
  have hBi : IntegrableOn B (Icc x₀ x₁) volume := by
    change Integrable B (volume.restrict (Icc x₀ x₁))
    apply integrable_finsetSum F
    intro z hz
    exact ((integrableOn_shifted_abs_log hxx z.1.re).const_mul (m z:ℝ)).add
      (integrableOn_const (C := C z) (isCompact_Icc.measure_ne_top (μ := volume)))
  refine ⟨δ,hδ,B,hBi,hBn,?_⟩
  have he := (F.finite_toSet.image (fun z : S => z.1.re)).countable.ae_notMem volume
  filter_upwards [he] with x hx hxt u hu hδu
  have hw : (x:ℂ)+u*Complex.I ∈ thickening δ S := by
    apply mem_thickening_iff.mpr
    refine ⟨(x:ℂ),⟨x,hxt,rfl⟩,?_⟩
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg hu.le,Complex.norm_I,mul_one]
    exact hδu
  obtain ⟨z,hz,hwz⟩ := mem_iUnion₂.mp (hsub hw)
  have hne : x ≠ z.1.re := by
    intro heq
    exact hx ⟨z,hz,heq.symm⟩
  have hnorm : ‖(x:ℂ)+u*Complex.I-z.1‖ ≤ 1 :=
    ((mem_ball_iff_norm.mp hwz).trans_le (hr₁ z)).le
  have hlog : |Real.log ‖(x:ℂ)+u*Complex.I-z.1‖| ≤ |Real.log (x-z.1.re)| := by
    rw [← hsreal z] at hnorm ⊢
    exact abs_log_upper_approach_le hne hnorm
  have hloc := hb z _ hwz (by simpa using hu)
  have hval : |f ((x:ℂ)+u*Complex.I)| ≤ (m z:ℝ)*|Real.log (x-z.1.re)|+C z := by
    have hab := abs_add_le
      (f ((x:ℂ)+u*Complex.I)-(m z:ℝ)*Real.log ‖(x:ℂ)+u*Complex.I-z.1‖)
      ((m z:ℝ)*Real.log ‖(x:ℂ)+u*Complex.I-z.1‖)
    rw [sub_add_cancel,abs_mul (m z:ℝ) _,
      abs_of_nonneg (Nat.cast_nonneg (m z): (0:ℝ) ≤ m z)] at hab
    have hh := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (m z): (0:ℝ) ≤ m z)
    linarith
  apply hval.trans
  change (m z:ℝ)*|Real.log (x-z.1.re)|+C z ≤
    ∑ y ∈ F, ((m y:ℝ)*|Real.log (x-y.1.re)|+C y)
  exact Finset.single_le_sum
    (f := fun y : S => (m y:ℝ)*|Real.log (x-y.1.re)|+C y)
    (fun y hy => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (hC y).le) hz

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
/-- No local trace estimate is a hypothesis: the proved
logarithmic singularity is used at every point of the real slice. -/
theorem quantumPrincipalLogTrace_re_uniform_majorant {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {x₀ x₁ : ℝ} (hxx : x₀ ≤ x₁)
    (hx₀ : -(1/1000:ℝ) < x₀) (hx₁ : x₁ < (1/1000:ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℝ → ℝ,
      IntegrableOn B (Icc x₀ x₁) volume ∧ (∀ x, 0 ≤ B x) ∧
      (∀ᵐ x : ℝ ∂volume, x ∈ Icc x₀ x₁ → ∀ u : ℝ,
        0 < u → u < δ →
        |(D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).re| ≤ B x) := by
  apply local_log_singularities_uniform_integrable_majorant
    (fun z => (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a z).re) hxx
  intro x hx
  have hxz : (x:ℂ) ∈ primaryStrip n :=
    ⟨by simpa using abs_lt.mpr ⟨hx₀.trans_le hx.1,hx.2.trans_lt hx₁⟩,
      by simpa using primaryStripHeight_pos n⟩
  obtain ⟨m,C,hC,hb,hm⟩ :=
    D.quantumPrincipalLogTrace_log_singularity_bounded hs b c hl ha γ hγ hxz
  exact ⟨m,C,hC,hb⟩

include c in
/-- The real part has a bounded L¹ norm as the height decreases to
zero. This is the fixed-slice bound used in the manuscript's
boundary averaging step, with the original trace. -/
theorem quantumPrincipalLogTrace_re_uniform_integral {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {x₀ x₁ : ℝ} (hxx : x₀ ≤ x₁)
    (hx₀ : -(1/1000:ℝ) < x₀) (hx₁ : x₁ < (1/1000:ℝ)) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ u : ℝ, 0 < u → u < δ →
      IntegrableOn (fun x : ℝ =>
        |(D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).re|)
          (Icc x₀ x₁) volume ∧
      (∫ x in Icc x₀ x₁,
        |(D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).re|) ≤ C := by
  obtain ⟨δ,hδ,B,hBi,hBn,hbound⟩ :=
    D.quantumPrincipalLogTrace_re_uniform_majorant hs b c hl ha γ hγ hxx hx₀ hx₁
  refine ⟨min δ (primaryStripHeight n), |∫ x in Icc x₀ x₁,B x|+1,
    lt_min hδ (primaryStripHeight_pos n),by positivity,?_⟩
  intro u hu hheight
  have hrect : MapsTo (fun x : ℝ => (x:ℂ)+u*Complex.I)
      (Icc x₀ x₁) (primaryUpperStrip n) := by
    intro x hx
    refine ⟨⟨by simpa using abs_lt.mpr ⟨hx₀.trans_le hx.1,hx.2.trans_lt hx₁⟩,?_⟩,
      by simpa using hu⟩
    simpa [abs_of_pos hu] using hheight.trans_le (min_le_right _ _)
  have hc : ContinuousOn (fun x : ℝ =>
      |(D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).re|)
      (Icc x₀ x₁) := by
    have ht : ContinuousOn (fun x : ℝ =>
        D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I))
        (Icc x₀ x₁) :=
      (D.quantumPrincipalLogTrace_upper_holomorphic hs b c hl ha γ hγ).continuousOn.comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn hrect
    exact (Complex.continuous_re.comp_continuousOn ht).abs
  have hi : IntegrableOn (fun x : ℝ =>
      |(D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).re|)
        (Icc x₀ x₁) volume := hc.integrableOn_Icc
  have hb : ∀ᵐ x : ℝ ∂volume.restrict (Icc x₀ x₁),
      |(D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).re| ≤ B x := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    exact hbound.mono (fun x hx hxt => hx hxt u hu (hheight.trans_le (min_le_left _ _)))
  exact ⟨hi,(integral_mono_ae hi hBi hb).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right (by norm_num)))⟩

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Uniform imaginary-trace bounds on the real slice

The proved complex local branch is consumed in a compact finite
cover, including neighborhoods of real singularities. The resulting
bound is independent of the approaching height. No boundary count
identity or bound on spectral multiplicities is assumed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter Metric
open scoped Topology InnerProductSpace
set_option backward.isDefEq.respectTransparency false

theorem compact_upper_approach_uniform_bound (f : ℂ → ℝ)
    {x₀ x₁ : ℝ}
    (hlocal : ∀ x ∈ Icc x₀ x₁,∃ C : ℝ,0<C ∧
      ∀ᶠ z in 𝓝 (x:ℂ),0<z.im → |f z|≤C) :
    ∃ δ C : ℝ,0<δ ∧ 0<C ∧ ∀ x ∈ Icc x₀ x₁,∀ u : ℝ,
      0<u → u<δ → |f ((x:ℂ)+u*Complex.I)|≤C := by
  classical
  let S : Set ℂ := Complex.ofReal '' Icc x₀ x₁
  have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hsreal (z : S) : (z.1.re:ℂ)=z.1 := by
    obtain ⟨x,hx,he⟩ := z.property
    rw [← he]
    rfl
  have hsmem (z : S) : z.1.re ∈ Icc x₀ x₁ := by
    obtain ⟨x,hx,he⟩ := z.property
    simpa [← he] using hx
  have hballs (z : S) : ∃ C r : ℝ,0<C ∧ 0<r ∧
      ∀ w ∈ ball z.1 r,0<w.im → |f w|≤C := by
    obtain ⟨C,hC,hb⟩ := hlocal z.1.re (hsmem z)
    rw [hsreal z] at hb
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hb
    exact ⟨C,r,hC,hr,fun w hw => hsub hw⟩
  choose C r hC hr hb using hballs
  obtain ⟨F,hF⟩ := hS.elim_nhds_subcover_nhdsSet'
    (fun z hz => ball z (r ⟨z,hz⟩))
    (fun z hz => ball_mem_nhds z (hr ⟨z,hz⟩))
  let U : Set ℂ := ⋃ z ∈ F,ball z.1 (r z)
  have hU : IsOpen U := isOpen_biUnion (fun z hz => isOpen_ball)
  obtain ⟨δ,hδ,hsub⟩ := hS.exists_thickening_subset_open hU
    (subset_of_mem_nhdsSet hF)
  let B : ℝ := (∑ z ∈ F,C z)+1
  have hsum : 0≤∑ z ∈ F,C z := Finset.sum_nonneg (fun z hz => (hC z).le)
  refine ⟨δ,B,hδ,by dsimp only [B]; linarith,?_⟩
  intro x hx u hu hδu
  have hw : (x:ℂ)+u*Complex.I ∈ thickening δ S := by
    apply mem_thickening_iff.mpr
    refine ⟨(x:ℂ),⟨x,hx,rfl⟩,?_⟩
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg hu.le,Complex.norm_I,mul_one]
    exact hδu
  obtain ⟨z,hz,hwz⟩ := mem_iUnion₂.mp (hsub hw)
  have hbound := hb z _ hwz (by simpa using hu)
  have hsingle : C z≤∑ y ∈ F,C y :=
    Finset.single_le_sum (fun y hy => (hC y).le) hz
  dsimp only [B]
  linarith

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
/-- The constant concerns a fixed slice and fixed data. It is not
claimed to be uniform over domains, dimensions, or frozen parameters. -/
theorem quantumPrincipalLogTrace_im_uniform_bound {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {x₀ x₁ : ℝ}
    (hx₀ : -(1/1000:ℝ)<x₀) (hx₁ : x₁<(1/1000:ℝ)) :
    ∃ δ C : ℝ,0<δ ∧ 0<C ∧ ∀ x ∈ Icc x₀ x₁,∀ u : ℝ,
      0<u → u<δ →
        |(D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).im|≤C := by
  apply compact_upper_approach_uniform_bound
    (fun z => (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a z).im)
  intro x hx
  have hxz : (x:ℂ) ∈ primaryStrip n :=
    ⟨by simpa using abs_lt.mpr ⟨hx₀.trans_le hx.1,hx.2.trans_lt hx₁⟩,
      by simpa using primaryStripHeight_pos n⟩
  exact D.quantumPrincipalLogTrace_im_locally_bounded hs b c hl ha γ hγ hxz

include c in
theorem quantumPrincipalLogTrace_im_uniform_integral {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {x₀ x₁ : ℝ}
    (hx₀ : -(1/1000:ℝ)<x₀) (hx₁ : x₁<(1/1000:ℝ)) :
    ∃ δ C : ℝ,0<δ ∧ 0<C ∧ ∀ u : ℝ,0<u → u<δ →
      IntegrableOn (fun x : ℝ =>
        |(D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).im|)
        (Icc x₀ x₁) volume ∧
      (∫ x in Icc x₀ x₁,
        |(D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).im|)≤C := by
  obtain ⟨δ,C,hδ,hC,hb⟩ :=
    D.quantumPrincipalLogTrace_im_uniform_bound hs b c hl ha γ hγ hx₀ hx₁
  refine ⟨min δ (primaryStripHeight n),
    C*(volume (Icc x₀ x₁)).toReal+1,
    lt_min hδ (primaryStripHeight_pos n),by positivity,?_⟩
  intro u hu hheight
  have hm : MapsTo (fun x : ℝ => (x:ℂ)+u*Complex.I)
      (Icc x₀ x₁) (primaryUpperStrip n) := by
    intro x hx
    refine ⟨⟨by simpa using abs_lt.mpr ⟨hx₀.trans_le hx.1,hx.2.trans_lt hx₁⟩,?_⟩,
      by simpa using hu⟩
    simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,
      Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,
      add_zero,zero_add,abs_of_pos hu] using
      hheight.trans_le (min_le_right _ _)
  have hc : ContinuousOn (fun x : ℝ =>
      |(D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).im|)
      (Icc x₀ x₁) :=
    (Complex.continuous_im.comp_continuousOn
      ((D.quantumPrincipalLogTrace_upper_holomorphic hs b c hl ha γ hγ).continuousOn.comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn hm)).abs
  have hi := hc.integrableOn_Icc (μ := volume)
  have hle := setIntegral_mono_on hi
    (integrableOn_const (C := C) isCompact_Icc.measure_ne_top)
    measurableSet_Icc (fun x hx => hb x hx u hu (hheight.trans_le (min_le_left _ _)))
  refine ⟨hi,?_⟩
  simpa only [integral_const,measureReal_restrict_apply_univ,measureReal_def,
    Measure.restrict_apply_univ,smul_eq_mul,mul_comm] using
    hle.trans (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1))

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Uniform real-slice bounds for the original matrix quantum trace

All constants concern the fixed slice and fixed data. The full matrix
local branch supplies them, including at singular real parameters.
-/
@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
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
theorem matrixQuantumPrincipalLogTrace_re_uniform_majorant {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {x₀ x₁ : ℝ} (hxx : x₀≤x₁)
    (hx₀ : -(1/1000:ℝ)<x₀) (hx₁ : x₁<(1/1000:ℝ)) :
    ∃ δ : ℝ,0<δ ∧ ∃ B : ℝ → ℝ,
      IntegrableOn B (Icc x₀ x₁) volume ∧ (∀ x,0≤B x) ∧
      (∀ᵐ x : ℝ ∂volume,x∈Icc x₀ x₁ → ∀ u : ℝ,0<u → u<δ →
        |(D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).re|≤B x) := by
  apply local_log_singularities_uniform_integrable_majorant
    (fun z => (D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a z).re) hxx
  intro x hx
  have hxz : (x:ℂ)∈primaryStrip n :=
    ⟨by simpa using abs_lt.mpr ⟨hx₀.trans_le hx.1,hx.2.trans_lt hx₁⟩,
      by simpa using primaryStripHeight_pos n⟩
  obtain ⟨m,C,hC,hb,hm⟩ :=
    D.matrixQuantumPrincipalLogTrace_re_log_singularity_bounded hs b c hl ha γ hγ hxz
  exact ⟨m,C,hC,hb⟩

include c in
omit [Countable κ] in
theorem matrixQuantumPrincipalLogTrace_im_uniform_bound {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {x₀ x₁ : ℝ}
    (hx₀ : -(1/1000:ℝ)<x₀) (hx₁ : x₁<(1/1000:ℝ)) :
    ∃ δ C : ℝ,0<δ ∧ 0<C ∧ ∀ x∈Icc x₀ x₁,∀ u : ℝ,0<u → u<δ →
      |(D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).im|≤C := by
  apply compact_upper_approach_uniform_bound
    (fun z => (D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a z).im)
  intro x hx
  have hxz : (x:ℂ)∈primaryStrip n :=
    ⟨by simpa using abs_lt.mpr ⟨hx₀.trans_le hx.1,hx.2.trans_lt hx₁⟩,
      by simpa using primaryStripHeight_pos n⟩
  exact D.matrixQuantumPrincipalLogTrace_im_locally_bounded hs b c hl ha γ hγ hxz

include c in
omit [Countable κ] in
lemma matrixQuantumTrace_density_product_integrable {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {x₀ x₁ u : ℝ}
    (hx₀ : -(1/1000:ℝ)<x₀) (hx₁ : x₁<(1/1000:ℝ))
    (hu : 0<u) (hh : u<primaryStripHeight n) :
    IntegrableOn (fun x : ℝ => φ x*
      D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I))
      (Icc x₀ x₁) volume := by
  have hrect : MapsTo (fun x : ℝ => (x:ℂ)+u*Complex.I)
      (Icc x₀ x₁) (primaryUpperStrip n) := by
    intro x hx
    refine ⟨⟨by simpa using abs_lt.mpr ⟨hx₀.trans_le hx.1,hx.2.trans_lt hx₁⟩,?_⟩,
      by simpa using hu⟩
    simpa [abs_of_pos hu] using hh
  have hc := (D.matrixQuantumPrincipalLogTrace_upper_holomorphic hs b c hl ha γ hγ).continuousOn.comp
    (Complex.continuous_ofReal.add continuous_const).continuousOn hrect
  exact (hφ.continuousOn.mul hc).integrableOn_Icc

include c in
omit [Countable κ] in
theorem matrixQuantumPrincipalLogTrace_re_uniform_integral {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {x₀ x₁ : ℝ} (hxx : x₀≤x₁)
    (hx₀ : -(1/1000:ℝ)<x₀) (hx₁ : x₁<(1/1000:ℝ)) :
    ∃ δ C : ℝ,0<δ ∧ 0<C ∧ ∀ u : ℝ,0<u → u<δ →
      IntegrableOn (fun x : ℝ =>
        |(D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).re|)
        (Icc x₀ x₁) volume ∧
      (∫ x in Icc x₀ x₁,
        |(D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).re|)≤C := by
  obtain ⟨δ,hδ,B,hBi,hBn,hbound⟩ :=
    D.matrixQuantumPrincipalLogTrace_re_uniform_majorant hs b c hl ha γ hγ hxx hx₀ hx₁
  refine ⟨min δ (primaryStripHeight n),|∫ x in Icc x₀ x₁,B x|+1,
    lt_min hδ (primaryStripHeight_pos n),by positivity,?_⟩
  intro u hu hheight
  have hiQ := D.matrixQuantumTrace_density_product_integrable hs b c hl ha γ hγ
    (continuous_const (y := (1:ℂ))) hx₀ hx₁ hu (hheight.trans_le (min_le_right _ _))
  simp only [one_mul] at hiQ
  have hi : IntegrableOn (fun x : ℝ =>
      |(D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).re|)
      (Icc x₀ x₁) volume := by
    simpa only [Real.norm_eq_abs,RCLike.re_eq_complex_re] using! hiQ.re.norm
  have hb : ∀ᵐ x : ℝ ∂volume.restrict (Icc x₀ x₁),
      |(D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).re|≤B x := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    exact hbound.mono (fun x hx hxt => hx hxt u hu (hheight.trans_le (min_le_left _ _)))
  exact ⟨hi,(integral_mono_ae hi hBi hb).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right (by norm_num)))⟩

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Averaged classical imaginary boundary integral

Fubini's null-threshold theorem and the height-independent integrable
majorant give dominated convergence for the original primary symbol.
The real density is integrated on a compact interval inside the strip.
The level a is arbitrary and independent of the correction level l.
This module does not identify the quantum boundary or the almost
analytic complex density boundary.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false

lemma principal_log_im_ofReal (q : ℝ) :
    (Complex.log (1-(q:ℂ))).im=if 1<q then Real.pi else 0 := by
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.log_im]
  by_cases hq : 1<q
  · rw [ite_eq_left hq]
    exact Complex.arg_ofReal_of_neg (by linarith)
  · rw [ite_eq_right hq]
    exact Complex.arg_ofReal_of_nonneg (by linarith)

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)

lemma correctedClassicalLog_im_real {a : ℝ} (ha : 0<a)
    (l γ x : ℝ) (ξ : Ambient d) :
    (D.correctedClassicalLogRaw l (γ:ℂ) a (x:ℂ) ξ).im=
      if a<(D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re then Real.pi else 0 := by
  have hr : D.correctedRaw l (γ:ℂ) (x:ℂ) ξ=
      ((D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re:ℂ) := by
    apply Complex.ext
    · simp
    · rw [D.correctedRaw_real]
      exact Complex.ofReal_im _
  have he : D.correctedNormalizedRaw l (γ:ℂ) a (x:ℂ) ξ=
      ((a⁻¹*(D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re:ℝ):ℂ) := by
    unfold correctedNormalizedRaw
    rw [hr,← Complex.ofReal_inv,← Complex.ofReal_mul]
    simp only [Complex.ofReal_re]
  unfold correctedClassicalLogRaw
  rw [he,principal_log_im_ofReal]
  have hi : (1<a⁻¹*(D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re) ↔
      a<(D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re := by
    rw [mul_comm,← div_eq_mul_inv,one_lt_div ha]
  simp only [hi]

lemma measurable_correctedClassicalLog_im_joint (l γ a u : ℝ) :
    Measurable (fun p : ℝ × Ambient d =>
      (D.correctedClassicalLogRaw l (γ:ℂ) a (p.1+u*Complex.I) p.2).im) := by
  have hz : Measurable (fun p : ℝ × Ambient d => (p.1:ℂ)+u*Complex.I) :=
    (Complex.continuous_ofReal.measurable.comp measurable_fst).add measurable_const
  have hr := (D.measurable_correctedRaw_joint l (γ:ℂ)).comp
    (hz.prodMk measurable_snd)
  exact Complex.continuous_im.measurable.comp
    (Complex.measurable_log.comp (measurable_const.sub (measurable_const.mul hr)))

lemma classicalImaginaryDensity_integrable {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ)
    {x₀ x₁ u : ℝ} (hx₀ : -(1/1000:ℝ)<x₀) (hx₁ : x₁<(1/1000:ℝ))
    (hu : |u|<primaryStripHeight n) :
    Integrable (fun p : ℝ × Ambient d => φ p.1*
      (D.correctedClassicalLogRaw l (γ:ℂ) a (p.1+u*Complex.I) p.2).im)
      ((volume.restrict (Icc x₀ x₁)).prod (angularFrequencyMeasure d)) := by
  have hφint : Integrable (fun x => ‖φ x‖) (volume.restrict (Icc x₀ x₁)) :=
    hφ.norm.continuousOn.integrableOn_Icc
  have hb := hφint.mul_prod
    (D.classicalImaginaryMajorant_integrable l (γ:ℂ) a)
  apply hb.mono'
    ((hφ.measurable.comp measurable_fst).mul
      (D.measurable_correctedClassicalLog_im_joint l γ a u)).aestronglyMeasurable
  have hx : ∀ᵐ x : ℝ ∂volume.restrict (Icc x₀ x₁), |x|<1/1000 :=
    ae_restrict_of_forall_mem measurableSet_Icc fun x hx =>
      abs_lt.mpr ⟨hx₀.trans_le hx.1,hx.2.trans_lt hx₁⟩
  have hxp : ∀ᵐ p : ℝ × Ambient d
      ∂(volume.restrict (Icc x₀ x₁)).prod (angularFrequencyMeasure d), |p.1|<1/1000 :=
    (Measure.ae_prod_iff_ae_ae
      (measurableSet_lt measurable_fst.abs measurable_const)).mpr
        (hx.mono fun _ hx => Eventually.of_forall fun _ => hx)
  filter_upwards [hxp] with p hp
  have hz : (p.1:ℂ)+u*Complex.I ∈ primaryStrip n := by
    exact ⟨by simpa using hp,by simpa using hu⟩
  change ‖φ p.1*(D.correctedClassicalLogRaw l (γ:ℂ) a (p.1+u*Complex.I) p.2).im‖≤
    ‖φ p.1‖*D.classicalImaginaryMajorant l (γ:ℂ) a p.2
  simp only [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (D.correctedClassicalLog_im_majorant hl ha (γ:ℂ) hz p.2) (abs_nonneg (φ p.1))

set_option maxHeartbeats 1600000 in
/-- The classical strict-count boundary at every positive level, already
integrated against the real density. The only conditions are the actual
primary scalar smallness and the density's interval inside the strip. -/
theorem correctedClassicalLog_im_averaged_tendsto {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {φ : ℝ → ℝ} (hφ : Continuous φ) {x₀ x₁ : ℝ}
    (hx₀ : -(1/1000:ℝ)<x₀) (hx₁ : x₁<(1/1000:ℝ)) :
    Tendsto (fun u : ℝ => ∫ x in Icc x₀ x₁, φ x*
      (∫ ξ,(D.correctedClassicalLogRaw l (γ:ℂ) a (x+u*Complex.I) ξ).im
        ∂angularFrequencyMeasure d)) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x in Icc x₀ x₁,φ x*
        (∫ ξ,if a<(D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re then Real.pi else 0
          ∂angularFrequencyMeasure d))) := by
  let μ := volume.restrict (Icc x₀ x₁)
  let ν := angularFrequencyMeasure d
  let L : Filter ℝ := 𝓝[>] (0:ℝ)
  let F (u : ℝ) (p : ℝ × Ambient d) :=
    φ p.1*(D.correctedClassicalLogRaw l (γ:ℂ) a (p.1+u*Complex.I) p.2).im
  let f (p : ℝ × Ambient d) :=
    φ p.1*(D.correctedClassicalLogRaw l (γ:ℂ) a (p.1:ℂ) p.2).im
  let bound (p : ℝ × Ambient d) :=
    ‖φ p.1‖*D.classicalImaginaryMajorant l (γ:ℂ) a p.2
  have hint : Integrable bound (μ.prod ν) :=
    hφ.norm.continuousOn.integrableOn_Icc.mul_prod
      (D.classicalImaginaryMajorant_integrable l (γ:ℂ) a)
  have hx : ∀ᵐ x : ℝ ∂μ, |x|<1/1000 :=
    ae_restrict_of_forall_mem measurableSet_Icc fun x hx =>
      abs_lt.mpr ⟨hx₀.trans_le hx.1,hx.2.trans_lt hx₁⟩
  have hxp : ∀ᵐ p : ℝ × Ambient d ∂μ.prod ν, |p.1|<1/1000 :=
    (Measure.ae_prod_iff_ae_ae
      (measurableSet_lt measurable_fst.abs measurable_const)).mpr
        (hx.mono fun _ hx => Eventually.of_forall fun _ => hx)
  have hreg : ∀ᵐ x : ℝ ∂μ, ∀ᵐ ξ ∂ν,
      |x|<1/1000 → (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re≠a :=
    (D.correctedRaw_threshold_ae_ae hl ha γ hγ).filter_mono ae_restrict_le
  have hrp : ∀ᵐ p : ℝ × Ambient d ∂μ.prod ν,
      |p.1|<1/1000 ∧ (D.correctedRaw l (γ:ℂ) (p.1:ℂ) p.2).re≠a := by
    apply (Measure.ae_prod_iff_ae_ae
      ((measurableSet_lt measurable_fst.abs measurable_const).inter
        (measurableSet_eq_fun (D.measurable_correctedRaw_real_joint l γ)
          measurable_const).compl)).mpr
    filter_upwards [hx,hreg] with x hx hr
    filter_upwards [hr] with ξ hr
    exact ⟨hx,hr hx⟩
  have hsmall : ∀ᶠ u : ℝ in L, |u|<primaryStripHeight n := by
    have he : ∀ᶠ u : ℝ in 𝓝 (0:ℝ), |u|<primaryStripHeight n :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds
        (by simpa using primaryStripHeight_pos n : |(0:ℝ)|<primaryStripHeight n)
    exact he.filter_mono nhdsWithin_le_nhds
  have hmeas : ∀ᶠ u in L,AEStronglyMeasurable (F u) (μ.prod ν) :=
    Eventually.of_forall fun u =>
      ((hφ.measurable.comp measurable_fst).mul
        (D.measurable_correctedClassicalLog_im_joint l γ a u)).aestronglyMeasurable
  have hbound : ∀ᶠ u in L,∀ᵐ p ∂μ.prod ν, ‖F u p‖≤bound p := by
    filter_upwards [hsmall] with u hu
    filter_upwards [hxp] with p hp
    have hz : (p.1:ℂ)+u*Complex.I ∈ primaryStrip n :=
      ⟨by simpa using hp,by simpa using hu⟩
    dsimp only [F,bound]
    simp only [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (D.correctedClassicalLog_im_majorant hl ha (γ:ℂ) hz p.2) (abs_nonneg _)
  have hlim : ∀ᵐ p ∂μ.prod ν,Tendsto (fun u => F u p) L (𝓝 (f p)) := by
    filter_upwards [hrp] with p hp
    have ht := (D.correctedClassicalLog_im_tendsto hl ha γ hγ hp.1 p.2 hp.2).const_mul
      (φ p.1)
    simpa only [F,f,D.correctedClassicalLog_im_real ha] using ht
  have ht := tendsto_integral_filter_of_dominated_convergence bound hmeas hbound hint hlim
  have hFint : ∀ᶠ u in L,Integrable (F u) (μ.prod ν) := by
    filter_upwards [hsmall] with u hu
    exact D.classicalImaginaryDensity_integrable hl ha γ hφ hx₀ hx₁ hu
  have hfint : Integrable f (μ.prod ν) := by
    simpa only [F,f,Complex.ofReal_zero,zero_mul,add_zero] using
      (D.classicalImaginaryDensity_integrable hl ha γ hφ hx₀ hx₁
        (by simpa using primaryStripHeight_pos n : |(0:ℝ)|<primaryStripHeight n))
  have he : (fun u => ∫ p,F u p ∂μ.prod ν)=ᶠ[L]
      (fun u => ∫ x in Icc x₀ x₁,φ x*
        (∫ ξ,(D.correctedClassicalLogRaw l (γ:ℂ) a (x+u*Complex.I) ξ).im ∂ν)) := by
    filter_upwards [hFint] with u hu
    rw [integral_prod (F u) hu]
    dsimp only [F,μ]
    congr 1
    funext x
    exact integral_const_mul _ _
  have hf : (∫ p,f p ∂μ.prod ν)=
      (∫ x in Icc x₀ x₁,φ x*
        (∫ ξ,if a<(D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re then Real.pi else 0 ∂ν)) := by
    rw [integral_prod f hfint]
    dsimp only [f,μ]
    simp_rw [D.correctedClassicalLog_im_real ha,integral_const_mul]
  rw [hf] at ht
  exact ht.congr' he

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))

/-- Imaginary part of the original classical compressed multiplier log
trace, with its actual volume and angular frequency normalization. -/
lemma correctedClassicalLog_trace_im {l a : ℝ} (hl : 0<l) (ha : 0<a)
    (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2) {z : ℂ}
    (hz : z ∈ primaryStrip n) (hu : 0<z.im) :
    (∑' i,⟪b i,isometricCompression (domainFourierIsometry hs)
      (principalRayLog ((a:ℂ)⁻¹ • D.correctedMultiplier hl (γ:ℂ) z)) (b i)⟫_ℂ).im=
      realVolume Ω*(∫ ξ,(D.correctedClassicalLogRaw l (γ:ℂ) a z ξ).im
        ∂angularFrequencyMeasure d) := by
  have hdisk : ‖(γ:ℂ)-(γ:ℂ)‖≤D.gammaDiskRadius z := by
    simpa using (D.gammaDiskRadius_pos hu).le
  have ht := D.correctedClassicalLog_trace hs b hl ha γ hγ hz hu hdisk
  dsimp only at ht
  rw [ht.2,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  congr 1
  exact (integral_im (D.correctedClassicalLogRaw_integrable hl ha γ hγ hz hu hdisk)).symm

set_option maxHeartbeats 1600000 in
/-- The classical log trace converges, after real density
averaging, to the strict classical count with its full volume factor.
No quantum spectral formula or no-eigenvalue assumption is used. -/
theorem correctedClassicalLog_trace_im_averaged_tendsto {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {φ : ℝ → ℝ} (hφ : Continuous φ) {x₀ x₁ : ℝ}
    (hx₀ : -(1/1000:ℝ)<x₀) (hx₁ : x₁<(1/1000:ℝ)) :
    Tendsto (fun u : ℝ => ∫ x in Icc x₀ x₁,φ x*
      (∑' i,⟪b i,isometricCompression (domainFourierIsometry hs)
        (principalRayLog ((a:ℂ)⁻¹ • D.correctedMultiplier hl (γ:ℂ)
          (x+u*Complex.I))) (b i)⟫_ℂ).im) (𝓝[>] (0:ℝ))
      (𝓝 (realVolume Ω*(∫ x in Icc x₀ x₁,φ x*
        (∫ ξ,if a<(D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re then Real.pi else 0
          ∂angularFrequencyMeasure d)))) := by
  have ht := (D.correctedClassicalLog_im_averaged_tendsto hl ha γ hγ hφ hx₀ hx₁).const_mul
    (realVolume Ω)
  have hsmall : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ), |u|<primaryStripHeight n := by
    have he : ∀ᶠ u : ℝ in 𝓝 (0:ℝ), |u|<primaryStripHeight n :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds
        (by simpa using primaryStripHeight_pos n : |(0:ℝ)|<primaryStripHeight n)
    exact he.filter_mono nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [hsmall,self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := (0:ℝ))] with u hu hupos
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  have hz : (x:ℂ)+u*Complex.I ∈ primaryStrip n :=
    ⟨by simpa using abs_lt.mpr ⟨hx₀.trans_le hx.1,hx.2.trans_lt hx₁⟩,
      by simpa using hu⟩
  have him : 0<((x:ℂ)+u*Complex.I).im := by simpa using hupos
  dsimp only
  rw [D.correctedClassicalLog_trace_im hs b hl ha γ hγ hz him]
  ring

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## The classical real logarithm near the boundary

The pointwise lower separation is linear in height on a fixed compact
slice. The real logarithm is bounded by an integrable primary symbol
times `1 + |log u|`. Constants here are allowed to depend on the fixed
slice and primary data, as in the source boundary argument.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option backward.isDefEq.respectTransparency false

lemma principal_log_re_separation_bound {q : ℂ} {δ : ℝ}
    (hδ : 0<δ) (hsep : δ≤‖1-q‖) :
    |(Complex.log (1-q)).re|≤(2+2*|Real.log δ|)*‖q‖ := by
  by_cases hsmall : ‖q‖≤1/2
  · have h := Complex.norm_log_one_add_half_le_self (z := -q)
      (by simpa only [norm_neg] using hsmall)
    exact (Complex.abs_re_le_norm _).trans
      ((by simpa only [sub_eq_add_neg,norm_neg] using h : ‖Complex.log (1-q)‖≤
        (3/2:ℝ)*‖q‖).trans (by
          nlinarith [abs_nonneg (Real.log δ),norm_nonneg q]))
  · have hq : (1/2:ℝ)≤‖q‖ := (lt_of_not_ge hsmall).le
    have hr : 0<‖1-q‖ := hδ.trans_le hsep
    have hlower : -|Real.log δ|≤Real.log ‖1-q‖ :=
      (neg_abs_le _).trans (Real.log_le_log hδ hsep)
    have hupper : Real.log ‖1-q‖≤‖q‖ := by
      have hn : ‖(1:ℂ)-q‖≤1+‖q‖ := by
        simpa only [norm_one] using norm_sub_le (1:ℂ) q
      exact (Real.log_le_sub_one_of_pos hr).trans (by linarith)
    rw [Complex.log_re]
    apply abs_le.mpr
    constructor
    · have hh := mul_le_mul_of_nonneg_left hq (abs_nonneg (Real.log δ))
      nlinarith [norm_nonneg q]
    · nlinarith [mul_nonneg (abs_nonneg (Real.log δ)) (norm_nonneg q)]

lemma height_log_bound_tendsto (C : ℝ) :
    Tendsto (fun u : ℝ => u*(1+|Real.log C|+|Real.log u|))
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
  have hu : Tendsto (fun u : ℝ => u) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun u : ℝ => u*|Real.log u|)
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
    have ht : Tendsto (fun u : ℝ => |u*Real.log u|)
        (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
      simpa only [zero_mul,abs_zero] using
        (Real.continuous_mul_log.tendsto (0:ℝ)).abs.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := (0:ℝ))]
      with u hu
    simp only [abs_mul,abs_of_pos hu]
  simpa only [mul_add,zero_mul,zero_add] using
    (hu.mul_const (1+|Real.log C|)).add hl

namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)

lemma weightBound_real_continuous :
    Continuous (fun x : ℝ => D.weightBound (x:ℂ)) := by
  unfold weightBound realTranslation
  fun_prop

lemma weightBound_real_eq (x u : ℝ) :
    D.weightBound ((x:ℂ)+u*Complex.I)=D.weightBound (x:ℂ) := by
  simp only [weightBound,realTranslation,Complex.add_re,Complex.ofReal_re,
    Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_zero,zero_mul,sub_zero,add_zero]

def classicalHeightGapScale (B : ℝ) : ℝ :=
  profileSlope D.t/(9600*(Real.exp 8)^2*B)

lemma classicalHeightGapScale_pos {B : ℝ} (hB : 0<B) :
    0<D.classicalHeightGapScale B := by
  exact div_pos (profileSlope_pos _) (by positivity)

lemma correctedNormalizedRaw_height_separation {l a B x u : ℝ}
    (hl : 0<l) (ha : 0<a) (_hB : 0<B)
    (hweight : D.weightBound (x:ℂ)≤B)
    (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    (hx : |x|<1/1000) (hu : 0<u) (hheight : u<primaryStripHeight n)
    (ξ : Ambient d) :
    D.classicalHeightGapScale B*u≤
      ‖1-D.correctedNormalizedRaw l (γ:ℂ) a (x+u*Complex.I) ξ‖ := by
  let z : ℂ := (x:ℂ)+u*Complex.I
  have hz : z ∈ primaryStrip n := ⟨by simpa [z] using hx,
    by simpa [z,abs_of_pos hu] using hheight⟩
  have him : 0<z.im := by simpa [z] using hu
  have hdisk : ‖(γ:ℂ)-(γ:ℂ)‖≤D.gammaDiskRadius z :=
    by simpa using (D.gammaDiskRadius_pos him).le
  have hs := D.correctedNormalizedRaw_ray_separation hl ha γ hγ hz him hdisk
    1 (by norm_num : (1:ℝ) ∈ Icc (0:ℝ) 1) ξ
  simp only [Complex.ofReal_one,one_mul] at hs
  have hη := D.gammaDiskSector_le_one hz him.le
  have hgap : D.gammaDiskGap 1 z=D.gammaDiskSector z/(2*D.weightBound z) := by
    unfold gammaDiskGap
    rw [min_eq_right (by nlinarith)]
    ring
  rw [hgap] at hs
  have hw : D.weightBound z≤B := by
    simpa only [z,D.weightBound_real_eq] using hweight
  have hdiv := div_le_div_of_nonneg_left (D.gammaDiskSector_pos him).le
    (mul_pos (by norm_num : (0:ℝ)<2) (D.weightBound_pos z))
    (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ)≤2))
  have he : D.gammaDiskSector z/(2*B)=D.classicalHeightGapScale B*u := by
    simp only [gammaDiskSector,sectorScale,classicalHeightGapScale,z,
      Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add]
    ring
  exact (he.symm.le.trans hdiv).trans hs

/-- On every fixed compact real slice the real log has an L¹
majorant of order `1+|log u|`. The majorant is the original primary
symbol, not a constant on the infinite frequency space. -/
theorem correctedClassicalLog_re_slice_bound {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    (x₀ x₁ : ℝ) :
    ∃ C : ℝ,0<C ∧ ∀ x ∈ Icc x₀ x₁,∀ u : ℝ,
      |x|<1/1000 → 0<u → u<primaryStripHeight n → ∀ ξ : Ambient d,
      |(D.correctedClassicalLogRaw l (γ:ℂ) a (x+u*Complex.I) ξ).re|≤
        C*(1+|Real.log u|)*liftedTrialSymbol D.E D.t D.R D.e D.r ξ := by
  obtain ⟨B₀,hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    D.weightBound_real_continuous.continuousOn
  let B := max B₀ 1
  have hB : 0<B := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_right _ _)
  let κ := D.classicalHeightGapScale B
  have hκ : 0<κ := D.classicalHeightGapScale_pos hB
  let A := a⁻¹*((1+‖(γ:ℂ)‖)*D.boundConstant)
  have hA : 0<A := by dsimp only [A,boundConstant]; positivity
  refine ⟨(2+2*|Real.log κ|)*A,by positivity,?_⟩
  intro x hx u hxs hu hheight ξ
  have hw : D.weightBound (x:ℂ)≤B := by
    have hn : |D.weightBound (x:ℂ)|≤B₀ := by
      simpa only [Real.norm_eq_abs] using hB₀ x hx
    exact (le_abs_self _).trans (hn.trans (le_max_left _ _))
  have hs := D.correctedNormalizedRaw_height_separation hl ha hB hw γ hγ hxs hu hheight ξ
  have hlog := principal_log_re_separation_bound (mul_pos hκ hu) hs
  rw [Real.log_mul hκ.ne' hu.ne'] at hlog
  have hn : ‖D.correctedNormalizedRaw l (γ:ℂ) a (x+u*Complex.I) ξ‖≤
      A*liftedTrialSymbol D.E D.t D.R D.e D.r ξ := by
    have hz : (x:ℂ)+u*Complex.I ∈ primaryStrip n :=
      ⟨by simpa using hxs,by simpa [abs_of_pos hu] using hheight⟩
    have hr := D.correctedExtension_norm_bound hl (γ:ℂ) (x+u*Complex.I) ξ
    rw [congrFun (D.correctedExtension_eq hz l (γ:ℂ)) ξ] at hr
    simp only [correctedNormalizedRaw,norm_mul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg ha.le]
    exact (mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr ha.le)).trans_eq (by
      dsimp only [A]; ring)
  have hh : 2+2*|Real.log κ+Real.log u|≤
      (2+2*|Real.log κ|)*(1+|Real.log u|) := by
    nlinarith [abs_add_le (Real.log κ) (Real.log u),
      mul_nonneg (abs_nonneg (Real.log κ)) (abs_nonneg (Real.log u))]
  exact hlog.trans ((mul_le_mul hh hn (norm_nonneg _)
    (by positivity)).trans_eq (by ring))

/-- Both parts of the principal logarithm have the same
height-dependent, integrable fixed-slice majorant. -/
theorem correctedClassicalLog_norm_slice_bound {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    (x₀ x₁ : ℝ) :
    ∃ C : ℝ,0<C ∧ ∀ x ∈ Icc x₀ x₁,∀ u : ℝ,
      |x|<1/1000 → 0<u → u<primaryStripHeight n → ∀ ξ : Ambient d,
      ‖D.correctedClassicalLogRaw l (γ:ℂ) a (x+u*Complex.I) ξ‖≤
        C*(1+|Real.log u|)*liftedTrialSymbol D.E D.t D.R D.e D.r ξ := by
  obtain ⟨C,hC,hreal⟩ := D.correctedClassicalLog_re_slice_bound hl ha γ hγ x₀ x₁
  let A := (2*Real.pi+2)*a⁻¹*((1+‖(γ:ℂ)‖)*D.boundConstant)
  have hA : 0<A := by dsimp only [A,boundConstant]; positivity
  refine ⟨C+A,by positivity,?_⟩
  intro x hx u hxs hu hheight ξ
  have hz : (x:ℂ)+u*Complex.I ∈ primaryStrip n :=
    ⟨by simpa using hxs,by simpa [abs_of_pos hu] using hheight⟩
  have hi := D.correctedClassicalLog_im_majorant hl ha (γ:ℂ) hz ξ
  change |(D.correctedClassicalLogRaw l (γ:ℂ) a (x+u*Complex.I) ξ).im|≤
    A*liftedTrialSymbol D.E D.t D.R D.e D.r ξ at hi
  have hextra : A*liftedTrialSymbol D.E D.t D.R D.e D.r ξ≤
      A*(1+|Real.log u|)*liftedTrialSymbol D.E D.t D.R D.e D.r ξ := by
    nlinarith only [mul_nonneg
      (mul_nonneg hA.le (abs_nonneg (Real.log u)))
      (liftedTrialSymbol_pos D.E D.t D.R D.e D.r ξ).le]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    ((add_le_add (hreal x hx u hxs hu hheight ξ) (hi.trans hextra)).trans_eq (by ring))

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Small error of the order-five density extension

The finite Taylor jet differs from the real density by O(u). This
statement concerns the existing extension with its literal
vertical bump, rather than a supplied almost-analytic approximation.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option backward.isDefEq.respectTransparency false

lemma densityJet_sub_real_norm_le {φ : ℝ → ℝ} {C : ℝ}
    (_hC : 0≤C) (hb : ∀ k ≤ 5,∀ x,|iteratedDeriv k φ x|≤C)
    {z : ℂ} (hz : |z.im|≤1) :
    ‖densityJet 5 φ z-(φ z.re:ℂ)‖≤5*C*|z.im| := by
  have he : densityJet 5 φ z-(φ z.re:ℂ)=
      ∑ k ∈ Finset.range 5,densityJetTerm (k+1) φ z := by
    unfold densityJet
    rw [Finset.sum_range_succ']
    simp only [densityJetTerm,pow_zero,Nat.factorial_zero,
      Nat.cast_one,div_one,one_mul,iteratedDeriv_zero]
    abel
  rw [he]
  calc
    _ ≤ ∑ k ∈ Finset.range 5,‖densityJetTerm (k+1) φ z‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range 5,C*|z.im| := by
      apply Finset.sum_le_sum
      intro k hk
      have hf : (1:ℝ)≤(k+1).factorial := by exact_mod_cast (Nat.factorial_pos (k+1))
      have hp : |z.im|^(k+1)≤|z.im| := by
        rw [pow_succ]
        exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) hz)
          (abs_nonneg _)).trans_eq (one_mul _)
      have hdiv : |z.im|^(k+1)/((k+1).factorial:ℝ)≤|z.im| :=
        (div_le_iff₀ (by positivity)).mpr
          (hp.trans (le_mul_of_one_le_right (abs_nonneg _) hf))
      simp only [densityJetTerm,norm_mul,norm_div,norm_pow,Complex.norm_I,Complex.norm_real,
        Real.norm_eq_abs,one_mul,Complex.norm_natCast]
      exact (mul_le_mul hdiv (hb (k+1) (by
        simp only [Finset.mem_range] at hk; omega) z.re)
        (abs_nonneg _) (abs_nonneg _)).trans_eq (mul_comm _ _)
    _ = _ := by simp; ring

lemma averagingDensityExtension_sub_real_norm_le {φ : ℝ → ℝ} {C : ℝ}
    (hC : 0≤C) (hb : ∀ k ≤ 5,∀ x,|iteratedDeriv k φ x|≤C)
    {u₀ u : ℝ} (hu₀ : 0<u₀) (hu : 0≤u)
    (hu1 : u≤1) (huhalf : u≤u₀/2) (x : ℝ) :
    ‖averagingDensityExtension densityVerticalBump φ u₀ (x+u*Complex.I)-
      (φ x:ℂ)‖≤5*C*u := by
  have hk : densityVerticalBump (u/u₀)=1 := by
    apply densityVerticalBump.one_of_mem_closedBall
    simp only [Metric.mem_closedBall,Real.dist_eq,sub_zero,densityVerticalBump]
    rw [abs_of_nonneg (div_nonneg hu hu₀.le)]
    exact (div_le_iff₀ hu₀).mpr (by linarith)
  simpa only [averagingDensityExtension,Complex.add_im,Complex.ofReal_im,
    Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,
    mul_zero,add_zero,zero_add,hk,Complex.ofReal_one,one_mul,Complex.add_re,
    Complex.mul_re,sub_zero,abs_of_nonneg hu] using
      densityJet_sub_real_norm_le hC hb
        (by simpa [abs_of_nonneg hu] using hu1 :
          |((x:ℂ)+u*Complex.I).im|≤1)

end HighDimPolya

end
end

/-! ## The density error against the full matrix quantum trace

The real L¹ bound and imaginary uniform bound are consumed
before replacing the almost analytic density by the real density.
-/
@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology ContDiff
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
theorem matrixQuantumPrincipalLogTrace_norm_uniform_integral {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {x₀ x₁ : ℝ} (hxx : x₀≤x₁)
    (hx₀ : -(1/1000:ℝ)<x₀) (hx₁ : x₁<(1/1000:ℝ)) :
    ∃ δ C : ℝ,0<δ ∧ 0<C ∧ ∀ u : ℝ,0<u → u<δ →
      IntegrableOn (fun x : ℝ =>
        ‖D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)‖)
        (Icc x₀ x₁) volume ∧
      (∫ x in Icc x₀ x₁,
        ‖D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)‖)≤C := by
  obtain ⟨δr,Cr,hδr,hCr,hr⟩ :=
    D.matrixQuantumPrincipalLogTrace_re_uniform_integral hs b c hl ha γ hγ hxx hx₀ hx₁
  obtain ⟨δi,Ci,hδi,hCi,hi⟩ :=
    D.matrixQuantumPrincipalLogTrace_im_uniform_bound hs b c hl ha γ hγ hx₀ hx₁
  refine ⟨min (min δr δi) (primaryStripHeight n),
    Cr+Ci*(volume (Icc x₀ x₁)).toReal,
    lt_min (lt_min hδr hδi) (primaryStripHeight_pos n),by positivity,?_⟩
  intro u hu hδu
  have hur := hδu.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hui := hδu.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hQ := D.matrixQuantumTrace_density_product_integrable hs b c hl ha γ hγ
    (continuous_const (y := (1:ℂ))) hx₀ hx₁ hu (hδu.trans_le (min_le_right _ _))
  simp only [one_mul] at hQ
  have hconst : IntegrableOn (fun _ : ℝ => Ci) (Icc x₀ x₁) volume :=
    integrableOn_const isCompact_Icc.measure_ne_top
  refine ⟨hQ.norm,?_⟩
  have hle := setIntegral_mono_on hQ.norm ((hr u hu hur).1.add hconst)
    measurableSet_Icc (fun x hx => (Complex.norm_le_abs_re_add_abs_im
      (D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I))).trans
        (add_le_add (le_refl _) (hi x hx u hu hui)))
  simp only [Pi.add_apply] at hle
  rw [integral_add (hr u hu hur).1 hconst] at hle
  simpa only [integral_const,measureReal_restrict_apply_univ,measureReal_def,
    Measure.restrict_apply_univ,smul_eq_mul,mul_comm Ci] using
      hle.trans (add_le_add (hr u hu hur).2 (le_refl _))

include c in
omit [Countable κ] in
theorem matrixQuantumDensity_complexTraceError_tendsto {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {x₀ x₁ u₀ : ℝ} (hxx : x₀≤x₁)
    (hx₀ : -(1/1000:ℝ)<x₀) (hx₁ : x₁<(1/1000:ℝ)) (hu₀ : 0<u₀) :
    Tendsto (fun u : ℝ => ∫ x in Icc x₀ x₁,
      (averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+u*Complex.I)-(φ x:ℂ))*
        D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I))
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) := by
  obtain ⟨δ,C,hδ,hC,hint⟩ :=
    D.matrixQuantumPrincipalLogTrace_norm_uniform_integral hs b c hl ha γ hγ hxx hx₀ hx₁
  obtain ⟨Cφ,hCφ,hφbound⟩ := density_derivatives_bounded hφ hc
  let Q (u x : ℝ) := D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)
  let F (u x : ℝ) := (averagingDensityExtension densityVerticalBump φ u₀
    ((x:ℂ)+u*Complex.I)-(φ x:ℂ))*Q u x
  have hψ (u : ℝ) : Continuous (fun x : ℝ =>
      averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+u*Complex.I)-(φ x:ℂ)) :=
    ((averagingDensityExtension_contDiff densityVerticalBump.contDiff hφ u₀).continuous.comp
      (Complex.continuous_ofReal.add continuous_const)).sub
        (Complex.continuous_ofReal.comp hφ.continuous)
  have hsmall : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),
      0<u ∧ u<δ ∧ u≤1 ∧ u≤u₀/2 ∧ u<primaryStripHeight n := by
    have hd : ∀ᶠ u : ℝ in 𝓝 (0:ℝ),u<δ := gt_mem_nhds hδ
    have h1 : ∀ᶠ u : ℝ in 𝓝 (0:ℝ),u<1 := gt_mem_nhds (by norm_num)
    have h2 : ∀ᶠ u : ℝ in 𝓝 (0:ℝ),u<u₀/2 := gt_mem_nhds (by positivity)
    have hh : ∀ᶠ u : ℝ in 𝓝 (0:ℝ),u<primaryStripHeight n :=
      gt_mem_nhds (primaryStripHeight_pos n)
    filter_upwards [hd.filter_mono nhdsWithin_le_nhds,h1.filter_mono nhdsWithin_le_nhds,
      h2.filter_mono nhdsWithin_le_nhds,hh.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := (0:ℝ))] with u hd h1 h2 hh hu
    exact ⟨hu,hd,h1.le,h2.le,hh⟩
  have hnorm : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),‖∫ x in Icc x₀ x₁,F u x‖≤(5*Cφ*u)*C := by
    filter_upwards [hsmall] with u hu
    have hFi : IntegrableOn (F u) (Icc x₀ x₁) volume :=
      D.matrixQuantumTrace_density_product_integrable hs b c hl ha γ hγ (hψ u)
        hx₀ hx₁ hu.1 hu.2.2.2.2
    have hi := (hint u hu.1 hu.2.1).1
    have hg : IntegrableOn (fun x : ℝ => (5*Cφ*u)*‖Q u x‖) (Icc x₀ x₁) volume :=
      hi.const_mul (5*Cφ*u)
    have hb (x : ℝ) : ‖F u x‖≤(5*Cφ*u)*‖Q u x‖ := by
      have hd := averagingDensityExtension_sub_real_norm_le hCφ
        (fun k hk => hφbound k (by omega)) hu₀ hu.1.le hu.2.2.1 hu.2.2.2.1 x
      dsimp only [F]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    have hle : ‖∫ x in Icc x₀ x₁,F u x‖≤∫ x in Icc x₀ x₁,(5*Cφ*u)*‖Q u x‖ :=
      (norm_integral_le_integral_norm _).trans
        (integral_mono_ae hFi.norm hg (Eventually.of_forall hb))
    rw [integral_const_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (hint u hu.1 hu.2.1).2
      (mul_nonneg (mul_nonneg (by norm_num) hCφ) hu.1.le))
  have ht : Tendsto (fun u : ℝ => (5*Cφ*u)*C) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
    have hu : Tendsto (fun u : ℝ => u) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero,zero_mul] using (hu.const_mul (5*Cφ)).mul_const C
  exact squeeze_zero_norm' hnorm ht

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## The classical boundary with the almost analytic density

All products below are proved integrable before Fubini or subtraction.
The original five-jet density error tends to zero in the complex
integral. The imaginary boundary is then the strict classical count.
No quantum boundary formula is asserted.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)

lemma measurable_correctedClassicalLog_joint (l γ a u : ℝ) :
    Measurable (fun p : ℝ × Ambient d =>
      D.correctedClassicalLogRaw l (γ:ℂ) a (p.1+u*Complex.I) p.2) := by
  have hz : Measurable (fun p : ℝ × Ambient d => (p.1:ℂ)+u*Complex.I) :=
    (Complex.continuous_ofReal.measurable.comp measurable_fst).add measurable_const
  have hr := (D.measurable_correctedRaw_joint l (γ:ℂ)).comp
    (hz.prodMk measurable_snd)
  exact Complex.measurable_log.comp (measurable_const.sub (measurable_const.mul hr))

lemma correctedClassicalLog_density_product_integrable {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {ψ : ℝ → ℂ} (hψ : Continuous ψ) {x₀ x₁ u : ℝ}
    (hx₀ : -(1/1000:ℝ)<x₀) (hx₁ : x₁<(1/1000:ℝ))
    (hu : 0<u) (hheight : u<primaryStripHeight n) :
    Integrable (fun p : ℝ × Ambient d => ψ p.1*
      D.correctedClassicalLogRaw l (γ:ℂ) a (p.1+u*Complex.I) p.2)
      ((volume.restrict (Icc x₀ x₁)).prod (angularFrequencyMeasure d)) := by
  obtain ⟨C,hC,hbound⟩ := D.correctedClassicalLog_norm_slice_bound hl ha γ hγ x₀ x₁
  have hs := (integrable_liftedTrialSymbol D.E D.t D.R D.hscale D.e D.he D.r).const_mul
    (C*(1+|Real.log u|))
  have hp : Integrable (fun x => ‖ψ x‖) (volume.restrict (Icc x₀ x₁)) :=
    hψ.norm.continuousOn.integrableOn_Icc
  apply (hp.mul_prod hs).mono'
    ((hψ.measurable.comp measurable_fst).mul
      (D.measurable_correctedClassicalLog_joint l γ a u)).aestronglyMeasurable
  have hxp : ∀ᵐ p : ℝ × Ambient d
      ∂(volume.restrict (Icc x₀ x₁)).prod (angularFrequencyMeasure d),
      p.1 ∈ Icc x₀ x₁ :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)).mpr
      ((ae_restrict_mem measurableSet_Icc).mono fun _ hx =>
        Eventually.of_forall fun _ => hx)
  filter_upwards [hxp] with p hp
  change ‖ψ p.1*D.correctedClassicalLogRaw l (γ:ℂ) a (p.1+u*Complex.I) p.2‖≤
    ‖ψ p.1‖*(C*(1+|Real.log u|)*liftedTrialSymbol D.E D.t D.R D.e D.r p.2)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (hbound p.1 hp u (abs_lt.mpr ⟨hx₀.trans_le hp.1,hp.2.trans_lt hx₁⟩)
      hu hheight p.2) (norm_nonneg _)

/-- Fubini for a continuous complex density times the original scalar
logarithm. It also establishes the outer integral's integrability. -/
lemma correctedClassicalLog_density_integral {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {ψ : ℝ → ℂ} (hψ : Continuous ψ) {x₀ x₁ u : ℝ}
    (hx₀ : -(1/1000:ℝ)<x₀) (hx₁ : x₁<(1/1000:ℝ))
    (hu : 0<u) (hheight : u<primaryStripHeight n) :
    Integrable (fun x => ψ x*(∫ ξ,
      D.correctedClassicalLogRaw l (γ:ℂ) a (x+u*Complex.I) ξ
        ∂angularFrequencyMeasure d)) (volume.restrict (Icc x₀ x₁)) ∧
    (∫ p : ℝ × Ambient d,ψ p.1*
      D.correctedClassicalLogRaw l (γ:ℂ) a (p.1+u*Complex.I) p.2
        ∂(volume.restrict (Icc x₀ x₁)).prod (angularFrequencyMeasure d))=
      ∫ x in Icc x₀ x₁,ψ x*(∫ ξ,
        D.correctedClassicalLogRaw l (γ:ℂ) a (x+u*Complex.I) ξ
          ∂angularFrequencyMeasure d) := by
  have hi := D.correctedClassicalLog_density_product_integrable
    hl ha γ hγ hψ hx₀ hx₁ hu hheight
  constructor
  · simpa only [integral_const_mul] using hi.integral_prod_left
  · rw [integral_prod _ hi]
    simp only [integral_const_mul]

set_option maxHeartbeats 1600000 in
/-- The almost-analytic density error has size O(u(1+|log u|))
in the double integral, and consequently tends to zero. -/
theorem correctedClassicalDensityError_tendsto {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {x₀ x₁ u₀ : ℝ} (hx₀ : -(1/1000:ℝ)<x₀) (hx₁ : x₁<(1/1000:ℝ))
    (hu₀ : 0<u₀) :
    Tendsto (fun u : ℝ => ∫ x in Icc x₀ x₁,
      (averagingDensityExtension densityVerticalBump φ u₀ (x+u*Complex.I)-
        (φ x:ℂ))*(∫ ξ,D.correctedClassicalLogRaw l (γ:ℂ) a
          (x+u*Complex.I) ξ ∂angularFrequencyMeasure d))
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) := by
  let μ := volume.restrict (Icc x₀ x₁)
  let ν := angularFrequencyMeasure d
  let S := liftedTrialSymbol D.E D.t D.R D.e D.r
  obtain ⟨Cφ,hCφ,hφbound⟩ := density_derivatives_bounded hφ hc
  obtain ⟨C,hC,hbound⟩ := D.correctedClassicalLog_norm_slice_bound hl ha γ hγ x₀ x₁
  let A := 5*Cφ*C
  let ψ (u x : ℝ) := averagingDensityExtension densityVerticalBump φ u₀
    (x+u*Complex.I)-(φ x:ℂ)
  let F (u : ℝ) (p : ℝ × Ambient d) :=
    ψ u p.1*D.correctedClassicalLogRaw l (γ:ℂ) a (p.1+u*Complex.I) p.2
  have hψ (u : ℝ) : Continuous (ψ u) := by
    have hΦ := (averagingDensityExtension_contDiff densityVerticalBump.contDiff hφ u₀).continuous
    exact (hΦ.comp (by fun_prop)).sub (Complex.continuous_ofReal.comp hφ.continuous)
  have hsmall : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),
      0<u ∧ u<primaryStripHeight n ∧ u≤1 ∧ u≤u₀/2 := by
    have h1 : ∀ᶠ u : ℝ in 𝓝 (0:ℝ),u<primaryStripHeight n :=
      isOpen_Iio.mem_nhds (primaryStripHeight_pos n)
    have h2 : ∀ᶠ u : ℝ in 𝓝 (0:ℝ),u<1 :=
      isOpen_Iio.mem_nhds (by norm_num : (0:ℝ)<1)
    have h3 : ∀ᶠ u : ℝ in 𝓝 (0:ℝ),u<u₀/2 :=
      isOpen_Iio.mem_nhds (by positivity : (0:ℝ)<u₀/2)
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds,
      h2.filter_mono nhdsWithin_le_nhds,h3.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := (0:ℝ))] with u h1 h2 h3 hu
    exact ⟨hu,h1,h2.le,h3.le⟩
  have hintS : Integrable S ν := integrable_liftedTrialSymbol
    D.E D.t D.R D.hscale D.e D.he D.r
  have hxp : ∀ᵐ p : ℝ × Ambient d ∂μ.prod ν,p.1 ∈ Icc x₀ x₁ :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)).mpr
      ((ae_restrict_mem measurableSet_Icc).mono fun _ hx =>
        Eventually.of_forall fun _ => hx)
  have hnorm : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),
      ‖∫ p,F u p ∂μ.prod ν‖≤
        A*(u*(1+|Real.log u|))*(μ.real univ)*(∫ ξ,S ξ ∂ν) := by
    filter_upwards [hsmall] with u hu
    have hi : Integrable (fun p : ℝ × Ambient d =>
        (A*(u*(1+|Real.log u|)))*S p.2) (μ.prod ν) :=
      (integrable_const (A*(u*(1+|Real.log u|))) : Integrable
        (fun _ : ℝ => A*(u*(1+|Real.log u|))) μ).mul_prod hintS
    have hb : ∀ᵐ p : ℝ × Ambient d ∂μ.prod ν,‖F u p‖≤
        (A*(u*(1+|Real.log u|)))*S p.2 := by
      filter_upwards [hxp] with p hp
      have he := averagingDensityExtension_sub_real_norm_le hCφ
        (fun k hk => hφbound k (by omega)) hu₀ hu.1.le hu.2.2.1 hu.2.2.2 p.1
      have hlb := hbound p.1 hp u
        (abs_lt.mpr ⟨hx₀.trans_le hp.1,hp.2.trans_lt hx₁⟩) hu.1 hu.2.1 p.2
      dsimp only [F,ψ]
      rw [norm_mul]
      exact (mul_le_mul he hlb (norm_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) hCφ) hu.1.le)).trans_eq
        (by dsimp only [A,S]; ring)
    have ht := norm_integral_le_of_norm_le hi hb
    change ‖∫ p,F u p ∂μ.prod ν‖≤∫ p,
      (fun _ : ℝ => A*(u*(1+|Real.log u|))) p.1*S p.2 ∂μ.prod ν at ht
    rw [integral_prod_mul (μ := μ) (ν := ν)
      (fun _ : ℝ => A*(u*(1+|Real.log u|))) S,integral_const,smul_eq_mul] at ht
    exact ht.trans_eq (by ring)
  have hvanish : Tendsto (fun u : ℝ =>
      A*(u*(1+|Real.log u|))*(μ.real univ)*(∫ ξ,S ξ ∂ν))
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
    simpa only [Real.log_one,abs_zero,add_zero,zero_mul,mul_zero] using
      (((height_log_bound_tendsto 1).const_mul A).mul_const (μ.real univ)).mul_const
        (∫ ξ,S ξ ∂ν)
  have ht : Tendsto (fun u : ℝ => ∫ p,F u p ∂μ.prod ν)
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) := squeeze_zero_norm' hnorm hvanish
  apply ht.congr'
  filter_upwards [hsmall] with u hu
  exact (D.correctedClassicalLog_density_integral hl ha γ hγ (hψ u)
    hx₀ hx₁ hu.1 hu.2.1).2

lemma correctedClassicalLog_real_density_im {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {φ : ℝ → ℝ} (hφ : Continuous φ) {x₀ x₁ u : ℝ}
    (hx₀ : -(1/1000:ℝ)<x₀) (hx₁ : x₁<(1/1000:ℝ))
    (hu : 0<u) (hheight : u<primaryStripHeight n) :
    (∫ x in Icc x₀ x₁,(φ x:ℂ)*(∫ ξ,
      D.correctedClassicalLogRaw l (γ:ℂ) a (x+u*Complex.I) ξ
        ∂angularFrequencyMeasure d)).im=
      ∫ x in Icc x₀ x₁,φ x*(∫ ξ,
        (D.correctedClassicalLogRaw l (γ:ℂ) a (x+u*Complex.I) ξ).im
          ∂angularFrequencyMeasure d) := by
  have hi := (D.correctedClassicalLog_density_integral hl ha γ hγ
    (Complex.continuous_ofReal.comp hφ) hx₀ hx₁ hu hheight).1
  dsimp only [Function.comp_def] at hi
  calc
    _ = ∫ x in Icc x₀ x₁,((φ x:ℂ)*(∫ ξ,
        D.correctedClassicalLogRaw l (γ:ℂ) a (x+u*Complex.I) ξ
          ∂angularFrequencyMeasure d)).im := (integral_im hi).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have hz : (x:ℂ)+u*Complex.I ∈ primaryStrip n :=
        ⟨by simpa using abs_lt.mpr ⟨hx₀.trans_le hx.1,hx.2.trans_lt hx₁⟩,
          by simpa [abs_of_pos hu] using hheight⟩
      have him : 0<((x:ℂ)+u*Complex.I).im := by simpa using hu
      have hdisk : ‖(γ:ℂ)-(γ:ℂ)‖≤D.gammaDiskRadius ((x:ℂ)+u*Complex.I) :=
        by simpa using (D.gammaDiskRadius_pos him).le
      have hiξ := D.correctedClassicalLogRaw_integrable hl ha γ hγ hz him hdisk
      simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      congr 1
      exact (integral_im hiξ).symm

set_option maxHeartbeats 1600000 in
/-- The manuscript's classical boundary with its actual almost analytic
extension. The positive threshold is arbitrary, with no regularity
premise or relation to the fixed correction level. -/
theorem correctedClassicalLog_almostAnalytic_im_tendsto {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {x₀ x₁ u₀ : ℝ} (hx₀ : -(1/1000:ℝ)<x₀) (hx₁ : x₁<(1/1000:ℝ))
    (hu₀ : 0<u₀) :
    Tendsto (fun u : ℝ => (∫ x in Icc x₀ x₁,
      averagingDensityExtension densityVerticalBump φ u₀ (x+u*Complex.I)*
        (∫ ξ,D.correctedClassicalLogRaw l (γ:ℂ) a (x+u*Complex.I) ξ
          ∂angularFrequencyMeasure d)).im)
      (𝓝[>] (0:ℝ))
      (𝓝 (∫ x in Icc x₀ x₁,φ x*(∫ ξ,
        if a<(D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re then Real.pi else 0
          ∂angularFrequencyMeasure d))) := by
  have he := (Complex.continuous_im.tendsto (0:ℂ)).comp
    (D.correctedClassicalDensityError_tendsto hl ha γ hγ hφ hc hx₀ hx₁ hu₀)
  dsimp only [Function.comp_def] at he
  have hr := D.correctedClassicalLog_im_averaged_tendsto
    hl ha γ hγ hφ.continuous hx₀ hx₁
  have ht := he.add hr
  simp only [Complex.zero_im,zero_add] at ht
  apply ht.congr'
  have hs : ∀ᶠ u : ℝ in 𝓝 (0:ℝ),u<primaryStripHeight n :=
    isOpen_Iio.mem_nhds (primaryStripHeight_pos n)
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := (0:ℝ))] with u hheight hu
  let Φ (x : ℝ) := averagingDensityExtension densityVerticalBump φ u₀
    (x+u*Complex.I)
  let F (x : ℝ) := ∫ ξ,D.correctedClassicalLogRaw l (γ:ℂ) a
    (x+u*Complex.I) ξ ∂angularFrequencyMeasure d
  have hΦ : Continuous Φ :=
    (averagingDensityExtension_contDiff densityVerticalBump.contDiff hφ u₀).continuous.comp
      (by fun_prop)
  have hAi := (D.correctedClassicalLog_density_integral
    hl ha γ hγ hΦ hx₀ hx₁ hu hheight).1
  have hRi := (D.correctedClassicalLog_density_integral hl ha γ hγ
    (Complex.continuous_ofReal.comp hφ.continuous) hx₀ hx₁ hu hheight).1
  have hsub : (∫ x in Icc x₀ x₁,(Φ x-(φ x:ℂ))*F x)=
      (∫ x in Icc x₀ x₁,Φ x*F x)-(∫ x in Icc x₀ x₁,(φ x:ℂ)*F x) := by
    simp_rw [sub_mul]
    exact integral_sub hAi hRi
  have him := D.correctedClassicalLog_real_density_im
    hl ha γ hγ hφ.continuous hx₀ hx₁ hu hheight
  change (∫ x in Icc x₀ x₁,(Φ x-(φ x:ℂ))*F x).im+
    (∫ x in Icc x₀ x₁,φ x*(∫ ξ,
      (D.correctedClassicalLogRaw l (γ:ℂ) a (x+u*Complex.I) ξ).im
        ∂angularFrequencyMeasure d))=(∫ x in Icc x₀ x₁,Φ x*F x).im
  rw [hsub,Complex.sub_im,← him]
  ring

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
open scoped InnerProductSpace

set_option maxHeartbeats 1600000 in
/-- The original full-multiplier compressed trace, averaged against
the extension, has the classical count boundary with its exact
volume and angular frequency measure. This is the classical term only. -/
theorem correctedClassicalLog_trace_almostAnalytic_im_tendsto {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {x₀ x₁ u₀ : ℝ} (hx₀ : -(1/1000:ℝ)<x₀) (hx₁ : x₁<(1/1000:ℝ))
    (hu₀ : 0<u₀) :
    Tendsto (fun u : ℝ => (∫ x in Icc x₀ x₁,
      averagingDensityExtension densityVerticalBump φ u₀ (x+u*Complex.I)*
        (∑' i,⟪b i,isometricCompression (domainFourierIsometry hs)
          (principalRayLog ((a:ℂ)⁻¹ • D.correctedMultiplier hl (γ:ℂ)
            (x+u*Complex.I))) (b i)⟫_ℂ)).im)
      (𝓝[>] (0:ℝ))
      (𝓝 (realVolume Ω*(∫ x in Icc x₀ x₁,φ x*(∫ ξ,
        if a<(D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re then Real.pi else 0
          ∂angularFrequencyMeasure d)))) := by
  have ht := (D.correctedClassicalLog_almostAnalytic_im_tendsto
    hl ha γ hγ hφ hc hx₀ hx₁ hu₀).const_mul (realVolume Ω)
  apply ht.congr'
  have hsmall : ∀ᶠ u : ℝ in 𝓝 (0:ℝ),u<primaryStripHeight n :=
    isOpen_Iio.mem_nhds (primaryStripHeight_pos n)
  filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := (0:ℝ))] with u hheight hu
  have he : (∫ x in Icc x₀ x₁,
      averagingDensityExtension densityVerticalBump φ u₀ (x+u*Complex.I)*
        (∑' i,⟪b i,isometricCompression (domainFourierIsometry hs)
          (principalRayLog ((a:ℂ)⁻¹ • D.correctedMultiplier hl (γ:ℂ)
            (x+u*Complex.I))) (b i)⟫_ℂ))=
      (realVolume Ω:ℂ)*(∫ x in Icc x₀ x₁,
        averagingDensityExtension densityVerticalBump φ u₀ (x+u*Complex.I)*
          (∫ ξ,D.correctedClassicalLogRaw l (γ:ℂ) a (x+u*Complex.I) ξ
            ∂angularFrequencyMeasure d)) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    have hz : (x:ℂ)+u*Complex.I ∈ primaryStrip n :=
      ⟨by simpa using abs_lt.mpr ⟨hx₀.trans_le hx.1,hx.2.trans_lt hx₁⟩,
        by simpa [abs_of_pos hu] using hheight⟩
    have him : 0<((x:ℂ)+u*Complex.I).im := by simpa using hu
    have hdisk : ‖(γ:ℂ)-(γ:ℂ)‖≤D.gammaDiskRadius ((x:ℂ)+u*Complex.I) :=
      by simpa using (D.gammaDiskRadius_pos him).le
    have htr := (D.correctedClassicalLog_trace hs b hl ha γ hγ hz him hdisk).2
    dsimp only
    rw [htr]
    ring
  rw [he,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Integrating the matrix inclusive boundary count

The count's measurability and integrability follow from the actual
boundary limit and a proved majorant. An auxiliary height remains
strictly inside the original strip for every approximant.
-/
@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
omit [Countable κ] in
theorem matrixQuantumPrincipalLogTrace_im_averaged_count_tendsto {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {φ : ℝ → ℝ} (hφ : Continuous φ) {x₀ x₁ : ℝ}
    (hx₀ : -(1/1000:ℝ)<x₀) (hx₁ : x₁<(1/1000:ℝ)) :
    IntegrableOn (fun x : ℝ => φ x*(Real.pi*(compactInclusiveCount
      (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ))) (Icc x₀ x₁) volume ∧
    Tendsto (fun u : ℝ => ∫ x in Icc x₀ x₁,φ x*
      (D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).im)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x in Icc x₀ x₁,φ x*(Real.pi*(compactInclusiveCount
        (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ)))) := by
  let μ := volume.restrict (Icc x₀ x₁)
  let L : Filter ℝ := 𝓝[>] (0:ℝ)
  let F (u x : ℝ) := φ x*
    (D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).im
  let f (x : ℝ) := φ x*(Real.pi*(compactInclusiveCount
    (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ))
  obtain ⟨δ,C,hδ,hC,hb⟩ :=
    D.matrixQuantumPrincipalLogTrace_im_uniform_bound hs b c hl ha γ hγ hx₀ hx₁
  let bound (x : ℝ) := |φ x| * C
  have hint : Integrable bound μ := hφ.abs.continuousOn.integrableOn_Icc.mul_const C
  have hsmall : ∀ᶠ u : ℝ in L,0<u ∧ u<δ ∧ u<primaryStripHeight n := by
    have h1 : ∀ᶠ u : ℝ in 𝓝 (0:ℝ),u<δ := gt_mem_nhds hδ
    have h2 : ∀ᶠ u : ℝ in 𝓝 (0:ℝ),u<primaryStripHeight n :=
      gt_mem_nhds (primaryStripHeight_pos n)
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds,h2.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := (0:ℝ))] with u h1 h2 hu
    exact ⟨hu,h1,h2⟩
  have hFi (u : ℝ) (hu : 0<u) (hh : u<primaryStripHeight n) : Integrable (F u) μ := by
    have h := (D.matrixQuantumTrace_density_product_integrable hs b c hl ha γ hγ
      (Complex.continuous_ofReal.comp hφ) hx₀ hx₁ hu hh).im
    simpa only [F,Function.comp_def,RCLike.im_eq_complex_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero] using! h
  have hmeas : ∀ᶠ u : ℝ in L,AEStronglyMeasurable (F u) μ := by
    filter_upwards [hsmall] with u hu
    exact (hFi u hu.1 hu.2.2).aestronglyMeasurable
  have hbound : ∀ᶠ u : ℝ in L,∀ᵐ x : ℝ ∂μ,‖F u x‖≤bound x := by
    filter_upwards [hsmall] with u hu
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    dsimp only [F,bound]
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb x hx u hu.1 hu.2.1) (abs_nonneg _)
  have hT : ∀ x∈Icc x₀ x₁,(x:ℂ)∈primaryStrip n := by
    intro x hx
    exact ⟨by simpa using abs_lt.mpr ⟨hx₀.trans_le hx.1,hx.2.trans_lt hx₁⟩,
      by simpa using primaryStripHeight_pos n⟩
  have hlim : ∀ᵐ x : ℝ ∂μ,Tendsto (fun u => F u x) L (𝓝 (f x)) := by
    filter_upwards [(D.matrixQuantumPrincipalLogTrace_im_ae_count_limit hs b c hl ha γ hγ
      isCompact_Icc hT).filter_mono ae_restrict_le,
      ae_restrict_mem measurableSet_Icc] with x hx hxt
    exact (hx hxt).const_mul (φ x)
  let v (u : ℝ) := if 0<u ∧ u<primaryStripHeight n then u else primaryStripHeight n/2
  have hv (u : ℝ) : 0<v u ∧ v u<primaryStripHeight n := by
    dsimp only [v]
    split_ifs with hu
    · exact hu
    · constructor <;> linarith [primaryStripHeight_pos n]
  have hFm (u : ℝ) : AEStronglyMeasurable (F (v u)) μ :=
    (hFi (v u) (hv u).1 (hv u).2).aestronglyMeasurable
  have hflim : ∀ᵐ x : ℝ ∂μ,Tendsto (fun u => F (v u) x) L (𝓝 (f x)) := by
    filter_upwards [hlim] with x hx
    apply hx.congr'
    filter_upwards [hsmall] with u hu
    dsimp only [v]
    rw [ite_eq_left ⟨hu.1,hu.2.2⟩]
  have hfmeas := aestronglyMeasurable_of_tendsto_ae L hFm hflim
  have hfb : ∀ᵐ x : ℝ ∂μ,‖f x‖≤bound x := by
    filter_upwards [hlim,ae_restrict_mem measurableSet_Icc] with x hx hxt
    apply le_of_tendsto hx.norm
    filter_upwards [hsmall] with u hu
    dsimp only [F,bound]
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb x hxt u hu.1 hu.2.1) (abs_nonneg _)
  exact ⟨hint.mono' hfmeas hfb,
    tendsto_integral_filter_of_dominated_convergence bound hmeas hbound hint hlim⟩

include c in
omit [Countable κ] in
lemma matrixQuantumPrincipalLogTrace_real_density_im {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {φ : ℝ → ℝ} (hφ : Continuous φ) {x₀ x₁ u : ℝ}
    (hx₀ : -(1/1000:ℝ)<x₀) (hx₁ : x₁<(1/1000:ℝ))
    (hu : 0<u) (hh : u<primaryStripHeight n) :
    (∫ x in Icc x₀ x₁,(φ x:ℂ)*
      D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).im=
      ∫ x in Icc x₀ x₁,φ x*
        (D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).im := by
  have hi := D.matrixQuantumTrace_density_product_integrable hs b c hl ha γ hγ
    (Complex.continuous_ofReal.comp hφ) hx₀ hx₁ hu hh
  dsimp only [Function.comp_def] at hi
  have him := (integral_im hi).symm
  simpa only [RCLike.im_eq_complex_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero] using him

include c in
omit [Countable κ] in
theorem matrixQuantumPrincipalLogTrace_almostAnalytic_im_count_tendsto {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {x₀ x₁ u₀ : ℝ} (hxx : x₀≤x₁)
    (hx₀ : -(1/1000:ℝ)<x₀) (hx₁ : x₁<(1/1000:ℝ)) (hu₀ : 0<u₀) :
    Tendsto (fun u : ℝ => (∫ x in Icc x₀ x₁,
      averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+u*Complex.I)*
        D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).im)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x in Icc x₀ x₁,φ x*(Real.pi*(compactInclusiveCount
        (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ)))) := by
  have he := (Complex.continuous_im.tendsto (0:ℂ)).comp
    (D.matrixQuantumDensity_complexTraceError_tendsto hs b c hl ha γ hγ hφ hc hxx hx₀ hx₁ hu₀)
  dsimp only [Function.comp_def] at he
  have hr := (D.matrixQuantumPrincipalLogTrace_im_averaged_count_tendsto hs b c hl ha γ hγ
    hφ.continuous hx₀ hx₁).2
  have ht := he.add hr
  simp only [Complex.zero_im,zero_add] at ht
  apply ht.congr'
  have hh : ∀ᶠ u : ℝ in 𝓝 (0:ℝ),u<primaryStripHeight n :=
    gt_mem_nhds (primaryStripHeight_pos n)
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := (0:ℝ))] with u hh hu
  let Φ (x : ℝ) := averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+u*Complex.I)
  let Q (x : ℝ) := D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)
  have hΦ : Continuous Φ :=
    (averagingDensityExtension_contDiff densityVerticalBump.contDiff hφ u₀).continuous.comp
      (Complex.continuous_ofReal.add continuous_const)
  have hAi := D.matrixQuantumTrace_density_product_integrable hs b c hl ha γ hγ hΦ hx₀ hx₁ hu hh
  have hRi := D.matrixQuantumTrace_density_product_integrable hs b c hl ha γ hγ
    (Complex.continuous_ofReal.comp hφ.continuous) hx₀ hx₁ hu hh
  have hsub : (∫ x in Icc x₀ x₁,(Φ x-(φ x:ℂ))*Q x)=
      (∫ x in Icc x₀ x₁,Φ x*Q x)-(∫ x in Icc x₀ x₁,(φ x:ℂ)*Q x) := by
    simp_rw [sub_mul]
    exact integral_sub hAi hRi
  have him := D.matrixQuantumPrincipalLogTrace_real_density_im hs b c hl ha γ hγ hφ.continuous
    hx₀ hx₁ hu hh
  change (∫ x in Icc x₀ x₁,(Φ x-(φ x:ℂ))*Q x).im+
    (∫ x in Icc x₀ x₁,φ x*(Q x).im)=(∫ x in Icc x₀ x₁,Φ x*Q x).im
  rw [hsub,Complex.sub_im,← him]
  ring

end PrimaryProfileData
end HighDimPolya

end
end
