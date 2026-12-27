/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.UniformDensity
public import HighDimPolya.Pairing.Boundary
import Mathlib.Tactic

/-! # Boundary averaging for four continuous derivatives

The cubic Taylor jet suffices for a cubic resolvent singularity. The
rectangle may have arbitrarily small height. We retain the upper side and
use continuity down to the real axis. No infinite smoothness is required.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Complex Set MeasureTheory
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

private lemma le_four_cast {k : ℕ} (hk : k ≤ 4) :
    (k : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hk

private lemma lt_four_cast {k : ℕ} (hk : k ≤ 3) :
    (k : WithTop ℕ∞) < 4 := by exact_mod_cast (show k < 4 by omega)

private lemma jet4Term_hasFDerivAt (k : ℕ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 4 φ) (hk : k ≤ 3) (z : ℂ) :
    HasFDerivAt (densityJetTerm k φ) (densityJetTermDerivative k φ z) z := by
  have hd := (hφ.differentiable_iteratedDeriv k (lt_four_cast hk) z.re).hasDerivAt
  rw [← iteratedDeriv_succ] at hd
  have hx := hd.ofReal_comp.hasFDerivAt.comp z reCLM.hasFDerivAt
  have hy := ((ofRealCLM.hasFDerivAt.comp z imCLM.hasFDerivAt).const_mul I).pow k
  have hall := (hy.const_mul (k.factorial:ℂ)⁻¹).mul hx
  convert hall using 1
  · funext w
    simp [densityJetTerm,div_eq_inv_mul,Function.comp_def]
  ext w
  simp only [densityJetTermDerivative,add_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,
    smul_apply,
    reCLM_apply,imCLM_apply,ofRealCLM_apply]
  simp [smul_eq_mul,div_eq_mul_inv]
  ring

private lemma jet4_differentiable {φ : ℝ → ℝ} (hφ : ContDiff ℝ 4 φ) (n : ℕ) (hn : n ≤ 3) :
    Differentiable ℝ (densityJet n φ) := by
  intro z
  change DifferentiableAt ℝ (fun a : ℂ =>
    ∑ k ∈ Finset.range (n+1),densityJetTerm k φ a) z
  exact (HasFDerivAt.fun_sum (u := Finset.range (n+1))
    fun k hk => jet4Term_hasFDerivAt k hφ (by simp at hk; omega) z).differentiableAt

private lemma jet4Term_green (k : ℕ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 4 φ) (hk : k ≤ 3) (z : ℂ) :
    greenDerivative (densityJetTerm k φ) z=
      I*(I*z.im)^k/(k.factorial:ℂ)*((iteratedDeriv (k+1) φ z.re:ℝ):ℂ)-
        (k:ℂ)*(I*z.im)^(k-1)*I/(k.factorial:ℂ)*((iteratedDeriv k φ z.re:ℝ):ℂ) := by
  rw [greenDerivative,(jet4Term_hasFDerivAt k hφ hk z).fderiv]
  simp [densityJetTermDerivative]
  ring

private lemma jet4_green (n : ℕ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 4 φ) (hn3 : n ≤ 3) (z : ℂ) :
    greenDerivative (densityJet n φ) z=
      I*(I*z.im)^n/(n.factorial:ℂ)*((iteratedDeriv (n+1) φ z.re:ℝ):ℂ) := by
  induction n with
  | zero =>
    have he : densityJet 0 φ=densityJetTerm 0 φ := by
      funext w
      simp only [densityJet,Nat.zero_add,Finset.sum_range_one]
    rw [he,jet4Term_green 0 hφ (by decide) z]
    simp
  | succ n ih =>
    rw [densityJet_succ,greenDerivative_add (jet4_differentiable hφ n (by omega) z)
      (jet4Term_hasFDerivAt (n+1) hφ hn3 z).differentiableAt,ih (by omega),
      jet4Term_green (n+1) hφ hn3 z]
    have hf : (n.factorial:ℂ)≠0 := by exact_mod_cast n.factorial_ne_zero
    have hn : (n+1:ℂ)≠0 := by exact_mod_cast (Nat.succ_ne_zero n)
    simp only [Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp
    ; ring

private lemma jet4_continuous_green {φ : ℝ → ℝ} (hφ : ContDiff ℝ 4 φ) :
    Continuous (greenDerivative (densityJet 3 φ)) := by
  rw [show greenDerivative (densityJet 3 φ) = _ from
    funext (jet4_green 3 hφ le_rfl)]
  have hc := hφ.continuous_iteratedDeriv (3 + 1) (le_four_cast le_rfl)
  fun_prop

private lemma jet4_side {φ : ℝ → ℝ} (hφ : ContDiff ℝ 4 φ)
    {a b : ℝ} (hs : tsupport φ ⊆ Icc a b) {x : ℝ} (hx : x ∉ Ioo a b) (u : ℝ) :
    densityJet 3 φ (x+u*I) = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  have hk4 : k ≤ 4 := by simp at hk; omega
  have hc := hφ.continuous_iteratedDeriv k (le_four_cast hk4)
  have he : Function.support (iteratedDeriv k φ) ⊆ Ioo a b := by
    rw [← interior_Icc]
    exact interior_maximal (subset_closure.trans ((tsupport_iteratedDeriv_subset φ k).trans hs))
      (isOpen_ne_fun hc continuous_const)
  have hz : iteratedDeriv k φ x = 0 := by
    by_contra hn
    exact hx (he hn)
  simp [densityJetTerm, hz]

private theorem jet4_green_rectangle {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 4 φ) {a b u₀ η : ℝ}
    (hab : a ≤ b) (hηu : η ≤ u₀) (hs : tsupport φ ⊆ Icc a b)
    (G : ℂ → ℂ) (hGc : ContinuousOn G (Icc a b ×ℂ Icc η u₀))
    (hGd : ∀ z ∈ Ioo a b ×ℂ Ioo η u₀, DifferentiableAt ℂ G z) :
    (∫ x in a..b, densityJet 3 φ (x+η*I)*G (x+η*I)) -
      (∫ x in a..b, densityJet 3 φ (x+u₀*I)*G (x+u₀*I)) =
      ∫ x in a..b,∫ y in η..u₀, G (x+y*I)*greenDerivative (densityJet 3 φ) (x+y*I) := by
  let Φ := densityJet 3 φ
  have hΦ := jet4_differentiable hφ 3 le_rfl
  have hgreen := jet4_continuous_green hφ
  have hrect : (uIcc (a+η*I:ℂ).re (b+u₀*I:ℂ).re ×ℂ
      uIcc (a+η*I:ℂ).im (b+u₀*I:ℂ).im)=Icc a b ×ℂ Icc η u₀ := by
    simp [uIcc_of_le hab,uIcc_of_le hηu]
  have hd (z : ℂ) (hz : z∈Ioo a b ×ℂ Ioo η u₀) :
      HasFDerivAt (fun w => Φ w*G w)
        ((G z) • fderiv ℝ Φ z+(Φ z) • ((deriv G z) • (1:ℂ →L[ℝ] ℂ))) z := by
    convert (hΦ z).hasFDerivAt.mul
      (hGd z hz).hasDerivAt.complexToReal_fderiv using 1
    ext v
    simp only [add_apply,smul_apply]
    abel
  have hdef (z : ℂ) :
      I*(((G z) • fderiv ℝ Φ z+(Φ z) • ((deriv G z) • (1:ℂ →L[ℝ] ℂ))) 1)-
        (((G z) • fderiv ℝ Φ z+(Φ z) • ((deriv G z) • (1:ℂ →L[ℝ] ℂ))) I)=
      G z*greenDerivative Φ z := by
    simp only [add_apply,smul_apply,one_apply_eq_self,smul_eq_mul,
      greenDerivative]
    ring
  have hi : IntegrableOn (fun z => G z*greenDerivative Φ z)
      (Icc a b ×ℂ Icc η u₀) :=
    (hGc.mul hgreen.continuousOn).integrableOn_compact
      (isCompact_Icc.reProdIm isCompact_Icc)
  have H := integral_boundary_rect_of_continuousOn_of_hasFDerivAt_real
    (fun z => Φ z*G z)
    (fun z => (G z) • fderiv ℝ Φ z+(Φ z) • ((deriv G z) • (1:ℂ →L[ℝ] ℂ)))
    (a+η*I) (b+u₀*I)
    (by rw [hrect]; exact hΦ.continuous.continuousOn.mul hGc)
    (by simpa only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,
      zero_mul,sub_zero,add_im,mul_im,mul_one,zero_add,add_zero,min_eq_left hab,
      max_eq_right hab,min_eq_left hηu,max_eq_right hηu] using hd)
    (by simp only [hrect,smul_eq_mul,hdef]; exact hi)
  simp only [smul_eq_mul,hdef] at H
  simp only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,
    zero_mul,sub_zero,add_im,mul_im,mul_one,zero_add,add_zero,
    Φ, jet4_side hφ hs (x := a) (by simp), jet4_side hφ hs (x := b) (by simp),
    intervalIntegral.integral_zero, sub_zero, add_zero] at H
  exact H

private lemma jet4_norm_le {φ : ℝ → ℝ} {C : ℝ}
    (_hC : 0≤C) (hb : ∀ k ≤ 4,∀ x,|iteratedDeriv k φ x|≤C)
    {z : ℂ} (hz : |z.im|≤1) :
    ‖densityJet 3 φ z‖≤4*C := by
  unfold densityJet
  calc
    _ ≤ ∑ k ∈ Finset.range 4,‖densityJetTerm k φ z‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range 4,C := by
      apply Finset.sum_le_sum
      intro k hk
      have hf : (1:ℝ)≤k.factorial := by exact_mod_cast (Nat.factorial_pos k)
      have hp : |z.im|^k≤1 := pow_le_one₀ (abs_nonneg _) hz
      simp only [densityJetTerm,norm_mul,norm_div,norm_pow,norm_I,Complex.norm_real,
        Real.norm_eq_abs,one_mul,Complex.norm_natCast]
      have hdiv : |z.im|^k/(k.factorial:ℝ)≤(1:ℝ) :=
        (div_le_one (by positivity)).mpr (hp.trans hf)
      exact (mul_le_mul hdiv
        (hb k (by simp only [Finset.mem_range] at hk; omega) z.re)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul C)
    _ = 4*C := by simp

/-- Cubic growth is harmless after averaging against any C⁴ density.
Writing the estimate with height H allows for directions of arbitrary speed. -/
theorem cubic_boundary_average {φ : ℝ → ℝ} (hφ : ContDiff ℝ 4 φ)
    {C M a b H : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hbound : ∀ k ≤ 4, ∀ x, |iteratedDeriv k φ x| ≤ C)
    (hab : a ≤ b) (hh : 0 < H) (hh' : H ≤ 1) (hs : tsupport φ ⊆ Icc a b)
    (G : ℂ → ℂ) (hGc : ContinuousOn G (Icc a b ×ℂ Icc 0 H))
    (hGd : ∀ z ∈ Ioo a b ×ℂ Ioo 0 H, DifferentiableAt ℂ G z)
    (hGM : ∀ z ∈ Icc a b ×ℂ Ioc 0 H, z.im ^ 3 * ‖G z‖ ≤ H ^ 3 * M) :
    ‖∫ x : ℝ, (φ x : ℂ) * G x‖ ≤ 5*C*M*(b-a) := by
  have htop (x : ℝ) (hx : x ∈ Icc a b) :
      ‖densityJet 3 φ (x+H*I)*G (x+H*I)‖ ≤ 4*C*M := by
    have hm := hGM (x+H*I) ⟨by simpa using hx, by simpa using (show H ∈ Ioc (0:ℝ) H from ⟨hh,le_rfl⟩)⟩
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, zero_mul,
      zero_add, add_zero] at hm
    rw [norm_mul]
    exact mul_le_mul (jet4_norm_le hC hbound (by simpa [abs_of_pos hh] using hh'))
      (le_of_mul_le_mul_left hm (by positivity)) (norm_nonneg _) (by positivity)
  have hpoint (x u : ℝ) (hx : x ∈ Icc a b) (hu : u ∈ Ioc 0 H) :
      ‖G (x+u*I)*greenDerivative (densityJet 3 φ) (x+u*I)‖ ≤ C*M := by
    have hm := hGM (x+u*I) ⟨by simpa using hx, by simpa using hu⟩
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, zero_mul,
      zero_add, add_zero] at hm
    rw [jet4_green 3 hφ le_rfl]
    simp only [norm_mul,norm_div,norm_pow,norm_I,Complex.norm_real, Real.norm_eq_abs,
      add_re, ofReal_re, mul_re, I_re, ofReal_im, mul_zero, sub_zero, add_zero,
      add_im, mul_im, I_im, mul_one, zero_add, one_mul, Complex.norm_natCast,
      abs_of_pos hu.1]
    calc
      _ = (u^3*‖G (x+u*I)‖)*|iteratedDeriv (3+1) φ x|/(Nat.factorial 3 : ℝ) := by ring
      _ ≤ M*C/(Nat.factorial 3 : ℝ) := by
        gcongr
        · exact hm.trans ((mul_le_mul_of_nonneg_right
            (pow_le_one₀ hh.le hh') hM).trans_eq (one_mul M))
        · exact hbound _ le_rfl x
      _ ≤ C*M := by
        rw [mul_comm C]
        exact div_le_self (by positivity) (by norm_num [Nat.factorial])
  have hbot := jet4_green_rectangle hφ hab hh.le hs G hGc hGd
  simp only [ofReal_zero, zero_mul, add_zero, densityJet_real] at hbot
  have htop' := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := 4*C*M) (fun x hx => htop x (Ioc_subset_Icc_self (by rwa [uIoc_of_le hab] at hx)))
  have hside (x : ℝ) (hx : x ∈ Icc a b) :
      ‖∫ u in (0:ℝ)..H, G (x+u*I)*greenDerivative (densityJet 3 φ) (x+u*I)‖ ≤ C*M := by
    have hh0 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := H)
      (C := C*M) (fun u hu => hpoint x u hx (by rwa [uIoc_of_le hh.le] at hu))
    rw [sub_zero, abs_of_pos hh] at hh0
    exact hh0.trans ((mul_le_mul_of_nonneg_left hh' (by positivity)).trans_eq (mul_one _))
  have hside' := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := C*M) (fun x hx => hside x (Ioc_subset_Icc_self (by rwa [uIoc_of_le hab] at hx)))
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at htop' hside'
  have hi : (∫ x : ℝ, (φ x : ℂ)*G x) = ∫ x in a..b, (φ x : ℂ)*G x := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)).symm
    simp [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)]
  rw [hi, sub_eq_iff_eq_add.mp hbot]
  exact (norm_add_le _ _).trans ((add_le_add hside' htop').trans_eq (by ring))

theorem meanSix_derivatives_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ 4, ∀ x, |iteratedDeriv k meanSixDensity x| ≤ C := by
  have hc : HasCompactSupport meanSixDensity :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) meanSixDensity_support
  have hb (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ (k ≤ 4 → ∀ x, |iteratedDeriv k meanSixDensity x| ≤ C) := by
    by_cases hk : k ≤ 4
    · obtain ⟨C,hC⟩ := (meanSixDensity_smooth.continuous_iteratedDeriv k
        (le_four_cast hk)).bounded_above_of_compact_support (compactSupport_iteratedDeriv hc k)
      exact ⟨C,(norm_nonneg _).trans (hC 0),fun _ => by simpa only [Real.norm_eq_abs] using hC⟩
    · exact ⟨0, le_rfl, fun h => (hk h).elim⟩
  choose B hB hbound using hb
  refine ⟨∑ k ∈ Finset.range 5,B k,Finset.sum_nonneg (fun k _ => hB k),?_⟩
  intro k hk x
  exact (hbound k hk x).trans (Finset.single_le_sum (fun j _ => hB j)
    (Finset.mem_range.mpr (by omega)))

lemma integral_meanSix_continuous {F : ℝ → ℂ}
    (hF : ContinuousOn F (Icc 0 1)) :
    (∫ v, F (meanSix v) ∂blockLaw) = ∫ x, (meanSixDensity x : ℂ)*F x := by
  have ha : ∀ᵐ x ∂blockLaw.map meanSix, x ∈ Icc (0 : ℝ) 1 :=
    (ae_map_iff meanSix_continuous.measurable.aemeasurable measurableSet_Icc).mpr
      (ae_block_mem.mono fun _ h => meanSix_mem h)
  have hi : Integrable F (blockLaw.map meanSix) := by
    have : IsProbabilityMeasure (blockLaw.map meanSix) :=
      (Measure.isProbabilityMeasure_map_iff meanSix_continuous.measurable.aemeasurable).mpr inferInstance
    rw [← Measure.restrict_eq_self_of_ae_mem ha]
    exact hF.integrableOn_compact isCompact_Icc
  rw [integral_meanSix hi.aestronglyMeasurable]
  simp only [Complex.real_smul]

/-- Single-variable boundary averaging, directly in the probability
space used for the random shifts. -/
theorem meanSix_boundary_average :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {H M : ℝ}, 0 < H → H ≤ 1 → 0 ≤ M → ∀ G : ℂ → ℂ,
      ContinuousOn G (Icc 0 1 ×ℂ Icc 0 H) →
      (∀ z ∈ Ioo 0 1 ×ℂ Ioo 0 H, DifferentiableAt ℂ G z) →
      (∀ z ∈ Icc 0 1 ×ℂ Ioc 0 H, z.im^3 * ‖G z‖ ≤ H^3*M) →
      ‖∫ u, G (meanSix u) ∂blockLaw‖ ≤ K*M := by
  obtain ⟨C,hC,hb⟩ := meanSix_derivatives_bounded
  refine ⟨5*C, by positivity, ?_⟩
  intro H M hh hh' hM G hGc hGd hGM
  have hc : ContinuousOn (fun x : ℝ => G x) (Icc 0 1) :=
    hGc.comp continuous_ofReal.continuousOn (fun x hx => ⟨by simpa using hx, by simp [hh.le]⟩)
  rw [integral_meanSix_continuous hc]
  simpa only [sub_zero, mul_one] using cubic_boundary_average meanSixDensity_smooth
    hC hM hb zero_le_one hh hh' meanSixDensity_support G hGc hGd hGM

end HighDimPolya.Quantitative
