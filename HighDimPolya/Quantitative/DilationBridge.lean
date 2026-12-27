/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.Reduction
public import HighDimPolya.Quantitative.TraceDilation
import Mathlib.Tactic

/-! # Dilation of the scaled multiplier and the actual spectral deficit -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory ContinuousLinearMap Filter Set Polynomial
open scoped Topology ContDiff ENNReal InnerProductSpace Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {c : ℝ} {Ω : Set (Ambient d)}

/-- Exact free scaling for any test. The angular frequency normalization is retained. -/
theorem free_dilation (d : ℕ) (hc : 0 < c) (ψ : ℝ → ℝ) :
    c ^ ((d : ℝ) / 2) * (∫ ξ, ψ (scaledSymbol16 d c ξ) ∂angularFrequencyMeasure d) =
      ∫ ξ, ψ (scaledSymbol16 d 1 ξ) ∂angularFrequencyMeasure d := by
  have he (ξ : Ambient d) : scaledSymbol16 d c ξ = scaledSymbol16 d 1 (Real.sqrt c • ξ) := by
    rw [scaledSymbol16, scaledSymbol16, one_mul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt hc.le]
  have hs : Real.sqrt c ^ d = c ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hc.le]
    congr 1
    ring
  simp_rw [he]
  rw [angularFrequencyMeasure, integral_smul_measure, integral_smul_measure,
    Measure.integral_comp_smul_of_nonneg volume (fun ξ => ψ (scaledSymbol16 d 1 ξ))
      (Real.sqrt c) (hR := Real.sqrt_nonneg _),
    finrank_euclideanSpace_fin, hs, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hp := Real.rpow_pos_of_pos hc ((d : ℝ) / 2)
  field_simp

variable (hs : MeasurableSet Ω) (hc : 0 < c) [IsFiniteMeasure (volume.restrict Ω)]

theorem scaled_eigen_mem (i : CompactEigenIndex (scaledCompression hs hc)) :
    i.1.re ∈ Icc 0 (profile16 ((d : ℝ) / 2)) := by
  let M := scaledCompression hs hc
  have hp := scaledCompression_positive hs hc
  have hk := scaledCompression_compact hs hc
  let a := compactEigenbasis M hk hp.isSelfAdjoint
  constructor
  · have hh := hp.re_inner_nonneg_left (a i)
    rw [compactEigenbasis_eigen M hk hp.isSelfAdjoint, inner_smul_left,
      inner_self_eq_norm_sq_to_K, a.orthonormal.norm_eq_one] at hh
    change 0 ≤ RCLike.re i.1
    simpa only [map_one, one_pow, mul_one, RCLike.conj_re] using hh
  apply (le_abs_self _).trans
  apply (Complex.abs_re_le_norm _).trans
  apply (compactEigenbasis_norm M hk hp.isSelfAdjoint i).trans
  have hn : ‖(domainFourierIsometry hs).toContinuousLinearMap‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro x
    change ‖domainFourierIsometry hs x‖ ≤ 1 * ‖x‖
    rw [LinearIsometry.norm_map, one_mul]
  have hb : ‖boundedMultiplier (angularFrequencyMeasure d) (scaledTop d hc)‖ ≤
      profile16 ((d : ℝ) / 2) := by
    apply boundedMultiplier_norm_le _ _ (profile16_pos _).le
    filter_upwards [scaledTop_coeFn d hc] with ξ hξ
    rw [hξ, Complex.norm_real, Real.norm_of_nonneg (scaledSymbol16_pos c ξ).le]
    exact scaledSymbol16_le hc ξ
  unfold M scaledCompression domainMultiplierCompression
  refine (opNorm_comp_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) hn).trans
    ((opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hn).trans hb))

theorem scaled_eigen_summable :
    Summable (fun i : CompactEigenIndex (scaledCompression hs hc) => i.1.re) := by
  let M := scaledCompression hs hc
  have hp := scaledCompression_positive hs hc
  have hk := scaledCompression_compact hs hc
  let a := compactEigenbasis M hk hp.isSelfAdjoint
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : Countable (CompactEigenIndex M) := hilbertBasis_countable_of_separable a
  have ht : positiveDiagonalTrace M a < ⊤ := by
    change positiveDiagonalTrace (scaledCompression hs hc) a < ⊤
    rw [scaledCompression_eq, positiveMultiplierCompression_trace]
    exact ENNReal.mul_lt_top (by simpa using measure_lt_top (volume.restrict Ω) univ)
      ENNReal.ofReal_lt_top
  have he : positiveDiagonalTrace M a = ∑' i : CompactEigenIndex M, ENNReal.ofReal i.1.re := by
    unfold positiveDiagonalTrace
    apply tsum_congr
    intro i
    rw [compactEigenbasis_eigen M hk hp.isSelfAdjoint, inner_smul_left,
      inner_self_eq_norm_sq_to_K, a.orthonormal.norm_eq_one]
    simp
  rw [he] at ht
  simpa only [ENNReal.toReal_ofReal (scaled_eigen_mem hs hc _).1] using ENNReal.summable_toReal ht.ne


/-- Extension of the positive-time-factor path by its time-zero value. The
extension is unused throughout the closed time window and a neighborhood of it. -/
def positiveFactor (d : ℕ) (s : ℝ) :=
  if 0 < timeFactor d s then timeFactor d s else 1

theorem positiveFactor_pos (d : ℕ) (s : ℝ) : 0 < positiveFactor d s := by
  unfold positiveFactor
  split <;> first | assumption | exact zero_lt_one

theorem positiveFactor_eq {s : ℝ} (h : 0 < timeFactor d s) :
    positiveFactor d s = timeFactor d s := ite_eq_left h

/-- The polynomial spectral trace on the moving compression. -/
def movingTrace (p : ℝ[X]) (s : ℝ) :=
  ∑' i : CompactEigenIndex (scaledCompression hs (positiveFactor_pos d s)), p.eval i.1.re

/-- All data needed to pass to the limit in the actual trace formulas. -/
theorem dilation_trace_data {h : ℝ → ℝ} {N : ℝ} (hN : 0 ≤ N)
    (hh : Continuous h) (hbound : ∀ x, |h x| ≤ N) (hf : volume Ω < ⊤) :
    Integrable (scaledSymbol16 d c) (volume Ω • angularFrequencyMeasure d) ∧
    Integrable (fun ξ => testPrimitive h (scaledSymbol16 d c ξ))
      (volume Ω • angularFrequencyMeasure d) ∧
    (∀ᵐ ξ ∂(volume Ω • angularFrequencyMeasure d),
      scaledSymbol16 d c ξ ∈ Icc 0 (profile16 ((d : ℝ) / 2))) ∧
    Summable (fun i : CompactEigenIndex (scaledCompression hs hc) => i.1.re) ∧
    Summable (fun i : CompactEigenIndex (scaledCompression hs hc) => testPrimitive h i.1.re) ∧
    (∀ i : CompactEigenIndex (scaledCompression hs hc), i.1.re ∈ Icc 0 (profile16 ((d : ℝ) / 2))) := by
  have hp := testPrimitive_lipschitz hh (C := ⟨N, hN⟩)
    (fun y => by rw [Real.norm_eq_abs]; exact hbound y)
  have hb (x : ℝ) (hx : 0 ≤ x) : ‖testPrimitive h x‖ ≤ N * x := by
    have hi := hp.norm_sub_le x 0
    rw [testPrimitive_zero, sub_zero, sub_zero, Real.norm_of_nonneg hx] at hi
    exact hi
  have hg := (scaledSymbol16_integrable d hc).smul_measure hf.ne
  have ha := scaled_eigen_summable hs hc
  refine ⟨hg, ?_, Eventually.of_forall (fun ξ => ⟨(scaledSymbol16_pos _ _).le,
    scaledSymbol16_le hc ξ⟩), ha, ?_, scaled_eigen_mem hs hc⟩
  · apply (hg.const_mul N).mono'
      (hp.continuous.comp (scaledSymbol16_continuous d c)).aestronglyMeasurable
    exact Eventually.of_forall (fun ξ => hb _ (scaledSymbol16_pos _ ξ).le)
  · exact (ha.mul_left N).of_norm_bounded (fun i => hb _ (scaled_eigen_mem hs hc i).1)


/-- The polynomial spectral derivative estimate implies dilation of the actual
trace deficit. The normalized measure includes the volume of the domain. -/
theorem traceDeficit_dilation {t C N : ℝ} (hd : 0 < d) (hΛ : 1 ≤ scale d)
    (hf : volume Ω < ⊤) (hp : 0 < volume Ω) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (ht : |t| ≤ 8 * Real.log (scale d)) (htp : 0 < timeFactor d t)
    (hct : ∀ s : ℝ, |s| ≤ 8 * Real.log (scale d) →
      9 / 10 ≤ timeFactor d s ∧ timeFactor d s ≤ 11 / 10 ∧
      timeFactor d s ^ ((d : ℝ) / 2 - 1) ≤ scale d ^ 8)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hS : tsupport h ⊆ levelRange d)
    (hN' : ∀ x, |h x| ≤ N ∧ |deriv h x| ≤ N ∧ |deriv (deriv h) x| ≤ N)
    (hpoly : ∀ (p : ℝ[X]) (L : ℝ), p.eval 0 = 0 → p.derivative.eval 0 = 0 →
      (∀ x ∈ Icc 0 (profile16 ((d : ℝ) / 2)),
        |(X * p).derivative.derivative.derivative.eval x| ≤ L) →
      ∀ s : ℝ, |s| ≤ 8 * Real.log (scale d) → ∃ T' : ℝ,
        HasDerivAt (movingTrace hs p) T' s ∧
        |(d : ℝ) / 2 * movingTrace hs p s - (d : ℝ) / 2 * timeFactor d s * T'| ≤
          C * scale d ^ 20 * Real.sqrt d * L * quantumHeatScale Ω) :
    |timeFactor d t ^ ((d : ℝ) / 2) * traceDeficit hs htp h -
      traceDeficit hs zero_lt_one h| ≤
      64 * C * scale d ^ 30 * (d : ℝ) ^ (-(1 : ℝ) / 2) * N * quantumHeatScale Ω := by
  have hΛ' : 0 < scale d := by linarith
  have hδ : 0 < 1 / scale d := by positivity
  have hz (x : ℝ) (hx : x < 1 / scale d) : h x = 0 := by
    by_contra hn
    exact hx.not_ge (hS (subset_tsupport h hn)).1
  have h0 : (0 : ℝ) ∉ tsupport h := fun hz' => hδ.not_ge (hS hz').1
  have hcpt : HasCompactSupport h := isCompact_Icc.of_isClosed_subset
    (isClosed_tsupport h) hS
  have hi : Integrable h := hh.continuous.integrable_of_hasCompactSupport hcpt
  have h₁ := contDiff_infty_iff_deriv.mp hh
  have h₂ := contDiff_infty_iff_deriv.mp h₁.2
  have h₃ (x) (hx : x ∉ levelRange d) : deriv (deriv h) x = 0 :=
    deriv_of_notMem_tsupport fun hx' => hx (hS (tsupport_deriv_subset hx'))
  let μ := volume Ω • angularFrequencyMeasure d
  let a := fun (s : ℝ) (i : CompactEigenIndex (scaledCompression hs (positiveFactor_pos d s))) =>
    i.1.re
  let g := fun s => scaledSymbol16 d (positiveFactor d s)
  have hfree (p : ℝ[X]) (_ : p.eval 0 = 0) :
      timeFactor d t ^ ((d : ℝ) / 2) * (∫ ξ, p.eval (g t ξ) ∂μ) =
        ∫ ξ, p.eval (g 0 ξ) ∂μ := by
    have hzero : positiveFactor d 0 = 1 := by simp [positiveFactor, timeFactor]
    unfold μ g
    rw [positiveFactor_eq htp, hzero, integral_smul_measure, integral_smul_measure,
      smul_eq_mul, smul_eq_mul, mul_left_comm, free_dilation d htp p.eval]
  have hmain := smooth_trace_dilation (μ := μ) (a := a) (g := g)
    (by exact_mod_cast hd : 0 < (d : ℝ)) hΛ hC (quantumHeatScale_pos hd hs hp hf).le
    hN (profile16_pos _).le ht hct (hasDerivAt_testPrimitive hh.continuous)
    (fun x => (h₁.1 x).hasDerivAt) (fun x => (h₂.1 x).hasDerivAt) h₂.2.continuous
    (testPrimitive_zero h) (hz 0 hδ) (deriv_of_notMem_tsupport h0)
    (fun x => (hN' x).2.1) (fun x => (hN' x).2.2) h₃
    (fun s _ => dilation_trace_data hs (positiveFactor_pos d s) hN hh.continuous
      (fun x => (hN' x).1) hf) hfree hpoly
  have hzero : positiveFactor d 0 = 1 := by simp [positiveFactor, timeFactor]
  rw [(traceDeficit_primitive hs htp hd hh.continuous.measurable hi hδ hz).2,
    (traceDeficit_primitive hs zero_lt_one hd hh.continuous.measurable hi hδ hz).2]
  have hsump (s c' : ℝ) (hc' : 0 < c') (he : positiveFactor d s = c') :
      (∑' i, testPrimitive h (a s i)) =
        ∑' i : CompactEigenIndex (scaledCompression hs hc'), testPrimitive h i.1.re := by
    subst c'
    rfl
  rw [hsump t _ htp (positiveFactor_eq htp), hsump 0 1 zero_lt_one hzero] at hmain
  simpa only [g, μ, integral_smul_measure, smul_eq_mul, positiveFactor_eq htp, hzero,
    realVolume, domainVolume] using hmain


/-- Uniform constants for the same translated mollifier used by the counting comparison.
Increasing the common constant is harmless in the final reduction. -/
theorem dilation_of_polynomial_estimate (C : ℝ) (hC : 0 ≤ C)
    {φ : ℝ → ℝ} (hφ : SmoothingKernel 1 φ)
    (hpoly : ∀ᶠ d : ℕ in atTop, ∀ Ω : Set (Ambient d), ∀ ho : IsOpen Ω,
      0 < volume Ω → volume Ω < ⊤ → ∀ (p : ℝ[X]) (L : ℝ), p.eval 0 = 0 → p.derivative.eval 0 = 0 →
      (∀ x ∈ Icc 0 (profile16 ((d : ℝ) / 2)),
        |(X * p).derivative.derivative.derivative.eval x| ≤ L) →
      ∀ s : ℝ, |s| ≤ 8 * Real.log (scale d) → ∃ T' : ℝ,
        HasDerivAt (movingTrace ho.measurableSet p) T' s ∧
        |(d : ℝ) / 2 * movingTrace ho.measurableSet p s - (d : ℝ) / 2 * timeFactor d s * T'| ≤
          C * scale d ^ 20 * Real.sqrt d * L * quantumHeatScale Ω) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ B ≥ B₀, ∀ᶠ d : ℕ in atTop,
      ∀ Ω : Set (Ambient d), ∀ ho : IsOpen Ω, 0 < volume Ω → volume Ω < ⊤ →
      ∀ x ∈ levelInterval d, ∀ hc : 0 < centerFactor d x,
        let h := fun y => levelKernel φ d (y - x)
        |centerFactor d x ^ ((d : ℝ) / 2) * traceDeficit ho.measurableSet hc h -
          traceDeficit ho.measurableSet zero_lt_one h| ≤ dilationCost B d * quantumHeatScale Ω := by
  obtain ⟨J, hJ, hjet⟩ := hφ.scaled_uniform_bound
  refine ⟨64 * C * J, by positivity, fun B hB => ?_⟩
  filter_upwards [hpoly, scale_tendsto.eventually_ge_atTop 17, width_small, window_bounds,
    time_bounds, eventually_ge_atTop 1] with d hpol hΛ hw hI ht hd
  intro Ω ho hv hf x hx hc
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  have hd' : 0 < d := hd
  let h := fun y => levelKernel φ d (y - x)
  have hk : SmoothingKernel (width d) (levelKernel φ d) := hφ.scale_kernel hw.1
  have hh : ContDiff ℝ ∞ h := hk.smooth.comp (contDiff_id.sub contDiff_const)
  have hs' : tsupport h ⊆ levelRange d := by
    apply closure_minimal _ isClosed_Icc
    intro y hy
    apply hI.2.2.2 x hx y
    by_contra hn
    exact hy (hk.vanish _ (fun hmem => hn (abs_le.mpr hmem)))
  have hxx := hI.2.2.2 x hx x (by rw [sub_self, abs_zero]; exact hw.1.le)
  have hwidth : width d ≤ 1 := by
    linarith [hw.2.1, one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 17) hΛ]
  have hwidth' := hw.1
  have hpos : 0 ≤ J * (width d)⁻¹ ^ 3 := by positivity
  have hmain := traceDeficit_dilation ho.measurableSet hd' (by linarith) hf hv hC hpos
    (profileInverse16_bound hΛ hxx.1 hxx.2) hc ht hh hs'
    (hjet _ hw.1 hwidth x) (hpol Ω ho hv hf)
  apply hmain.trans
  calc
    _ = dilationCost (64 * C * J) d * quantumHeatScale Ω := by unfold dilationCost; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB (by positivity))
      (quantumHeatScale_pos hd' ho.measurableSet hv hf).le

end HighDimPolya.Quantitative
