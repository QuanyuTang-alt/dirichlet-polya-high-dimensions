/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.TrialCount
public import HighDimPolya.Lift.Comparison
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic

/-! # Poisson approximation to the inclusive count

We use ε for the horizontal displacement and ε² for the vertical height.
The factor π is left in the approximation to simplify the trace formula.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Set Filter MeasureTheory
open scoped Topology Real
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

def poissonPoint (ε y : ℝ) : ℂ := ((y - ε : ℝ) : ℂ) + (ε : ℂ)^2 * Complex.I

@[simp] theorem poissonPoint_re (ε y : ℝ) : (poissonPoint ε y).re = y - ε := by
  simp [poissonPoint, ← Complex.ofReal_pow]

@[simp] theorem poissonPoint_im (ε y : ℝ) : (poissonPoint ε y).im = ε^2 := by
  simp [poissonPoint, ← Complex.ofReal_pow]

def poissonCount (ε y v : ℝ) : ℝ :=
  Real.arctan ((v-y+ε)/ε^2) - Real.arctan ((0-y+ε)/ε^2)

@[simp] theorem poissonCount_zero (ε y : ℝ) : poissonCount ε y 0 = 0 := sub_self _

lemma poissonCount_continuous (ε : ℝ) : Continuous (fun p : ℝ × ℝ => poissonCount ε p.1 p.2) := by
  unfold poissonCount
  fun_prop

private lemma tendsto_left_argument {v y : ℝ} (h : v < y) :
    Tendsto (fun ε : ℝ => (v-y+ε)/ε^2) (𝓝[>] 0) atBot := by
  have ht := tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  refine tendsto_atBot_mono' _ ?_ ht
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show 0 < (y-v)/2 by linarith)]
    with ε he hε
  change (v-y+ε)/ε^2 ≤ -ε⁻¹
  have hp := hε.1
  field_simp
  linarith [hε.2]

/-- The value at the threshold tends to π as well. -/
theorem poissonCount_tendsto {y : ℝ} (hy : 0 < y) (v : ℝ) :
    Tendsto (fun ε : ℝ => poissonCount ε y v) (𝓝[>] 0)
      (𝓝 (if y ≤ v then π else 0)) := by
  have ha := Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
  have hb := ha.comp (tendsto_left_argument hy)
  split_ifs with h
  · have ht : Tendsto (fun ε : ℝ => (v-y+ε)/ε^2) (𝓝[>] 0) atTop := by
      refine tendsto_atTop_mono' _ ?_ tendsto_inv_nhdsGT_zero
      filter_upwards [self_mem_nhdsWithin] with ε he
      change 0 < ε at he
      change ε⁻¹ ≤ (v-y+ε)/ε^2
      field_simp
      linarith
    have hd := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ht).sub hb
    rw [show π/2 - -(π/2) = π by ring] at hd
    exact hd
  · simpa only [sub_self] using! (ha.comp (tendsto_left_argument (lt_of_not_ge h))).sub hb

def poissonKernel (ε y v : ℝ) := ε^2 / ((v-y+ε)^2+(ε^2)^2)

lemma poissonKernel_continuous {ε : ℝ} (he : 0 < ε) :
    Continuous (fun p : ℝ × ℝ => poissonKernel ε p.1 p.2) := by
  unfold poissonKernel
  fun_prop (disch := intros; positivity)

lemma poissonKernel_eq (ε y v : ℝ) :
    poissonKernel ε y v = -((poissonPoint ε y - (v:ℂ))⁻¹).im := by
  rw [Complex.inv_im, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, poissonPoint_re, poissonPoint_im,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero, neg_div, neg_neg]
  unfold poissonKernel
  congr 1
  ring

lemma poissonCount_hasDerivAt_value {ε : ℝ} (he : 0 < ε) (y v : ℝ) :
    HasDerivAt (poissonCount ε y) (poissonKernel ε y v) v := by
  have hd := ((((hasDerivAt_id' v).sub_const y).add_const ε).div_const (ε^2)).arctan
  convert hd.sub_const (Real.arctan ((0-y+ε)/ε^2)) using 1
  · rfl
  unfold poissonKernel
  field_simp
  ring

lemma poissonCount_hasDerivAt_level {ε : ℝ} (he : 0 < ε) (y v : ℝ) :
    HasDerivAt (fun x => poissonCount ε x v)
      (poissonKernel ε y 0 - poissonKernel ε y v) y := by
  have hd (u : ℝ) : HasDerivAt (fun x => Real.arctan ((u-x+ε)/ε^2))
      (-poissonKernel ε y u) y := by
    convert ((((hasDerivAt_id' y).const_sub u).add_const ε).div_const (ε^2)).arctan using 1
    unfold poissonKernel
    field_simp
    ring
  simpa only [neg_sub_neg] using! (hd v).sub (hd 0)

theorem poissonCount_eq_integral {ε : ℝ} (he : 0 < ε) (y v : ℝ) :
    poissonCount ε y v = ∫ s in (0:ℝ)..v, poissonKernel ε y s := by
  have hc : Continuous (poissonKernel ε y) :=
    (poissonKernel_continuous he).comp (continuous_const.prodMk continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => poissonCount_hasDerivAt_value he y x) (hc.intervalIntegrable _ _),
    poissonCount_zero, sub_zero]

theorem poissonCount_difference {ε : ℝ} (he : 0 < ε) (y y' v : ℝ) :
    poissonCount ε y' v - poissonCount ε y v =
      ∫ s in y..y', ((poissonPoint ε s - v)⁻¹ - (poissonPoint ε s)⁻¹).im := by
  have hc (w : ℝ) : Continuous (fun s => poissonKernel ε s w) :=
    (poissonKernel_continuous he).comp (continuous_id.prodMk continuous_const)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => poissonCount_hasDerivAt_level he s v)
    (((hc 0).sub (hc v)).intervalIntegrable y y')
  rw [← h]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [poissonKernel_eq, Complex.ofReal_zero, sub_zero, neg_sub_neg, Complex.sub_im]

theorem poissonPoint_dist_lower (ε : ℝ) (y v : ℝ) :
    ε^2 ≤ ‖poissonPoint ε y - v‖ := by
  simpa [abs_of_nonneg (sq_nonneg ε)] using
    Complex.abs_im_le_norm (poissonPoint ε y - v)

theorem poissonCount_nonneg (ε y : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ poissonCount ε y v :=
  sub_nonneg.mpr (Real.arctan_mono (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)))

theorem poissonCount_bound {l ε y v : ℝ} (hl : 0 < l) (hy : 3*l ≤ y)
    (he : 0 < ε) (he' : ε ≤ l) (hv : 0 ≤ v) :
    ‖poissonCount ε y v‖ ≤ (π/l)*v := by
  rcases le_total v l with h | h
  · rw [poissonCount_eq_integral he]
    have hp (s : ℝ) (hs : s ∈ uIoc (0:ℝ) v) : ‖poissonKernel ε y s‖ ≤ π/l := by
      rw [uIoc_of_le hv] at hs
      have hdist : l ≤ ‖poissonPoint ε y - s‖ := calc
        _ ≤ (poissonPoint ε y - s).re := by simp only [Complex.sub_re, poissonPoint_re, Complex.ofReal_re]; linarith [hs.2]
        _ ≤ _ := Complex.re_le_norm _
      rw [poissonKernel_eq, norm_neg, Real.norm_eq_abs]
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_inv, ← one_div]
      exact div_le_div₀ (by positivity) (by linarith [Real.pi_gt_three]) hl hdist
    simpa [abs_of_nonneg hv] using intervalIntegral.norm_integral_le_of_norm_le_const hp
  · rw [Real.norm_eq_abs, abs_of_nonneg (poissonCount_nonneg ε y hv)]
    refine le_trans ?_ (show π ≤ (π/l)*v by
      calc
        π = (π/l)*l := (div_mul_cancel₀ _ hl.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity))
    unfold poissonCount
    linarith [Real.arctan_lt_pi_div_two ((v-y+ε)/ε^2),
      Real.neg_pi_div_two_lt_arctan ((0-y+ε)/ε^2)]

theorem poissonCount_integral_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ} (hg : Measurable g) (h₀ : ∀ x, 0 ≤ g x) (hi : Integrable g μ)
    {y : ℝ} (hy : 0 < y) :
    Tendsto (fun ε => ∫ x, poissonCount ε y (g x) ∂μ) (𝓝[>] 0)
      (𝓝 (π * ∫ x, {x | y ≤ g x}.indicator (fun _ => (1:ℝ)) x ∂μ)) := by
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => π/(y/3)*g x)
    (.of_forall fun ε => ?_) ?_ (hi.const_mul _) (ae_of_all _ fun x => ?_)
  · exact ((poissonCount_continuous ε).measurable.comp
      (measurable_const.prodMk hg)).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (show 0 < y/3 by positivity)] with ε he
    exact ae_of_all _ fun x => poissonCount_bound (by positivity) (by linarith) he.1 he.2.le (h₀ x)
  · simpa only [indicator, mem_ofPred_eq, mul_ite, mul_one, mul_zero] using
      poissonCount_tendsto hy (g x)

theorem poissonCount_sum_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H)
    (hc : IsCompactOperator T) (hT : IsSelfAdjoint T)
    (h₀ : ∀ i : CompactEigenIndex T, 0 ≤ i.1.re)
    (hi : Summable (fun i : CompactEigenIndex T => i.1.re))
    {y : ℝ} (hy : 0 < y) :
    Tendsto (fun ε => ∑' i : CompactEigenIndex T, poissonCount ε y i.1.re) (𝓝[>] 0)
      (𝓝 (π * (compactInclusiveCount T y : ℝ))) := by
  classical
  let S := {i : CompactEigenIndex T | y ≤ i.1.re}
  let g := fun i : CompactEigenIndex T => if y ≤ i.1.re then π else 0
  have hs : Function.support g ⊆ S := by
    intro i hi
    exact of_not_not (fun h => hi (ite_eq_right h))
  have hv : (∑' i, g i) = π * (compactInclusiveCount T y : ℝ) := by
    let : Fintype S := (compactEigenbasis_threshold_finite T hc hT hy).fintype
    rw [← tsum_subtype_eq_of_support_subset hs, tsum_fintype]
    have he : ∀ i : S, g i = π := fun i => ite_eq_left i.property
    change _ = π * (Nat.card S : ℝ)
    simp [he, Nat.card_eq_fintype_card, mul_comm]
  rw [← hv]
  refine tendsto_tsum_of_dominated_convergence (hi.mul_left (π/(y/3)))
    (fun i => poissonCount_tendsto hy i.1.re) ?_
  filter_upwards [Ioo_mem_nhdsGT (show 0 < y/3 by positivity)] with ε he i
  exact poissonCount_bound (by positivity) (by linarith) he.1 he.2.le (h₀ i)


open scoped ENNReal InnerProductSpace
open ContinuousLinearMap

section
variable {d : ℕ} (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]
    (g : Ambient d → ℝ) (hg : Continuous g) (h₀ : ∀ ξ, 0 ≤ g ξ)
    (h₁ : Integrable g (angularFrequencyMeasure d))

theorem positive_compression_spectral_sum :
    let T := positiveMultiplierCompression Ω g hg h₀ h₁
    HasSum (fun i : CompactEigenIndex T => i.1.re)
      (realVolume Ω * ∫ ξ, g ξ ∂angularFrequencyMeasure d) := by
  let M := positiveMultiplierCompression Ω g hg h₀ h₁
  have hp := positiveMultiplierCompression_isPositive Ω g hg h₀ h₁
  have hk := compact_positive_compression Ω g hg h₀ h₁
  let a := compactEigenbasis M hk hp.isSelfAdjoint
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : Countable (CompactEigenIndex M) := hilbertBasis_countable_of_separable a
  have he : positiveDiagonalTrace M a = ∑' i : CompactEigenIndex M, ENNReal.ofReal i.1.re := by
    unfold positiveDiagonalTrace
    apply tsum_congr
    intro i
    rw [compactEigenbasis_eigen M hk hp.isSelfAdjoint, inner_smul_left,
      inner_self_eq_norm_sq_to_K, a.orthonormal.norm_eq_one]
    simp
  have hn := positive_compactEigenIndex_nonneg M hk hp
  have ht : positiveDiagonalTrace M a < ⊤ := by
    rw [positiveMultiplierCompression_trace]
    exact ENNReal.mul_lt_top (by simpa using measure_lt_top (volume.restrict Ω) univ)
      ENNReal.ofReal_lt_top
  rw [he] at ht
  have hh := (ENNReal.summable_toReal ht.ne).hasSum
  rw [← ENNReal.tsum_toReal_eq (fun i => ENNReal.ofReal_ne_top), ← he,
    positiveMultiplierCompression_trace, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (integral_nonneg h₀)] at hh
  simpa only [ENNReal.toReal_ofReal (hn _), realVolume, domainVolume] using! hh

def poissonError (ε y : ℝ) : ℝ :=
  (∑' i : CompactEigenIndex (positiveMultiplierCompression Ω g hg h₀ h₁),
    poissonCount ε y i.1.re) -
      realVolume Ω * ∫ ξ, poissonCount ε y (g ξ) ∂angularFrequencyMeasure d

theorem poissonError_tendsto {y : ℝ} (hy : 0 < y) :
    Tendsto (fun ε => poissonError Ω g hg h₀ h₁ ε y) (𝓝[>] 0)
      (𝓝 (π * countError Ω g hg h₀ h₁ y)) := by
  have hp := positiveMultiplierCompression_isPositive Ω g hg h₀ h₁
  have hk := compact_positive_compression Ω g hg h₀ h₁
  have hi := positive_compression_spectral_sum Ω g hg h₀ h₁
  have hh := (poissonCount_sum_tendsto _ hk hp.isSelfAdjoint
    (positive_compactEigenIndex_nonneg _ hk hp) hi.summable hy).sub
      ((poissonCount_integral_tendsto hg.measurable h₀ h₁ hy).const_mul (realVolume Ω))
  unfold countError referenceMass
  rw [mul_sub, mul_left_comm π (realVolume Ω)]
  exact hh

theorem poissonError_bound {l ε y : ℝ} (hl : 0 < l) (hy : 3*l ≤ y)
    (he : 0 < ε) (he' : ε ≤ l) :
    ‖poissonError Ω g hg h₀ h₁ ε y‖ ≤ 2 * (π/l) *
      (realVolume Ω * ∫ ξ, g ξ ∂angularFrequencyMeasure d) := by
  have hp := positiveMultiplierCompression_isPositive Ω g hg h₀ h₁
  have hk := compact_positive_compression Ω g hg h₀ h₁
  have hn := positive_compactEigenIndex_nonneg _ hk hp
  have hi := (positive_compression_spectral_sum Ω g hg h₀ h₁).mul_left (π/l)
  have hb (i : CompactEigenIndex (positiveMultiplierCompression Ω g hg h₀ h₁)) :=
    poissonCount_bound hl hy he he' (hn i)
  have hsum := Summable.of_nonneg_of_le (fun i => norm_nonneg _) hb hi.summable
  have hq := (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_le_tsum hb hi.summable).trans_eq
    hi.tsum_eq)
  have hc := norm_integral_le_of_norm_le (h₁.const_mul (π/l))
    (ae_of_all _ fun ξ => poissonCount_bound hl hy he he' (h₀ ξ))
  rw [integral_const_mul] at hc
  unfold poissonError
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ realVolume Ω from ENNReal.toReal_nonneg)]
  exact (add_le_add hq (mul_le_mul_of_nonneg_left hc (show 0 ≤ realVolume Ω from ENNReal.toReal_nonneg))).trans_eq (by ring)
end

end HighDimPolya.Quantitative
