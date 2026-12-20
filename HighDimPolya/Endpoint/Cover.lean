/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Endpoint.Local
public import HighDimPolya.Moments.Tails
import Mathlib.Tactic

/-! # Moment tails and the finite smooth cover -/

/-! Uniform control of the two cutoff errors using the fractional and cubic
trace moments. The parameters are fixed before the choice of dimension. -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

variable {B r R : ℝ}

lemma momentTest_error_pointwise (_hB : 2 ≤ B) (hb : ∀ x,|deriv testRamp x| ≤ B)
    (hr : 0 < r) (hR : 0 < R) (D : ℝ → ℝ) {y : ℝ} (hy : 0 < y) (hn : 0 ≤ D y) :
    2 * D y ≤ D y * deriv (momentTest r R) y +
      (B+2) * ((Ioo 0 (3*r)).indicator D y + (Ioi (R/2)).indicator D y) := by
  have h1 : D y * (2 - deriv testRamp (y/r)) ≤ (B+2) * (Ioo 0 (3*r)).indicator D y := by
    by_cases h : y < 3*r
    · rw [indicator_of_mem (show y ∈ Ioo 0 (3*r) from ⟨hy,h⟩),mul_comm (D y)]
      exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hb (y/r))).1]) hn
    rw [testRamp_linear ((lt_div_iff₀ hr).mpr (by linarith)),
      indicator_of_notMem (show y ∉ Ioo 0 (3*r) from fun hh => h hh.2),sub_self,mul_zero,mul_zero]
  have h2 : D y * deriv testRamp (y/R) ≤ (B+2) * (Ioi (R/2)).indicator D y := by
    by_cases h : R/2 < y
    · rw [indicator_of_mem (mem_Ioi.mpr h),mul_comm (D y)]
      exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hb (y/R))).2]) hn
    rw [testRamp_flat ((div_lt_one hR).mpr (by linarith)),
      indicator_of_notMem (show y ∉ Ioi (R/2) from h),mul_zero,mul_zero]
  rw [momentTest_deriv hr hR]
  linarith only [h1,h2]

def momentTailCost (B r R : ℝ) : ℝ :=
  (B+2)*((3*r)^(1/2:ℝ)*((10/3)*fractionalCommutatorConstant) +
    (R/2)⁻¹*((5/12)*(radialTranslationConstant+radialSquareTranslationConstant)))

lemma momentTest_error (hB : 2 ≤ B) (hb : ∀ x,|deriv testRamp x| ≤ B)
    (hr : 0 < r) (hrR : r ≤ R) {d : ℕ} (hd : 4 ≤ d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤) :
    2 * (∫ y in Ioi (0:ℝ),radialDp hs y) ≤
      radialTest (momentTest r R) hs + momentTailCost B r R := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  have hR := hr.trans_le hrR
  have hi := integrableOn_radialDp hs
  have hi' := integrable_test_deriv hs (momentTest_compact hr hrR) (momentTest_smooth r R)
  have hS : Ioo 0 (3*r) ⊆ Ioi (0:ℝ) := fun _ hy => hy.1
  have hL : Ioi (R/2) ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi (by positivity)
  have hz := hi.indicator (t:=Ioo 0 (3*r)) measurableSet_Ioo
  have hw := hi.indicator (t:=Ioi (R/2)) measurableSet_Ioi
  have hsum := Integrable.const_mul (Integrable.add hz hw) (B+2)
  have hl := setIntegral_mono_on (hi.const_mul 2) (Integrable.add hi' hsum)
    measurableSet_Ioi (fun y hy => momentTest_error_pointwise hB hb hr hR (radialDp hs) hy
      (radialDp_nonneg (by omega) hs hp hf hy.le))
  simp only [Pi.add_apply] at hsum hl
  rw [integral_const_mul,integral_add hi' hsum,integral_const_mul,
    integral_add hz hw,setIntegral_indicator measurableSet_Ioo,setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr hS,inter_eq_right.mpr hL] at hl
  exact hl.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
    (radialDp_small_tail_uniform hd hs hp hf (show 0 < 3*r by positivity))
    (radialDp_large_tail_uniform hd hs hp hf (show 0 < R/2 by positivity))) (by linarith)))

theorem exists_moment_scales (B : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ r R : ℝ,0 < r ∧ r ≤ R ∧ momentTailCost B r R < η := by
  have hi : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h1 : Tendsto (fun R : ℝ => (3*R⁻¹)^(1/2:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,Real.zero_rpow (by norm_num : (1/2:ℝ)≠0)] using
      (hi.const_mul 3).rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 1/2))
  have h2 : Tendsto (fun R : ℝ => (R/2)⁻¹) atTop (𝓝 0) := by
    simp_rw [inv_div,div_eq_mul_inv]
    simpa only [mul_zero] using hi.const_mul 2
  have hh : Tendsto (fun R : ℝ => momentTailCost B R⁻¹ R) atTop (𝓝 0) := by
    simpa only [momentTailCost,zero_mul,add_zero,mul_zero] using
      ((h1.mul_const ((10/3)*fractionalCommutatorConstant)).add
        (h2.mul_const ((5/12)*(radialTranslationConstant+radialSquareTranslationConstant)))).const_mul
          (B+2)
  obtain ⟨R,hR,hR'⟩ := ((eventually_gt_atTop (1:ℝ)).and (hh.eventually (gt_mem_nhds hη))).exists
  exact ⟨R⁻¹,R,inv_pos.mpr (by linarith),(inv_le_one_of_one_le₀ hR.le).trans hR.le,hR'⟩

end HighDimPolya

end
end

/-! A finite smooth decomposition. At each stage take the product with a
nonnegative bump, and pass the product with its complement to the remaining
cover. This keeps the quantifiers over the domain outside the decomposition. -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {c a : ℝ}

lemma finite_testEstimate {ι : Type*} (x : ι → ℝ) (b : ∀ i, ContDiffBump (x i))
    (hb : ∀ i, ∀ h : ℝ → ℝ, HasCompactSupport h → ContDiff ℝ ∞ h →
      (∀ y,0 ≤ h y) → Function.support h ⊆ ball (x i) (b i).rOut → TestEstimate c a h)
    (S : Finset ι) (h : ℝ → ℝ) (hc : HasCompactSupport h) (hh : ContDiff ℝ ∞ h)
    (hn : ∀ y,0 ≤ h y) (hs : ∀ y,h y ≠ 0 → ∃ i ∈ S,y ∈ ball (x i) (b i).rIn) :
    TestEstimate c a h := by
  induction S using Finset.induction_on generalizing h with
  | empty =>
    have hz : h = 0 := by
      funext y
      by_contra hy
      obtain ⟨i,hi,_⟩ := hs y hy
      exact Finset.notMem_empty i hi
    rw [hz]
    exact TestEstimate.zero
  | @insert i S hi ih =>
    let f := (b i : ℝ → ℝ)
    have fd : ContDiff ℝ ∞ f := (b i).contDiff
    have h1 : HasCompactSupport (h*f) := hc.mul_right
    have h2 : HasCompactSupport (h*((1:ℝ → ℝ)-f)) := hc.mul_right
    have d1 : ContDiff ℝ ∞ (h*f) := hh.mul fd
    have d2 : ContDiff ℝ ∞ (h*((1:ℝ → ℝ)-f)) := hh.mul (contDiff_const.sub fd)
    have ht : TestEstimate c a (h*f) := by
      apply hb i _ h1 d1 (fun y => mul_nonneg (hn y) (b i).nonneg)
      rw [← (b i).support_eq]
      exact fun y hy => right_ne_zero_of_mul (show h y*f y ≠ 0 from hy)
    have hr : TestEstimate c a (h*((1:ℝ → ℝ)-f)) := by
      apply ih _ h2 d2 (fun y => mul_nonneg (hn y) (sub_nonneg.mpr (b i).le_one))
      intro y hy
      change h y * (1 - f y) ≠ 0 at hy
      obtain ⟨j,hj,hj'⟩ := hs y (left_ne_zero_of_mul hy)
      rcases Finset.mem_insert.mp hj with rfl|hj
      · have he : f y = 1 := (b _).one_of_mem_closedBall (ball_subset_closedBall hj')
        exact (hy (by rw [he,sub_self,mul_zero])).elim
      exact ⟨j,hj,hj'⟩
    have he : h*f + h*((1:ℝ → ℝ)-f) = h := by rw [← mul_add,add_sub_cancel,mul_one]
    exact he ▸ ht.add hr h1 d1 h2 d2

theorem global_testEstimate (hca : c < a) (h : ℝ → ℝ) (hc : HasCompactSupport h)
    (hh : ContDiff ℝ ∞ h) (hn : ∀ y,0 ≤ h y) (hs : tsupport h ⊆ Ioi 0) :
    TestEstimate c a h := by
  let ι := ↥(tsupport h)
  let x : ι → ℝ := Subtype.val
  choose r hr hgood using fun i : ι => exists_local_testEstimate hca (show 0 < x i from hs i.property)
  let b : ∀ i,ContDiffBump (x i) := fun i =>
    ⟨r i/2,r i,half_pos (hr i),half_lt_self (hr i)⟩
  have hcov : tsupport h ⊆ ⋃ i : ι,ball (x i) (b i).rIn := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (b ⟨y,hy⟩).rIn_pos⟩
  obtain ⟨S,hS⟩ := (show IsCompact (tsupport h) from hc).elim_finite_subcover
    (fun i => ball (x i) (b i).rIn) (fun _ => isOpen_ball) hcov
  apply finite_testEstimate x b hgood S h hc hh hn
  intro y hy
  obtain ⟨i,hi,hy'⟩ := mem_iUnion₂.mp (hS (subset_tsupport h hy))
  exact ⟨i,hi,hy'⟩

end HighDimPolya

end
end
