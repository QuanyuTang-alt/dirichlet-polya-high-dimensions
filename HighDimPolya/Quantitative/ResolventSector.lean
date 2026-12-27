/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.ResolventAverage
import Mathlib.Tactic

/-! # Sector separation and the cubic relative trace estimate -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology Real ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- A real linear separating functional, normalized to have norm at most two. -/
def sectorWeight (r : ℝ) (q : ℂ) := r * q.re + q.im

lemma sectorWeight_bound {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (q : ℂ) :
    sectorWeight r q ≤ 2 * ‖q‖ := by
  unfold sectorWeight
  have h := (mul_le_mul_of_nonneg_left (Complex.re_le_norm q) hr.1).trans
    (mul_le_of_le_one_left (norm_nonneg _) hr.2)
  linarith [Complex.im_le_norm q]

lemma sectorWeight_distance {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    {z q : ℂ} (hq : sectorWeight r q ≤ 0) :
    sectorWeight r z / 2 ≤ ‖z-q‖ := by
  have hh := sectorWeight_bound hr (z-q)
  simp only [sectorWeight, Complex.sub_re, Complex.sub_im] at hq hh ⊢
  linarith

lemma sectorWeight_inner {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Q : Lp ℂ ⊤ μ) {r : ℝ} (hQ : ∀ᵐ x ∂μ, sectorWeight r (Q x) ≤ 0)
    (v : Lp ℂ 2 μ) :
    sectorWeight r ⟪v,boundedMultiplier μ Q v⟫_ℂ ≤ 0 := by
  let M := boundedMultiplier μ Q
  have hi := L2.integrable_inner (𝕜 := ℂ) v (M v)
  unfold sectorWeight
  rw [L2.inner_def, ← RCLike.re_eq_complex_re, ← RCLike.im_eq_complex_im,
    ← integral_re hi, ← integral_im hi, ← integral_const_mul,
    ← integral_add (hi.re.const_mul r) hi.im]
  apply integral_nonpos_of_ae
  filter_upwards [hQ, boundedMultiplier_coeFn μ Q v] with ξ hξ hv
  change r * (⟪v ξ, boundedMultiplier μ Q v ξ⟫_ℂ).re +
    (⟪v ξ, boundedMultiplier μ Q v ξ⟫_ℂ).im ≤ 0
  rw [hv, ← smul_eq_mul (Q ξ), inner_smul_right, inner_self_eq_norm_sq_to_K]
  change r * (Q ξ * (‖v ξ‖:ℂ)^2).re + (Q ξ * (‖v ξ‖:ℂ)^2).im ≤ 0
  simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, mul_zero, sub_zero, zero_add]
  exact (show _ = sectorWeight r (Q ξ) * ‖v ξ‖^2 by unfold sectorWeight; ring).trans_le
    (mul_nonpos_of_nonpos_of_nonneg hξ (sq_nonneg _))

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
lemma sectorWeight_vector {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (A : H →L[ℂ] H) (hA : ∀ v, sectorWeight r ⟪v,A v⟫_ℂ ≤ 0)
    (z : ℂ) (v : H) :
    sectorWeight r z / 2 * ‖v‖ ≤ ‖z • v - A v‖ := by
  by_cases h : v = 0
  · simp [h]
  have hh := (sectorWeight_bound hr ⟪v, z • v - A v⟫_ℂ).trans
    (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by norm_num))
  rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K] at hh
  change sectorWeight r (z*(‖v‖:ℂ)^2 - ⟪v,A v⟫_ℂ) ≤ _ at hh
  simp only [sectorWeight, ← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_im, Complex.ofReal_re,
    mul_zero, sub_zero,zero_add] at hh
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h)
  have ha := hA v
  unfold sectorWeight at ha ⊢
  linarith only [ha, hh]

theorem sectorWeight_resolvent {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (A : H →L[ℂ] H) (hA : ∀ v, sectorWeight r ⟪v,A v⟫_ℂ ≤ 0)
    (hc : IsCompactOperator A) {z : ℂ} (hz : 0 < sectorWeight r z) :
    z ∈ resolventSet ℂ A ∧ ‖resolvent A z‖ ≤ (sectorWeight r z / 2)⁻¹ := by
  have hn : z ≠ 0 := by
    rintro rfl
    simp [sectorWeight] at hz
  have hi : z ∈ resolventSet ℂ A := by
    apply (hc.hasEigenvalue_or_mem_resolventSet hn).resolve_left
    intro h
    obtain ⟨v,hv⟩ := h.exists_hasEigenvector
    have ht := sectorWeight_vector hr A hA z v
    rw [show A v = z • v from hv.apply_eq_smul, sub_self, norm_zero] at ht
    exact (mul_pos (half_pos hz) (norm_pos_iff.mpr hv.2)).not_ge ht
  refine ⟨hi,opNorm_le_bound _ (by positivity) ?_⟩
  intro v
  have hh : z • resolvent A z v - A (resolvent A z v) = v :=
    congrArg (fun T : H →L[ℂ] H => T v) (operator_resolvent_right_inverse A hi)
  exact (le_inv_mul_iff₀ (half_pos hz)).mpr
    ((sectorWeight_vector hr A hA z _).trans_eq (congrArg norm hh))
end

section
variable {d : ℕ} {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)]
    (hs : MeasurableSet Ω) (Q : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (h₂ : MemLp (Q : Ambient d → ℂ) 2 (angularFrequencyMeasure d))
    {ι κ : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include b h₂ in
theorem multiplier_sector_resolvent {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (hQ : ∀ᵐ ξ ∂angularFrequencyMeasure d, sectorWeight r (Q ξ) ≤ 0)
    {z : ℂ} (hz : 0 < sectorWeight r z) :
    z ∈ resolventSet ℂ (boundedMultiplier _ Q) ∧
      z ∈ resolventSet ℂ (domainMultiplierCompression hs Q) ∧
      ‖resolvent (boundedMultiplier _ Q) z‖ ≤ (sectorWeight r z / 2)⁻¹ ∧
      ‖resolvent (domainMultiplierCompression hs Q) z‖ ≤ (sectorWeight r z / 2)⁻¹ := by
  have hsep := hQ.mono (fun _ h => sectorWeight_distance (z := z) hr h)
  have ha (v : ComplexDomainL2 Ω) :
      sectorWeight r ⟪v,domainMultiplierCompression hs Q v⟫_ℂ ≤ 0 := by
    change sectorWeight r ⟪v,isometricCompression (domainFourierIsometry hs)
      (boundedMultiplier _ Q) v⟫_ℂ ≤ 0
    rw [isometricCompression_inner]
    exact sectorWeight_inner _ Q hQ _
  have hc := sectorWeight_resolvent hr (domainMultiplierCompression hs Q) ha
    (domainMultiplierCompression_isCompact hs Q h₂ b) hz
  exact ⟨boundedMultiplier_mem_resolventSet _ Q z (half_pos hz) hsep, hc.1,
    boundedMultiplier_resolvent_norm_le _ Q z (half_pos hz) hsep,hc.2⟩

include h₂ in
theorem multiplier_sector_trace {r D B u : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (hQ : ∀ᵐ ξ ∂angularFrequencyMeasure d, sectorWeight r (Q ξ) ≤ 0)
    {z : ℂ} (hu : 0 < u) (hD : 0 < D) (hz : D * u ≤ sectorWeight r z / 2)
    (hB : 0 ≤ B) (hcomm : hilbertSchmidtEnergy (fourierMultiplierCommutator hs Q) c ≤
      ENNReal.ofReal B) :
    u^3 * ‖relativeCompressionResolventTrace (domainFourierIsometry hs)
      (boundedMultiplier _ Q) b z‖ ≤ D⁻¹^3 * B := by
  have hp := mul_pos hD hu
  have hzz : 0 < sectorWeight r z := by linarith
  obtain ⟨hm,hc,hm',hc'⟩ := multiplier_sector_resolvent hs Q h₂ b hr hQ hzz
  have he := hcomm.trans_lt ENNReal.ofReal_lt_top
  have ht := (relativeCompressionResolvent_commutator_trace_bound
    (domainFourierIsometry hs) (boundedMultiplier _ Q) hm hc b c he).2
  change ‖relativeCompressionResolventTrace (domainFourierIsometry hs) (boundedMultiplier _ Q)
    b z‖ ≤ ‖resolvent (domainMultiplierCompression hs Q) z‖*‖resolvent (boundedMultiplier _ Q) z‖^2*
      (hilbertSchmidtEnergy (fourierMultiplierCommutator hs Q) c).toReal at ht
  have hd := (inv_le_inv₀ (hp.trans_le hz) hp).mpr hz
  have he' := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomm).trans_eq
    (ENNReal.toReal_ofReal hB)
  calc
    _ ≤ u^3 * ((D*u)⁻¹ * ((D*u)⁻¹)^2 * B) := by
      refine mul_le_mul_of_nonneg_left (ht.trans ?_) (by positivity)
      exact mul_le_mul (mul_le_mul (hc'.trans hd)
        (pow_le_pow_left₀ (norm_nonneg _) (hm'.trans hd) 2) (by positivity) (by positivity))
        he' ENNReal.toReal_nonneg (by positivity)
    _ = _ := by field_simp

end

end HighDimPolya.Quantitative
