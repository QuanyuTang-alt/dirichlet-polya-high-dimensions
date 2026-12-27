/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.SegmentKernel

/-! # Trace norm of commutators from one-dimensional masks -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {Ω : Set (Ambient d)}
open scoped ComplexConjugate SchwartzMap

local notation "F₂" => Lp ℂ 2 (angularFrequencyMeasure d)

lemma mask16_norm_le (A : EndpointUnitMask d) (g : F₂) : ‖A.multiplier g‖ ≤ ‖g‖ := by
  simpa using A.multiplier.le_of_opNorm_le A.multiplier_norm_le_one g

lemma segmentProduct16_bound (r : SignedPositionData d) (e : Ambient d) (g f : F₂) (z : ℝ × ℝ) :
    extendedTraceNorm (segmentProduct16 r e g f z) ≤
      ENNReal.ofReal ((∫ x, |r.value x|) * ‖g‖ * ‖f‖) := by
  apply (r.fourierProduct_traceNorm_le _ _).trans
  apply ENNReal.ofReal_le_ofReal
  have hr : 0 ≤ (∫ x, |r.value x|) := integral_nonneg fun _ => abs_nonneg _
  exact mul_le_mul (mul_le_mul_of_nonneg_left (mask16_norm_le _ _) hr)
    (mask16_norm_le _ _) (norm_nonneg _) (by positivity)

theorem FourierGradient16.deriv {r r' : SignedPositionData d} {e : Ambient d}
    (h : FourierGradient16 r r' e) {θ : ℝ → ℂ} {φ : 𝓢(ℝ,ℂ)}
    (hd : ∀ s, HasDerivAt θ (φ s) s) {A : EndpointUnitMask d}
    (hA : ∀ ξ, A.weight ξ = θ ⟪e,ξ⟫_ℝ) (g f : F₂) :
    extendedTraceNorm (weightedCommutator16 r A g f) ≤
      ENNReal.ofReal (segmentCost16 φ * (∫ x, |r'.value x|) * ‖g‖ * ‖f‖) := by
  let C := (∫ x, |r'.value x|) * ‖g‖ * ‖f‖
  have hC : 0 ≤ C := mul_nonneg
    (mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  apply (extendedTraceNorm_le_iff _ _).mpr
  intro n u hu v hv
  let F := fun i z => segmentWeight16 φ z * ⟪v i,segmentProduct16 r' e g f z (u i)⟫_ℂ
  have hi (i : Fin n) : Integrable (fun z => ‖F i z‖) segmentMeasure16 :=
    (segmentProduct16_inner_integrable r' e φ g f (u i) (v i)).norm
  have hs (z : ℝ × ℝ) : (∑ i, ‖F i z‖) ≤ ‖segmentWeight16 φ z‖ * C := by
    simp only [F,norm_mul,← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (ENNReal.ofReal_le_ofReal_iff hC).mp
    exact (finite_orthonormal_trace_le _ hu hv).trans (segmentProduct16_bound r' e g f z)
  apply ENNReal.ofReal_le_ofReal
  simp_rw [h.commutator hd hA]
  apply (Finset.sum_le_sum (fun i _ => norm_integral_le_integral_norm (μ := segmentMeasure16)
    (F i))).trans
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply (integral_mono (integrable_finsetSum _ (fun i _ => hi i))
    ((segmentWeight16_integrable φ).norm.mul_const C) hs).trans_eq
  rw [integral_mul_const,segmentWeight16_norm_integral]
  unfold C
  ring

lemma weightedCommutator16_add (r s q : SignedPositionData d)
    (hq : ∀ x,q.value x=r.value x+s.value x) (A : EndpointUnitMask d) (g f : F₂) :
    weightedCommutator16 q A g f =
      weightedCommutator16 r A g f + weightedCommutator16 s A g f := by
  simp only [weightedCommutator16,r.fourierProduct_add s q hq]
  abel

lemma weightedCommutator16_rough (r : SignedPositionData d) (A : EndpointUnitMask d) (g f : F₂) :
    extendedTraceNorm (weightedCommutator16 r A g f) ≤
      ENNReal.ofReal (2 * (∫ x, |r.value x|) * ‖g‖ * ‖f‖) := by
  have hr : 0 ≤ (∫ x, |r.value x|) := integral_nonneg fun _ => abs_nonneg _
  apply (extendedTraceNorm_sub_le _ _).trans
  apply (add_le_add (r.fourierProduct_traceNorm_le _ _) (r.fourierProduct_traceNorm_le _ _)).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mask16_norm_le A.conjugate g) hr) (norm_nonneg f)
  have h₂ := mul_le_mul_of_nonneg_left (mask16_norm_le A f)
    (mul_nonneg hr (norm_nonneg g))
  exact (add_le_add h₁ h₂).trans_eq (by ring)

def singleCost16 (φ : 𝓢(ℝ,ℂ)) := (2 + segmentCost16 φ) * heatLossConstant16

lemma singleCost16_pos (φ : 𝓢(ℝ,ℂ)) : 0 < singleCost16 φ :=
  mul_pos (add_pos_of_pos_of_nonneg (by norm_num) (segmentCost16_nonneg φ)) heatLossConstant16_pos

theorem weightedCommutator16_single (hd : 0 < d) (hs : MeasurableSet Ω)
    (hp : 0 < volume Ω) (hf : volume Ω < ⊤) {e : Ambient d} (he : ‖e‖ = 1)
    {θ : ℝ → ℂ} {φ : 𝓢(ℝ,ℂ)} (hdθ : ∀ s, HasDerivAt θ (φ s) s)
    {A : EndpointUnitMask d} (hA : ∀ ξ, A.weight ξ = θ ⟪e,ξ⟫_ℝ) (g f : F₂) :
    extendedTraceNorm (weightedCommutator16 (domainPositionData hs hf) A g f) ≤
      ENNReal.ofReal (singleCost16 φ * (quantumHeatScale Ω / radialWeylDensity d) * ‖g‖ * ‖f‖) := by
  let J : Ambient d →L[ℝ] Ambient d := .id ℝ _
  let r := roughPosition16 J 1 hs hf
  let s := smoothPosition16 J 1 hs hf
  let s' := gradientPosition16 J 1 hs hf e
  have hsum (x) : (domainPositionData hs hf).value x = r.value x + s.value x := by
    change chi16 Ω x = (chi16 Ω x - projectedSmooth16 J 1 Ω x) + projectedSmooth16 J 1 Ω x
    rw [sub_add_cancel]
  have hd' : FourierGradient16 s s' e := gradientPosition16_fourier J 1 zero_lt_one hs hf he rfl
  have hr : 0 ≤ ∫ x, |r.value x| := integral_nonneg fun _ => abs_nonneg _
  have hg : 0 ≤ ∫ x, |s'.value x| := integral_nonneg fun _ => abs_nonneg _
  have hh : (∫ x, |r.value x|) + (∫ x, |s'.value x|) ≤
      heatLossConstant16 * (quantumHeatScale Ω / radialWeylDensity d) :=
    projectedSmooth16_id_bound hd hs hp hf he.le
  have hn := segmentCost16_nonneg φ
  rw [weightedCommutator16_add r s _ hsum]
  apply (extendedTraceNorm_add_le _ _).trans
  apply (add_le_add (weightedCommutator16_rough r A g f) (hd'.deriv hdθ hA g f)).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← add_mul,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (add_le_add
    (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right hg).trans hh) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left hr).trans hh) hn)).trans_eq
  unfold singleCost16
  ring

theorem weightedCommutator16_frame {L : ℕ} (hd : 0 < d) (hs : MeasurableSet Ω)
    (hp : 0 < volume Ω) (hf : volume Ω < ⊤) {a : Fin L → Fin d} (ha : SelectedFrame16 a Ω)
    {b : ℝ} (hb : 0 < b) (hbL : b^2 * L ≤ 4 * d)
    {e : Ambient d} (he : ‖e‖ = 1) (hJe : frameProj16 a e = e)
    {θ : ℝ → ℂ} {φ : 𝓢(ℝ,ℂ)} (hdθ : ∀ s, HasDerivAt θ (φ s) s)
    {A : EndpointUnitMask d} (hA : ∀ ξ, A.weight ξ = θ ⟪e,ξ⟫_ℝ) (g f : F₂) :
    extendedTraceNorm (weightedCommutator16 (smoothPosition16 (frameProj16 a) b hs hf) A g f) ≤
      ENNReal.ofReal ((segmentCost16 φ * heatLossConstant16 / b) *
        (quantumHeatScale Ω / radialWeylDensity d) * ‖g‖ * ‖f‖) := by
  apply ((gradientPosition16_fourier _ b hb hs hf he hJe).deriv hdθ hA g f).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hn := projectedSmooth16_frame_bound hd hs hp hf ha hb hbL he.le
  have h := (le_div_iff₀' hb).mpr ((le_add_of_nonneg_left
    (integral_nonneg fun _ => abs_nonneg _)).trans hn)
  apply (mul_le_mul_of_nonneg_left h (segmentCost16_nonneg φ)).trans_eq
  ring

end HighDimPolya.Quantitative
end
end
