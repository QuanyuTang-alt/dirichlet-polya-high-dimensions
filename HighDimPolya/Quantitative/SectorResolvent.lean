/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.ProbeTrace
public import HighDimPolya.Quantitative.ResolventAverage
import Mathlib.Tactic

/-! # Sector estimates for the continued resolvents -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate Topology NNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U S B : H →L[ℂ] H} {a δ σ γ κ : ℝ}

/-- The operator whose resolvent occurs in the continuation with no square root. -/
def rowPencil16 (U S B : H →L[ℂ] H) (a : ℝ) :=
  (S - ((a:ℂ) * Complex.I) • B) * U

def rowRes16 (U S B : H →L[ℂ] H) (a δ : ℝ) :=
  U * resolvent (rowPencil16 U S B a) (pencilPole16 a δ)

/-- A sector condition that also applies on a subspace where the symbol vanishes. -/
structure RowSector16 (U : H →L[ℂ] H) (σ γ κ : ℝ) : Prop where
  sign : |σ| = 1
  nonneg : 0 ≤ γ
  pos : 0 < κ
  real : ∀ x, κ*‖U x‖^2 ≤ (⟪x,U x⟫_ℂ).re
  imag : ∀ x, γ*‖U x‖^2 ≤ -σ*(⟪x,U x⟫_ℂ).im

namespace RowSector16

variable (h : RowSector16 U σ γ κ) (hS : IsSelfAdjoint S) (hB : B.IsPositive)
  (ha : 0 < a) (hd : 0 < δ)
include h hS hB ha hd


theorem vector (x : H) :
    (γ + a*δ*κ)*‖U x‖ ≤ ‖pencilPole16 (σ*a) δ • x - rowPencil16 U S B (σ*a) x‖ := by
  let y := U x
  let v := pencilPole16 (σ*a) δ • x - rowPencil16 U S B (σ*a) x
  have h₁ : (γ + a*δ*κ)*‖y‖^2 ≤ σ * (⟪y,v⟫_ℂ).im := by
    have hs : (⟪y,S y⟫_ℂ).im = 0 :=
      Complex.conj_eq_iff_im.mp ((inner_conj_symm _ _).trans
        ((isSelfAdjoint_iff_isSymmetric.mp hS).apply_clm _ _))
    have he : v = pencilPole16 (σ*a) δ • x - (S y - (((σ*a:ℝ):ℂ)*Complex.I) • B y) := rfl
    rw [he,inner_sub_right,inner_smul_right,inner_sub_right,inner_smul_right,
      ← inner_conj_symm y x]
    simp only [pencilPole16,Complex.sub_im,Complex.mul_im,Complex.add_im,Complex.add_re,
      Complex.one_im,Complex.one_re,Complex.mul_re,Complex.I_im,Complex.I_re,Complex.ofReal_im,
      Complex.ofReal_re,Complex.conj_im,Complex.conj_re,hs]
    have hs₁ : γ*‖y‖^2 ≤ -σ*(⟪x,y⟫_ℂ).im := h.imag x
    have hs₂ : κ*‖y‖^2 ≤ (⟪x,y⟫_ℂ).re := h.real x
    have hs₃ : 0 ≤ (⟪y,B y⟫_ℂ).re := hB.re_inner_nonneg_right y
    have hσ : σ^2 = 1 := by rw [← sq_abs,h.sign,one_pow]
    nlinarith only [hs₁, mul_le_mul_of_nonneg_left hs₂ (mul_pos ha hd).le,
      mul_nonneg ha.le hs₃,
      congrArg (fun t => t*(a*δ*(⟪x,y⟫_ℂ).re+a*(⟪y,B y⟫_ℂ).re)) hσ]
  have h₂ : σ * (⟪y,v⟫_ℂ).im ≤ ‖y‖ * ‖v‖ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,h.sign,one_mul]
    exact (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)
  by_cases hy : y = 0
  · change _ * ‖y‖ ≤ _
    rw [hy,norm_zero,mul_zero]
    exact norm_nonneg _
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hy)
  change ‖y‖ * (_ * ‖y‖) ≤ ‖y‖ * ‖v‖
  rw [mul_left_comm,← sq]
  exact h₁.trans h₂


variable (cs : IsCompactOperator S) (cb : IsCompactOperator B)
include cs cb

theorem mem :
    pencilPole16 (σ*a) δ ∈ resolventSet ℂ (rowPencil16 U S B (σ*a)) := by
  have hc : IsCompactOperator (rowPencil16 U S B (σ*a)) :=
    (cs.sub (cb.smul (((σ*a:ℝ):ℂ)*Complex.I))).comp_clm U
  apply (hc.hasEigenvalue_or_mem_resolventSet (pencilPole16_ne (σ*a) δ)).resolve_left
  intro hh
  obtain ⟨v,hv⟩ := hh.exists_hasEigenvector
  have he : rowPencil16 U S B (σ*a) v = pencilPole16 (σ*a) δ • v := hv.apply_eq_smul
  have ht := h.vector hS hB ha hd v
  rw [he,sub_self,norm_zero] at ht
  have hz : U v = 0 := norm_le_zero_iff.mp
    (nonpos_of_mul_nonpos_right ht (add_pos_of_nonneg_of_pos h.nonneg
      (mul_pos (mul_pos ha hd) h.pos)))
  apply (smul_ne_zero (pencilPole16_ne (σ*a) δ) hv.2)
  rw [← he,rowPencil16,mul_apply_eq_comp,hz,map_zero]

theorem bound : ‖rowRes16 U S B (σ*a) δ‖ ≤ (γ+a*δ*κ)⁻¹ := by
  have hp := add_pos_of_nonneg_of_pos h.nonneg (mul_pos (mul_pos ha hd) h.pos)
  apply opNorm_le_bound _ (by positivity)
  intro x
  have hm := h.mem hS hB ha hd cs cb
  let R := resolvent (rowPencil16 U S B (σ*a)) (pencilPole16 (σ*a) δ)
  have he : pencilPole16 (σ*a) δ • R x - rowPencil16 U S B (σ*a) (R x) = x :=
    congrArg (fun T : H →L[ℂ] H => T x) (operator_resolvent_right_inverse _ hm)
  exact (le_inv_mul_iff₀ hp).mpr
    ((h.vector hS hB ha hd (R x)).trans_eq (congrArg norm he))

theorem norm (hg : 0 < γ) : ‖rowRes16 U S B (σ*a) δ‖ ≤ γ⁻¹ :=
  (h.bound hS hB ha hd cs cb).trans (by simpa only [one_div] using (one_div_le_one_div_of_le hg
    (le_add_of_nonneg_right (mul_pos (mul_pos ha hd) h.pos).le)))

end RowSector16

omit [CompleteSpace H] in
theorem rowRes16_resolves (hm : pencilPole16 a δ ∈ resolventSet ℂ (rowPencil16 U S B a))
    (x : H) : Resolves16 U S B a δ x (rowRes16 U S B a δ x) := by
  let R := resolvent (rowPencil16 U S B a) (pencilPole16 a δ)
  have he : pencilPole16 a δ • R x - rowPencil16 U S B a (R x) = x :=
    congrArg (fun T : H →L[ℂ] H => T x) (operator_resolvent_right_inverse _ hm)
  change pencilPole16 a δ • U (R x) = U (x + S (U (R x)) - _ • B (U (R x)))
  rw [← map_smul,sub_eq_iff_eq_add.mp he]
  simp [rowPencil16,mul_apply_eq_comp,add_sub_assoc]


theorem rowRes16_differentiableAt
    (hm : pencilPole16 a δ ∈ resolventSet ℂ (rowPencil16 U S B a)) :
    DifferentiableAt ℂ (fun V => rowRes16 V S B a δ) U := by
  have hp : DifferentiableAt ℂ (fun V => rowPencil16 V S B a) U :=
    (differentiableAt_const _).mul differentiableAt_id
  have hr : DifferentiableAt ℂ (fun V => resolvent (rowPencil16 V S B a) (pencilPole16 a δ)) U :=
    ((differentiableAt_const (algebraMap ℂ (H →L[ℂ] H) (pencilPole16 a δ))).sub hp).inverse hm
  exact differentiableAt_id.mul hr


theorem RowSector16.multiplier {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Q : Lp ℂ ⊤ μ) (hσ : |σ|=1) (hγ : 0 ≤ γ) (hκ : 0 < κ)
    (hQ : ∀ᵐ ξ ∂μ, κ * ‖Q ξ‖^2 ≤ (Q ξ).re ∧ γ * ‖Q ξ‖^2 ≤ -σ*(Q ξ).im) :
    RowSector16 (boundedMultiplier μ Q) σ γ κ := by
  let M := boundedMultiplier μ Q
  have hi (x) := L2.integrable_inner (𝕜 := ℂ) x (M x)
  have hj (x) := L2.integrable_inner (𝕜 := ℂ) (M x) (M x)
  have he (x : Lp ℂ 2 μ) : ∀ᵐ ξ ∂μ,
      κ*‖(M x) ξ‖^2 ≤ (⟪x ξ,(M x) ξ⟫_ℂ).re ∧
      γ*‖(M x) ξ‖^2 ≤ -σ*(⟪x ξ,(M x) ξ⟫_ℂ).im := by
    filter_upwards [hQ,boundedMultiplier_coeFn μ Q x] with ξ hξ hx
    rw [show M x ξ = Q ξ * x ξ from hx,norm_mul,mul_pow,← smul_eq_mul (Q ξ),
      inner_smul_right,inner_self_eq_norm_sq_to_K]
    change κ * _ ≤ (Q ξ * (‖x ξ‖:ℂ)^2).re ∧ γ * _ ≤ -σ*(Q ξ * (‖x ξ‖:ℂ)^2).im
    simp only [← Complex.ofReal_pow,Complex.mul_re,Complex.mul_im,Complex.ofReal_im,
      Complex.ofReal_re,mul_zero,sub_zero,zero_add,← mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_right hξ.1 (sq_nonneg _),
      mul_le_mul_of_nonneg_right hξ.2 (sq_nonneg _)⟩
  refine ⟨hσ,hγ,hκ,fun x => ?_,fun x => ?_⟩
  · rw [← inner_self_eq_norm_sq (𝕜 := ℂ),L2.inner_def,L2.inner_def,← RCLike.re_eq_complex_re,
      ← integral_re (hj x),← integral_re (hi x),← integral_const_mul]
    apply integral_mono_ae ((hj x).re.const_mul κ) (hi x).re
    filter_upwards [he x] with ξ hξ
    rw [inner_self_eq_norm_sq]
    exact hξ.1
  · rw [← inner_self_eq_norm_sq (𝕜 := ℂ),L2.inner_def,L2.inner_def,← RCLike.im_eq_complex_im,
      ← integral_re (hj x),← integral_im (hi x),← integral_const_mul,← integral_const_mul]
    apply integral_mono_ae ((hj x).re.const_mul γ) ((hi x).im.const_mul (-σ))
    filter_upwards [he x] with ξ hξ
    rw [inner_self_eq_norm_sq]
    exact hξ.2


theorem RowSector16.diagonal {I : Type*} [Fintype I] {E : I → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    (V : ∀ i, E i →L[ℂ] E i) (hσ : |σ|=1) (hγ : 0 ≤ γ) (hκ : 0 < κ)
    (h : ∀ i, RowSector16 (V i) σ γ κ) :
    RowSector16 (pairedFiniteBlockDiagonal V) σ γ κ := by
  refine ⟨hσ,hγ,hκ,fun x => ?_,fun x => ?_⟩
  · rw [PiLp.norm_sq_eq_of_L2,Finset.mul_sum,PiLp.inner_apply,Complex.re_sum]
    exact Finset.sum_le_sum fun i _ => (h i).real (x i)
  · rw [PiLp.norm_sq_eq_of_L2,Finset.mul_sum,PiLp.inner_apply,Complex.im_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (h i).imag (x i)

end HighDimPolya.Quantitative
end
end
