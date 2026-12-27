/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.WindowTrace
public import HighDimPolya.Center.Roots
import Mathlib.Tactic

/-! # Congruence by the positive regularizer -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false


open ContinuousLinearMap Module
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H} {a δ : ℝ}

open scoped ComplexOrder
variable {R : PencilRoot B δ}

def normalized16 (R : PencilRoot B δ) (A : H →L[ℂ] H) :=
  R.Z * (B + δ • A) * R.Z

lemma normalized16_compact (R : PencilRoot B δ)
    (cb : IsCompactOperator B) (ca : IsCompactOperator A) :
    IsCompactOperator (normalized16 R A) :=
  ((cb.add (ca.smul δ)).clm_comp R.Z).comp_clm R.Z

lemma normalized16_self (R : PencilRoot B δ)
    (hb : IsSelfAdjoint B) (ha : IsSelfAdjoint A) :
    IsSelfAdjoint (normalized16 R A) :=
  (hb.add (IsSelfAdjoint.smul (show IsSelfAdjoint δ from rfl) ha)).conjugate_self R.Z_self

lemma normalized16_positive (R : PencilRoot B δ) (hd : 0 < δ)
    (hb : B.IsPositive) (ha : A.IsPositive) : (normalized16 R A).IsPositive := by
  have h : (B + δ • A).IsPositive := nonneg_iff_isPositive.mp
    (add_nonneg (nonneg_iff_isPositive.mpr hb) (smul_nonneg hd.le (nonneg_iff_isPositive.mpr ha)))
  have h' := h.conj_adjoint R.Z
  rw [isSelfAdjoint_iff'.mp R.Z_self] at h'
  exact h'

lemma normalized16_sub_id (R : PencilRoot B δ) (A : H →L[ℂ] H) (x : H) :
    normalized16 R A x - x = δ • R.Z (A (R.Z x) - R.Z x) := by
  change R.Z (B (R.Z x) + δ • A (R.Z x)) - x = _
  have hu : R.Z (δ • R.Z x + B (R.Z x)) = x := by rw [R.solve,R.ZW]
  rw [show R.Z (B (R.Z x) + δ • A (R.Z x)) - x =
      R.Z (B (R.Z x) + δ • A (R.Z x)) - R.Z (δ • R.Z x + B (R.Z x)) by rw [hu],
      ← map_sub,show B (R.Z x) + δ • A (R.Z x) - (δ • R.Z x + B (R.Z x)) =
        δ • (A (R.Z x) - R.Z x) by rw [smul_sub]; abel]
  exact R.Z.map_smul_of_tower _ _

lemma normalized16_count (R : PencilRoot B δ) (hd : 0 < δ) (cb : IsCompactOperator B)
    (hb : IsSelfAdjoint B) (ca : IsCompactOperator A) (ha : IsSelfAdjoint A) :
    compactInclusiveCount (normalized16 R A) 1 = compactInclusiveCount A 1 := by
  apply compactInclusiveCount_congruence (normalized16_compact R cb ca) (normalized16_self R hb ha)
    ca ha zero_lt_one zero_lt_one R.Z R.W R.ZW R.WZ
  intro x
  have h : (⟪normalized16 R A x - x,x⟫_ℂ).re =
      δ * ((⟪A (R.Z x),R.Z x⟫_ℂ).re - ‖R.Z x‖^2) := by
    rw [normalized16_sub_id,← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,
      Complex.re_ofReal_mul,R.innerZ,inner_sub_left,Complex.sub_re,
      show (⟪R.Z x,R.Z x⟫_ℂ).re = _ from inner_self_eq_norm_sq (𝕜 := ℂ) (R.Z x)]
  rw [inner_sub_left,Complex.sub_re,
    show (⟪x,x⟫_ℂ).re = _ from inner_self_eq_norm_sq (𝕜 := ℂ) x] at h
  rw [one_mul,one_mul,← sub_nonneg,h,mul_nonneg_iff_of_pos_left hd,sub_nonneg]

variable {A' : H →L[ℂ] H}

lemma normalized16_perturb (R : PencilRoot B δ) (A' A : H →L[ℂ] H) (x : H) :
    (⟪(normalized16 R A' - normalized16 R A) x,x⟫_ℂ).re =
      δ * (⟪(A'-A) (R.Z x),R.Z x⟫_ℂ).re := by
  have h : (normalized16 R A' - normalized16 R A) x =
      δ • R.Z ((A'-A) (R.Z x)) := by
    rw [sub_apply,← sub_sub_sub_cancel_right (normalized16 R A' x) (normalized16 R A x) x,
      normalized16_sub_id,normalized16_sub_id,← smul_sub,← map_sub,sub_sub_sub_cancel_right,
      sub_apply]
  rw [h,← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,R.innerZ]

theorem normalized16_norm_sub (R : PencilRoot B δ) (hd : 0 < δ)
    (hb : IsSelfAdjoint B) (ha : IsSelfAdjoint A) (ha' : IsSelfAdjoint A')
    (hdom : ∀ x, |(⟪(A'-A) x,x⟫_ℂ).re| ≤ (⟪B x,x⟫_ℂ).re) :
    ‖normalized16 R A' - normalized16 R A‖ ≤ δ := by
  apply opNorm_le_bound _ hd.le
  intro x
  refine norm_of_quadratic16 ((normalized16_self R hb ha').sub (normalized16_self R hb ha))
    (E := ⊤) (fun _ _ => Submodule.mem_top) hd ?_ (Submodule.mem_top)
  intro y _
  rw [normalized16_perturb,abs_mul,abs_of_pos hd]
  have h := R.normW (R.Z y)
  rw [R.WZ] at h
  exact mul_le_mul_of_nonneg_left ((hdom _).trans (by linarith [show 0 ≤ δ*‖R.Z y‖^2 by positivity])) hd.le

/-- In the original coordinates the finite-dimensional crossing space has
graph energy at most five and a residual form bounded away from zero. -/
theorem normalized16_crossing (R : PencilRoot B δ) (hd : 0 < δ)
    (hb : B.IsPositive) (cb : IsCompactOperator B)
    (ha : A.IsPositive) (ca : IsCompactOperator A) (ha' : IsSelfAdjoint A') (ca' : IsCompactOperator A')
    (hdom : ∀ x, |(⟪(A'-A) x,x⟫_ℂ).re| ≤ (⟪B x,x⟫_ℂ).re)
    (hp : 0 < a) (hs : a*δ ≤ 1/2)
    (ht : Summable (fun i : CompactEigenIndex (normalized16 R A) => i.1.re))
    (F : H →L[ℂ] H) (hf : ∀ x, |(⟪F x,x⟫_ℂ).re| ≤ (a/2)*(⟪B x,x⟫_ℂ).re) :
    ∃ V : Submodule ℂ H, ∃ _ : FiniteDimensional ℂ V,
      (∀ x ∈ V, ‖R.W (R.Z x)‖^2 + ‖R.Z (R.Z x - A (R.Z x))‖^2 ≤ 5*‖x‖^2 ∧
        a/2*‖x‖^2 ≤ |(⟪(A'-A-F) (R.Z x),R.Z x⟫_ℂ).re|) ∧
      |(compactInclusiveCount A' 1 : ℝ) - (compactInclusiveCount A 1 : ℝ)| ≤
        4*a * (∑' i : CompactEigenIndex (normalized16 R A), windowTraceWeight a δ i.1.re) +
          (finrank ℂ V : ℝ) := by
  have hc := normalized16_compact R cb ca
  have hq := normalized16_positive R hd hb ha
  have hl := normalized16_norm_sub R hd hb.isSelfAdjoint ha.isSelfAdjoint ha' hdom
  obtain ⟨V,hV,hx,hr⟩ := crossingSpace16 hc hq.isSelfAdjoint (normalized16_compact R cb ca')
    (normalized16_self R hb.isSelfAdjoint ha') hd hp (by linarith) hl
  refine ⟨V,hV,?_,?_⟩
  · intro x h
    obtain ⟨h₁,h₂⟩ := hx x h
    rw [normalized16_sub_id,norm_smul,Real.norm_eq_abs,abs_of_pos hd,mul_comm 2,
      mul_assoc,mul_le_mul_iff_right₀ hd] at h₁
    rw [normalized16_perturb,abs_mul,abs_of_pos hd,mul_comm a,mul_assoc,
      mul_le_mul_iff_right₀ hd] at h₂
    constructor
    · rw [R.WZ,map_sub,norm_sub_rev]
      rw [map_sub] at h₁
      linarith [pow_le_pow_left₀ (norm_nonneg _) h₁ 2]
    · have h₃ := R.normW (R.Z x)
      rw [R.WZ] at h₃
      have h₄ : (⟪B (R.Z x),R.Z x⟫_ℂ).re ≤ ‖x‖^2 :=
        by linarith [show 0 ≤ δ*‖R.Z x‖^2 by positivity]
      rw [sub_apply,inner_sub_left,Complex.sub_re]
      linarith [(hf (R.Z x)).trans (mul_le_mul_of_nonneg_left h₄ (by positivity)),
        abs_sub_abs_le_abs_sub (⟪(A'-A) (R.Z x),R.Z x⟫_ℂ).re (⟪F (R.Z x),R.Z x⟫_ℂ).re]
  · rw [← normalized16_count R hd cb hb.isSelfAdjoint ca' ha',
      ← normalized16_count R hd cb hb.isSelfAdjoint ca ha.isSelfAdjoint]
    exact hr.trans (add_le_add_left (count_window_trace16 hc hq ht hp hd hs) _)

end HighDimPolya.Quantitative
end
end
