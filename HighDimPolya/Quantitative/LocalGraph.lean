/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.TraceFixed
public import HighDimPolya.Quantitative.IndexEstimate
import Mathlib.Tactic

/-! # Verifying the graph inequalities for localized multiplication weights -/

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

variable {S T V K D : H →L[ℂ] H}


lemma sandwich_inner16 (hT : IsSelfAdjoint T) (B : H →L[ℂ] H) (x y : H) :
    ⟪(T*B*T) x,y⟫_ℂ = ⟪B (T x),T y⟫_ℂ := by
  change ⟪T (B (T x)),y⟫_ℂ = _
  rw [← adjoint_inner_right,isSelfAdjoint_iff'.mp hT]

omit [CompleteSpace H] in
lemma contraction_sq16 (hk : ‖K‖ ≤ 1) (y : H) : ‖K y‖^2 ≤ ‖y‖^2 := by
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((K.le_opNorm y).trans ((mul_le_mul_of_nonneg_right hk (norm_nonneg _)).trans_eq (one_mul _))) _

lemma commutator_abs16 (hk : IsSelfAdjoint K) (hs : IsSelfAdjoint S) :
    traceAbs16 (adjoint (K.comp S - S.comp K)) = traceAbs16 (K.comp S - S.comp K) := by
  have h : adjoint (K.comp S - S.comp K) = -(K.comp S - S.comp K) := by
    rw [map_sub,adjoint_comp,adjoint_comp,isSelfAdjoint_iff'.mp hk,isSelfAdjoint_iff'.mp hs,
      neg_sub]
  rw [h,traceAbs16,traceAbs16,map_neg,neg_comp,comp_neg,neg_neg]

lemma localMajorant16_inner (K D B : H →L[ℂ] H) (x : H) :
    (⟪localMajorant16 K D B x,x⟫_ℂ).re =
      (⟪B (adjoint K x),adjoint K x⟫_ℂ).re + (⟪D x,x⟫_ℂ).re := by
  rw [localMajorant16,add_apply,inner_add_left,Complex.add_re,adjoint_inner_right]
  rfl

lemma localRoot16_le (hδ : 0 ≤ δ) (hT : IsSelfAdjoint T) (hV : IsSelfAdjoint V)
    (hK : IsSelfAdjoint K) (hk : ‖K‖ ≤ 1) (hD : D.IsPositive) (hv : K*V = T*K)
    (P : PencilRoot (T*B*T) δ) (Q : PencilRoot (V*localMajorant16 K D B*V) δ) (y : H) :
    ‖P.W (adjoint K y)‖ ≤ ‖Q.W y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),P.normW,Q.normW,
    sandwich_inner16 hT,sandwich_inner16 hV,localMajorant16_inner,isSelfAdjoint_iff'.mp hK,
    show K (V y) = T (K y) from DFunLike.congr_fun hv y]
  exact add_le_add (mul_le_mul_of_nonneg_left (contraction_sq16 hk y) hδ)
    (le_add_of_nonneg_right (hD.re_inner_nonneg_left _))


lemma localRoot16_comm (hδ : 0 ≤ δ) (hB : B.IsPositive) (hS : IsSelfAdjoint S)
    (hV : IsSelfAdjoint V) (hK : IsSelfAdjoint K)
    (hD : D = traceAbs16 (K.comp S - S.comp K)) (hv : V*K = K*T)
    (Q : PencilRoot (V*localMajorant16 K D B*V) δ) (x y : H) :
    ‖⟪(1 - V*S*V) (K x) - K (x - (T*S*T) x),y⟫_ℂ‖ ≤
      Real.sqrt (⟪D (T x),T x⟫_ℂ).re * ‖Q.W y‖ := by
  have h₁ : (1 - V*S*V) (K x) - K (x - (T*S*T) x) =
      V ((K.comp S - S.comp K) (T x)) := by
    change K x - V (S (V (K x))) - K (x - T (S (T x))) = _
    simp only [sub_apply,map_sub,comp_apply,
      show V (K x) = K (T x) from DFunLike.congr_fun hv x,
      show V (K (S (T x))) = K (T (S (T x))) from DFunLike.congr_fun hv _]
    abel
  rw [h₁,← adjoint_inner_right,isSelfAdjoint_iff'.mp hV]
  have h₂ := traceAbs16_cross (K.comp S - S.comp K) (T x) (V y)
  rw [commutator_abs16 hK hS,← hD] at h₂
  refine h₂.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _,?_⟩
  rw [Q.normW,sandwich_inner16 hV,localMajorant16_inner]
  exact (le_add_of_nonneg_left (hB.re_inner_nonneg_left _)).trans
    (le_add_of_nonneg_left (mul_nonneg hδ (sq_nonneg _)))

theorem localRoot16_budget {ι : Type*} (hδ : 0 ≤ δ) (hT : IsSelfAdjoint T)
    (K D V : ι → H →L[ℂ] H) (hV : ∀ i, IsSelfAdjoint (V i)) (hk : ∀ i, ‖K i‖ ≤ 1)
    (hv : ∀ i, V i * K i = K i * T)
    (P : PencilRoot (T*B*T) δ) (Q : ∀ i, PencilRoot (V i*localMajorant16 (K i) (D i) B*V i) δ)
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) (s : Finset ι) (hts : ∑ i ∈ s, t i ≤ 1)
    (h : ∀ x, ∑ i ∈ s, t i * ((⟪localMajorant16 (K i) (D i) B (K i x),K i x⟫_ℂ).re +
      (⟪D i x,x⟫_ℂ).re) ≤ (⟪B x,x⟫_ℂ).re) (x : H) :
    ∑ i ∈ s, t i * (‖(Q i).W (K i x)‖^2 + (⟪D i (T x),T x⟫_ℂ).re) ≤ ‖P.W x‖^2 := by
  rw [P.normW,sandwich_inner16 hT]
  have h₁ (i : ι) := (Q i).normW (K i x)
  have h₂ (i : ι) : V i (K i x) = K i (T x) := DFunLike.congr_fun (hv i) x
  simp_rw [h₁,sandwich_inner16 (hV _),h₂,add_assoc,
    mul_add (t _) (δ * _),Finset.sum_add_distrib]
  refine add_le_add ?_ (h _)
  calc
    _ ≤ ∑ i ∈ s, t i * (δ * ‖x‖^2) := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (contraction_sq16 (hk i) x) hδ) (ht i)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left (by positivity) hts

end HighDimPolya.Quantitative
end
end
