/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.IndexWindows
import Mathlib.Tactic

/-! # A two-sided variational estimate for inclusive counts -/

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

/-- Both the graph bound and the diagonal lower bound hold on the same
linear subspace, giving a squared Hilbert–Schmidt estimate. -/
def Crossing16 (A B : H →L[ℂ] H) (a δ : ℝ) (V : Submodule ℂ H) : Prop :=
  ∀ x ∈ V, ‖A x - x‖ ≤ 2*δ*‖x‖ ∧
    a*δ*‖x‖^2 ≤ |(⟪(B-A) x,x⟫_ℂ).re|

theorem increase16 (ca : IsCompactOperator A) (ha : IsSelfAdjoint A)
    (cb : IsCompactOperator B) (hb : IsSelfAdjoint B)
    (hd : 0 < δ) (hp : 0 < a) (hs : 0 < 1 - a*δ) (hBA : ‖B-A‖ ≤ δ) :
    ∃ V : Submodule ℂ H, ∃ _ : FiniteDimensional ℂ V,
      Crossing16 A B a δ V ∧
      compactInclusiveCount B 1 ≤ compactInclusiveCount A (1-a*δ) + finrank ℂ V := by
  obtain ⟨P,_,hP,hi,_,hl,_⟩ := high_space16 A ca ha hs
  obtain ⟨W,_,hW,_,hw,_,_⟩ := high_space16 B cb hb zero_lt_one
  let E := Pᗮ
  let C := subCompression16 E B
  have hc : IsSelfAdjoint C := subCompression16_self E hb
  have cc : IsCompactOperator C := subCompression16_compact E cb
  obtain ⟨V,_,hV,hcv,hlo,_,hv⟩ := high_space16 C cc hc zero_lt_one
  have hve : V ≤ E := hv E (fun x => E.starProjection_apply_mem _)
  have hlow (x : H) (hx : x ∈ E) : (⟪A x,x⟫_ℂ).re ≤ (1-a*δ)*‖x‖^2 := by
    by_cases h : x = 0
    · simp [h]
    exact (hl x hx h).le
  have hup (x : H) (hx : x ∈ V) : (⟪C x,x⟫_ℂ).re ≤ ‖x‖^2 + δ*‖x‖^2 := by
    rw [show ⟪C x,x⟫_ℂ = _ from subCompression16_form (B := B) (hve hx)]
    linarith [(abs_le.mp (form16_perturb hBA x)).2,hlow _ (hve hx),
      show 0 ≤ a*δ*‖x‖^2 by positivity]
  refine ⟨V,inferInstance,?_,?_⟩
  · intro x hx
    have h₁ := hlo x hx
    rw [show ⟪C x,x⟫_ℂ = _ from subCompression16_form (B := B) (hve hx)] at h₁
    refine ⟨crossing_norm16 hd hBA (invariant_complement16 ha hi) hc hve hcv hlo hup
      (fun y hy => by rw [show C y = _ from subCompression16_apply (B := B) hy]) x hx,?_⟩
    rw [sub_apply,inner_sub_left,Complex.sub_re]
    exact le_trans (by linarith [hlow _ (hve hx)]) (le_abs_self _)
  · obtain ⟨Z,_,hzw,hze,hz⟩ := high_space16_inter W P
    have hn := finrank_le_compactInclusiveCount C cc hc zero_lt_one Z (fun x hx => by
      rw [show ⟪C x,x⟫_ℂ = _ from subCompression16_form (B := B) (hze hx)]
      exact hw _ (hzw hx))
    rw [← hP,← hW]
    omega

theorem decrease16 (ca : IsCompactOperator A) (ha : IsSelfAdjoint A)
    (cb : IsCompactOperator B) (hb : IsSelfAdjoint B)
    (hd : 0 < δ) (hp : 0 < a) (hBA : ‖B-A‖ ≤ δ) :
    ∃ V : Submodule ℂ H, ∃ _ : FiniteDimensional ℂ V,
      Crossing16 A B a δ V ∧
      compactInclusiveCount A (1+a*δ) ≤ compactInclusiveCount B 1 + finrank ℂ V := by
  obtain ⟨E,_,hE,hi,hl,_,_⟩ := high_space16 A ca ha (show 0 < 1+a*δ by positivity)
  obtain ⟨W,_,hW,_,_,hw,_⟩ := high_space16 B cb hb zero_lt_one
  let P := E.starProjection
  let C := P + P - subCompression16 E B
  have hP : IsSelfAdjoint P := E.starProjection_isSymmetric.isSelfAdjoint
  have hc : IsSelfAdjoint C := (hP.add hP).sub (subCompression16_self E hb)
  have cp : IsCompactOperator P := projection16_compact E
  have cc : IsCompactOperator C := (cp.add cp).sub (subCompression16_compact E cb)
  obtain ⟨V,_,hV,hcv,hlo,_,hv⟩ := high_space16 C cc hc zero_lt_one
  have hve : V ≤ E := hv E fun x =>
    E.sub_mem (E.add_mem (E.starProjection_apply_mem _) (E.starProjection_apply_mem _))
      (E.starProjection_apply_mem _)
  have he (x : H) (hx : x ∈ E) : C x = x+x-E.starProjection (B x) := by
    unfold C P
    rw [sub_apply,add_apply,Submodule.starProjection_eq_self_iff.mpr hx,subCompression16_apply hx]
  have hq (x : H) (hx : x ∈ E) : (⟪C x,x⟫_ℂ).re = 2 * ‖x‖^2 - (⟪B x,x⟫_ℂ).re := by
    rw [he x hx,inner_sub_left,inner_add_left,E.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hx,Complex.sub_re,Complex.add_re,
      show (⟪x,x⟫_ℂ).re = ‖x‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) x]
    ring
  have hup (x : H) (hx : x ∈ V) : (⟪C x,x⟫_ℂ).re ≤ ‖x‖^2 + δ*‖x‖^2 := by
    rw [hq x (hve hx)]
    linarith [(abs_le.mp (form16_perturb hBA x)).1,hl _ (hve hx),
      show 0 ≤ a*δ*‖x‖^2 by positivity]
  refine ⟨V,inferInstance,?_,?_⟩
  · intro x hx
    have h₁ := hlo x hx
    rw [hq x (hve hx)] at h₁
    refine ⟨crossing_norm16 hd hBA hi hc hve hcv hlo hup (fun y hy => ?_) x hx,?_⟩
    · rw [he _ hy,show y+y-E.starProjection (B y)-y = y-E.starProjection (B y) by abel,
        norm_sub_rev]
    · rw [sub_apply,inner_sub_left,Complex.sub_re]
      exact le_trans (by linarith [hl _ (hve hx)]) (neg_le_abs _)
  · obtain ⟨Z,_,hze,hzw,hz⟩ := high_space16_inter E W
    have hn := finrank_le_compactInclusiveCount C cc hc zero_lt_one Z (fun x hx => by
      rw [hq x (hze hx)]
      by_cases h : x = 0
      · simp [h]
      linarith [hw _ (hzw hx) h])
    rw [← hE,← hW]
    omega

/-- The dimension estimate uses inclusive counts on both sides of the perturbation. -/
theorem crossingSpace16 (ca : IsCompactOperator A) (ha : IsSelfAdjoint A)
    (cb : IsCompactOperator B) (hb : IsSelfAdjoint B)
    (hd : 0 < δ) (hp : 0 < a) (hs : 0 < 1-a*δ) (hBA : ‖B-A‖ ≤ δ) :
    ∃ V : Submodule ℂ H, ∃ _ : FiniteDimensional ℂ V,
      Crossing16 A B a δ V ∧
      |(compactInclusiveCount B 1 : ℝ) - (compactInclusiveCount A 1 : ℝ)| ≤
        (compactInclusiveCount A (1-a*δ) : ℝ) - (compactInclusiveCount A (1+a*δ) : ℝ) +
          (finrank ℂ V : ℝ) := by
  have h₁ : (compactInclusiveCount A 1:ℝ) ≤ compactInclusiveCount A (1-a*δ) :=
    by exact_mod_cast compact_count_antitone A ca ha hs (sub_le_self 1 (by positivity))
  have h₂ : (compactInclusiveCount A (1+a*δ):ℝ) ≤ compactInclusiveCount A 1 :=
    by exact_mod_cast compact_count_antitone A ca ha zero_lt_one (le_add_of_nonneg_right (by positivity : 0 ≤ a*δ))
  by_cases h : (compactInclusiveCount A 1:ℝ) ≤ compactInclusiveCount B 1
  · obtain ⟨V,_,hv,hv'⟩ := increase16 ca ha cb hb hd hp hs hBA
    refine ⟨V,inferInstance,hv,?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have hr : (compactInclusiveCount B 1:ℝ) ≤
        (compactInclusiveCount A (1-a*δ):ℝ) + (finrank ℂ V:ℝ) := by exact_mod_cast hv'
    linarith
  · obtain ⟨V,_,hv,hv'⟩ := decrease16 ca ha cb hb hd hp hBA
    refine ⟨V,inferInstance,hv,?_⟩
    rw [abs_of_neg (sub_neg.mpr (not_le.mp h))]
    have hr : (compactInclusiveCount A (1+a*δ):ℝ) ≤
        (compactInclusiveCount B 1:ℝ) + (finrank ℂ V:ℝ) := by exact_mod_cast hv'
    linarith

end HighDimPolya.Quantitative
end
end
