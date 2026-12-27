/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.EnvelopeMass
import Mathlib.Tactic

/-! # Overlap decay from a fourth directional moment -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Real Set
open scoped InnerProductSpace
set_option maxHeartbeats 800000

variable {d L : ℕ}

private theorem overlap_direction (hd : 0 < d) (v : Ambient d) :
    ∃ u : Ambient d, ‖u‖ = 1 ∧ ⟪v,u⟫_ℝ = ‖v‖ := by
  by_cases hv : v = 0
  · exact ⟨EuclideanSpace.single ⟨0,hd⟩ 1, EuclideanSpace.orthonormal_single.norm_eq_one _,
      by simp [hv]⟩
  have hn := norm_ne_zero_iff.mpr hv
  refine ⟨‖v‖⁻¹ • v,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn]
  · rw [real_inner_smul_right,real_inner_self_eq_norm_sq,pow_two,← mul_assoc,
      inv_mul_cancel₀ hn,one_mul]

private theorem overlap_pointwise (a b s t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 + (t-s)^2) * (a*b) ≤ 2 * (a^2 * (1+|s|^4) + b^2 * (1+|t|^4)) := by
  rw [show |s|^4 = s^4 by rw [show 4 = 2*2 from rfl,pow_mul,pow_mul,sq_abs],
      show |t|^4 = t^4 by rw [show 4 = 2*2 from rfl,pow_mul,pow_mul,sq_abs]]
  linarith only [mul_nonneg (sq_nonneg (s+t)) (mul_nonneg ha hb),sq_nonneg (a-b),
    sq_nonneg (s^2*a-b),sq_nonneg (t^2*b-a),sq_nonneg (s^2*a),sq_nonneg (t^2*b),
    sq_nonneg a,sq_nonneg b]

/-- A fourth directional moment yields inverse quadratic decay uniformly
in the direction and the length of the translation. -/
theorem overlap_from_fourth16 (hd : 0 < d) {b : Ambient d → ℝ} (hc : Continuous b)
    (hn : ∀ ξ, 0 ≤ b ξ) {A : ℝ}
    (hm : ∀ u : Ambient d, ‖u‖ = 1 →
      Integrable (fun ξ => b ξ ^ 2 * (1 + |⟪ξ,u⟫_ℝ| ^ 4)) (angularFrequencyMeasure d) ∧
      (∫ ξ, b ξ ^ 2 * (1 + |⟪ξ,u⟫_ℝ| ^ 4) ∂angularFrequencyMeasure d) ≤ A)
    (v : Ambient d) :
    Integrable (fun ξ => b ξ * b (ξ+v)) (angularFrequencyMeasure d) ∧
    (∫ ξ, b ξ * b (ξ+v) ∂angularFrequencyMeasure d) ≤ 4 * A / (1+‖v‖^2) := by
  obtain ⟨u,hu,hvu⟩ := overlap_direction hd v
  let F := fun ξ => b ξ ^ 2 * (1 + |⟪ξ,u⟫_ℝ| ^ 4)
  obtain ⟨hi,ha⟩ := hm u hu
  have hp : 0 < 1 + ‖v‖^2 := by positivity
  have hmaj (ξ : Ambient d) :
      b ξ * b (ξ+v) ≤ (2 * (F ξ + F (ξ+v))) / (1+‖v‖^2) := by
    rw [le_div_iff₀ hp,mul_comm]
    have h := overlap_pointwise (b ξ) (b (ξ+v)) ⟪ξ,u⟫_ℝ ⟪ξ+v,u⟫_ℝ (hn _) (hn _)
    rw [show ⟪ξ+v,u⟫_ℝ - ⟪ξ,u⟫_ℝ = ‖v‖ by rw [inner_add_left,hvu]; ring] at h
    exact h
  have hi' : Integrable (fun ξ => F ξ + F (ξ+v)) (angularFrequencyMeasure d) :=
    hi.add (hi.comp_add_right v)
  have hj := (hi'.const_mul 2).div_const (1+‖v‖^2)
  have ht : Integrable (fun ξ => b ξ * b (ξ+v)) (angularFrequencyMeasure d) := by
    apply hj.mono' (by fun_prop)
    filter_upwards with ξ
    rw [Real.norm_of_nonneg (mul_nonneg (hn _) (hn _))]
    exact hmaj ξ
  refine ⟨ht,(integral_mono ht hj hmaj).trans ?_⟩
  rw [integral_div,integral_const_mul,integral_add hi (hi.comp_add_right v),
    integral_add_right_eq_self (fun ξ => b ξ ^ 2 * (1 + |⟪ξ,u⟫_ℝ| ^ 4)) v]
  exact div_le_div_of_nonneg_right (by linarith only [ha]) hp.le

def envelopeOverlapConstant16 := (1 + ((4:ℕ).factorial:ℝ)) * (3 * directionMoment16 10)

theorem envelope16_overlap (hd : 16 ≤ d) (hL : 0 < L) (e : Fin L → Fin d) (v : Ambient d) :
    let b := envelope16 (coordinateAverage16 e)
    Integrable (fun ξ => b ξ * b (ξ+v)) (angularFrequencyMeasure d) ∧
    (∫ ξ, b ξ * b (ξ+v) ∂angularFrequencyMeasure d) ≤
      4 * (envelopeOverlapConstant16 * scale d ^ 22 * radialWeylDensity d) / (1+‖v‖^2) :=
  overlap_from_fourth16 (by omega : 0 < d)
    (continuous_envelope16 (continuous_coordinateAverage16 e))
    (fun ξ => (envelope16_pos (by omega) _ ξ).le)
    (fun _ hu => envelope16_moment hd hL e (Or.inr rfl : 2 = 1 ∨ 2 = 2) 4 hu) v


theorem envelopeOverlapConstant16_nonneg : 0 ≤ envelopeOverlapConstant16 :=
  mul_nonneg (by positivity) (mul_nonneg (by norm_num) (directionMoment16_nonneg _))

theorem envelope16_overlap_lintegral (hd : 16 ≤ d) (hL : 0 < L)
    (e : Fin L → Fin d) (v : Ambient d) :
    let b := envelope16 (coordinateAverage16 e)
    (∫⁻ ξ, ENNReal.ofReal (b ξ * b (ξ+v)) ∂angularFrequencyMeasure d) ≤
      ENNReal.ofReal (4 * (envelopeOverlapConstant16 * scale d ^ 22 *
        radialWeylDensity d) / (1+‖v‖^2)) := by
  obtain ⟨hi,hb⟩ := envelope16_overlap hd hL e v
  have hn (ξ : Ambient d) := (envelope16_pos (by omega : 0 < d) (coordinateAverage16 e) ξ).le
  dsimp only
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun ξ => mul_nonneg (hn ξ) (hn (ξ+v)))]
  exact ENNReal.ofReal_le_ofReal hb

end HighDimPolya.Quantitative
end
end
