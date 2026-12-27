/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.TurnSum

/-! # Feasibility of the weighted trace bounds at the prescribed scale -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {Ω : Set (Ambient d)}
open scoped ComplexConjugate SchwartzMap

open ContinuousLinearMap

lemma decay16_budget {d L : ℕ} (hd : 1 ≤ (d:ℝ))
    (hlog : 10 / badRate16 ≤ log d) (hL : (log d)^2 ≤ L) :
    (d:ℝ)^4 * decay16 L ≤ (d:ℝ)⁻¹ := by
  have hl := log_nonneg hd
  have hp := badRate16_pos
  have hb : 10 * log d ≤ badRate16 * L := by
    have h := (div_le_iff₀ hp).mp hlog
    linarith only [mul_le_mul_of_nonneg_right h hl,mul_le_mul_of_nonneg_left hL hp.le]
  have hd₀ : (0:ℝ) < d := zero_lt_one.trans_le hd
  have h : decay16 L ≤ ((d:ℝ)^5)⁻¹ := by
    rw [decay16,show ((d:ℝ)^5)⁻¹ = exp (-log ((d:ℝ)^5)) by rw [exp_neg,exp_log (by positivity)]]
    rw [exp_le_exp,log_pow]
    norm_num
    linarith
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (d:ℝ)^4)).trans_eq
  field_simp

theorem turn_parameters16 :
    ∀ᶠ d : ℕ in atTop, ∀ (Ω : Set (Ambient d)), MeasurableSet Ω → 0 < volume Ω → volume Ω < ⊤ →
      ∀ a : Fin (retainedDim d) → Fin d, SelectedFrame16 a Ω → TurnParameters16 a Ω (width d) := by
  filter_upwards [envelope16_parameters,scale_estimates 1,scale_tendsto.eventually_ge_atTop 2,
    log_pow_le_scale 2,(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (10 / badRate16)] with d he hρ hs hl hlog
  intro Ω hm hp hf a ha
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by have := he.1;omega)
  have hd' : (0:ℝ) < d := zero_lt_one.trans_le hd
  have hi := (retainedDim_le hd).trans hl
  have hs' : 0 < scale d := by linarith
  have hρ₀ := hρ.1
  have hw : width d ≤ (scale d)⁻¹ :=
    (width_upper hs).trans (by rw [one_div]; linarith [inv_pos.mpr hs'])
  have hw' := hw.trans ((inv_le_one₀ hs').mpr (by linarith))
  have hsL : scale d ≤ (d:ℝ) * width d ^ 2 := by
    have hb := (le_inv_comm₀ hρ₀ hs').mp hw
    apply hb.trans
    rw [inv_le_iff_one_le_mul₀ hρ₀]
    apply hρ.2.2.1.trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hd'.le
    rw [← pow_succ]
    exact pow_le_pow_of_le_one hρ₀.le hw' (by norm_num)
  have hLd : retainedDim d ≤ d := by
    have h := hi.trans (hsL.trans (mul_le_of_le_one_right hd'.le (pow_le_one₀ hρ₀.le hw')))
    exact_mod_cast h
  refine ⟨he.1,he.2.1,hLd,hm,hp,hf,ha,hρ₀,hw',hi.trans hsL,he.2.2,?_⟩
  apply (decay16_budget hd hlog (Nat.le_ceil _)).trans
  rw [inv_le_iff_one_le_mul₀ hd',mul_comm]
  exact hρ.2.2.1.trans
    (mul_le_mul_of_nonneg_left (pow_le_of_le_one hρ₀.le hw' (by decide : 15 ≠ 0)) hd'.le)

end HighDimPolya.Quantitative
end
end
