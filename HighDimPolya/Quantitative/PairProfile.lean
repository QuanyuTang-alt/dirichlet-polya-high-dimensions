/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.RowContinuation
import Mathlib.Tactic

/-! # Uniform sector estimates for the local pair multipliers -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Set Filter MeasureTheory
open scoped Topology Real ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open scoped ComplexConjugate


lemma complexProfile16_inv (z : ℂ) :
    (complexProfile16 z)⁻¹ = Complex.exp (-(z/4)) + 16 * Complex.exp (-z-z/4) := by
  rw [complexProfile16,inv_div,profileDen16,add_div,one_div,Complex.exp_neg (z/4),
    Complex.exp_sub,mul_div_assoc]

lemma complexProfile16_real_lower {z : ℂ} (hz : |z.im| ≤ 1) :
    ‖complexProfile16 z‖^2 ≤ 8 * profile16 z.re * (complexProfile16 z).re := by
  have hh := pow_le_one₀ (abs_nonneg _) hz (n := 2)
  rw [sq_abs] at hh
  have hc₀ : 1/8 ≤ Real.cos (-(z/4)).im := by
    have h : (-(z/4)).im = -(z.im/4) := by norm_num
    rw [h]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := -(z.im/4))]
  have hc₁ : 1/8 ≤ Real.cos (-z-z/4).im := by
    have h : (-z-z/4).im = -z.im-z.im/4 := by norm_num
    rw [h]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := -z.im-z.im/4)]
  have he : (profile16 z.re)⁻¹ =
      Real.exp (-(z/4)).re + 16 * Real.exp (-z-z/4).re := by
    have h : (z/4).re = z.re/4 := by norm_num
    rw [profile16,inv_div,add_div,one_div,Complex.neg_re,Complex.sub_re,Complex.neg_re,h,
      Real.exp_neg (z.re/4),Real.exp_sub,mul_div_assoc]
  have hi : (profile16 z.re)⁻¹ ≤ 8 * (complexProfile16 z)⁻¹.re := by
    rw [he,complexProfile16_inv,Complex.add_re,
      show ∀ w : ℂ, (16*w).re = 16*w.re by intro w; norm_num,Complex.exp_re,Complex.exp_re]
    linarith [mul_le_mul_of_nonneg_left hc₀ (Real.exp_pos (-(z/4)).re).le,
      mul_le_mul_of_nonneg_left hc₁ (Real.exp_pos (-z-z/4).re).le]
  rw [Complex.inv_re,Complex.normSq_eq_norm_sq] at hi
  have hn : 0 < ‖complexProfile16 z‖ :=
    norm_pos_iff.mpr (div_ne_zero (Complex.exp_ne_zero _) (profileDen16_ne hz))
  have h := profile16_pos z.re
  field_simp at hi
  linarith

lemma complexProfile16_sign {z : ℂ} {r σ : ℝ} (hr : 0 ≤ r) (hσ : |σ| = 1)
    (hmin : 8 * r ≤ -σ*z.im) (hmax : -σ*z.im ≤ 1) :
    r * (complexProfile16 z).re ≤ -σ * (complexProfile16 z).im := by
  rcases eq_or_eq_neg_of_abs_eq hσ with h | h
  · subst σ
    have H := complexProfile16_sector (z := z) hr (by linarith) (by linarith)
    unfold sectorWeight at H
    linarith
  · subst σ
    have H := complexProfile16_sector (z := conj z) hr
      (by rw [Complex.conj_im]; linarith) (by rw [Complex.conj_im]; linarith)
    have hc : complexProfile16 (conj z) = conj (complexProfile16 z) := by
      simp [complexProfile16,profileDen16,← Complex.exp_conj,map_ofNat]
    rw [hc,sectorWeight,Complex.conj_re,Complex.conj_im] at H
    linarith

def pairKappa16 : ℝ := 1/72

lemma pairKappa16_pos : 0 < pairKappa16 := by norm_num [pairKappa16]

lemma pairProfile16_sector {z : ℂ} {r σ p x : ℝ} (hr : 0 ≤ r) (hσ : |σ| = 1)
    (hmin : 8 * r ≤ -σ*z.im) (hmax : -σ*z.im ≤ 1)
    (hp : 0 ≤ p) (hp' : p * profile16 x ≤ 1) (hx : z.re ≤ x+1) :
    let u := (p:ℂ) * complexProfile16 z
    ‖u‖ ≤ 17 ∧ pairKappa16 * ‖u‖^2 ≤ u.re ∧
      (r*pairKappa16) * ‖u‖^2 ≤ -σ*u.im := by
  intro u
  have hz : |z.im| ≤ 1 := by
    rw [← one_mul |z.im|,← hσ,← abs_neg σ,← abs_mul,abs_of_nonneg (by linarith)]
    simpa [hσ] using hmax
  have hm : 2*(p * profile16 z.re) ≤ 17 := by
    have h₀ := (mul_le_mul_of_nonneg_left (strictMono_profile16.monotone hx)
      (by norm_num : (0:ℝ) ≤ 2)).trans (RowLine16.profile16_succ x)
    linarith [mul_le_mul_of_nonneg_left h₀ hp]
  have hu : ‖u‖ ≤ 17 := by
    unfold u
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
    linarith [mul_le_mul_of_nonneg_left (complexProfile16_norm hz) hp]
  have hl : 0 ≤ (complexProfile16 z).re := nonneg_of_mul_nonneg_right
    ((sq_nonneg _).trans (complexProfile16_real_lower hz)) (by have := profile16_pos z.re; positivity)
  have hk : pairKappa16 * ‖u‖^2 ≤ u.re := by
    unfold u pairKappa16
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp,mul_pow,Complex.re_ofReal_mul]
    linarith [mul_le_mul_of_nonneg_left (complexProfile16_real_lower hz) (sq_nonneg p),
      mul_le_mul_of_nonneg_right hm (mul_nonneg hp hl),mul_nonneg hp hl]
  refine ⟨hu,hk,?_⟩
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hk hr).trans ?_
  unfold u
  rw [Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  linarith [mul_le_mul_of_nonneg_left (complexProfile16_sign hr hσ hmin hmax) hp]

end HighDimPolya.Quantitative
