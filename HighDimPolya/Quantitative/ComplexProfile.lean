/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.MultiplierPath
public import HighDimPolya.Refinement.Sectors
import Mathlib.Tactic

/-! # The analytic profile on the complex strip -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology Real ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def profileDen16 (z : ℂ) := 1 + 16 * Complex.exp (-z)

def complexProfile16 (z : ℂ) := Complex.exp (z/4) / profileDen16 z

def complexQ16 (z : ℂ) := 1/4 + 16 * Complex.exp (-z) / profileDen16 z

lemma complexProfile16_real (x : ℝ) : complexProfile16 x = (profile16 x : ℂ) := by
  simp [complexProfile16,profileDen16,profile16,Complex.ofReal_exp]

lemma profileDen16_re (z : ℂ) :
    (profileDen16 z).re = 1 + 16 * (Real.exp (-z.re) * Real.cos (-z.im)) := by
  simp [profileDen16,Complex.exp_re]

lemma profileDen16_im (z : ℂ) :
    (profileDen16 z).im = 16 * (Real.exp (-z.re) * Real.sin (-z.im)) := by
  simp [profileDen16,Complex.exp_im]

lemma cos_half_lower {x : ℝ} (hx : |x| ≤ 1) : 1/2 ≤ Real.cos x := by
  have h := pow_le_one₀ (abs_nonneg x) hx (n := 2)
  rw [sq_abs] at h
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

lemma profileDen16_lower {z : ℂ} (hz : |z.im| ≤ 1) :
    (1+16*Real.exp (-z.re))/2 ≤ (profileDen16 z).re := by
  rw [profileDen16_re]
  have hc := cos_half_lower (show |-z.im| ≤ 1 by rwa [abs_neg])
  linarith [mul_le_mul_of_nonneg_left hc (Real.exp_pos (-z.re)).le]

lemma profileDen16_ne {z : ℂ} (hz : |z.im| ≤ 1) : profileDen16 z ≠ 0 :=
  norm_pos_iff.mp ((show 0 < (1+16*Real.exp (-z.re))/2 by positivity).trans_le
    ((profileDen16_lower hz).trans (Complex.re_le_norm _)))

lemma complexProfile16_norm {z : ℂ} (hz : |z.im| ≤ 1) :
    ‖complexProfile16 z‖ ≤ 2*profile16 z.re := by
  have hd := (profileDen16_lower hz).trans (Complex.re_le_norm _)
  rw [complexProfile16,norm_div,Complex.norm_exp,profile16]
  have he : (z/4).re = z.re/4 := by norm_num
  rw [he]
  refine (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hd).trans_eq ?_
  field_simp

lemma complexQ16_norm {z : ℂ} (hz : |z.im| ≤ 1) : ‖complexQ16 z‖ ≤ 3 := by
  have hd := (profileDen16_lower hz).trans (Complex.re_le_norm _)
  unfold complexQ16
  refine (norm_add_le _ _).trans ?_
  rw [norm_div,norm_div,norm_mul,Complex.norm_exp,Complex.neg_re]
  norm_num
  have hh : 16 * Real.exp (-z.re) / ‖profileDen16 z‖ ≤ 2 :=
    (div_le_iff₀ (norm_pos_iff.mpr (profileDen16_ne hz))).mpr (by linarith)
  linarith

lemma complexProfile16_deriv {z : ℂ} (hz : |z.im| ≤ 1) :
    HasDerivAt complexProfile16 (complexQ16 z * complexProfile16 z) z := by
  have hn := ((hasDerivAt_id' z).div_const 4).cexp
  have hd := (((hasDerivAt_id' z).neg.cexp).const_mul 16).const_add 1
  have h := hn.div hd (profileDen16_ne hz)
  convert h using 1
  · rfl
  simp only [Pi.neg_apply]
  have hd' := profileDen16_ne hz
  unfold complexQ16 complexProfile16 profileDen16 at *
  field_simp
  ring

lemma sectorWeight_div {r : ℝ} (hr : 0 ≤ r) {a b : ℂ} (ha : 0 ≤ a.re)
    (ha' : sectorWeight r a ≤ 0) (hb : 0 ≤ b.re) (hb' : 0 ≤ b.im) :
    sectorWeight r (a/b) ≤ 0 := by
  have hi : a.im ≤ 0 := by
    unfold sectorWeight at ha'
    linarith [mul_nonneg hr ha]
  have he : sectorWeight r (a/b) =
      (sectorWeight r a * b.re + (r*a.im-a.re)*b.im)/Complex.normSq b := by
    rw [sectorWeight,Complex.div_re,Complex.div_im,sectorWeight]
    ring
  rw [he]
  exact div_nonpos_of_nonpos_of_nonneg (add_nonpos
    (mul_nonpos_of_nonpos_of_nonneg ha' hb)
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
      ((mul_nonpos_of_nonneg_of_nonpos hr hi).trans ha)) hb')) (Complex.normSq_nonneg _)

lemma sectorWeight_mul {r : ℝ} {a : ℝ} (ha : 0 ≤ a)
    {z : ℂ} (hz : sectorWeight r z ≤ 0) : sectorWeight r ((a:ℂ)*z) ≤ 0 := by
  rw [show sectorWeight r ((a:ℂ)*z) = a*sectorWeight r z by
    simp only [sectorWeight, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring]
  exact mul_nonpos_of_nonneg_of_nonpos ha hz

/-- Direct trigonometry gives the sector condition without choosing an
argument of the holomorphic function. -/
theorem complexProfile16_sector {z : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hmin : 8*r ≤ -z.im) (hmax : -z.im ≤ 1) :
    sectorWeight r (complexProfile16 z) ≤ 0 := by
  have hz : 0 ≤ -z.im := by linarith
  have hp := Real.pi_gt_three
  have hi : (z/4).im = z.im/4 := by norm_num
  have hc := cos_half_lower (show |z.im/4| ≤ 1 by rw [abs_le]; constructor <;> linarith)
  have hn : 0 ≤ (Complex.exp (z/4)).re := by
    rw [Complex.exp_re,hi]
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have hb : 0 ≤ (profileDen16 z).re := by
    have ha : |z.im| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    exact (show 0 ≤ (1+16*Real.exp (-z.re))/2 by positivity).trans (profileDen16_lower ha)
  have hb' : 0 ≤ (profileDen16 z).im := by
    rw [profileDen16_im]
    exact mul_nonneg (by norm_num) (mul_nonneg (Real.exp_pos _).le
      (Real.sin_nonneg_of_nonneg_of_le_pi hz (by linarith)))
  apply sectorWeight_div hr hn _ hb hb'
  have he : 1/2 ≤ 2/π := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  have hs := Real.mul_le_sin (x := -(z.im/4)) (by linarith) (by linarith)
  rw [Real.sin_neg] at hs
  have hhs : r*Real.cos (z.im/4)+Real.sin (z.im/4) ≤ 0 := by
    linarith only [hs, hmin, mul_le_mul_of_nonneg_right he (show 0 ≤ -(z.im/4) by linarith),
      mul_le_of_le_one_right hr (Real.cos_le_one (z.im/4))]
  rw [sectorWeight,Complex.exp_re,Complex.exp_im,hi]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (z/4).re).le hhs]

end HighDimPolya.Quantitative
