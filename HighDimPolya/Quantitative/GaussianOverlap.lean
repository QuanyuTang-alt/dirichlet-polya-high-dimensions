/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.SquareMoment
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Gaussian decay of the radial overlap -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
set_option maxHeartbeats 1200000

open scoped Topology

/-- Radial majorant obtained after centering the two translates. -/
def overlap (p a : ℝ) := ∫ x : ℝ, profile16 (x-a) ^ 2 * max (1-x/p) 0 ^ (p-1)

private theorem max_pow_deriv {p : ℝ} (hp : 2 ≤ p) (x : ℝ) :
    HasDerivAt (fun t : ℝ => max t 0 ^ p) (p * max x 0 ^ (p-1)) x := by
  have h : 1 < p := by linarith
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_right hx.le, Real.zero_rpow (by linarith : p-1 ≠ 0), mul_zero]
    apply (hasDerivAt_const x ((0:ℝ)^p)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    rw [max_eq_right (le_of_lt hy)]
  · rw [max_self,Real.zero_rpow (by linarith : p-1 ≠ 0),mul_zero]
    have hl : HasDerivWithinAt (fun t : ℝ => max t 0 ^ p) 0 (Iic 0) 0 :=
      (hasDerivAt_const (0:ℝ) ((0:ℝ)^p)).hasDerivWithinAt.congr
        (fun _ hy => by rw [max_eq_right (mem_Iic.mp hy)]) (by rw [max_self])
    have hu := Real.hasDerivAt_rpow_const (x := 0) (p := p) (Or.inr h.le)
    rw [Real.zero_rpow (by linarith : p-1 ≠ 0),mul_zero] at hu
    have hr : HasDerivWithinAt (fun t : ℝ => max t 0 ^ p) 0 (Ici 0) 0 :=
      hu.hasDerivWithinAt.congr (fun _ hy => by rw [max_eq_left (mem_Ici.mp hy)]) (by rw [max_self])
    exact (hl.union hr).hasDerivAt (by simp)
  · rw [max_eq_left hx.le]
    apply (Real.hasDerivAt_rpow_const (Or.inr h.le)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [max_eq_left (le_of_lt hy)]

theorem weight_deriv {p : ℝ} (hp : 2 ≤ p) (x : ℝ) :
    HasDerivAt (fun t : ℝ => max (1-t/p) 0 ^ p) (-(max (1-x/p) 0 ^ (p-1))) x := by
  have hp' : 0 < p := by linarith
  have h := ((hasDerivAt_id' x).div_const p).const_sub 1
  convert (max_pow_deriv hp _).comp x h using 1
  · rfl
  field_simp

variable {p a : ℝ}

private theorem sq_integrable_weight {s : ℝ} (hs : 0 ≤ s)
    (hi : Integrable (fun x : ℝ => k16 (x-a) * max (1-x/p) 0 ^ s)) :
    Integrable (fun x : ℝ => profile16 (x-a) ^ 2 * max (1-x/p) 0 ^ s) := by
  have hc : Continuous (fun x : ℝ => max (1-x/p) 0) := by fun_prop
  have hf : Continuous (fun x : ℝ => profile16 (x-a) ^ 2 * max (1-x/p) 0 ^ s) :=
    ((continuous_profile16.comp (continuous_id.sub continuous_const)).pow 2).mul
      (hc.rpow_const fun _ => Or.inr hs)
  apply (hi.const_mul 2).mono' hf.aestronglyMeasurable
  filter_upwards with x
  have hh : 0 ≤ max (1-x/p) 0 ^ s := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hh),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hh
  rw [k16,← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) (by linarith [(q16_bounds (x-a)).1])

theorem overlap_integrable (hp : 2 ≤ p) (ha : 0 ≤ a) :
    Integrable (fun x : ℝ => profile16 (x-a) ^ 2 * max (1-x/p) 0 ^ (p-1)) :=
  sq_integrable_weight (by linarith) (k16_weighted_integrable ha hp)

/-- The two endpoints at infinity drop out by integrability of the product. -/
theorem overlap_eq (hp : 2 ≤ p) (ha : 0 ≤ a) :
    overlap p a = ∫ x : ℝ, k16 (x-a) * max (1-x/p) 0 ^ p := by
  have hu : ∀ x : ℝ, HasDerivAt (fun t => profile16 (t-a) ^ 2) (k16 (x-a)) x := by
    intro x
    simpa only [Function.comp_def,mul_one] using
      (hasDerivAt_profile16_sq (x-a)).comp x ((hasDerivAt_id' x).sub_const a)
  have hv : Integrable ((fun x : ℝ => profile16 (x-a) ^ 2) *
      (fun x : ℝ => -(max (1-x/p) 0 ^ (p-1)))) := by
    simpa only [Pi.mul_def,Pi.neg_def,mul_neg] using (overlap_integrable hp ha).neg
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => hu x) (fun x _ => weight_deriv hp x) hv (k16_weighted_integrable_p ha hp)
    (sq_integrable_weight (by linarith) (k16_weighted_integrable_p ha hp))
  simpa only [overlap,mul_neg,integral_neg,neg_inj] using h

theorem overlap_zero (hp : 2 ≤ p) : overlap p 0 = squareMoment p := by
  rw [overlap_eq hp le_rfl,squareMoment_eq]
  simp only [sub_zero]

theorem overlap_continuousOn (hp : 2 ≤ p) : ContinuousOn (overlap p) (Ici 0) := by
  refine continuousOn_of_dominated
    (F := fun a x : ℝ => profile16 (x-a) ^ 2 * max (1-x/p) 0 ^ (p-1))
    (fun a ha => (overlap_integrable hp ha).aestronglyMeasurable) ?_
      (overlap_integrable hp (a := 0) le_rfl) ?_
  · intro a ha
    filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (profile16_pos _).le
      (strictMono_profile16.monotone (sub_le_sub_left ha _)) _) (by positivity)
  · filter_upwards with x
    exact ((((continuous_profile16.comp (continuous_const.sub continuous_id)).pow 2).mul
      continuous_const)).continuousOn

theorem overlap_deriv (hp : 2 ≤ p) (ha : 0 < a) :
    HasDerivAt (overlap p) (-(∫ x : ℝ, k16 (x-a) * max (1-x/p) 0 ^ (p-1))) a := by
  rw [← integral_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun a x : ℝ => profile16 (x-a) ^ 2 * max (1-x/p) 0 ^ (p-1))
    (F' := fun a x : ℝ => -(k16 (x-a) * max (1-x/p) 0 ^ (p-1)))
    (Ioi_mem_nhds ha) ?_ (overlap_integrable hp ha.le)
      (k16_weighted_integrable ha.le hp).aestronglyMeasurable.neg ?_
      (k16_weighted_integrable (a := 0) le_rfl hp) ?_).2
  · filter_upwards [Ioi_mem_nhds ha] with b hb
    exact (overlap_integrable hp (le_of_lt hb)).aestronglyMeasurable
  · filter_upwards with x
    intro b hb
    rw [norm_neg, Real.norm_of_nonneg (mul_nonneg (k16_pos _).le (by positivity))]
    exact mul_le_mul_of_nonneg_right (monotone_k16
      (sub_le_sub_left (le_of_lt hb) _)) (by positivity)
  · filter_upwards with x
    intro b _
    simpa only [Function.comp_def,mul_neg,mul_one,neg_mul] using
      ((hasDerivAt_profile16_sq (x-b)).comp b
        ((hasDerivAt_id' b).const_sub x)).mul_const (max (1-x/p) 0 ^ (p-1))

/-- Gaussian comparison at every shift, including the endpoint a = 0. -/
theorem overlap_le (hp : 2 ≤ p) (ha : 0 ≤ a) :
    overlap p a ≤ squareMoment p * Real.exp (-a) := by
  have hdec : AntitoneOn (fun x => Real.exp x * overlap p x) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (Real.continuous_exp.continuousOn.mul (overlap_continuousOn hp))
    · rw [interior_Ici]
      intro x hx
      exact ((Real.hasDerivAt_exp x).mul (overlap_deriv hp hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      have hx' : 0 ≤ x := le_of_lt hx
      rw [((Real.hasDerivAt_exp x).mul (overlap_deriv hp hx)).deriv,
        overlap_eq hp hx',← mul_add]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos x).le
        (by linarith only [k16_weighted_integral_le hx' hp])
  have h : Real.exp a * overlap p a ≤ Real.exp 0 * overlap p 0 := hdec (mem_Ici.mpr le_rfl) ha ha
  rw [Real.exp_zero,one_mul,overlap_zero hp] at h
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact h

end HighDimPolya.Quantitative
end
end
