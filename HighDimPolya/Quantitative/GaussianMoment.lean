/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.Profile

/-! # A signed first moment of the radial derivative

The negative half-line costs at most 16/25 times the central value.
The positive half-line contributes at least p/(p+1) times that value.
-/
@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative

open Real Set MeasureTheory
set_option maxHeartbeats 700000
variable {a p : ℝ}

theorem k16_tail_moment_exp :
    (∫ x : ℝ in Iic 0, x * exp (5*x/4)) = -(16/25) := by
  have he := integral_comp_neg_Ioi 0 (fun x : ℝ => x * exp (5*x/4))
  rw [neg_zero] at he
  rw [← he]
  have h : (∫ t : ℝ in Ioi 0, t * exp (-(5/4 * t))) = 16/25 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
      (by norm_num : (0:ℝ) < 2) (by norm_num : (0:ℝ) < 5/4)
    rw [show (2:ℝ)-1 = 1 by norm_num, Gamma_two, Real.rpow_two] at h
    norm_num at h ⊢
    exact h
  rw [← h,← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  rw [show 5 * -x / 4 = -(5/4*x) by ring,neg_mul]

theorem k16_tail_moment_exp_integrable :
    IntegrableOn (fun x : ℝ => x * exp (5*x/4)) (Iic 0) := by
  by_contra hn
  have h := k16_tail_moment_exp
  rw [integral_undef hn] at h
  norm_num at h

private theorem radial_moment_deriv (hp : 2 ≤ p) {x : ℝ} (hx : x ≤ p) :
    HasDerivAt (fun y : ℝ => (-p/(p+1)) * ((1+y) * (1-y/p)^p))
      (x * (1-x/p)^(p-1)) x := by
  have hp' : 0 < p := by linarith
  have hp1 : 0 < p+1 := by linarith
  have hbase : 0 ≤ 1-x/p := sub_nonneg.mpr ((div_le_one hp').mpr hx)
  have hder := (((hasDerivAt_id' x).div_const p).const_sub 1).rpow_const
    (p := p) (Or.inr (by linarith))
  convert (((hasDerivAt_id' x).const_add 1).mul hder).const_mul (-p/(p+1)) using 1
  · have hmul := Real.rpow_add_one' hbase (y := p-1) (by linarith)
    rw [sub_add_cancel] at hmul
    rw [hmul]
    field_simp
    ring

theorem radial_weight16_first_moment (hp : 2 ≤ p) :
    (∫ x : ℝ in Ioc 0 p, x * (max (1-x/p) 0) ^ (p-1)) = p / (p+1) := by
  have hp' : 0 < p := by linarith
  have hp1 : 0 ≤ p-1 := by linarith
  have hcon : Continuous (fun x : ℝ => x * (1-x/p) ^ (p-1)) :=
    continuous_id.mul ((continuous_const.sub (continuous_id.div_const p)).rpow_const
      fun _ => Or.inr hp1)
  calc
    _ = ∫ x : ℝ in Ioc 0 p, x * (1-x/p)^(p-1) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      dsimp only
      rw [max_eq_left (sub_nonneg.mpr ((div_le_one hp').mpr hx.2))]
    _ = _ := by
      rw [← intervalIntegral.integral_of_le hp'.le,
          intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x hx => radial_moment_deriv hp (x:=x) (by
            rw [uIcc_of_le hp'.le] at hx
            exact hx.2)) (hcon.intervalIntegrable _ _)]
      rw [div_self hp'.ne',sub_self,Real.zero_rpow hp'.ne',zero_div,sub_zero,Real.one_rpow]
      ring

/-- The derivative of the square profile is continuous. -/
theorem continuous_k16 : Continuous k16 := (show Differentiable ℝ k16 from
  fun x => (hasDerivAt_k16 x).differentiableAt).continuous

private theorem moment_union16 (hp : 2 ≤ p) :
    Iic (0:ℝ) ∪ Ioc 0 p = Iic p := by
  ext x
  simp only [mem_union,mem_Iic,mem_Ioc]
  grind

private theorem integral_domain16 {f : ℝ → ℝ} (hp : 2 ≤ p) (hc : Continuous f)
    (hs : ∀ x : ℝ, p < x → f x = 0) (hn : IntegrableOn f (Iic 0)) :
    Integrable f := by
  have hs' : Function.support f ⊆ Iic p := by
    intro x hx
    exact le_of_not_gt fun h => hx (hs x h)
  apply (integrableOn_iff_integrable_of_support_subset hs').mp
  rw [← moment_union16 hp,integrableOn_union]
  exact ⟨hn,hc.integrableOn_Ioc⟩

private theorem moment_density16_zero {x : ℝ} (hp : 2 ≤ p) (hx : p < x) :
    (max (1-x/p) 0) ^ (p-1) = 0 := by
  have hp' : 0 < p := by linarith
  have hz : 1-x/p ≤ 0 := sub_nonpos.mpr ((one_le_div hp').mpr hx.le)
  rw [max_eq_right hz,Real.zero_rpow (by linarith : p-1 ≠ 0)]

theorem k16_weighted_integrable (ha : 0 ≤ a) (hp : 2 ≤ p) :
    Integrable (fun x : ℝ => k16 (x-a) * (max (1-x/p) 0)^(p-1)) := by
  have hc : Continuous (fun x : ℝ => max (1-x/p) 0) := by fun_prop
  have hcont : Continuous (fun x : ℝ => k16 (x-a) * (max (1-x/p) 0)^(p-1)) :=
    (continuous_k16.comp (continuous_id.sub continuous_const)).mul
      (hc.rpow_const fun _ => Or.inr (by linarith : 0 ≤ p-1))
  apply integral_domain16 hp hcont
  · intro x hx
    rw [moment_density16_zero hp hx,mul_zero]
  have he := (integrableOn_exp_Iic 0).const_mul (k16 (-a))
  apply Integrable.mono' he hcont.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
  have hk := k16_pos (x-a)
  rw [Real.norm_of_nonneg (by positivity)]
  exact (k16_neg_bound ha (by linarith : 1 ≤ p) hx).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [show x ≤ 0 from hx]))
      (k16_pos _).le)

/-- The signed first moment density for the shifted square-profile derivative. -/
def k16MomentDensity (a p x : ℝ) : ℝ :=
  x * k16 (x-a) * (max (1-x/p) 0)^(p-1)

theorem continuous_k16MomentDensity (a : ℝ) (hp : 2 ≤ p) :
    Continuous (k16MomentDensity a p) := by
  have hc : Continuous (fun x : ℝ => max (1-x/p) 0) := by fun_prop
  exact (continuous_id.mul (continuous_k16.comp (continuous_id.sub continuous_const))).mul
    (hc.rpow_const fun _ => Or.inr (by linarith : 0 ≤ p-1))

theorem k16MomentDensity_neg {x : ℝ} (ha : 0 ≤ a) (hp : 2 ≤ p) (hx : x ≤ 0) :
    k16 (-a) * (x * exp (5*x/4)) ≤ k16MomentDensity a p x ∧ k16MomentDensity a p x ≤ 0 := by
  unfold k16MomentDensity
  constructor
  · have hm := mul_le_mul_of_nonpos_left
      (k16_neg_bound ha (by linarith : 1 ≤ p) hx) hx
    linarith only [hm]
  · exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hx (k16_pos _).le) (by positivity)

theorem k16MomentDensity_pos {x : ℝ} (hx : 0 ≤ x) (a p : ℝ) :
    k16 (-a) * (x * (max (1-x/p) 0)^(p-1)) ≤ k16MomentDensity a p x := by
  unfold k16MomentDensity
  have hk := monotone_k16 (show -a ≤ x-a by linarith)
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hx)
    (show 0 ≤ (max (1-x/p) 0)^(p-1) by positivity)]

theorem k16MomentDensity_integrable_neg (ha : 0 ≤ a) (hp : 2 ≤ p) :
    IntegrableOn (k16MomentDensity a p) (Iic 0) := by
  apply Integrable.mono (k16_tail_moment_exp_integrable.const_mul (k16 (-a)))
    (continuous_k16MomentDensity a hp).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
  obtain ⟨h,h'⟩ := k16MomentDensity_neg ha hp hx
  rw [Real.norm_of_nonpos h',Real.norm_of_nonpos (h.trans h')]
  exact neg_le_neg h

theorem k16_first_moment_integrable (ha : 0 ≤ a) (hp : 2 ≤ p) :
    Integrable (fun x : ℝ => x * k16 (x-a) * (max (1-x/p) 0)^(p-1)) := by
  apply integral_domain16 hp (continuous_k16MomentDensity a hp)
    _ (k16MomentDensity_integrable_neg ha hp)
  intro x hx
  rw [k16MomentDensity,moment_density16_zero hp hx,mul_zero]

theorem k16_weighted_eq (hp : 2 ≤ p) (a x : ℝ) :
    k16 (x-a) * (max (1-x/p) 0)^p =
      k16 (x-a) * (max (1-x/p) 0)^(p-1) -
        x * k16 (x-a) * (max (1-x/p) 0)^(p-1) / p := by
  have hp' : 0 < p := by linarith
  have hmul := Real.rpow_add_one' (le_max_right (1-x/p) 0)
    (y := p-1) (by linarith)
  rw [sub_add_cancel] at hmul
  rw [hmul]
  rcases le_or_gt x p with h|h
  · rw [max_eq_left (sub_nonneg.mpr ((div_le_one hp').mpr h))]
    ring
  · rw [moment_density16_zero hp h]
    ring

theorem k16_weighted_integrable_p (ha : 0 ≤ a) (hp : 2 ≤ p) :
    Integrable (fun x : ℝ => k16 (x-a) * (max (1-x/p) 0)^p) := by
  simp_rw [k16_weighted_eq hp]
  exact (k16_weighted_integrable ha hp).sub ((k16_first_moment_integrable ha hp).div_const p)

theorem k16_first_moment_lower (ha : 0 ≤ a) (hp : 2 ≤ p) :
    k16 (-a) * (p/(p+1) - 16/25) ≤
      ∫ x : ℝ, x * k16 (x-a) * (max (1-x/p) 0)^(p-1) := by
  have hn := k16MomentDensity_integrable_neg ha hp
  have hplus : IntegrableOn (k16MomentDensity a p) (Ioc 0 p) :=
    (continuous_k16MomentDensity a hp).integrableOn_Ioc
  have h1 := setIntegral_mono_on (k16_tail_moment_exp_integrable.const_mul (k16 (-a))) hn
    measurableSet_Iic (fun x hx => (k16MomentDensity_neg ha hp hx).1)
  rw [integral_const_mul,k16_tail_moment_exp] at h1
  have hc : Continuous (fun x : ℝ => max (1-x/p) 0) := by fun_prop
  have hw : Continuous (fun x : ℝ => x * (max (1-x/p) 0)^(p-1)) :=
    continuous_id.mul (hc.rpow_const fun _ => Or.inr (by linarith : 0 ≤ p-1))
  have h2 := setIntegral_mono_on (hw.integrableOn_Ioc.const_mul (k16 (-a))) hplus
    measurableSet_Ioc (fun x hx => k16MomentDensity_pos hx.1.le a p)
  rw [integral_const_mul,radial_weight16_first_moment hp] at h2
  have hs : ∀ x ∉ Iic p, k16MomentDensity a p x = 0 := by
    intro x hx
    rw [k16MomentDensity,moment_density16_zero hp (lt_of_not_ge hx),mul_zero]
  have hdis : Disjoint (Iic (0:ℝ)) (Ioc 0 p) :=
    Set.disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx
  change _ ≤ ∫ x : ℝ, k16MomentDensity a p x
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs,← moment_union16 hp,
    setIntegral_union hdis measurableSet_Ioc hn hplus]
  linarith only [h1,h2]

theorem k16_first_moment_nonneg (ha : 0 ≤ a) (hp : 2 ≤ p) :
    0 ≤ ∫ x : ℝ, x * k16 (x-a) * (max (1-x/p) 0)^(p-1) := by
  have hratio : 16/25 ≤ p/(p+1) := by
    rw [le_div_iff₀ (by linarith : 0 < p+1)]
    linarith
  exact (mul_nonneg (k16_pos _).le (sub_nonneg.mpr hratio)).trans (k16_first_moment_lower ha hp)

/-- Replacing power p-1 by p can only decrease the integrated derivative. -/
theorem k16_weighted_integral_le (ha : 0 ≤ a) (hp : 2 ≤ p) :
    (∫ x : ℝ, k16 (x-a) * (max (1-x/p) 0)^p) ≤
      ∫ x : ℝ, k16 (x-a) * (max (1-x/p) 0)^(p-1) := by
  simp_rw [k16_weighted_eq hp]
  rw [integral_sub (k16_weighted_integrable ha hp)
      ((k16_first_moment_integrable ha hp).div_const p),integral_div]
  exact sub_le_self _ (div_nonneg (k16_first_moment_nonneg ha hp) (by linarith))

end HighDimPolya.Quantitative
end
end
