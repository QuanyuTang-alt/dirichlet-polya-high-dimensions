/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.Envelope
import Mathlib.Tactic

/-! # Exponentially small exceptional sets for the common envelope

Comparison with the product Gaussian costs a factor of order d. For
the selected block of size ⌈(log d)²⌉ this cost is absorbed by the
exponential decay of the probability of missing a fixed interval.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Real Set Filter
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

variable {d L : ℕ} {e : Fin L → Fin d}

def bad16 (e : Fin L → Fin d) := {ξ : Ambient d | ∀ i, ξ (e i) ∉ Icc (1/8:ℝ) 1}
def large16 (e : Fin L → Fin d) := {ξ : Ambient d | ∃ i, (L:ℝ) < |ξ (e i)|}

theorem bad16_measurable (e : Fin L → Fin d) : MeasurableSet (bad16 e) := by
  unfold bad16
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_Icc.preimage (show Continuous fun ξ : Ambient d => ξ (e i) by fun_prop).measurable).compl

theorem large16_measurable (e : Fin L → Fin d) : MeasurableSet (large16 e) := by
  unfold large16
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun i =>
    isOpen_lt continuous_const (show Continuous fun ξ : Ambient d => |ξ (e i)| by fun_prop)
      |>.measurableSet

private theorem radialDensity_gaussian {p : ℝ} (hp : 2 ≤ p) :
    (∫ s, radialDensity p s * exp (-s)) ≤ exp 1 * p := by
  have hp' : 0 < p := by linarith
  have ha : -p⁻¹ < 0 := by simp [hp']
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (-p)) (by
    intro s hs
    rw [radialDensity,ite_eq_right (show ¬ -p < s from hs),zero_mul])]
  calc
    _ ≤ ∫ s in Ioi (-p), exp (-p⁻¹ * s) := by
      refine integral_mono_of_nonneg ?_ (integrableOn_exp_mul_Ioi ha _) ?_
      · exact ae_of_all _ fun s => mul_nonneg (radialDensity_bounds hp s).1 (exp_pos _).le
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hb : 0 < 1 + s/p := by
        have ht : -1 < s / p := (lt_div_iff₀ hp').2 (by linarith [show -p < s from hs])
        linarith
      rw [radialDensity,ite_eq_left (show -p < s from hs),rpow_def_of_pos hb,← exp_add, exp_le_exp]
      have hlog : log (1+s/p) ≤ s/p := by linarith [log_le_sub_one_of_pos hb]
      have ht := mul_le_mul_of_nonneg_right hlog (show 0 ≤ p-1 by linarith)
      linarith only [ht,div_mul_cancel₀ s hp'.ne',show s/p = p⁻¹*s by ring]
    _ = _ := by
      rw [integral_exp_mul_Ioi ha,neg_mul_neg,inv_mul_cancel₀ hp'.ne']
      field_simp

theorem gaussian_mass_le (hd : 4 ≤ d) :
    (∫ ξ, exp ((d:ℝ)/2) * exp (-1 * ‖ξ‖^2) ∂angularFrequencyMeasure d) ≤
      radialWeylDensity d * (exp 1 * ((d:ℝ)/2)) := by
  have hp : 2 ≤ (d:ℝ)/2 := by linarith [show (4:ℝ) ≤ d by exact_mod_cast hd]
  have hr := angular_integral_radialDensity (by omega : 0 < d) (fun s => exp (-s))
  simp only [neg_sub] at hr
  simp only [sub_eq_add_neg,exp_add] at hr
  simp only [neg_one_mul]
  rw [hr]
  exact mul_le_mul_of_nonneg_left (radialDensity_gaussian hp) (radialWeylDensity_pos (by omega)).le


def coordGaussian16 (t : ℝ) := exp (-1 * t^2)
def goodRange16 := Icc (1/8:ℝ) 1
def missFactor16 := (∫ t in goodRange16ᶜ, coordGaussian16 t) / ∫ t, coordGaussian16 t

private theorem coordGaussian16_pos (t : ℝ) : 0 < coordGaussian16 t := exp_pos _

private theorem coordGaussian16_mass : 0 < ∫ t, coordGaussian16 t := by
  exact (integral_pos_iff_support_of_nonneg (fun t => (coordGaussian16_pos t).le)
    (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1))).mpr
      (by simp [Function.support,coordGaussian16,Real.exp_ne_zero])

private theorem missFactor16_bounds : 0 ≤ missFactor16 ∧ missFactor16 < 1 := by
  have hi : Integrable coordGaussian16 := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)
  have hpos : 0 < ∫ t in goodRange16, coordGaussian16 t := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun t => (coordGaussian16_pos t).le) hi.integrableOn).mpr
    refine lt_of_lt_of_le ?_ (measure_mono (s := goodRange16) ?_)
    · rw [goodRange16,Real.volume_Icc]
      exact ENNReal.ofReal_pos.mpr (by norm_num)
    · exact fun t ht => ⟨(coordGaussian16_pos t).ne',ht⟩
  unfold missFactor16
  refine ⟨div_nonneg (integral_nonneg fun t => (coordGaussian16_pos t).le) coordGaussian16_mass.le,
    (div_lt_one coordGaussian16_mass).mpr ?_⟩
  have hh := integral_add_compl (show MeasurableSet goodRange16 from measurableSet_Icc) hi
  linarith

private theorem gaussian_product (ξ : Ambient d) :
    exp (-1 * ‖ξ‖^2) = ∏ j, coordGaussian16 (ξ j) := by
  unfold coordGaussian16
  rw [PiLp.norm_sq_eq_of_L2,Finset.mul_sum,Real.exp_sum]
  simp [Real.norm_eq_abs]

private def coordFilter (e : Fin L → Fin d) (j : Fin d) : ℝ → ℝ :=
  if j ∈ Finset.univ.image e then goodRange16ᶜ.indicator coordGaussian16 else coordGaussian16

private theorem gaussian_missing (e : Fin L → Fin d) (ξ : Ambient d) :
    (bad16 e).indicator (fun z => exp (-1 * ‖z‖^2)) ξ =
      ∏ j, coordFilter e j (ξ j) := by
  classical
  by_cases h : ξ ∈ bad16 e
  · rw [indicator_of_mem h,gaussian_product]
    apply Finset.prod_congr rfl
    intro j _
    unfold coordFilter
    split_ifs with hj
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
      exact (indicator_of_mem (show ξ (e i) ∈ goodRange16ᶜ from h i) coordGaussian16).symm
    · rfl
  · rw [indicator_of_notMem h]
    symm
    change ¬ ∀ i, ξ (e i) ∉ goodRange16 at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ (e i))
    rw [coordFilter,ite_eq_left (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
      indicator_of_notMem (show ξ (e i) ∉ goodRange16ᶜ from fun hn => hn hi)]

private theorem angular_product16 (f : Fin d → ℝ → ℝ) :
    (∫ ξ : Ambient d, ∏ j, f j (ξ j) ∂angularFrequencyMeasure d) =
      (ENNReal.ofReal (((2 * π : ℝ) ^ d)⁻¹)).toReal * ∏ j, ∫ x, f j x := by
  rw [angularFrequencyMeasure, integral_smul_measure,smul_eq_mul,
    ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  congr 1
  exact integral_fintype_prod_volume_eq_prod f

private theorem gaussian_bad16 (he : Function.Injective e) :
    (∫ ξ in bad16 e, exp (-1 * ‖ξ‖^2) ∂angularFrequencyMeasure d) =
      missFactor16 ^ L * ∫ ξ, exp (-1 * ‖ξ‖^2) ∂angularFrequencyMeasure d := by
  have hh (j : Fin d) : (∫ x, coordFilter e j x) =
      (if j ∈ Finset.univ.image e then missFactor16 else 1) * ∫ x, coordGaussian16 x := by
    unfold coordFilter
    split_ifs
    · rw [integral_indicator (show MeasurableSet goodRange16ᶜ from measurableSet_Icc.compl),
        missFactor16,div_mul_cancel₀ _ coordGaussian16_mass.ne']
    · rw [one_mul]
  rw [← integral_indicator (bad16_measurable e)]
  simp_rw [gaussian_missing,gaussian_product]
  rw [angular_product16,angular_product16 (fun _ => coordGaussian16)]
  simp_rw [hh]
  rw [Finset.prod_mul_distrib,← Finset.prod_filter,
    show Finset.univ.filter (fun j => j ∈ Finset.univ.image e) = Finset.univ.image e by ext; simp,
    Finset.prod_const,Finset.card_image_of_injective _ he,Finset.card_univ,Fintype.card_fin]
  ring


/-- Exponential decay for a miss of the selected block. -/
def badRate16 : ℝ := (1 - missFactor16) / 4

theorem badRate16_pos : 0 < badRate16 := by
  unfold badRate16
  linarith [missFactor16_bounds.2]

theorem badRate16_le : badRate16 ≤ 1/4 := by
  unfold badRate16
  linarith [missFactor16_bounds.1]

theorem badRate16_budget :
    ∀ᶠ d : ℕ in atTop, log d ≤ badRate16 * retainedDim d := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1 / badRate16))] with d h
  have h' : 1 / badRate16 ≤ log d := h
  have hpos := badRate16_pos
  have hx : 0 ≤ log d := le_trans (by positivity) h'
  have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ hpos).mp h') hx
  have hu := mul_le_mul_of_nonneg_left (Nat.le_ceil ((log d)^2)) hpos.le
  unfold retainedDim
  linarith only [hm,hu]

theorem weight16_bad (hd : 4 ≤ d) (he : Function.Injective e)
    (hL : log d ≤ badRate16 * L) :
    (∫ ξ in bad16 e, frequencyWeight16 d ξ ∂angularFrequencyMeasure d) ≤
      exp 1 * exp (-2 * badRate16 * L) * radialWeylDensity d := by
  have hdim : 0 < d := by omega
  have hp : 0 < (d:ℝ) := by positivity
  have hw := (radialWeylDensity_pos hdim).le
  have hm : missFactor16 ^ L ≤ exp (-4*badRate16*L) := by
    rw [show -4 * badRate16 * L = (L:ℝ) * (missFactor16 - 1) by unfold badRate16; ring,
      Real.exp_natCast_mul]
    apply pow_le_pow_left₀ missFactor16_bounds.1
    linarith only [Real.add_one_le_exp (missFactor16 - 1)]
  have hu : missFactor16 ^ L * ((d:ℝ)/2) ≤ exp (-2 * badRate16 * L) := by
    calc
      _ ≤ exp (-4 * badRate16 * L) * exp (log d) := by
        rw [Real.exp_log hp]
        exact mul_le_mul hm (by linarith) (by positivity) (exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add,exp_le_exp]
        linarith only [hL,mul_nonneg badRate16_pos.le (Nat.cast_nonneg L : 0 ≤ (L:ℝ))]
  have hi := (integrable_gaussian_norm d (by norm_num : (0:ℝ) < 1)).const_mul (exp ((d:ℝ)/2))
  calc
    _ ≤ ∫ ξ in bad16 e, exp ((d:ℝ)/2) * exp (-1*‖ξ‖^2) ∂angularFrequencyMeasure d :=
      integral_mono (integrable_frequencyWeight16 d).integrableOn hi.integrableOn
        (frequencyWeight16_gaussian d)
    _ = missFactor16 ^ L * (∫ ξ, exp ((d:ℝ)/2) * exp (-1*‖ξ‖^2) ∂angularFrequencyMeasure d) := by
      rw [integral_const_mul,gaussian_bad16 he,integral_const_mul]
      ring
    _ ≤ missFactor16 ^ L * (radialWeylDensity d * (exp 1 * ((d:ℝ)/2))) :=
      mul_le_mul_of_nonneg_left (gaussian_mass_le hd) (pow_nonneg missFactor16_bounds.1 _)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hu (mul_nonneg (exp_pos 1).le hw)]

theorem weight16_coord_exp (hd : 16 ≤ d) {a : ℝ} (ha : 0 ≤ a) (j : Fin d) :
    Integrable (fun ξ => frequencyWeight16 d ξ * exp (a * |ξ j|)) (angularFrequencyMeasure d) ∧
      (∫ ξ, frequencyWeight16 d ξ * exp (a * |ξ j|) ∂angularFrequencyMeasure d) ≤
        directionMoment16 a * radialWeylDensity d := by
  have hn : ‖EuclideanSpace.single j (1:ℝ)‖ = 1 :=
    EuclideanSpace.orthonormal_single.norm_eq_one j
  simpa only [EuclideanSpace.inner_single_right,RCLike.conj_to_real,one_mul,mul_one] using
    directed_weight16_moment hd ha hn


theorem weight16_large (hd : 16 ≤ d) (e : Fin L → Fin d) :
    (∫ ξ in large16 e, frequencyWeight16 d ξ ∂angularFrequencyMeasure d) ≤
      2 * directionMoment16 1 * exp (-2 * badRate16 * L) * radialWeylDensity d := by
  let f (i : Fin L) (ξ : Ambient d) := frequencyWeight16 d ξ * exp (1 * |ξ (e i)|)
  have hi (i : Fin L) : Integrable (f i) (angularFrequencyMeasure d) :=
    (weight16_coord_exp hd (by norm_num : (0:ℝ) ≤ 1) (e i)).1
  have hn (i : Fin L) (ξ : Ambient d) : 0 ≤ f i ξ :=
    mul_nonneg (frequencyWeight16_pos _ _).le (exp_pos _).le
  have hs : Integrable (fun ξ => ∑ i, f i ξ) (angularFrequencyMeasure d) :=
    integrable_finsetSum _ fun i _ => hi i
  have hw : 0 ≤ radialWeylDensity d := (radialWeylDensity_pos (by omega)).le
  have hl : exp (-(L:ℝ)) * L ≤ 2 * exp (-2 * badRate16 * L) := by
    calc
      _ ≤ exp (-(L:ℝ)) * (2 * exp ((L:ℝ)/2)) := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        linarith only [Real.add_one_le_exp ((L:ℝ)/2)]
      _ = 2 * exp (-(L:ℝ) + L/2) := by rw [exp_add]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [exp_le_exp]
        linarith only [mul_le_mul_of_nonneg_right badRate16_le (Nat.cast_nonneg L : 0 ≤ (L:ℝ))]
  rw [← integral_indicator (large16_measurable e)]
  calc
    _ ≤ ∫ ξ, exp (-(L:ℝ)) * (∑ i, f i ξ) ∂angularFrequencyMeasure d := by
      refine integral_mono ((integrable_frequencyWeight16 d).indicator (large16_measurable e))
        (hs.const_mul _) fun ξ => ?_
      by_cases hξ : ξ ∈ large16 e
      · rw [indicator_of_mem hξ]
        obtain ⟨i,hi'⟩ := hξ
        refine le_trans ?_ (mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ => hn j ξ) (Finset.mem_univ i)) (exp_pos _).le)
        unfold f
        rw [one_mul,mul_left_comm,← exp_add]
        exact le_mul_of_one_le_right (frequencyWeight16_pos _ _).le
          (Real.one_le_exp_iff.mpr (by linarith))
      · rw [indicator_of_notMem hξ]
        exact mul_nonneg (exp_pos _).le (Finset.sum_nonneg fun i _ => hn i ξ)
    _ ≤ exp (-(L:ℝ)) * ((L:ℝ) * (directionMoment16 1 * radialWeylDensity d)) := by
      rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      exact (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        (weight16_coord_exp hd (by norm_num : (0:ℝ) ≤ 1) (e i)).2).trans_eq (by simp)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg (directionMoment16_nonneg 1) hw)]

end HighDimPolya.Quantitative
end
end
