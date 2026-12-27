/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.EnvelopeTail
public import HighDimPolya.Quantitative.Parameter
import Mathlib.Tactic

/-! # Uniform moments of the trial envelope

Jensen's inequality reduces both coordinate averages to single
coordinates. Squaring the exponential tilt gives the same uniform
control and permits restriction to the two exceptional regions.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Real Filter
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

variable {d L : ℕ} {e : Fin L → Fin d} {v : Ambient d} {a : ℝ}

theorem continuous_coordinateAverage16 (e : Fin L → Fin d) :
    Continuous (coordinateAverage16 e) := by
  unfold coordinateAverage16
  fun_prop

theorem shifted_profile_le_envelope16 {t x : ℝ} (hd : trialStart ≤ d)
    (ht : |t| ≤ 8 * log (scale d)) (hx : 0 ≤ x) (he : Function.Injective e)
    {u : Fin d → ℝ} (hu : ∀ j, u j ∈ Icc 0 1) (ξ : Ambient d) :
    scale d * profile16 (t - timeFactor d t *
      (‖ξ+frameShift16 e u‖^2 - (d:ℝ)/2 + x * trialTheta (‖ξ‖^2/d))) ≤
      envelope16 (coordinateAverage16 e) ξ :=
  envelope16_profile hd ht hx ξ (frameShift16_inner_abs he hu ξ)

private def meanTilt (e : Fin L → Fin d) (ξ : Ambient d) :=
  (∑ i, frequencyWeight16 d ξ * exp (10 * |ξ (e i)|)) / L

private theorem meanTilt_bounds (hd : 16 ≤ d) (hL : 0 < L) (e : Fin L → Fin d) :
    Integrable (meanTilt e) (angularFrequencyMeasure d) ∧
    (∫ ξ, meanTilt e ξ ∂angularFrequencyMeasure d) ≤
      directionMoment16 10 * radialWeylDensity d := by
  have hi (i : Fin L) := (weight16_coord_exp hd (by norm_num : (0:ℝ) ≤ 10) (e i)).1
  refine ⟨(integrable_finsetSum _ fun i _ => hi i).div_const _,?_⟩
  unfold meanTilt
  rw [integral_div,integral_finsetSum _ (fun i _ => hi i),div_le_iff₀ (by positivity : (0:ℝ) < L)]
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (weight16_coord_exp hd (by norm_num : (0:ℝ) ≤ 10) (e i)).2).trans_eq (by simp [mul_comm])

private theorem meanTilt_jensen (hL : 0 < L) (e : Fin L → Fin d) (ξ : Ambient d) :
    frequencyWeight16 d ξ * exp (10 * ((∑ i, |ξ (e i)|) / L)) ≤ meanTilt e ξ := by
  have hp : 0 < (L:ℝ) := by positivity
  have h := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun _ : Fin L => (L:ℝ)⁻¹)
    (p := fun i => 10 * |ξ (e i)|) (by intros; positivity) (by simp [hp.ne'])
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul,← Finset.mul_sum] at h
  rw [show (L:ℝ)⁻¹ * (10 * ∑ i, |ξ (e i)|) =
    10 * ((∑ i, |ξ (e i)|)/L) by ring] at h
  refine (mul_le_mul_of_nonneg_left h (frequencyWeight16_pos d ξ).le).trans_eq ?_
  unfold meanTilt
  rw [← Finset.mul_sum]
  ring

private def momentMajorant (e : Fin L → Fin d) (v ξ : Ambient d) :=
  meanTilt e ξ + meanTilt (id : Fin d → Fin d) ξ +
    frequencyWeight16 d ξ * exp (10 * |⟪ξ,v⟫_ℝ|)

private theorem momentMajorant_bounds (hd : 16 ≤ d) (hL : 0 < L)
    (e : Fin L → Fin d) (hv : ‖v‖ = 1) :
    Integrable (momentMajorant e v) (angularFrequencyMeasure d) ∧
    (∫ ξ, momentMajorant e v ξ ∂angularFrequencyMeasure d) ≤
      3 * directionMoment16 10 * radialWeylDensity d := by
  obtain ⟨hi,h₁⟩ := meanTilt_bounds hd hL e
  obtain ⟨hj,h₂⟩ := meanTilt_bounds hd (by omega : 0 < d) id
  obtain ⟨hk,h₃⟩ := directed_weight16_moment hd (by norm_num : (0:ℝ) ≤ 10) hv
  refine ⟨(hi.add hj).add hk,?_⟩
  unfold momentMajorant
  have hij : Integrable (fun ξ => meanTilt e ξ + meanTilt id ξ) (angularFrequencyMeasure d) := hi.add hj
  rw [integral_add hij hk, integral_add hi hj]
  linarith only [h₁,h₂,h₃]


private theorem scalar_three_exp {a b c u : ℝ} (hu : u ≤ 4*a + 4*b + 2*c) :
    exp u ≤ exp (10*a) + exp (10*b) + exp (10*c) := by
  rcases le_total a b with h | h
  · rcases le_total b c with h' | h'
    · exact (exp_le_exp.mpr (by linarith : u ≤ 10*c)).trans
        (le_add_of_nonneg_left (by positivity))
    · linarith only [exp_le_exp.mpr (by linarith : u ≤ 10*b),exp_pos (10*a),exp_pos (10*c)]
  · rcases le_total a c with h' | h'
    · exact (exp_le_exp.mpr (by linarith : u ≤ 10*c)).trans
        (le_add_of_nonneg_left (by positivity))
    · linarith only [exp_le_exp.mpr (by linarith : u ≤ 10*a),exp_pos (10*b),exp_pos (10*c)]

private theorem tilt_majorant (hd : 0 < d) (hL : 0 < L)
    (e : Fin L → Fin d) (v ξ : Ambient d) {u : ℝ}
    (hu : u ≤ 2 * (2 * coordinateAverage16 e ξ + |⟪ξ,v⟫_ℝ|)) :
    frequencyWeight16 d ξ * exp u ≤ momentMajorant e v ξ := by
  have he := scalar_three_exp (a := (∑ i, |ξ (e i)|)/L) (b := (∑ j, |ξ j|)/d)
    (c := |⟪ξ,v⟫_ℝ|) (by unfold coordinateAverage16 at hu; linarith : u ≤ _)
  apply (mul_le_mul_of_nonneg_left he (frequencyWeight16_pos d ξ).le).trans
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add (meanTilt_jensen hL e ξ) (meanTilt_jensen hd id ξ)) le_rfl

/-- The weighted integrand of the directional moment estimate. -/
def envelopeMoment16 (e : Fin L → Fin d) (j N : ℕ) (v ξ : Ambient d) :=
  envelope16 (coordinateAverage16 e) ξ ^ j * (1 + |⟪ξ,v⟫_ℝ|^N)

theorem envelopeMoment16_nonneg (hd : 0 < d) (e : Fin L → Fin d) (j N : ℕ)
    (v ξ : Ambient d) : 0 ≤ envelopeMoment16 e j N v ξ :=
  mul_nonneg (pow_nonneg (envelope16_pos hd _ _).le _) (by positivity)

private theorem moment_le_tilt (e : Fin L → Fin d) {j : ℕ} (hj : j = 1 ∨ j = 2)
    (N : ℕ) (v ξ : Ambient d) :
    envelopeMoment16 e j N v ξ ≤ (scale d ^ (11*j) * (1 + (N.factorial:ℝ))) *
      (frequencyWeight16 d ξ * exp (2 * coordinateAverage16 e ξ + |⟪ξ,v⟫_ℝ|)) := by
  have h := (div_le_iff₀ (show 0 < (N.factorial:ℝ) by positivity)).mp
    (Real.pow_div_factorial_le_exp _ (abs_nonneg ⟪ξ,v⟫_ℝ) N)
  have hp : 1 + |⟪ξ,v⟫_ℝ|^N ≤ (1 + (N.factorial:ℝ)) * exp |⟪ξ,v⟫_ℝ| := by
    linarith only [h, Real.one_le_exp_iff.mpr (abs_nonneg ⟪ξ,v⟫_ℝ)]
  unfold envelopeMoment16
  refine (mul_le_mul (envelope16_power _ (coordinateAverage16_nonneg e) hj ξ) hp
    (by positivity) (mul_nonneg (by unfold scale; positivity)
      (mul_nonneg (frequencyWeight16_pos _ _).le (exp_pos _).le))).trans_eq ?_
  rw [exp_add]
  ring


/-- The uniform bound on both powers of the envelope, with arbitrary fixed
directional moments. -/
theorem envelope16_moment (hd : 16 ≤ d) (hL : 0 < L) (e : Fin L → Fin d)
    {j : ℕ} (hj : j = 1 ∨ j = 2) (N : ℕ) (hv : ‖v‖ = 1) :
    Integrable (envelopeMoment16 e j N v) (angularFrequencyMeasure d) ∧
    (∫ ξ, envelopeMoment16 e j N v ξ ∂angularFrequencyMeasure d) ≤
      ((1 + (N.factorial:ℝ)) * (3 * directionMoment16 10)) *
        scale d ^ (11*j) * radialWeylDensity d := by
  let C := scale d ^ (11*j) * (1 + (N.factorial:ℝ))
  have hC : 0 ≤ C := by unfold C scale; positivity
  have hd' : 0 < d := by omega
  have hmaj (ξ : Ambient d) : envelopeMoment16 e j N v ξ ≤ C * momentMajorant e v ξ :=
    (moment_le_tilt e hj N v ξ).trans (mul_le_mul_of_nonneg_left
      (tilt_majorant hd' hL e v ξ (u := 2 * coordinateAverage16 e ξ + |⟪ξ,v⟫_ℝ|) (by linarith [coordinateAverage16_nonneg e ξ, abs_nonneg (⟪ξ,v⟫_ℝ)])) hC)
  obtain ⟨hi,hb⟩ := momentMajorant_bounds hd hL e hv
  have hc : Continuous (envelopeMoment16 e j N v) := by
    have h := continuous_envelope16 (continuous_coordinateAverage16 e)
    unfold envelopeMoment16
    fun_prop
  have hI : Integrable (envelopeMoment16 e j N v) (angularFrequencyMeasure d) := by
    apply (hi.const_mul C).mono' hc.aestronglyMeasurable
    filter_upwards with ξ
    rw [Real.norm_of_nonneg (envelopeMoment16_nonneg hd' _ _ _ _ _)]
    exact hmaj ξ
  refine ⟨hI,(integral_mono hI (hi.const_mul C) hmaj).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hb hC).trans_eq (by unfold C; ring)

private theorem restricted_tilt (hd : 0 < d) (hL : 0 < L) (e : Fin L → Fin d)
    (v ξ : Ambient d) (b : ℝ) :
    frequencyWeight16 d ξ * exp (2 * coordinateAverage16 e ξ + |⟪ξ,v⟫_ℝ|) ≤
      exp (-b) * momentMajorant e v ξ + exp b * frequencyWeight16 d ξ := by
  let z := 2 * coordinateAverage16 e ξ + |⟪ξ,v⟫_ℝ|
  have h := tilt_majorant hd hL e v ξ (u := 2 * z) le_rfl
  have hw := (frequencyWeight16_pos d ξ).le
  rcases le_total b z with h' | h'
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (exp_pos _).le hw)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (exp_pos _).le)
    rw [mul_left_comm,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by change z ≤ _; linarith)) hw
  · apply le_add_of_nonneg_of_le
      (mul_nonneg (exp_pos _).le ((mul_nonneg hw (exp_pos _).le).trans h))
    rw [mul_comm (exp b)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr h') hw

theorem envelope16_moment_restrict (hd : 16 ≤ d) (hL : 0 < L) (e : Fin L → Fin d)
    {j : ℕ} (hj : j = 1 ∨ j = 2) (N : ℕ) (hv : ‖v‖ = 1)
    {s : Set (Ambient d)} {A : ℝ}
    (hs : (∫ ξ in s, frequencyWeight16 d ξ ∂angularFrequencyMeasure d) ≤
      A * exp (-2 * badRate16 * L) * radialWeylDensity d) :
    (∫ ξ in s, envelopeMoment16 e j N v ξ ∂angularFrequencyMeasure d) ≤
      ((1 + (N.factorial:ℝ)) * (3 * directionMoment16 10 + A)) *
        scale d ^ (11*j) * exp (-badRate16 * L) * radialWeylDensity d := by
  let C := scale d ^ (11*j) * (1 + (N.factorial:ℝ))
  let b := badRate16 * L
  have hC : 0 ≤ C := by unfold C scale; positivity
  have hd' : 0 < d := by omega
  obtain ⟨hi,hb⟩ := momentMajorant_bounds hd hL e hv
  have hj' : IntegrableOn (momentMajorant e v) s (angularFrequencyMeasure d) := hi.integrableOn
  have hI := (envelope16_moment hd hL e hj N hv).1
  have hw : IntegrableOn (frequencyWeight16 d) s (angularFrequencyMeasure d) :=
    (integrable_frequencyWeight16 d).integrableOn
  have hpos : 0 ≤ᵐ[angularFrequencyMeasure d] momentMajorant e v := by
    filter_upwards with ξ
    exact (mul_nonneg (frequencyWeight16_pos d ξ).le (exp_pos _).le).trans
      (tilt_majorant hd' hL e v ξ le_rfl)
  have hm : (∫ ξ in s, momentMajorant e v ξ ∂angularFrequencyMeasure d) ≤
      3 * directionMoment16 10 * radialWeylDensity d :=
    (setIntegral_le_integral hi hpos).trans hb
  calc
    _ ≤ ∫ ξ in s, C * (exp (-b) * momentMajorant e v ξ + exp b * frequencyWeight16 d ξ)
        ∂angularFrequencyMeasure d :=
      integral_mono hI.integrableOn
        (((Integrable.const_mul hj' (exp (-b))).add (Integrable.const_mul hw (exp b))).const_mul C)
        (fun ξ => (moment_le_tilt e hj N v ξ).trans
          (mul_le_mul_of_nonneg_left (restricted_tilt hd' hL e v ξ b) hC))
    _ ≤ C * (exp (-b) * (3 * directionMoment16 10 * radialWeylDensity d) +
        exp b * (A * exp (-2 * badRate16 * L) * radialWeylDensity d)) := by
      rw [integral_const_mul,integral_add (Integrable.const_mul hj' _) (Integrable.const_mul hw _),
        integral_const_mul,integral_const_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hm (exp_pos _).le)
        (mul_le_mul_of_nonneg_left hs (exp_pos _).le)) hC
    _ = _ := by
      rw [show -2 * badRate16 * L = -b + -b by unfold b; ring,
        exp_add,show -badRate16 * L = -b by unfold b; ring]
      have he : exp b * exp (-b) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
      unfold C
      linear_combination (scale d ^ (11*j) * (1 + (N.factorial:ℝ)) * A *
        exp (-b) * radialWeylDensity d) * he


theorem envelope16_bad_moment (hd : 16 ≤ d) (he : Function.Injective e)
    (hL : 0 < L) (hbudget : log d ≤ badRate16 * L) {j : ℕ}
    (hj : j = 1 ∨ j = 2) (N : ℕ) (hv : ‖v‖ = 1) :
    (∫ ξ in bad16 e, envelopeMoment16 e j N v ξ ∂angularFrequencyMeasure d) ≤
      ((1 + (N.factorial:ℝ)) * (3 * directionMoment16 10 + exp 1)) *
        scale d ^ (11*j) * exp (-badRate16 * L) * radialWeylDensity d :=
  envelope16_moment_restrict hd hL e hj N hv (weight16_bad (by omega) he hbudget)

theorem envelope16_large_moment (hd : 16 ≤ d) (e : Fin L → Fin d) (hL : 0 < L)
    {j : ℕ} (hj : j = 1 ∨ j = 2) (N : ℕ) (hv : ‖v‖ = 1) :
    (∫ ξ in large16 e, envelopeMoment16 e j N v ξ ∂angularFrequencyMeasure d) ≤
      ((1 + (N.factorial:ℝ)) * (3 * directionMoment16 10 + 2 * directionMoment16 1)) *
        scale d ^ (11*j) * exp (-badRate16 * L) * radialWeylDensity d :=
  envelope16_moment_restrict hd hL e hj N hv (weight16_large hd e)

theorem envelope16_parameters :
    ∀ᶠ d : ℕ in atTop, 16 ≤ d ∧ 0 < retainedDim d ∧ log d ≤ badRate16 * retainedDim d := by
  filter_upwards [eventually_ge_atTop 16,badRate16_budget] with d hd hb
  have hp : 0 < log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  exact ⟨hd,Nat.ceil_pos.mpr (by positivity),hb⟩

end HighDimPolya.Quantitative
end
end
