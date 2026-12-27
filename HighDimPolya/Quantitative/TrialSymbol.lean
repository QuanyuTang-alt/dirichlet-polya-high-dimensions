/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.Multiplier
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-! # The trial symbol and the cutoff regions

The inner cutoff is paid for by applying the profile tangent inequality
twice, at arguments separated by d/16. Outside the large ball the tangent
is nonpositive. Both modifications preserve the relevant level sets.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped ContDiff
set_option maxHeartbeats 1000000

/-- Outer cutoff on the variable ‖ξ‖²/d, equal to one up to 1. -/
def trialZeta (s : ℝ) := Real.smoothTransition (2-s)

/-- Inner cutoff on the variable ‖ξ‖²/d, equal to zero from 1/8 onward. -/
def trialTheta (s : ℝ) := Real.smoothTransition ((1/8-s)/(3/32))

theorem trialZeta_smooth : ContDiff ℝ ∞ trialZeta :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem trialTheta_smooth : ContDiff ℝ ∞ trialTheta :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

theorem trialZeta_antitone : Antitone trialZeta :=
  fun _ _ h => Real.smoothTransition.monotone (sub_le_sub_left h 2)

theorem trialTheta_antitone : Antitone trialTheta :=
  fun _ _ h => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_left h _) (by norm_num))

theorem trialZeta_bounds (s : ℝ) : trialZeta s ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem trialTheta_bounds (s : ℝ) : trialTheta s ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem trialZeta_one {s : ℝ} (hs : s ≤ 1) : trialZeta s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem trialZeta_zero {s : ℝ} (hs : 2 ≤ s) : trialZeta s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem trialTheta_one {s : ℝ} (hs : s ≤ 1/32) : trialTheta s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem trialTheta_zero {s : ℝ} (hs : 1/8 ≤ s) : trialTheta s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

def trialSymbol (d : ℕ) (t : ℝ) (r : Ambient d) (x : ℝ) (ξ : Ambient d) : ℝ :=
  trialZeta (‖ξ‖^2/d) * profile16 (t-timeFactor d t *
    (‖ξ+r‖^2 - (d:ℝ)/2 + x*trialTheta (‖ξ‖^2/d)))

variable {d : ℕ} {t x y : ℝ} {r : Ambient d}

theorem trialSymbol_nonneg (d : ℕ) (t : ℝ) (r : Ambient d) (x : ℝ) (ξ : Ambient d) :
    0 ≤ trialSymbol d t r x ξ :=
  mul_nonneg (trialZeta_bounds _).1 (profile16_pos _).le

theorem trialSymbol_continuous (d : ℕ) (t : ℝ) (r : Ambient d) (x : ℝ) :
    Continuous (trialSymbol d t r x) := by
  have hz := trialZeta_smooth.continuous
  have hθ := trialTheta_smooth.continuous
  have hp := continuous_profile16
  unfold trialSymbol
  fun_prop

theorem trialSymbol_compact (hd : 0 < d) (t : ℝ) (r : Ambient d) (x : ℝ) :
    HasCompactSupport (trialSymbol d t r x) := by
  refine exists_compact_iff_hasCompactSupport.mp
    ⟨Metric.closedBall (0 : Ambient d) (Real.sqrt (2*d)),isCompact_closedBall _ _,?_⟩
  intro ξ hξ
  have h : Real.sqrt (2*d) < ‖ξ‖ := by
    simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hξ
  have ht := (Real.sqrt_lt (by positivity : (0:ℝ) ≤ 2*d) (norm_nonneg ξ)).mp h
  rw [trialSymbol,trialZeta_zero ((le_div_iff₀ (by positivity : (0:ℝ) < d)).mpr ht.le),zero_mul]

theorem trialSymbol_integrable (hd : 0 < d) (t : ℝ) (r : Ambient d) (x : ℝ) :
    Integrable (trialSymbol d t r x) (angularFrequencyMeasure d) :=
  ((trialSymbol_continuous d t r x).integrable_of_hasCompactSupport (μ := volume)
    (trialSymbol_compact hd t r x)).smul_measure ENNReal.ofReal_ne_top

theorem trialArgument_eq (hd : 0 < d) (t z : ℝ) :
    t - timeFactor d t * (z - (d:ℝ)/2) = (d:ℝ)/2 - timeFactor d t * z := by
  have hp : 0 < (d:ℝ)/2 := by positivity
  have he : timeFactor d t * ((d:ℝ)/2) = (d:ℝ)/2 - t := by
    rw [timeFactor,sub_mul,one_mul,div_mul_cancel₀ _ hp.ne']
  rw [mul_sub,he]
  ring

theorem trialSymbol_le_scaled (hd : 0 < d) (hc : 0 < timeFactor d t)
    (r : Ambient d) (hx : 0 ≤ x) (ξ : Ambient d) :
    trialSymbol d t r x ξ ≤ scaledSymbol16 d (timeFactor d t) (ξ+r) := by
  unfold trialSymbol scaledSymbol16
  refine (mul_le_of_le_one_left (profile16_pos _).le (trialZeta_bounds _).2).trans ?_
  apply strictMono_profile16.monotone
  rw [← trialArgument_eq hd]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg hx (trialTheta_bounds _).1)) hc.le) _


/-- Joint eventual estimates used on the two cutoff regions. -/
def TrialLarge (d : ℕ) : Prop :=
  4096 ≤ (d:ℝ) ∧ 17 ≤ scale d ∧ 8 * Real.log (scale d) ≤ (d:ℝ)/20 ∧
  ∀ t : ℝ, |t| ≤ 8 * Real.log (scale d) → timeFactor d t ∈ Icc (9/10) (11/10)

theorem eventually_trialLarge : ∀ᶠ d : ℕ in atTop, TrialLarge d := by
  filter_upwards [time_bounds,scale_tendsto.eventually_ge_atTop 160,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (4096:ℝ)] with d ht hs hd
  have h : 160 * scale d ≤ (d:ℝ) := by
    calc
      _ ≤ scale d ^ 2 := by rw [sq]; gcongr
      _ ≤ scale d ^ 512 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = _ := scale_pow d
  exact ⟨hd,by linarith,by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < scale d)],
    fun t h' => ⟨(ht t h').1,(ht t h').2.1⟩⟩

def trialStart := (eventually_atTop.mp eventually_trialLarge).choose

theorem trialLarge (hd : trialStart ≤ d) : TrialLarge d :=
  (eventually_atTop.mp eventually_trialLarge).choose_spec d hd

theorem trialLarge_pos (hd : trialStart ≤ d) : 0 < d := by
  have h : 0 < (d:ℝ) := by linarith [(trialLarge hd).1]
  exact_mod_cast h

theorem trialFactor_pos (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d)) :
    0 < timeFactor d t := by
  linarith [((trialLarge hd).2.2.2 t ht).1]

theorem trialSymbol_upper (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    (r : Ambient d) (hx : x ∈ Icc 0 1) (ξ : Ambient d) :
    trialSymbol d t r x ξ ≤ scaledSymbol16 d (timeFactor d t) (ξ+r) :=
  trialSymbol_le_scaled (trialLarge_pos hd) (trialFactor_pos hd ht) r hx.1 ξ

theorem trialSymbol_middle (hd : 0 < d) (t : ℝ) (r : Ambient d) (x : ℝ)
    {ξ : Ambient d} (hξ : ‖ξ‖^2/d ∈ Icc (1/8:ℝ) 1) :
    trialSymbol d t r x ξ = scaledSymbol16 d (timeFactor d t) (ξ+r) := by
  rw [trialSymbol,trialZeta_one hξ.2,trialTheta_zero hξ.1,mul_zero,add_zero,one_mul,
    trialArgument_eq hd,scaledSymbol16]

private theorem shifted_norm_sq (a b : Ambient d) :
    ‖a+b‖^2 ≤ 6/5 * ‖a‖^2 + 6 * ‖b‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) _).trans ?_
  linarith only [sq_nonneg (‖a‖-5*‖b‖)]

theorem trial_inner_norm (hd : trialStart ≤ d) (hr : ‖r‖ < 1/100) {ξ : Ambient d}
    (hξ : ‖ξ‖^2/d ≤ 1/8) : ‖ξ+r‖^2 ≤ (d:ℝ)/4 := by
  have hp : 0 < (d:ℝ) := by linarith [(trialLarge hd).1]
  have h := (div_le_iff₀ hp).mp hξ
  linarith only [shifted_norm_sq ξ r,h,(trialLarge hd).1,
    pow_le_pow_left₀ (norm_nonneg _) hr.le 2]

theorem trial_outer_norm (hd : trialStart ≤ d) (hr : ‖r‖ < 1/100) {ξ : Ambient d}
    (hξ : 1 ≤ ‖ξ‖^2/d) : 3*(d:ℝ)/4 ≤ ‖ξ+r‖^2 := by
  have hp : 0 < (d:ℝ) := by linarith [(trialLarge hd).1]
  have h := (le_div_iff₀ hp).mp hξ
  have hu := shifted_norm_sq (ξ+r) (-r)
  rw [add_neg_cancel_right,norm_neg] at hu
  linarith only [hu,h,(trialLarge hd).1,pow_le_pow_left₀ (norm_nonneg _) hr.le 2]


private theorem profile_growth (hd : trialStart ≤ d) (t : ℝ) :
    profile16 t * (1 + (d:ℝ)) ≤ profile16 (t + (d:ℝ)/8) := by
  have hA : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  have hstep (z : ℝ) :
      profile16 z * (1 + (d:ℝ)/64) ≤ profile16 (z + (d:ℝ)/16) := by
    refine le_trans ?_ (profile16_tangent z _)
    linarith only [mul_le_mul_of_nonneg_right (q16_bounds z).1.le
      (mul_nonneg (profile16_pos z).le hA)]
  calc
    _ ≤ profile16 t * (1 + (d:ℝ)/64)^2 := by
      apply mul_le_mul_of_nonneg_left _ (profile16_pos _).le
      linarith only [mul_le_mul_of_nonneg_right (trialLarge hd).1 hA,hA]
    _ ≤ profile16 (t + (d:ℝ)/16) * (1 + (d:ℝ)/64) := by
      rw [pow_two,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hstep t) (by positivity)
    _ ≤ _ := by
      have h := hstep (t + (d:ℝ)/16)
      rwa [show t + (d:ℝ)/16 + (d:ℝ)/16 = t + (d:ℝ)/8 by ring] at h

theorem trialSymbol_inner (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    (hr : ‖r‖ < 1/100) (hx : x ∈ Icc 0 1) {ξ : Ambient d} (hξ : ‖ξ‖^2/d ≤ 1/8) :
    profile16 (t + (d:ℝ)/8) ≤ trialSymbol d t r x ξ := by
  rw [trialSymbol,trialZeta_one (by linarith : ‖ξ‖^2/d ≤ 1),one_mul]
  apply strictMono_profile16.monotone
  have h1 : x * trialTheta (‖ξ‖^2/d) ≤ 1 :=
    (mul_le_of_le_one_right hx.1 (trialTheta_bounds _).2).trans hx.2
  have h2 : ‖ξ+r‖^2 - (d:ℝ)/2 + x * trialTheta (‖ξ‖^2/d) ≤ -(d:ℝ)/5 := by
    linarith only [trial_inner_norm hd hr hξ,h1,(trialLarge hd).1]
  linarith only [mul_le_mul_of_nonneg_left h2 (trialFactor_pos hd ht).le,
    mul_le_mul_of_nonneg_right ((trialLarge hd).2.2.2 t ht).1 (Nat.cast_nonneg d : 0 ≤ (d:ℝ)),
    (trialLarge hd).1]

theorem trialSymbol_tangent (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    (hr : ‖r‖ < 1/100) (hx : x ∈ Icc 0 1) (ξ : Ambient d) :
    profile16 t - timeFactor d t * (q16 t * profile16 t) * (‖ξ+r‖^2 - (d:ℝ)/2) ≤
      trialSymbol d t r x ξ := by
  have hct := (trialLarge hd).2.2.2 t ht
  have hc := trialFactor_pos hd ht
  have hp := profile16_pos t
  have hq := q16_pos t
  rcases le_total (‖ξ‖^2/d) (1/8:ℝ) with hi | hi
  · refine le_trans ?_ ((profile_growth hd t).trans (trialSymbol_inner hd ht hr hx hi))
    have h2 : timeFactor d t * q16 t ≤ 2 := by
      exact (mul_le_mul hct.2 (q16_bounds t).2.le hq.le (by norm_num)).trans (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right h2
      (mul_nonneg hp.le (Nat.cast_nonneg d : 0 ≤ (d:ℝ))),
      show 0 ≤ timeFactor d t * q16 t * profile16 t * ‖ξ+r‖^2 by positivity]
  rcases le_total (‖ξ‖^2/d) (1:ℝ) with ho | ho
  · rw [trialSymbol_middle (trialLarge_pos hd) t r x ⟨hi,ho⟩,scaledSymbol16,
      ← trialArgument_eq (trialLarge_pos hd)]
    refine (le_of_eq ?_).trans (profile16_tangent t _)
    ring
  · refine le_trans ?_ (trialSymbol_nonneg _ _ _ _ _)
    have h2 : 1/5 ≤ timeFactor d t * q16 t :=
      le_trans (by norm_num : (1:ℝ)/5 ≤ (9/10)*(1/4))
        (mul_le_mul hct.1 (q16_bounds t).1.le (by norm_num) hc.le)
    have h3 : 5 ≤ ‖ξ+r‖^2 - (d:ℝ)/2 := by
      linarith only [trial_outer_norm hd hr ho,(trialLarge hd).1]
    have h4 := mul_le_mul h2 h3 (by norm_num) (mul_nonneg hc.le hq.le)
    linarith only [mul_le_mul_of_nonneg_right h4 hp.le]


/-- No selected level crosses either cutoff region. -/
theorem trialSymbol_superlevel (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    (hr : ‖r‖ < 1/100) (hx : x ∈ Icc 0 1) (hy : y ∈ levelRange d) (ξ : Ambient d) :
    y ≤ trialSymbol d t r x ξ ↔ y ≤ scaledSymbol16 d (timeFactor d t) (ξ+r) := by
  refine ⟨fun h => h.trans (trialSymbol_upper hd ht r hx ξ),?_⟩
  intro hg
  have h := trialLarge hd
  have hs : 0 < scale d := by linarith [h.2.1]
  have hy' : 0 < y := lt_of_lt_of_le (by positivity : 0 < 1/scale d) hy.1
  have hb := abs_le.mp (profileInverse16_bound h.2.1 hy.1 hy.2)
  rcases le_total (‖ξ‖^2/d) (1/8:ℝ) with hi | hi
  · refine le_trans ?_ (trialSymbol_inner hd ht hr hx hi)
    rw [← profile16_inverse hy',strictMono_profile16.le_iff_le]
    linarith only [hb.2,(abs_le.mp ht).1,h.2.2.1,h.1]
  rcases le_total (‖ξ‖^2/d) (1:ℝ) with ho | ho
  · rw [trialSymbol_middle (trialLarge_pos hd) t r x ⟨hi,ho⟩]
    exact hg
  · rw [scaledSymbol16,← profile16_inverse hy',strictMono_profile16.le_iff_le] at hg
    have hm := mul_le_mul (h.2.2.2 t ht).1 (trial_outer_norm hd hr ho)
      (by positivity) (trialFactor_pos hd ht).le
    exfalso
    linarith only [hm,hg,hb.1,h.2.2.1,h.1]

theorem trialSymbol_superlevel_eq (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    (hr : ‖r‖ < 1/100) (hx : x ∈ Icc 0 1) (hy : y ∈ levelRange d) :
    {ξ | y ≤ trialSymbol d t r x ξ} =
      {ξ | y ≤ scaledSymbol16 d (timeFactor d t) (ξ+r)} :=
  Set.ext fun ξ => trialSymbol_superlevel hd ht hr hx hy ξ


theorem profile16_smooth : ContDiff ℝ ∞ profile16 := by
  unfold profile16
  apply ContDiff.div
  · fun_prop
  · fun_prop
  · intro z
    positivity

/-- Simultaneous variation of the parameters and of the frequency. -/
theorem trialSymbol_family_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) {x : E → ℝ} {r ξ : E → Ambient d} (hx : ContDiff ℝ ∞ x)
    (hr : ContDiff ℝ ∞ r) (hξ : ContDiff ℝ ∞ ξ) :
    ContDiff ℝ ∞ (fun s => trialSymbol d t (r s) (x s) (ξ s)) := by
  have hu := (hξ.norm_sq ℝ).div_const (d:ℝ)
  exact (trialZeta_smooth.comp hu).mul
    (profile16_smooth.comp (contDiff_const.sub
      (contDiff_const.mul ((((hξ.add hr).norm_sq ℝ).sub contDiff_const).add
        (hx.mul (trialTheta_smooth.comp hu))))))

theorem trialSymbol_smooth (d : ℕ) (t : ℝ) (r : Ambient d) (x : ℝ) :
    ContDiff ℝ ∞ (trialSymbol d t r x) :=
  trialSymbol_family_smooth t (contDiff_const (c := x)) (contDiff_const (c := r)) contDiff_id

theorem trialSymbol_joint_smooth (d : ℕ) (t : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × Ambient d × Ambient d => trialSymbol d t z.2.1 z.1 z.2.2) :=
  trialSymbol_family_smooth t contDiff_fst (contDiff_fst.comp contDiff_snd)
    (contDiff_snd.comp contDiff_snd)

end HighDimPolya.Quantitative
end
end
