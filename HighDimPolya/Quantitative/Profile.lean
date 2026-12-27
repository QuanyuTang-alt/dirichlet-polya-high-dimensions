/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-! # Scalar multiplier for the quantitative Dirichlet counting estimate

This profile has positive logarithmic slope on the entire real line.
The square profile has a derivative with faster exponential decay on
the negative half-line. The latter yields a signed first moment estimate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative

open Real Set
set_option maxHeartbeats 800000

/-- The increasing scalar profile of the quantitative multiplier. -/
def profile16 (x : ℝ) : ℝ := exp (x / 4) / (1 + 16 * exp (-x))

/-- Logistic part of the logarithmic slope. -/
def z16 (x : ℝ) : ℝ := 16 / (16 + exp x)

/-- Logarithmic slope of the profile. -/
def q16 (x : ℝ) : ℝ := 1 / 4 + z16 x

/-- Derivative of the square profile. -/
def k16 (x : ℝ) : ℝ := 2 * q16 x * profile16 x ^ 2

theorem profile16_pos (x : ℝ) : 0 < profile16 x := by unfold profile16; positivity

theorem z16_pos (x : ℝ) : 0 < z16 x := by unfold z16; positivity

theorem z16_lt_one (x : ℝ) : z16 x < 1 := by
  rw [z16, div_lt_one (by positivity : 0 < 16 + exp x)]
  linarith [exp_pos x]

theorem q16_bounds (x : ℝ) : 1/4 < q16 x ∧ q16 x < 5/4 := by
  unfold q16
  constructor <;> linarith [z16_pos x,z16_lt_one x]

theorem q16_pos (x : ℝ) : 0 < q16 x := by linarith [(q16_bounds x).1]

theorem k16_pos (x : ℝ) : 0 < k16 x :=
  mul_pos (mul_pos (by norm_num) (q16_pos x)) (pow_pos (profile16_pos x) 2)

theorem z16_neg_lower {x : ℝ} (hx : x ≤ 0) : 16/17 ≤ z16 x := by
  rw [z16,le_div_iff₀ (by positivity : 0 < 16 + exp x)]
  linarith [exp_le_one_iff.mpr hx]

theorem z16_eq (x : ℝ) : z16 x = 16 * exp (-x) / (1 + 16 * exp (-x)) := by
  rw [z16,exp_neg]
  field_simp
  ring

theorem hasDerivAt_z16 (x : ℝ) : HasDerivAt z16 (-z16 x * (1 - z16 x)) x := by
  have h := (hasDerivAt_exp x).const_add 16
  convert (hasDerivAt_const x (16 : ℝ)).div h (by dsimp; positivity) using 1
  · rfl
  · unfold z16
    field_simp
    ring

theorem hasDerivAt_q16 (x : ℝ) : HasDerivAt q16 (-z16 x * (1 - z16 x)) x :=
  (hasDerivAt_z16 x).const_add (1/4)

theorem hasDerivAt_profile16 (x : ℝ) :
    HasDerivAt profile16 (q16 x * profile16 x) x := by
  have hd := ((hasDerivAt_id' x).div_const 4).exp
  have hg := (((hasDerivAt_id' x).neg.exp).const_mul 16).const_add 1
  convert hd.div hg (by dsimp; positivity) using 1
  · rfl
  · unfold q16 profile16
    rw [z16_eq]
    simp only [Pi.neg_apply]
    field_simp
    ring

theorem deriv_profile16 (x : ℝ) : deriv profile16 x = q16 x * profile16 x :=
  (hasDerivAt_profile16 x).deriv

theorem differentiable_profile16 : Differentiable ℝ profile16 :=
  fun x => (hasDerivAt_profile16 x).differentiableAt

theorem continuous_profile16 : Continuous profile16 := differentiable_profile16.continuous

theorem strictMono_profile16 : StrictMono profile16 := by
  apply strictMono_of_deriv_pos
  intro x
  rw [deriv_profile16]
  exact mul_pos (q16_pos x) (profile16_pos x)

theorem hasDerivAt_log_profile16 (x : ℝ) :
    HasDerivAt (fun y => log (profile16 y)) (q16 x) x := by
  simpa only [mul_div_cancel_right₀ _ (profile16_pos x).ne'] using
    (hasDerivAt_profile16 x).log (profile16_pos x).ne'

theorem hasDerivAt_deriv_profile16 (x : ℝ) :
    HasDerivAt (deriv profile16) ((2 * (z16 x - 1/8)^2 + 1/32) * profile16 x) x := by
  rw [show deriv profile16 = fun t => q16 t * profile16 t from funext deriv_profile16]
  convert (hasDerivAt_q16 x).mul (hasDerivAt_profile16 x) using 1
  unfold q16
  ring

theorem strictMono_deriv_profile16 : StrictMono (deriv profile16) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hasDerivAt_deriv_profile16 x).deriv]
  exact mul_pos (by positivity) (profile16_pos x)

theorem convexOn_profile16 : ConvexOn ℝ univ profile16 :=
  (strictMono_deriv_profile16.monotone.monotoneOn _).convexOn_of_deriv
    convex_univ continuous_profile16.continuousOn differentiable_profile16.differentiableOn

theorem strictAnti_q16 : StrictAnti q16 := by
  apply strictAnti_of_deriv_neg
  intro x
  rw [(hasDerivAt_q16 x).deriv]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (z16_pos x)) (sub_pos.mpr (z16_lt_one x))

theorem concaveOn_log_profile16 : ConcaveOn ℝ univ (fun t => log (profile16 t)) := by
  have h : Differentiable ℝ (fun t => log (profile16 t)) :=
    fun x => (hasDerivAt_log_profile16 x).differentiableAt
  apply AntitoneOn.concaveOn_of_deriv convex_univ h.continuous.continuousOn h.differentiableOn
  intro x _ y _ hxy
  rw [(hasDerivAt_log_profile16 x).deriv,(hasDerivAt_log_profile16 y).deriv]
  exact strictAnti_q16.antitone hxy

theorem profile16_tangent (t x : ℝ) :
    profile16 t + q16 t * profile16 t * (x - t) ≤ profile16 x := by
  rcases lt_trichotomy t x with h | h | h
  · have hs := convexOn_profile16.le_slope_of_hasDerivAt (mem_univ t)
      (mem_univ x) h (hasDerivAt_profile16 t)
    rw [slope_def_field] at hs
    linarith only [(le_div_iff₀ (sub_pos.mpr h)).mp hs]
  · subst x
    simp
  · have hs := convexOn_profile16.slope_le_of_hasDerivAt (mem_univ x)
      (mem_univ t) h (hasDerivAt_profile16 t)
    rw [slope_def_field] at hs
    linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp hs]

theorem profile16_log_midpoint (x y : ℝ) :
    profile16 x * profile16 y ≤ profile16 ((x + y) / 2) ^ 2 := by
  have h := concaveOn_log_profile16.2 (mem_univ x) (mem_univ y)
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul,show (1:ℝ)/2*x+1/2*y = (x+y)/2 by ring] at h
  apply (log_le_log_iff (mul_pos (profile16_pos x) (profile16_pos y))
    (pow_pos (profile16_pos _) 2)).mp
  rw [log_mul (profile16_pos x).ne' (profile16_pos y).ne',log_pow]
  push_cast
  linarith

theorem profile16_le_exp (x : ℝ) : profile16 x ≤ exp (x / 4) := by
  rw [profile16,div_le_iff₀ (by positivity : 0 < 1 + 16 * exp (-x))]
  nlinarith [mul_pos (exp_pos (x/4)) (exp_pos (-x))]

theorem profile16_le_exp_five (x : ℝ) : profile16 x ≤ exp (5 * x / 4) / 16 := by
  rw [profile16,div_le_div_iff₀ (by positivity : 0 < 1 + 16 * exp (-x)) (by norm_num)]
  have h : exp (5 * x / 4) * exp (-x) = exp (x / 4) := by
    rw [← exp_add]; congr 1; ring
  linarith only [h,exp_pos (5*x/4)]

theorem exists_profile16 {y : ℝ} (hy : 0 < y) : ∃ x : ℝ, profile16 x = y := by
  let l := 4 * log y
  let r := max 0 (4 * log (17 * y))
  have hl : profile16 l ≤ y := by
    apply (profile16_le_exp _).trans
    rw [show l/4 = log y by unfold l; ring, exp_log hy]
  have hr : y ≤ profile16 r := by
    have hs : exp (-r) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _))
    have h : 17*y ≤ exp (r/4) := by
      rw [← exp_log (by positivity : 0 < 17*y),exp_le_exp]
      linarith only [show 4 * log (17 * y) ≤ r from le_max_right _ _]
    rw [profile16,le_div_iff₀ (by positivity : 0 < 1 + 16 * exp (-r))]
    linarith only [h,mul_le_mul_of_nonneg_left hs hy.le]
  have hlr : l ≤ r := strictMono_profile16.le_iff_le.mp (hl.trans hr)
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc hlr continuous_profile16.continuousOn ⟨hl,hr⟩
  exact ⟨x,hx⟩

/-- Inverse profile, used only on the positive half-line. -/
def profileInverse16 (y : ℝ) : ℝ := Function.invFun profile16 y

theorem profile16_inverse {y : ℝ} (hy : 0 < y) : profile16 (profileInverse16 y) = y :=
  Function.invFun_eq (exists_profile16 hy)

theorem inverse_profile16 (x : ℝ) : profileInverse16 (profile16 x) = x :=
  Function.leftInverse_invFun strictMono_profile16.injective x

/-- The inclusive superlevel corresponds to the closed frequency ball. -/
theorem profile16_level {p t r : ℝ} (hp : 0 < p) (ht : t < p) :
    profile16 t ≤ profile16 (p - (1 - t/p) * r) ↔ r ≤ p := by
  have hc : 0 < 1 - t/p := sub_pos.mpr ((div_lt_one hp).mpr ht)
  have h : (1 - t/p)*p = p - t := by field_simp
  rw [strictMono_profile16.le_iff_le,← (mul_le_mul_iff_right₀ hc : _*r ≤ _*p ↔ r ≤ p),h]
  constructor <;> intro hr <;> linarith

/-- Low radial tail with the slope and shift of the quantitative multiplier. -/
theorem profile16_tail_neg {s t c L : ℝ} (hL : 1 ≤ L)
    (ht : t ≤ 8 * log L) (hc : c ≤ 11/10) (hs : s ≤ 0) :
    profile16 (t-c*s) ≤ L^2 * exp (-s/3) := by
  apply (profile16_le_exp _).trans
  have he : L^2 = exp (2 * log L) := by
    rw [two_mul,exp_add,exp_log (by linarith : 0 < L)]
    ring
  rw [he,← exp_add,exp_le_exp]
  linarith only [ht,hs,mul_le_mul_of_nonpos_right hc hs]

/-- High radial tail. -/
theorem profile16_tail_pos {s t c L : ℝ} (hL : 1 ≤ L)
    (ht : t ≤ 8 * log L) (hc : 9/10 ≤ c) (hs : 0 ≤ s) :
    profile16 (t-c*s) ≤ L^10 * exp (-9*s/8) := by
  apply (profile16_le_exp_five _).trans
  apply (div_le_self (exp_pos _).le (by norm_num : (1:ℝ) ≤ 16)).trans
  have he : L^10 = exp (10 * log L) := by
    rw [mul_comm,exp_mul,exp_log (by linarith : 0 < L)]
    norm_cast
  rw [he,← exp_add,exp_le_exp]
  linarith only [ht,mul_le_mul_of_nonneg_right hc hs]

theorem hasDerivAt_profile16_sq (x : ℝ) :
    HasDerivAt (fun y => profile16 y ^ 2) (k16 x) x := by
  convert (hasDerivAt_profile16 x).pow 2 using 1
  unfold k16
  norm_num
  ring

theorem hasDerivAt_k16 (x : ℝ) :
    HasDerivAt k16 (2 * (2 * q16 x ^ 2 - z16 x * (1 - z16 x)) * profile16 x ^ 2) x := by
  convert ((hasDerivAt_q16 x).const_mul 2).mul (hasDerivAt_profile16_sq x) using 1
  · rfl
  · unfold k16
    ring

theorem strictMono_k16 : StrictMono k16 := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hasDerivAt_k16 x).deriv]
  have hs : 0 < 2 * q16 x ^ 2 - z16 x * (1 - z16 x) := by
    unfold q16
    nlinarith [sq_nonneg (z16 x)]
  exact mul_pos (mul_pos (by norm_num) hs) (pow_pos (profile16_pos x) 2)

theorem monotone_k16 : Monotone k16 := strictMono_k16.monotone

theorem convexOn_profile16_sq : ConvexOn ℝ univ (fun y => profile16 y ^ 2) := by
  have h : Differentiable ℝ (fun y => profile16 y ^ 2) :=
    fun x => (hasDerivAt_profile16_sq x).differentiableAt
  apply MonotoneOn.convexOn_of_deriv convex_univ h.continuous.continuousOn h.differentiableOn
  intro x _ y _ hxy
  rw [(hasDerivAt_profile16_sq x).deriv,(hasDerivAt_profile16_sq y).deriv]
  exact monotone_k16 hxy

theorem hasDerivAt_log_k16 (x : ℝ) :
    HasDerivAt (fun y => log (k16 y)) (2 * q16 x - z16 x * (1 - z16 x) / q16 x) x := by
  convert (hasDerivAt_k16 x).log (k16_pos x).ne' using 1
  have hq := q16_pos x
  have hp := profile16_pos x
  unfold k16
  field_simp

theorem log_k16_slope_lower {x : ℝ} (hx : x ≤ 0) :
    9 / 4 ≤ deriv (fun y => log (k16 y)) x := by
  rw [(hasDerivAt_log_k16 x).deriv, le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le,
    div_le_iff₀ (q16_pos x)]
  unfold q16
  nlinarith only [z16_neg_lower hx,sq_nonneg (z16 x - 16/17)]

theorem k16_shift_neg {x a : ℝ} (ha : 0 ≤ a) (hx : x ≤ 0) :
    k16 (x-a) ≤ k16 (-a) * exp (9*x/4) := by
  have h : Differentiable ℝ (fun t => log (k16 t)) :=
    fun t => (hasDerivAt_log_k16 t).differentiableAt
  have hdiff : ∀ t ∈ interior (Iic (0:ℝ)), 9/4 ≤ deriv (fun t => log (k16 t)) t :=
    fun t ht => log_k16_slope_lower (interior_subset ht)
  have hv := (convex_Iic (0:ℝ)).mul_sub_le_image_sub_of_le_deriv
    h.continuous.continuousOn h.differentiableOn hdiff
    (x-a) (show x-a ≤ 0 by linarith) (-a) (by simpa) (by linarith)
  apply (log_le_log_iff (k16_pos _) (mul_pos (k16_pos _) (exp_pos _))).mp
  rw [log_mul (k16_pos _).ne' (exp_pos _).ne',log_exp]
  linarith

/-- The negative tail after multiplication by the radial density. -/
theorem k16_neg_bound {x a p : ℝ} (ha : 0 ≤ a) (hp : 1 ≤ p) (hx : x ≤ 0) :
    k16 (x-a) * (max (1-x/p) 0) ^ (p-1) ≤ k16 (-a) * exp (5*x/4) := by
  have hp' : 0 < p := by linarith
  have hbase : max (1-x/p) 0 ≤ exp (-x/p) := by
    apply max_le _ (exp_pos _).le
    rw [neg_div]
    linarith only [add_one_le_exp (-(x/p))]
  have hd : (max (1-x/p) 0) ^ (p-1) ≤ exp (-x) := by
    apply (Real.rpow_le_rpow (le_max_right _ _) hbase (sub_nonneg.mpr hp)).trans
    rw [← exp_mul, exp_le_exp]
    have hb : 0 ≤ -x/p := div_nonneg (by linarith) hp'.le
    linarith only [hb,div_mul_cancel₀ (-x) hp'.ne']
  apply (mul_le_mul (k16_shift_neg ha hx) hd (by positivity)
    (mul_pos (k16_pos _) (exp_pos _)).le).trans
  rw [mul_assoc,← exp_add,show 9*x/4 + -x = 5*x/4 by ring]

/-- Frequency shifts give the midpoint majorant for the radial profile. -/
theorem profile16_radial_midpoint {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (p : ℝ) (u v : X) :
    profile16 (p-‖u‖^2) * profile16 (p-‖u+v‖^2) ≤
      profile16 (p - ‖u+(1/2:ℝ) • v‖^2 - ‖v‖^2/4)^2 := by
  have mid : (p-‖u‖^2 + (p-‖u+v‖^2))/2 =
      p - ‖u+(1/2:ℝ) • v‖^2 - ‖v‖^2/4 := by
    rw [norm_add_sq_real,norm_add_sq_real,real_inner_smul_right,norm_smul,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    ring
  rw [← mid]
  exact profile16_log_midpoint _ _

/-- The inverse of every level in the growing window has logarithmic size. -/
theorem profileInverse16_bound {L y : ℝ} (hL : 17 ≤ L)
    (hl : 1/L ≤ y) (hu : y ≤ L) : |profileInverse16 y| ≤ 8 * log L := by
  have hL' : 0 < L := by linarith
  have hy := lt_of_lt_of_le (by positivity : 0 < 1/L) hl
  have hlp := log_nonneg (by linarith : 1 ≤ L)
  have he : exp (2 * log L) = L^2 := by rw [two_mul,exp_add,exp_log hL']; ring
  have hneg : profile16 (- (8 * log L)) ≤ 1/L := by
    apply (profile16_le_exp _).trans
    rw [show -(8*log L)/4= -(2*log L) by ring,exp_neg,he,one_div]
    simpa only [one_div] using one_div_le_one_div_of_le hL' (by nlinarith : L ≤ L^2)
  have hpos : L ≤ profile16 (8 * log L) := by
    have hd : exp (-(8*log L)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    rw [profile16,show 8 * log L / 4 = 2 * log L by ring,he,
      le_div_iff₀ (by positivity : 0 < 1 + 16 * exp (-(8 * log L)))]
    nlinarith [mul_le_mul_of_nonneg_left hd hL'.le]
  rw [abs_le,← strictMono_profile16.le_iff_le,← strictMono_profile16.le_iff_le
    (a := profileInverse16 y),profile16_inverse hy]
  exact ⟨hneg.trans hl,hu.trans hpos⟩

/-- The radial weight in the quantitative moment estimates. -/
def radialWeight16 (s : ℝ) : ℝ := exp (3 * max (-s) 0 / 4 - 9 * max s 0 / 8)

theorem radialWeight16_pos (s : ℝ) : 0 < radialWeight16 s := exp_pos _

theorem profile16_tail_sq {s t c L : ℝ} (hL : 1 ≤ L) (ht : t ≤ 8 * log L)
    (hcl : 9/10 ≤ c) (hcu : c ≤ 11/10) :
    profile16 (t-c*s)^2 ≤ L^20 * radialWeight16 s := by
  have hL' : 0 < L := by linarith
  rcases le_total s 0 with hs|hs
  · apply (pow_le_pow_left₀ (profile16_pos _).le (profile16_tail_neg hL ht hcu hs) 2).trans
    rw [mul_pow,← pow_mul,sq (exp _),← exp_add,
      radialWeight16,max_eq_left (neg_nonneg.mpr hs),max_eq_right hs]
    exact mul_le_mul (pow_le_pow_right₀ hL (by norm_num))
      (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by positivity)
  · apply (pow_le_pow_left₀ (profile16_pos _).le (profile16_tail_pos hL ht hcl hs) 2).trans
    rw [mul_pow,← pow_mul,sq (exp _),← exp_add,
      radialWeight16,max_eq_right (neg_nonpos.mpr hs),max_eq_left hs]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)

theorem profile16_moment_weight (s : ℝ) :
    profile16 (-s) + profile16 (-s)^3 ≤ 2 * radialWeight16 s := by
  have hf := profile16_pos (-s)
  rcases le_total s 0 with hs|hs
  · have h := profile16_le_exp (-s)
    rw [radialWeight16,max_eq_left (neg_nonneg.mpr hs),max_eq_right hs]
    have h₁ : profile16 (-s) ≤ exp (3 * -s / 4 - 9 * 0 / 8) :=
      h.trans (exp_le_exp.mpr (by linarith))
    have h₃ := pow_le_pow_left₀ hf.le h 3
    rw [show exp (-s/4)^3 = exp (3 * -s / 4 - 9 * 0 / 8) by
      rw [pow_succ,sq,← exp_add,← exp_add];congr 1;ring] at h₃
    linarith only [h₁,h₃]
  · have h := (profile16_le_exp_five (-s)).trans
      (div_le_self (exp_pos _).le (by norm_num : (1:ℝ) ≤ 16))
    rw [radialWeight16,max_eq_right (neg_nonpos.mpr hs),max_eq_left hs]
    have h₁ : profile16 (-s) ≤ exp (3 * 0 / 4 - 9 * s / 8) :=
      h.trans (exp_le_exp.mpr (by linarith))
    have h₃ := pow_le_pow_left₀ hf.le h 3
    rw [pow_succ (exp _),sq (exp _),← exp_add,← exp_add] at h₃
    have hs' : profile16 (-s)^3 ≤ exp (3 * 0 / 4 - 9 * s / 8) := by
      apply le_trans _ (exp_le_exp.mpr (show 5 * -s /4 + 5 * -s /4 + 5 * -s /4 ≤ _ by linarith))
      exact h₃
    linarith only [h₁,hs']

end HighDimPolya.Quantitative
end
end
