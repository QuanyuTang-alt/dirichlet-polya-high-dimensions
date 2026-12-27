/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Localization.Symbols
public import HighDimPolya.Quantitative.Frame

/-! # Gaussian smoothing in a subspace and the translation loss of indicators -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ENNReal ComplexConjugate Topology
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {Ω : Set (Ambient d)}

def chi16 (Ω : Set (Ambient d)) := Ω.indicator (fun _ => (1:ℝ))

lemma chi16_measurable (hs : MeasurableSet Ω) : Measurable (chi16 Ω) :=
  measurable_const.indicator hs

lemma chi16_integrable (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) : Integrable (chi16 Ω) :=
  domainIndicator_integrable hs hf

lemma chi16_bounds (Ω : Set (Ambient d)) (x : Ambient d) : 0 ≤ chi16 Ω x ∧ chi16 Ω x ≤ 1 := by
  by_cases h : x ∈ Ω <;> simp [chi16,h]

lemma chi16_diff_abs (Ω : Set (Ambient d)) (x y : Ambient d) :
    |chi16 Ω x - chi16 Ω y| =
      ‖Ω.indicator (fun _ => (1:ℂ)) x - Ω.indicator (fun _ => (1:ℂ)) y‖^2 := by
  by_cases hx : x ∈ Ω <;> by_cases hy : y ∈ Ω <;> simp [chi16,hx,hy]

lemma angular_phase_integrable16 {f : Ambient d → ℂ} (hf : Integrable f) (v : Ambient d) :
    Integrable (fun x => Complex.exp (-(↑(⟪x,v⟫_ℝ) * Complex.I)) * f x) := by
  refine hf.norm.mono'
    (((show Continuous (fun x : Ambient d => Complex.exp (-(↑(⟪x,v⟫_ℝ) * Complex.I))) from
      by fun_prop).aestronglyMeasurable).mul hf.aestronglyMeasurable) ?_
  exact ae_of_all _ fun x => by rw [norm_mul,← planeWave_conj,RCLike.norm_conj,planeWave_norm,one_mul]

lemma angular_shift16 (f : Ambient d → ℂ) (z v : Ambient d) :
    angularFourier (fun x => f (x+z)) v = planeWave v z * angularFourier f v := by
  rw [angularFourier,angularFourier,← integral_const_mul]
  rw [← integral_add_right_eq_self (fun x =>
    planeWave v z * (Complex.exp (-(↑(⟪x,v⟫_ℝ) * Complex.I)) * f x)) z]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    dsimp only
    rw [planeWave,← mul_assoc,← Complex.exp_add,inner_add_left,Complex.ofReal_add]
    congr 2
    ring

lemma angular_shift_difference16 {f : Ambient d → ℂ} (hf : Integrable f) (z v : Ambient d) :
    angularFourier (fun x => f (x+z) - f x) v = (planeWave v z - 1) * angularFourier f v := by
  rw [sub_mul,one_mul,← angular_shift16]
  simp only [angularFourier,mul_sub]
  rw [integral_sub (angular_phase_integrable16 (hf.comp_add_right z) v)
    (angular_phase_integrable16 hf v)]

/-- The Fourier-side translation cost equals the L¹ distance for indicators. -/
theorem chi16_translation_loss (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (z : Ambient d) :
    (∫ x, |chi16 Ω (x+z)-chi16 Ω x|) =
      ∫ v, ‖domainFourierIndicator Ω v‖^2 * ‖planeWave v z - 1‖^2
        ∂angularFrequencyMeasure d := by
  let f := Ω.indicator (fun _ => (1:ℂ))
  let u : Lp ℂ 2 (volume : Measure (Ambient d)) := indicatorConstLp 2 hs hf.ne 1
  have hi : Integrable f := (integrableOn_const hf.ne).integrable_indicator hs
  have hu : (u : Ambient d → ℂ) =ᵐ[volume] f := indicatorConstLp_coeFn
  let T := Lp.compMeasurePreserving (fun x : Ambient d => x+z)
    (measurePreserving_add_right volume z) u
  have hT : (T : Ambient d → ℂ) =ᵐ[volume] fun x => f (x+z) := by
    have hh := (measurePreserving_add_right volume z).quasiMeasurePreserving.ae hu
    filter_upwards [Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume z),hh]
      with x h₁ h₂
    exact h₁.trans h₂
  have hv : ((T-u : Lp ℂ 2 volume) : Ambient d → ℂ) =ᵐ[volume] fun x => f (x+z)-f x := by
    filter_upwards [Lp.coeFn_sub T u, hT,hu] with x h₁ h₂ h₃
    rw [h₁,Pi.sub_apply,h₂,h₃]
  have hw := angularFourierL2_coeFn_of_integrable (T-u) ((hi.comp_add_right z).sub hi) hv
  calc
    _ = ‖T-u‖^2 := by
      rw [sq_norm_L2_eq_integral]
      apply integral_congr_ae
      filter_upwards [hv] with x hx
      rw [hx]
      exact chi16_diff_abs Ω _ _
    _ = ‖angularFourierL2 d (T-u)‖^2 := by rw [LinearIsometry.norm_map]
    _ = _ := by
      rw [sq_norm_L2_eq_integral]
      apply integral_congr_ae
      filter_upwards [hw] with v hv'
      rw [hv']
      change ‖angularFourier (fun x => f (x+z) - f x) v‖^2 = _
      rw [angular_shift_difference16 hi,norm_mul,mul_pow,mul_comm,domainFourierIndicator_eq hs]

def heatWeight16 (e y : Ambient d) := freeHeatKernel d (1/4) y * (1+|⟪e,y⟫_ℝ|)

lemma heatWeight16_pos (e y : Ambient d) : 0 < heatWeight16 e y :=
  mul_pos (freeHeatKernel_pos _ (by norm_num) _) (by positivity)

lemma heatWeight16_integrable (e : Ambient d) : Integrable (heatWeight16 e) := by
  unfold heatWeight16
  simp only [mul_add,mul_one]
  exact
    (integrable_freeHeatKernel d (by norm_num : (0:ℝ)<1/4)).add
      (quarterHeat_directional_integrable e)

lemma phase16_uniform (v x : Ambient d) : ‖planeWave v x - 1‖ ≤ 2 := by
  apply (norm_sub_le _ _).trans
  rw [norm_one,planeWave_norm]
  norm_num

lemma phase16_linear (v x : Ambient d) : ‖planeWave v x - 1‖ ≤ 2 * |⟪x,v⟫_ℝ| := by
  by_cases h : |⟪x,v⟫_ℝ| ≤ 1
  · have he : ‖(↑⟪x,v⟫_ℝ : ℂ) * Complex.I‖ = |⟪x,v⟫_ℝ| := by
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    rw [planeWave,← he]
    exact Complex.norm_exp_sub_one_le (he.trans_le h)
  · exact (phase16_uniform v x).trans (by linarith)

lemma phase16_min (r z : ℝ) {w : ℝ} (hw : 0 ≤ w) (hs : w ≤ 2)
    (hl : w ≤ 2 * |2*r*z|) :
    w ^ 2 ≤ 32 * exp |z| * min 1 (r^2) := by
  have he : 1 ≤ exp |z| := one_le_exp_iff.mpr (abs_nonneg z)
  by_cases hr : r^2 ≤ 1
  · rw [min_eq_right hr]
    have ht := pow_le_pow_left₀ hw hl 2
    rw [mul_pow,sq_abs] at ht
    have hz := Real.pow_div_factorial_le_exp |z| (abs_nonneg _) 2
    norm_num [Nat.factorial] at hz
    nlinarith only [ht,mul_le_mul_of_nonneg_right hz (sq_nonneg r)]
  · rw [min_eq_left (le_of_not_ge hr),mul_one]
    nlinarith only [he,pow_le_pow_left₀ hw hs 2]

def pairTilt16 (e u y : Ambient d) :=
  freeHeatKernel d (1/4) y * exp ⟪e+u,y⟫_ℝ + freeHeatKernel d (1/4) y * exp ⟪e-u,y⟫_ℝ

lemma pairTilt16_integrable (e u : Ambient d) : Integrable (pairTilt16 e u) :=
  (quarterHeat_tilt_integrable (e+u)).add (quarterHeat_tilt_integrable (e-u))

lemma pairTilt16_integral {e u : Ambient d} (he : ‖e‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    (∫ y, pairTilt16 e u y) ≤ 2 * exp 1 := by
  unfold pairTilt16
  rw [integral_add (quarterHeat_tilt_integrable _) (quarterHeat_tilt_integrable _),
    quarterHeat_tilt_integral,quarterHeat_tilt_integral,two_mul]
  apply add_le_add
  · apply exp_le_exp.mpr
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le e u).trans (add_le_add he hu)) 2]
  · apply exp_le_exp.mpr
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le e u).trans (add_le_add he hu)) 2]

lemma pairTilt16_bound (e u y : Ambient d) :
    heatWeight16 e y * exp |⟪u,y⟫_ℝ| ≤ pairTilt16 e u y + pairTilt16 (-e) u y := by
  have hk := (freeHeatKernel_pos d (by norm_num : (0:ℝ)<1/4) y).le
  have ha (s : ℝ) : exp |s| ≤ exp s + exp (-s) := by
    rcases le_total 0 s with h|h
    · rw [abs_of_nonneg h];exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos h];exact le_add_of_nonneg_left (exp_pos _).le
  have he := (show 1+|⟪e,y⟫_ℝ| ≤ exp |⟪e,y⟫_ℝ| from
    (add_comm _ _).trans_le (add_one_le_exp _)).trans (ha _)
  apply (mul_le_mul (mul_le_mul_of_nonneg_left he hk) (ha ⟪u,y⟫_ℝ)
    (exp_pos _).le (mul_nonneg hk (by positivity))).trans_eq
  simp only [pairTilt16,inner_add_left,inner_neg_left,sub_eq_add_neg,exp_add]
  ring

def projectedShift16 (J : Ambient d →L[ℝ] Ambient d) (b : ℝ) (y : Ambient d) := (2*b) • J y

def projectedLoss16 (J : Ambient d →L[ℝ] Ambient d) (b : ℝ) (v : Ambient d) :=
  min 1 (b^2 * ‖J v‖^2)

lemma projectedLoss16_nonneg (J : Ambient d →L[ℝ] Ambient d) (b : ℝ) (v : Ambient d) :
    0 ≤ projectedLoss16 J b v :=
  le_min zero_le_one (by positivity)

lemma projectedPhase16_bound (J : Ambient d →L[ℝ] Ambient d)
    (hJ : ∀ x y, ⟪J x,y⟫_ℝ = ⟪x,J y⟫_ℝ) (b : ℝ) (v y : Ambient d) :
    ‖planeWave v (projectedShift16 J b y) - 1‖^2 ≤
      32 * exp |⟪‖J v‖⁻¹ • J v,y⟫_ℝ| * projectedLoss16 J b v := by
  have he : ⟪projectedShift16 J b y,v⟫_ℝ = 2 * (b * ‖J v‖) * ⟪‖J v‖⁻¹ • J v,y⟫_ℝ := by
    rw [projectedShift16,real_inner_smul_left,hJ,real_inner_comm y,real_inner_smul_right]
    by_cases h : J v = 0
    · simp [h]
    · have := norm_ne_zero_iff.mpr h
      field_simp
  have h := phase16_linear v (projectedShift16 J b y)
  rw [he] at h
  rw [projectedLoss16,← mul_pow]
  exact phase16_min _ _ (norm_nonneg _) (phase16_uniform _ _) h

theorem projectedPhase16_integral (J : Ambient d →L[ℝ] Ambient d)
    (hJ : ∀ x y, ⟪J x,y⟫_ℝ = ⟪x,J y⟫_ℝ) (b : ℝ) {e : Ambient d}
    (he : ‖e‖ ≤ 1) (v : Ambient d) :
    (∫ y, heatWeight16 e y * ‖planeWave v (projectedShift16 J b y) - 1‖^2) ≤
      (128 * exp 1) * projectedLoss16 J b v := by
  let u := ‖J v‖⁻¹ • J v
  have hu : ‖u‖ ≤ 1 := by
    unfold u
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    by_cases h : J v = 0
    · simp [h]
    · exact (inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)).le
  let c := 32 * projectedLoss16 J b v
  have hc : 0 ≤ c := mul_nonneg (by norm_num) (projectedLoss16_nonneg _ _ _)
  have hi : Integrable (fun y => c * (pairTilt16 e u y + pairTilt16 (-e) u y)) :=
    ((pairTilt16_integrable e u).add (pairTilt16_integrable (-e) u)).const_mul c
  refine (integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg (heatWeight16_pos e y).le
    (sq_nonneg _)) hi ?_).trans ?_
  · apply ae_of_all
    intro y
    refine (mul_le_mul_of_nonneg_left (projectedPhase16_bound J hJ b v y)
      (heatWeight16_pos e y).le).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left (pairTilt16_bound e u y) hc)
    dsimp only [u,c]
    exact le_of_eq (by ring)
  · rw [integral_const_mul,integral_add (pairTilt16_integrable e u) (pairTilt16_integrable (-e) u)]
    exact (mul_le_mul_of_nonneg_left (add_le_add (pairTilt16_integral he hu)
      (pairTilt16_integral (by simpa using he : ‖-e‖ ≤ 1) hu)) hc).trans_eq (by dsimp [c];ring)

end HighDimPolya.Quantitative
end
end
