/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.L2Differentiation

/-! # Real coordinate symbols and their classes in angular frequency space -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 600000

variable {d : ℕ} {t : ℝ}

def gaussian16 (C a : ℝ) (ξ : Ambient d) := C * exp (-a * ‖ξ‖^2)

lemma gaussian16_integrable_sq (d : ℕ) (C : ℝ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun ξ : Ambient d => gaussian16 C a ξ ^ 2) (angularFrequencyMeasure d) := by
  have hi := (integrable_gaussian_norm d (by positivity : 0 < 2*a)).const_mul (C^2)
  have he (ξ : Ambient d) : gaussian16 C a ξ^2 = C^2 * exp (-(2*a) * ‖ξ‖^2) := by
    rw [gaussian16,mul_pow,sq (exp _),← exp_add]
    congr 2
    ring
  simp_rw [he]
  exact hi

lemma gaussian16_memLp {C a : ℝ} (ha : 0 < a) (f : Ambient d → ℝ) (hf : Continuous f)
    (hb : ∀ ξ, |f ξ| ≤ gaussian16 C a ξ) :
    MemLp (fun ξ => (f ξ : ℂ)) 2 (angularFrequencyMeasure d) ∧
      MemLp (fun ξ => (f ξ : ℂ)) ⊤ (angularFrequencyMeasure d) := by
  constructor
  · apply (memLp_two_iff_integrable_sq_norm
      (Complex.continuous_ofReal.comp hf).aestronglyMeasurable).mpr
    refine (gaussian16_integrable_sq d C ha).mono'
      ((Complex.continuous_ofReal.comp hf).norm.pow 2).aestronglyMeasurable ?_
    filter_upwards with ξ
    rw [Real.norm_of_nonneg (sq_nonneg _),Function.comp_apply,Complex.norm_real,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb ξ) 2
  · apply memLp_top_of_bound (Complex.continuous_ofReal.comp hf).aestronglyMeasurable |C|
    filter_upwards with ξ
    rw [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs]
    apply (hb ξ).trans
    exact (mul_le_mul_of_nonneg_right (le_abs_self C) (exp_pos _).le).trans
      (mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _))))

def gaussianCoefficient16 (d : ℕ) (c : ℝ) :=
  (1+2*c) * (1+8/c) * exp (((d:ℝ)/2)/4)

lemma gaussianCoefficient16_pos (d : ℕ) {c : ℝ} (hc : 0 < c) :
    0 < gaussianCoefficient16 d c := by unfold gaussianCoefficient16; positivity

lemma scaled_gaussian16 {c : ℝ} (hc : 0 < c) (ξ : Ambient d) :
    (1+2*c) * (1+‖ξ‖^2) * scaledSymbol16 d c ξ ≤
      gaussian16 (gaussianCoefficient16 d c) (c/8) ξ := by
  have h : 1+‖ξ‖^2 ≤ (1+8/c) * exp (c*‖ξ‖^2/8) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity : 0 ≤ 1+8/c))
    field_simp
    nlinarith [sq_nonneg (c*‖ξ‖)]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1+2*c))
    (profile16_le_exp ((d:ℝ)/2-c*‖ξ‖^2)) (scaledSymbol16_pos c ξ).le (by positivity)).trans_eq
  unfold gaussian16 gaussianCoefficient16
  rw [← mul_assoc, mul_assoc ((1+2*c)*(1+8/c)), ← exp_add,
    mul_assoc ((1+2*c)*(1+8/c)), ← exp_add]
  congr 2
  ring

def symbolA16 (t : ℝ) (j : Fin d) (ξ : Ambient d) := ξ j * g16 t ξ

def symbolB16 (t : ℝ) (j : Fin d) (ξ : Ambient d) := Y16 t ξ j * g16 t ξ

def symbolC16 (t : ℝ) (j : Fin d) (ξ : Ambient d) := ξ j * Y16 t ξ j * g16 t ξ

def symbolBound16 (t : ℝ) (ξ : Ambient d) :=
  gaussian16 (gaussianCoefficient16 d (timeFactor d t)) (timeFactor d t / 8) ξ

lemma symbols16_bounds (hc : 0 < timeFactor d t) (j : Fin d) (ξ : Ambient d) :
    |g16 t ξ| ≤ symbolBound16 t ξ ∧ |symbolA16 t j ξ| ≤ symbolBound16 t ξ ∧
      |symbolB16 t j ξ| ≤ symbolBound16 t ξ ∧ |symbolC16 t j ξ| ≤ symbolBound16 t ξ := by
  let c := timeFactor d t
  have hc' : 0 < c := hc
  have hq : |Q16 t ξ| ≤ 2*c := by
    rw [Q16,abs_mul,abs_of_pos hc,abs_of_pos (q16_pos _),mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [(q16_bounds ((d:ℝ)/2-timeFactor d t*‖ξ‖^2)).2]) hc.le
  have hj : |ξ j| ≤ ‖ξ‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le ξ j
  have hj' : |ξ j| ≤ 1+‖ξ‖^2 := by nlinarith only [hj,sq_nonneg (1-‖ξ‖),sq_nonneg ‖ξ‖]
  have hb : |Y16 t ξ j| ≤ 2*c * |ξ j| := by
    rw [Y16,PiLp.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
  have hc'' : |ξ j * Y16 t ξ j| ≤ (2*c)*‖ξ‖^2 := by
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans
    rw [mul_left_comm,← sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hj 2) (by positivity)
  have hl : 1+‖ξ‖^2 ≤ (1+2*c)*(1+‖ξ‖^2) := le_mul_of_one_le_left (by positivity) (by linarith)
  have hu : (2*c)*(1+‖ξ‖^2) ≤ (1+2*c)*(1+‖ξ‖^2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h (x : ℝ) (hx : |x| ≤ (1+2*c)*(1+‖ξ‖^2)) : |x * g16 t ξ| ≤ symbolBound16 t ξ := by
    rw [abs_mul,abs_of_pos (g16_pos t ξ)]
    exact (mul_le_mul_of_nonneg_right hx (g16_pos t ξ).le).trans (scaled_gaussian16 hc ξ)
  refine ⟨?_,h _ (hj'.trans hl),h _ (hb.trans
    ((mul_le_mul_of_nonneg_left hj' (by positivity)).trans hu)),h _ (hc''.trans
      ((mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hu))⟩
  simpa only [one_mul] using h 1 (by rw [abs_one];linarith [sq_nonneg ‖ξ‖])

def symbolACut16 (t : ℝ) (j : Fin d) (R : ℝ) (ξ : Ambient d) := clip16 R (ξ j) * g16 t ξ

def symbolBCut16 (t : ℝ) (j : Fin d) (R : ℝ) (ξ : Ambient d) := clip16 R (Y16 t ξ j) * g16 t ξ

def symbolCCut16 (t : ℝ) (j : Fin d) (R : ℝ) (ξ : Ambient d) :=
  clip16 R (ξ j) * clip16 R (Y16 t ξ j) * g16 t ξ

lemma abs_clip16_le (R x : ℝ) : |clip16 R x| ≤ |x| := by
  have h := (clip16_lipschitz R).dist_le_mul x 0
  rw [clip16_eq (by rw [abs_zero];exact abs_nonneg _ : |(0:ℝ)| ≤ |R|),
    Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,NNReal.coe_one,one_mul] at h
  exact h

lemma symbolACut16_le (t : ℝ) (j : Fin d) (R : ℝ) (ξ : Ambient d) :
    |symbolACut16 t j R ξ| ≤ |symbolA16 t j ξ| := by
  rw [symbolACut16,symbolA16,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_clip16_le _ _) (abs_nonneg _)

lemma symbolBCut16_le (t : ℝ) (j : Fin d) (R : ℝ) (ξ : Ambient d) :
    |symbolBCut16 t j R ξ| ≤ |symbolB16 t j ξ| := by
  rw [symbolBCut16,symbolB16,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_clip16_le _ _) (abs_nonneg _)

lemma symbolCCut16_le (t : ℝ) (j : Fin d) (R : ℝ) (ξ : Ambient d) :
    |symbolCCut16 t j R ξ| ≤ |symbolC16 t j ξ| := by
  simp only [symbolCCut16,symbolC16,abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (abs_clip16_le _ _) (abs_clip16_le _ _)
    (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)

lemma g16_memLp (hc : 0 < timeFactor d t) :
    MemLp (fun ξ : Ambient d => (g16 t ξ : ℂ)) 2 (angularFrequencyMeasure d) ∧
      MemLp (fun ξ : Ambient d => (g16 t ξ : ℂ)) ⊤ (angularFrequencyMeasure d) := by
  have hb (ξ : Ambient d) : |g16 t ξ| ≤ symbolBound16 t ξ := by
    rw [abs_of_pos (g16_pos _ _)]
    apply le_trans _ (scaled_gaussian16 hc ξ)
    exact le_mul_of_one_le_left (g16_pos _ _).le
      (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith [sq_nonneg ‖ξ‖]))
  exact gaussian16_memLp (by positivity : 0 < timeFactor d t / 8) _ (continuous_g16 d _) hb

/-! ## Realization of the symbols -/

def M16Two (d : ℕ) (t : ℝ) : Lp ℂ 2 (angularFrequencyMeasure d) :=
  if hc : 0 < timeFactor d t then (g16_memLp hc).1.toLp _ else 0

lemma M16Two_coeFn (hc : 0 < timeFactor d t) :
    (M16Two d t : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (g16 t ξ : ℂ) := by
  rw [M16Two,dite_eq_left hc]
  exact (g16_memLp hc).1.coeFn_toLp

def M16Top (d : ℕ) (t : ℝ) : Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  if hc : 0 < timeFactor d t then (g16_memLp hc).2.toLp _ else 0

lemma M16Top_coeFn (hc : 0 < timeFactor d t) :
    (M16Top d t : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (g16 t ξ : ℂ) := by
  rw [M16Top,dite_eq_left hc]
  exact (g16_memLp hc).2.coeFn_toLp

lemma symbolA16_memLp (hc : 0 < timeFactor d t) (j : Fin d) :
    MemLp (fun ξ => (symbolA16 t j ξ : ℂ)) 2 (angularFrequencyMeasure d) ∧
      MemLp (fun ξ => (symbolA16 t j ξ : ℂ)) ⊤ (angularFrequencyMeasure d) := by
  have hc' : Continuous (symbolA16 t j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).mul (continuous_g16 d t)
  exact gaussian16_memLp (by positivity : 0 < timeFactor d t / 8)
    _ hc' (fun ξ => (symbols16_bounds hc j ξ).2.1)

def A16Two (t : ℝ) (j : Fin d) : Lp ℂ 2 (angularFrequencyMeasure d) :=
  if hc : 0 < timeFactor d t then (symbolA16_memLp hc j).1.toLp _ else 0

lemma A16Two_coeFn (hc : 0 < timeFactor d t) (j : Fin d) :
    (A16Two t j : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (symbolA16 t j ξ : ℂ) := by
  rw [A16Two,dite_eq_left hc]
  exact (symbolA16_memLp hc j).1.coeFn_toLp

def A16Top (t : ℝ) (j : Fin d) : Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  if hc : 0 < timeFactor d t then (symbolA16_memLp hc j).2.toLp _ else 0

lemma A16Top_coeFn (hc : 0 < timeFactor d t) (j : Fin d) :
    (A16Top t j : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (symbolA16 t j ξ : ℂ) := by
  rw [A16Top,dite_eq_left hc]
  exact (symbolA16_memLp hc j).2.coeFn_toLp

lemma symbolB16_memLp (hc : 0 < timeFactor d t) (j : Fin d) :
    MemLp (fun ξ => (symbolB16 t j ξ : ℂ)) 2 (angularFrequencyMeasure d) ∧
      MemLp (fun ξ => (symbolB16 t j ξ : ℂ)) ⊤ (angularFrequencyMeasure d) := by
  have hc' : Continuous (symbolB16 t j) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).comp (continuous_Y16 d t)).mul (continuous_g16 d t)
  exact gaussian16_memLp (by positivity : 0 < timeFactor d t / 8)
    _ hc' (fun ξ => (symbols16_bounds hc j ξ).2.2.1)

def B16Two (t : ℝ) (j : Fin d) : Lp ℂ 2 (angularFrequencyMeasure d) :=
  if hc : 0 < timeFactor d t then (symbolB16_memLp hc j).1.toLp _ else 0

lemma B16Two_coeFn (hc : 0 < timeFactor d t) (j : Fin d) :
    (B16Two t j : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (symbolB16 t j ξ : ℂ) := by
  rw [B16Two,dite_eq_left hc]
  exact (symbolB16_memLp hc j).1.coeFn_toLp

def B16Top (t : ℝ) (j : Fin d) : Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  if hc : 0 < timeFactor d t then (symbolB16_memLp hc j).2.toLp _ else 0

lemma B16Top_coeFn (hc : 0 < timeFactor d t) (j : Fin d) :
    (B16Top t j : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (symbolB16 t j ξ : ℂ) := by
  rw [B16Top,dite_eq_left hc]
  exact (symbolB16_memLp hc j).2.coeFn_toLp

lemma symbolC16_memLp (hc : 0 < timeFactor d t) (j : Fin d) :
    MemLp (fun ξ => (symbolC16 t j ξ : ℂ)) 2 (angularFrequencyMeasure d) ∧
      MemLp (fun ξ => (symbolC16 t j ξ : ℂ)) ⊤ (angularFrequencyMeasure d) := by
  have hc' : Continuous (symbolC16 t j) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).mul ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).comp (continuous_Y16 d t))).mul (continuous_g16 d t)
  exact gaussian16_memLp (by positivity : 0 < timeFactor d t / 8)
    _ hc' (fun ξ => (symbols16_bounds hc j ξ).2.2.2)

def C16Two (t : ℝ) (j : Fin d) : Lp ℂ 2 (angularFrequencyMeasure d) :=
  if hc : 0 < timeFactor d t then (symbolC16_memLp hc j).1.toLp _ else 0

lemma C16Two_coeFn (hc : 0 < timeFactor d t) (j : Fin d) :
    (C16Two t j : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (symbolC16 t j ξ : ℂ) := by
  rw [C16Two,dite_eq_left hc]
  exact (symbolC16_memLp hc j).1.coeFn_toLp

def C16Top (t : ℝ) (j : Fin d) : Lp ℂ ⊤ (angularFrequencyMeasure d) :=
  if hc : 0 < timeFactor d t then (symbolC16_memLp hc j).2.toLp _ else 0

lemma C16Top_coeFn (hc : 0 < timeFactor d t) (j : Fin d) :
    (C16Top t j : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (symbolC16 t j ξ : ℂ) := by
  rw [C16Top,dite_eq_left hc]
  exact (symbolC16_memLp hc j).2.coeFn_toLp

lemma symbolACut16_memLp (hc : 0 < timeFactor d t) (j : Fin d) (R : ℝ) :
    MemLp (fun ξ => (symbolACut16 t j R ξ : ℂ)) 2 (angularFrequencyMeasure d) ∧
      MemLp (fun ξ => (symbolACut16 t j R ξ : ℂ)) ⊤ (angularFrequencyMeasure d) := by
  have hc' : Continuous (symbolACut16 t j R) :=
    ((clip16_lipschitz R).continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j)).mul (continuous_g16 d t)
  exact gaussian16_memLp (by positivity : 0 < timeFactor d t / 8)
    _ hc' (fun ξ => (symbolACut16_le t j R ξ).trans (symbols16_bounds hc j ξ).2.1)

def A16CutTwo (t : ℝ) (j : Fin d) (R : ℝ) : Lp ℂ 2 (angularFrequencyMeasure d) :=
  if hc : 0 < timeFactor d t then (symbolACut16_memLp hc j R).1.toLp _ else 0

lemma A16CutTwo_coeFn (hc : 0 < timeFactor d t) (j : Fin d) (R : ℝ) :
    (A16CutTwo t j R : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (symbolACut16 t j R ξ : ℂ) := by
  rw [A16CutTwo,dite_eq_left hc]
  exact (symbolACut16_memLp hc j R).1.coeFn_toLp

lemma symbolBCut16_memLp (hc : 0 < timeFactor d t) (j : Fin d) (R : ℝ) :
    MemLp (fun ξ => (symbolBCut16 t j R ξ : ℂ)) 2 (angularFrequencyMeasure d) ∧
      MemLp (fun ξ => (symbolBCut16 t j R ξ : ℂ)) ⊤ (angularFrequencyMeasure d) := by
  have hc' : Continuous (symbolBCut16 t j R) :=
    ((clip16_lipschitz R).continuous.comp ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).comp (continuous_Y16 d t))).mul (continuous_g16 d t)
  exact gaussian16_memLp (by positivity : 0 < timeFactor d t / 8)
    _ hc' (fun ξ => (symbolBCut16_le t j R ξ).trans (symbols16_bounds hc j ξ).2.2.1)

def B16CutTwo (t : ℝ) (j : Fin d) (R : ℝ) : Lp ℂ 2 (angularFrequencyMeasure d) :=
  if hc : 0 < timeFactor d t then (symbolBCut16_memLp hc j R).1.toLp _ else 0

lemma B16CutTwo_coeFn (hc : 0 < timeFactor d t) (j : Fin d) (R : ℝ) :
    (B16CutTwo t j R : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (symbolBCut16 t j R ξ : ℂ) := by
  rw [B16CutTwo,dite_eq_left hc]
  exact (symbolBCut16_memLp hc j R).1.coeFn_toLp

lemma symbolCCut16_memLp (hc : 0 < timeFactor d t) (j : Fin d) (R : ℝ) :
    MemLp (fun ξ => (symbolCCut16 t j R ξ : ℂ)) 2 (angularFrequencyMeasure d) ∧
      MemLp (fun ξ => (symbolCCut16 t j R ξ : ℂ)) ⊤ (angularFrequencyMeasure d) := by
  have hc' : Continuous (symbolCCut16 t j R) :=
    (((clip16_lipschitz R).continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j)).mul ((clip16_lipschitz R).continuous.comp ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).comp (continuous_Y16 d t)))).mul (continuous_g16 d t)
  exact gaussian16_memLp (by positivity : 0 < timeFactor d t / 8)
    _ hc' (fun ξ => (symbolCCut16_le t j R ξ).trans (symbols16_bounds hc j ξ).2.2.2)

def C16CutTwo (t : ℝ) (j : Fin d) (R : ℝ) : Lp ℂ 2 (angularFrequencyMeasure d) :=
  if hc : 0 < timeFactor d t then (symbolCCut16_memLp hc j R).1.toLp _ else 0

lemma C16CutTwo_coeFn (hc : 0 < timeFactor d t) (j : Fin d) (R : ℝ) :
    (C16CutTwo t j R : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (symbolCCut16 t j R ξ : ℂ) := by
  rw [C16CutTwo,dite_eq_left hc]
  exact (symbolCCut16_memLp hc j R).1.coeFn_toLp

end HighDimPolya.Quantitative
end
end
