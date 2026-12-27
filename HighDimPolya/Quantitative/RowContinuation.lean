/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.RowPath
public import HighDimPolya.Quantitative.PolynomialPath
public import HighDimPolya.Quantitative.EnvelopeMass
import Mathlib.Tactic

/-! # Sectorial continuation on each conditional row -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Set Filter MeasureTheory
open scoped Topology Real ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {d L : ℕ} {e : Fin L → Fin d} {s : Bool} {i : AllRows16 d L} {t : ℝ}

namespace RowLine16

variable (P : RowLine16 e s i) (t : ℝ)

def base : Ambient d := frameShift16 e (P.u 0)

def A (ξ : Ambient d) :=
  t - timeFactor d t * (‖ξ + P.base‖^2 - (d:ℝ)/2 + P.x₀*trialTheta (‖ξ‖^2/d))

def B (ξ : Ambient d) :=
  timeFactor d t * (2*⟪ξ + P.base,P.v⟫_ℝ + P.a*trialTheta (‖ξ‖^2/d))

def C (_ : Ambient d) := timeFactor d t * ‖P.v‖^2

def G (x : ℝ) : Ambient d → ℝ :=
  rowSymbol16 e s i t (frameShift16 e (P.u x)) (P.x₀ + P.a*x)

def Z (z : ℂ) (ξ : Ambient d) := phase16 (P.A t ξ) (P.B t ξ) (P.C t ξ) z

def Q := quadraticSymbol16 (rowCut16 e s i) (P.A t) (P.B t) (P.C t)

lemma Q_eq (z : ℂ) (ξ : Ambient d) :
    P.Q t z ξ = (rowCut16 e s i ξ:ℂ) * complexProfile16 (P.Z t z ξ) := rfl

lemma G_eq (x : ℝ) (ξ : Ambient d) :
    P.G t x ξ = rowCut16 e s i ξ * profile16 (P.A t ξ - P.B t ξ*x - P.C t ξ*x^2) := by
  unfold G rowSymbol16 trialSymbol rowCut16 A B C base
  rw [P.affine x,← add_assoc,norm_add_sq_real (ξ + _),real_inner_smul_right,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← mul_assoc]
  congr 2
  ring

variable {t}

lemma B_C (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    {ξ : Ambient d} (h : rowCut16 e s i ξ ≠ 0) :
    |P.B t ξ| + 4*|P.C t ξ| ≤ 1/2 ∧
    ∀ x ∈ Icc (0:ℝ) 1,
      8*rowSpeed16 L (rowParts16 d L i) ≤ P.B t ξ + 2*P.C t ξ*x := by
  obtain ⟨hc₀,hc₁⟩ := (trialLarge hd).2.2.2 t ht
  obtain ⟨h₀,h₁⟩ := P.slope ξ h
  have hβ : 0 ≤ rowSpeed16 L (rowParts16 d L i) := by unfold rowSpeed16; positivity
  have hc : 0 ≤ timeFactor d t := by linarith
  have hb : 9*rowSpeed16 L (rowParts16 d L i) ≤ P.B t ξ := by
    unfold B base
    linarith [mul_le_mul h₀ hc₀ (by norm_num)
      (show 0 ≤ 2*⟪ξ + frameShift16 e (P.u 0),P.v⟫_ℝ + P.a*trialTheta (‖ξ‖^2/d) by linarith)]
  have hn : 0 ≤ P.C t ξ := by unfold C; positivity
  constructor
  · rw [abs_of_nonneg (by linarith : 0 ≤ P.B t ξ),abs_of_nonneg hn]
    unfold B base C
    linarith [mul_le_mul_of_nonneg_left h₁ hc,
      mul_le_mul hc₁ (pow_le_pow_left₀ (norm_nonneg _) P.small 2) (sq_nonneg _) (by norm_num)]
  · intro x hx
    linarith [mul_nonneg hn hx.1]

lemma sectorial (hd : trialStart ≤ d) (hL : 0 < L) (ht : |t| ≤ 8 * Real.log (scale d)) :
    ∃ D : SectorialSymbol (P.G t) (rowSpeed16 L (rowParts16 d L i)), ∀ z ∈ parameterBox,
      (D.Q z : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] P.Q t z := by
  have hd₀ := trialLarge_pos hd
  obtain ⟨hβ,hβ'⟩ := rowSpeed16_range hL (rowParts16_pos hd₀ i)
  refine quadraticSymbol16_path (p := rowCut16 e s i) (a := P.A t) (b := P.B t) (c := P.C t)
    ((rotationRow16_continuous _ _ _).mul
      (trialZeta_smooth.continuous.comp ((continuous_norm.pow 2).div_const _)))
    (fun ξ => ⟨mul_nonneg (rotationRow16_mem e s i ξ).1 (trialZeta_bounds _).1,
      (mul_le_of_le_one_left (trialZeta_bounds _).1 (rotationRow16_mem e s i ξ).2).trans
        (trialZeta_bounds _).2⟩)
    ?_ ?_ ?_ continuous_const (fun x _ => P.G_eq t x) hβ (by linarith)
    (fun _ h => (P.B_C hd ht h).1) (fun _ h => (P.B_C hd ht h).2)
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0:Ambient d) (2*(d:ℝ))) ?_
    intro ξ h
    simpa [Metric.mem_closedBall] using rowCut16_norm hd₀
      (show rowCut16 e s i ξ ≠ 0 from h)
  · have hθ := trialTheta_smooth.continuous
    unfold A
    fun_prop
  · have hθ := trialTheta_smooth.continuous
    unfold B
    fun_prop




lemma profile16_succ (a : ℝ) : 2 * profile16 (a+1) ≤ 17 * profile16 a := by
  have h₁ : Real.exp (1/4) ≤ 11/4 := by
    exact (Real.exp_le_exp.mpr (by norm_num : (1:ℝ)/4 ≤ 1)).trans
      (by linarith [Real.exp_one_lt_d9])
  have h₂ : Real.exp (-a) ≤ 11/4 * Real.exp (-(a+1)) := by
    calc
      _ = Real.exp 1 * Real.exp (-(a+1)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (by positivity)
  unfold profile16
  rw [add_div,Real.exp_add]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (-a)).le,Real.exp_pos (-(a+1))]

lemma profile16_diff {z w : ℂ} (hz : |z.im| ≤ 1) (hw : |w.im| ≤ 1) (h : w.re ≤ z.re) :
    ‖complexProfile16 z - complexProfile16 w‖ ≤ 3 * (2*profile16 z.re) * ‖z-w‖ := by
  let S := {u : ℂ | |u.im| ≤ 1 ∧ u.re ≤ z.re}
  have hs : Convex ℝ S := by
    intro u hu v hv a b ha hb hab
    obtain ⟨hu,hu'⟩ := hu
    obtain ⟨hv,hv'⟩ := hv
    simp [S,Complex.real_smul]
    constructor
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
      linarith [mul_le_mul_of_nonneg_left hu ha,mul_le_mul_of_nonneg_left hv hb]
    · linarith [mul_le_mul_of_nonneg_left hu' ha,mul_le_mul_of_nonneg_left hv' hb,
        congrArg (fun r : ℝ => r*z.re) hab]
  refine hs.norm_image_sub_le_of_norm_deriv_le (f := complexProfile16) (s := S) (fun u hu =>
    (complexProfile16_deriv hu.1).differentiableAt) ?_ ⟨hw,h⟩ ⟨hz,le_rfl⟩
  intro u hu
  rw [(complexProfile16_deriv hu.1).deriv,norm_mul]
  exact mul_le_mul (complexQ16_norm hu.1) ((complexProfile16_norm hu.1).trans
    (mul_le_mul_of_nonneg_left (strictMono_profile16.monotone hu.2) (by norm_num)))
    (norm_nonneg _) (by norm_num)

lemma re_le (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    (he : Function.Injective e) {z : ℂ} (hz : z ∈ parameterBox)
    {ξ : Ambient d} (h : rowCut16 e s i ξ ≠ 0) :
    2*profile16 (P.Z t z ξ).re ≤ envelope16 (coordinateAverage16 e) ξ := by
  have h₀ : P.x₀ ∈ Icc (0:ℝ) 1 := by simpa using P.xmem 0 (by simp)
  calc
    _ ≤ 2*profile16 (P.A t ξ + 1) := by
      exact mul_le_mul_of_nonneg_left (strictMono_profile16.monotone
        (phase16_re_bound (parameterBox_subset hz) _ (P.B_C hd ht h).1)) (by norm_num)
    _ ≤ 17 * profile16 (P.A t ξ) := profile16_succ _
    _ ≤ scale d * profile16 (P.A t ξ) :=
      mul_le_mul_of_nonneg_right (trialLarge hd).2.1 (profile16_pos _).le
    _ ≤ _ := shifted_profile_le_envelope16 hd ht h₀.1 he (P.mem 0 (by simp)) ξ

lemma im_le (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    {z : ℂ} (hz : z ∈ parameterBox) {ξ : Ambient d} (h : rowCut16 e s i ξ ≠ 0) :
    |(P.Z t z ξ).im| ≤ 1 :=
  phase16_im_bound (parameterBox_subset hz) _ (P.B_C hd ht h).1

end RowLine16

end HighDimPolya.Quantitative
