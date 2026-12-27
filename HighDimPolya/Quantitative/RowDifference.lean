/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.RowSector
import Mathlib.Tactic

/-! # Two endpoint estimates for complex row symbols -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Set Filter MeasureTheory
open scoped Topology Real ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {d L : ℕ} {e : Fin L → Fin d} {s : Bool} {i : AllRows16 d L} {t : ℝ}

namespace RowLine16

variable (P : RowLine16 e s i) {ξ η w : Ambient d}

private lemma Z_diff (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    (he : Function.Injective e) {z : ℂ} (hz : z ∈ parameterBox)
    (h : rowCut16 e s i ξ ≠ 0) (hξη : ‖ξ-η‖ ≤ 1)
    (hw : |⟪ξ,ξ-η⟫_ℝ| ≤ ‖ξ-η‖ * |⟪ξ,w⟫_ℝ|) :
    ‖P.Z t z ξ - P.Z t z η‖ ≤
      600 * rowLoss16 d L i * ‖ξ-η‖ * (1+|⟪ξ,w⟫_ℝ|) := by
  let R := rowLoss16 d L i * ‖ξ-η‖
  let U := R * (1+|⟪ξ,w⟫_ℝ|)
  have hd' := trialLarge_pos hd
  have hR : ‖ξ-η‖ ≤ R := le_mul_of_one_le_left (norm_nonneg _) (rowLoss16_one hd' _)
  have hR' : 0 ≤ R := (norm_nonneg _).trans hR
  have hU : R ≤ U := le_mul_of_one_le_right hR' (le_add_of_nonneg_right (abs_nonneg _))
  have hθ : |trialTheta (‖ξ‖^2/d) - trialTheta (‖η‖^2/d)| ≤ 80*U := by
    have h₀ := (trialTheta_diff _ _).trans (mul_le_mul_of_nonneg_left
      (rowRadial16_diff hd' h hξη) (by have := transitionSlope16_pos; positivity))
    have h₁ : transitionSlope16 * ‖ξ-η‖ ≤ R :=
      mul_le_mul_of_nonneg_right (rowLoss16_ge hd' i) (norm_nonneg _)
    linarith
  have hbase : ‖P.base‖ ≤ 1 := by
    have h₀ : ‖P.base‖ < 1/100 := frameShift16_norm he (P.mem 0 (by simp))
    linarith
  have hnorm : |‖ξ+P.base‖^2-‖η+P.base‖^2| ≤ 5*U := by
    rw [show η + P.base = (ξ + P.base) - (ξ-η) by abel,norm_sub_sq_real,inner_add_left,
      show ∀ a b c : ℝ, a-(a-2*b+c) = 2*b-c by intros; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_of_nonneg (sq_nonneg ‖ξ-η‖)]
    have h₀ := (abs_real_inner_le_norm P.base (ξ-η)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hbase)
    have h₁ := (abs_add_le _ _).trans (add_le_add hw h₀)
    unfold U
    linarith [mul_le_mul_of_nonneg_right hR (abs_nonneg ⟪ξ,w⟫_ℝ),
      mul_le_mul_of_nonneg_left hξη (norm_nonneg (ξ-η))]
  obtain ⟨hc₀,hc₁⟩ := (trialLarge hd).2.2.2 t ht
  have hc : |timeFactor d t| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hx : P.x₀ ∈ Icc (0:ℝ) 1 := by simpa using P.xmem 0 (by simp)
  have ha : |P.a| ≤ 1 := by
    have h₁ := P.xmem 1 (by simp)
    exact abs_le.mpr ⟨by linarith [h₁.1,hx.2],by linarith [h₁.2,hx.1]⟩
  have hA : |P.A t ξ - P.A t η| ≤ 170*U := by
    unfold A
    rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_sub_comm,
      add_sub_add_comm,sub_sub_sub_cancel_right,← mul_sub]
    refine (mul_le_mul hc (abs_add_le _ _) (abs_nonneg _) (by norm_num)).trans ?_
    rw [abs_mul,abs_of_nonneg hx.1]
    linarith [mul_le_of_le_one_left (abs_nonneg
      (trialTheta (‖ξ‖^2/d) - trialTheta (‖η‖^2/d))) hx.2]
  have hB : |P.B t ξ - P.B t η| ≤ 164*U := by
    unfold B
    rw [← mul_sub,abs_mul,add_sub_add_comm,← mul_sub,← mul_sub,← inner_sub_left,
      add_sub_add_right_eq_sub]
    refine (mul_le_mul hc (abs_add_le _ _) (abs_nonneg _) (by norm_num)).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith [mul_le_of_le_one_left (abs_nonneg
      (trialTheta (‖ξ‖^2/d) - trialTheta (‖η‖^2/d))) ha,
      (abs_real_inner_le_norm (ξ-η) P.v).trans
        (mul_le_of_le_one_right (norm_nonneg _) (by linarith [P.small]))]
  have hz' : ‖z‖ ≤ 2 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_nonneg hz.1.1,abs_of_nonneg hz.2.1]
    linarith [hz.1.2,hz.2.2]
  unfold Z phase16 C
  rw [sub_sub_sub_cancel_right,sub_sub_sub_comm,← sub_mul,← Complex.ofReal_sub,
    ← Complex.ofReal_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  have h₀ := mul_le_mul_of_nonneg_left hz' (abs_nonneg (P.B t ξ-P.B t η))
  unfold U R at *
  linarith


private lemma Q_side (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    (hLd : L ≤ d) (he : Function.Injective e) {z : ℂ} (hz : z ∈ parameterBox)
    (h : rowCut16 e s i ξ ≠ 0) (hξη : ‖ξ-η‖ ≤ 1)
    (hw : |⟪ξ,ξ-η⟫_ℝ| ≤ ‖ξ-η‖ * |⟪ξ,w⟫_ℝ|)
    (hord : rowCut16 e s i η ≠ 0 → (P.Z t z η).re ≤ (P.Z t z ξ).re) :
    ‖P.Q t z ξ - P.Q t z η‖ ≤
      3000 * rowLoss16 d L i * ‖ξ-η‖ * (1+|⟪ξ,w⟫_ℝ|) * envelope16 (coordinateAverage16 e) ξ := by
  let p := rowCut16 e s i
  let f := fun u => complexProfile16 (P.Z t z u)
  let E := envelope16 (coordinateAverage16 e) ξ
  let R := rowLoss16 d L i * ‖ξ-η‖
  have hd' := trialLarge_pos hd
  have hE : 0 ≤ E := (envelope16_pos hd' _ _).le
  have hR : 0 ≤ R := mul_nonneg (zero_le_one.trans (rowLoss16_one hd' i)) (norm_nonneg _)
  have h₀ : ‖f ξ‖ ≤ E := (complexProfile16_norm (P.im_le hd ht hz h)).trans (P.re_le hd ht he hz h)
  have h₁ : ‖(((p ξ-p η:ℝ):ℂ) * f ξ)‖ ≤ 1030 * R * E := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul ((rowCut16_diff hd' hLd h hξη).trans_eq (by unfold R; ring)) h₀
      (norm_nonneg _) (by positivity)
  have h₂ : ‖((p η:ℂ) * (f ξ - f η))‖ ≤ 1800*R*(1+|⟪ξ,w⟫_ℝ|)*E := by
    by_cases hη : p η = 0
    · rw [hη,Complex.ofReal_zero,zero_mul,norm_zero]
      positivity
    have hp : |p η| ≤ 1 := by
      unfold p rowCut16
      rw [abs_mul,abs_of_nonneg (rotationRow16_mem e s i η).1,
        abs_of_nonneg (trialZeta_bounds _).1]
      exact (mul_le_of_le_one_left (trialZeta_bounds _).1
        (rotationRow16_mem e s i η).2).trans (trialZeta_bounds _).2
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) hp).trans
      ((profile16_diff (P.im_le hd ht hz h) (P.im_le hd ht hz hη) (hord hη)).trans ?_)
    refine (mul_le_mul_of_nonneg_left (P.Z_diff hd ht he hz h hξη hw)
      (by have := profile16_pos (P.Z t z ξ).re; positivity)).trans ?_
    have h₃ := mul_le_mul_of_nonneg_right (P.re_le hd ht he hz h)
      (show 0 ≤ 1800*R*(1+|⟪ξ,w⟫_ℝ|) by positivity)
    unfold R E at *
    linarith
  change ‖(p ξ:ℂ) * f ξ - p η * f η‖ ≤ _
  rw [show (p ξ:ℂ) * f ξ - p η * f η =
    ((p ξ-p η:ℝ):ℂ) * f ξ + (p η:ℂ) * (f ξ - f η) by push_cast; ring]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have h₃ := mul_nonneg (mul_nonneg hR hE) (abs_nonneg ⟪ξ,w⟫_ℝ)
  have h₄ := mul_nonneg hR hE
  unfold R E at *
  linarith

end RowLine16

def rowRegion16 (e : Fin L → Fin d) (i : AllRows16 d L) :=
  if rowGrowth16 d L i = 1 then univ else bad16 e

def rowMajor16 (e : Fin L → Fin d) (i : AllRows16 d L) (w : Ambient d) :=
  (rowRegion16 e i).indicator (envelopeMoment16 e 2 2 w)

lemma rowMajor16_nonneg (hd : 0 < d) (e : Fin L → Fin d) (i : AllRows16 d L)
    (w ξ : Ambient d) : 0 ≤ rowMajor16 e i w ξ :=
  Set.indicator_nonneg (fun _ _ => envelopeMoment16_nonneg hd _ _ _ _ _) _

lemma rowMajor16_eq (hi : s = false ∨ i ≠ none) {ξ : Ambient d} (h : rowCut16 e s i ξ ≠ 0)
    (w : Ambient d) : rowMajor16 e i w ξ = envelope16 (coordinateAverage16 e) ξ^2 *
      (1 + |⟪ξ,w⟫_ℝ|^2) := by
  have hh : ξ ∈ rowRegion16 e i := by
    unfold rowRegion16
    split
    · exact mem_univ _
    · exact (rowGrowth16_bad hi h).resolve_left (by assumption)
  exact indicator_of_mem hh _

namespace RowLine16
variable (P : RowLine16 e s i) {ξ η w : Ambient d}

lemma Q_sq (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    (hi : s = false ∨ i ≠ none) (he : Function.Injective e) {z : ℂ} (hz : z ∈ parameterBox)
    (ξ w : Ambient d) :
    ‖P.Q t z ξ‖^2 ≤ rowMajor16 e i w ξ := by
  rw [P.Q_eq]
  by_cases h : rowCut16 e s i ξ = 0
  · simpa [h] using rowMajor16_nonneg (trialLarge_pos hd) e i w ξ
  rw [rowMajor16_eq hi h,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hp : |rowCut16 e s i ξ| ≤ 1 := by
    unfold rowCut16
    rw [abs_mul,abs_of_nonneg (rotationRow16_mem e s i ξ).1,
      abs_of_nonneg (trialZeta_bounds _).1]
    exact (mul_le_of_le_one_left (trialZeta_bounds _).1
      (rotationRow16_mem e s i ξ).2).trans (trialZeta_bounds _).2
  exact (pow_le_pow_left₀ (by positivity)
    ((mul_le_of_le_one_left (norm_nonneg _) hp).trans
      ((complexProfile16_norm (P.im_le hd ht hz h)).trans (P.re_le hd ht he hz h))) 2).trans
    (le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)))

private lemma Q_side_sq (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    (hi : s = false ∨ i ≠ none) (hLd : L ≤ d) (he : Function.Injective e)
    {z : ℂ} (hz : z ∈ parameterBox)
    (h : rowCut16 e s i ξ ≠ 0) (hξη : ‖ξ-η‖ ≤ 1)
    (hw : |⟪ξ,ξ-η⟫_ℝ| ≤ ‖ξ-η‖ * |⟪ξ,w⟫_ℝ|)
    (hord : rowCut16 e s i η ≠ 0 → (P.Z t z η).re ≤ (P.Z t z ξ).re) :
    ‖P.Q t z ξ - P.Q t z η‖^2 ≤
      18000000 * rowLoss16 d L i ^ 2 * ‖ξ-η‖^2 * rowMajor16 e i w ξ := by
  rw [rowMajor16_eq hi h]
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (P.Q_side hd ht hLd he hz h hξη hw hord) 2).trans ?_
  have hh : (1+|⟪ξ,w⟫_ℝ|)^2 ≤ 2*(1+|⟪ξ,w⟫_ℝ|^2) := by nlinarith [sq_nonneg (1-|⟪ξ,w⟫_ℝ|)]
  have h₀ := mul_le_mul_of_nonneg_left hh (show 0 ≤
    9000000 * rowLoss16 d L i ^ 2 * ‖ξ-η‖^2 * envelope16 (coordinateAverage16 e) ξ^2
    by positivity)
  linarith


theorem Q_diff_sq (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    (hi : s = false ∨ i ≠ none) (hLd : L ≤ d) (he : Function.Injective e)
    {z : ℂ} (hz : z ∈ parameterBox) (ξ v : Ambient d) (hw : v = ‖v‖ • w) :
    ‖P.Q t z (ξ-v) - P.Q t z ξ‖^2 ≤ 18000000 * rowLoss16 d L i ^ 2 * min 1 (‖v‖^2) *
      (rowMajor16 e i w ξ + rowMajor16 e i w (ξ-v)) := by
  have hd' := trialLarge_pos hd
  have h₀ := rowMajor16_nonneg hd' e i w ξ
  have h₁ := rowMajor16_nonneg hd' e i w (ξ-v)
  by_cases hv : ‖v‖ ≤ 1
  · rw [min_eq_right (by nlinarith [norm_nonneg v] : ‖v‖^2 ≤ 1)]
    have hdir (u) : |⟪u,v⟫_ℝ| ≤ ‖v‖ * |⟪u,w⟫_ℝ| := by
      conv_lhs => rw [hw,real_inner_smul_right,abs_mul,abs_of_nonneg (norm_nonneg v)]
    have hleft (h : rowCut16 e s i ξ ≠ 0)
        (hord : rowCut16 e s i (ξ-v) ≠ 0 → (P.Z t z (ξ-v)).re ≤ (P.Z t z ξ).re) :=
      P.Q_side_sq hd ht hi hLd he hz h (η := ξ-v) (by simpa using hv)
        (w := w) (by simpa using hdir ξ) hord
    have hright (h : rowCut16 e s i (ξ-v) ≠ 0)
        (hord : rowCut16 e s i ξ ≠ 0 → (P.Z t z ξ).re ≤ (P.Z t z (ξ-v)).re) :=
      P.Q_side_sq hd ht hi hLd he hz h (η := ξ) (by simpa using hv)
        (w := w) (by simpa using hdir (ξ-v)) hord
    have hl (h : rowCut16 e s i ξ ≠ 0)
        (hord : rowCut16 e s i (ξ-v) ≠ 0 → (P.Z t z (ξ-v)).re ≤ (P.Z t z ξ).re) :
        ‖P.Q t z (ξ-v) - P.Q t z ξ‖^2 ≤
          18000000 * rowLoss16 d L i ^ 2 * ‖v‖^2 * rowMajor16 e i w ξ := by
      simpa [norm_sub_rev (P.Q t z ξ)] using hleft h hord
    have hr (h : rowCut16 e s i (ξ-v) ≠ 0)
        (hord : rowCut16 e s i ξ ≠ 0 → (P.Z t z ξ).re ≤ (P.Z t z (ξ-v)).re) :
        ‖P.Q t z (ξ-v) - P.Q t z ξ‖^2 ≤
          18000000 * rowLoss16 d L i ^ 2 * ‖v‖^2 * rowMajor16 e i w (ξ-v) := by
      simpa using hright h hord
    by_cases ho : rowCut16 e s i ξ ≠ 0
    · by_cases ho' : rowCut16 e s i (ξ-v) ≠ 0 → (P.Z t z (ξ-v)).re ≤ (P.Z t z ξ).re
      · exact (hl ho ho').trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h₁)
          (by positivity))
      · push Not at ho'
        exact (hr ho'.1 (fun _ => ho'.2.le)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h₀) (by positivity))
    · by_cases ho' : rowCut16 e s i (ξ-v) ≠ 0
      · exact (hr ho' (fun h => False.elim (ho h))).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h₀) (by positivity))
      · push Not at ho ho'
        rw [P.Q_eq,P.Q_eq,ho,ho',Complex.ofReal_zero,zero_mul,zero_mul,sub_zero,norm_zero,
          zero_pow (by decide : 2 ≠ 0)]
        positivity
  · rw [min_eq_left (by nlinarith : 1 ≤ ‖v‖^2),mul_one]
    have hK : 2 ≤ 18000000 * rowLoss16 d L i ^ 2 := by nlinarith [rowLoss16_one hd' i]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hK (add_nonneg h₀ h₁))
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    nlinarith [P.Q_sq hd ht hi he hz ξ w,P.Q_sq hd ht hi he hz (ξ-v) w,
      sq_nonneg (‖P.Q t z (ξ-v)‖ - ‖P.Q t z ξ‖)]
end RowLine16

end HighDimPolya.Quantitative
