/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.PairLine
import Mathlib.Tactic

/-! # Signed frequency quotients on the complex line -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Set Filter MeasureTheory
open scoped Topology Real ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {d L : ℕ} {e : Fin L → Fin d} {k j : Fin L} {t h y l r σ : ℝ} {u : PlaneVelocity}
  {i : AllRows16 d L}

def pairPrefactor16 (e : Fin L → Fin d) (y : ℝ) (i : AllRows16 d L) (ξ : Ambient d) :=
  rowCut16 e false i ξ / (y * envelope16 (coordinateAverage16 e) ξ)

lemma pairPrefactor16_continuous (hd : trialStart ≤ d) (hy : y ∈ levelRange d)
    (e : Fin L → Fin d) (i : AllRows16 d L) :
    Continuous (pairPrefactor16 e y i) := by
  have hy' : 0 < y := lt_of_lt_of_le (one_div_pos.mpr (by linarith [(trialLarge hd).2.1])) hy.1
  exact ((rotationRow16_continuous e false i).mul
    (trialZeta_smooth.continuous.comp ((continuous_norm.pow 2).div_const _))).div
    (continuous_const.mul (continuous_envelope16 (continuous_coordinateAverage16 e)))
    (fun ξ => (mul_pos hy' (envelope16_pos (trialLarge_pos hd) _ _)).ne')

lemma pairPrefactor16_nonneg (hd : trialStart ≤ d) (hy : y ∈ levelRange d)
    (e : Fin L → Fin d) (i : AllRows16 d L) (ξ : Ambient d) :
    0 ≤ pairPrefactor16 e y i ξ := by
  have hy' : 0 < y := lt_of_lt_of_le (one_div_pos.mpr (by linarith [(trialLarge hd).2.1])) hy.1
  exact div_nonneg (mul_nonneg (rotationRow16_mem e false i ξ).1 (trialZeta_bounds _).1)
    (mul_pos hy' (envelope16_pos (trialLarge_pos hd) _ _)).le

lemma pairPrefactor16_compact (hd : trialStart ≤ d) (e : Fin L → Fin d) (y : ℝ)
    (i : AllRows16 d L) :
    HasCompactSupport (pairPrefactor16 e y i) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:Ambient d) (2*(d:ℝ))) ?_
  intro ξ h
  have h₀ : rowCut16 e false i ξ ≠ 0 := by
    intro h'
    exact h (by simp [pairPrefactor16,h'])
  simpa [Metric.mem_closedBall] using rowCut16_norm (trialLarge_pos hd) h₀

namespace PairLine16

variable (P : PairLine16 e k j h u l r)
  (S : AllRows16 d L → Set (Ambient d))

def quotient (t y : ℝ) (i : AllRows16 d L) :=
  quadraticSymbol16 ((S i).indicator (pairPrefactor16 e y i)) (P.A t) (P.B t) (P.C t)

lemma quotient_real (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    (he : Function.Injective e) (hy : y ∈ levelRange d) (i : AllRows16 d L)
    {x : ℝ} (hx : x ∈ Icc l r) (ξ : Ambient d) :
    P.quotient S t y i x ξ =
      Complex.ofReal ((S i).indicator
        ((rotationData16 hd ht P.inner_nonneg he (P.param_mem x hx) hy).quotient i) ξ) := by
  rw [quotient,quadraticSymbol16,phase16_real,complexProfile16_real,← Complex.ofReal_mul,
    P.real_argument]
  congr 1
  by_cases hξ : ξ ∈ S i
  · rw [indicator_of_mem hξ,indicator_of_mem hξ,rotationData16_quotient,
      pairPrefactor16,rowCut16,trialSymbol]
    ring
  · simp [hξ]

variable {P S} {ξ : Ambient d} {z : ℂ}

lemma Directed.phase_signed (hs : P.Directed σ S) (hd : trialStart ≤ d)
    (ht : |t| ≤ 8 * Real.log (scale d)) (hξ : ξ ∈ S i)
    (hz : z ∈ Icc l r ×ℂ Icc 0 1) :
    8*(pairSpeed16 L h*z.im) ≤ -σ*(P.Z t z ξ).im ∧ -σ*(P.Z t z ξ).im ≤ 1 := by
  obtain ⟨hl,hu⟩ := hs.slope hd ht hξ hz.1
  rw [Z,phase16_im]
  constructor
  · linarith [mul_le_mul_of_nonneg_right hl hz.2.1]
  · linarith [mul_le_mul_of_nonneg_right hu hz.2.1,hz.2.2]

lemma Directed.quotient_sector (hs : P.Directed σ S) (hσ : |σ| = 1)
    (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d)) (he : Function.Injective e)
    (hy : y ∈ levelRange d) (i : AllRows16 d L) (hz : z ∈ Icc l r ×ℂ Icc 0 1)
    (ξ : Ambient d) :
    let v := P.quotient S t y i z ξ
    ‖v‖ ≤ 17 ∧ pairKappa16 * ‖v‖^2 ≤ v.re ∧ pairGamma16 L h z.im * ‖v‖^2 ≤ -σ*v.im := by
  intro v
  by_cases hξ : ξ ∈ S i
  · obtain ⟨h₀,h₁⟩ := hs.phase_signed hd ht hξ hz
    have h₂ := pairPrefactor16_nonneg hd hy e i ξ
    have hx : pairPrefactor16 e y i ξ *
        profile16 (P.A t ξ - P.B t ξ*z.re - P.C t ξ*z.re^2) ≤ 1 := by
      rw [P.real_argument]
      have hh := (trial_envelope_quotient hd ht P.inner_nonneg he (P.param_mem z.re hz.1)
        hy (rotationRow16_mem e false i ξ) ξ).2
      unfold pairPrefactor16 rowCut16
      unfold trialSymbol at hh
      exact (le_of_eq (by ring)).trans hh
    have hr : (P.Z t z ξ).re ≤ P.A t ξ - P.B t ξ*z.re - P.C t ξ*z.re^2 + 1 := by
      rw [Z,phase16_re]
      have h₃ : z.im^2 ≤ 1 := pow_le_one₀ hz.2.1 hz.2.2
      linarith [mul_le_mul (P.C_bounds hd ht ξ).2 h₃ (sq_nonneg _) (by norm_num)]
    unfold v quotient
    rw [quadraticSymbol16,indicator_of_mem hξ]
    exact pairProfile16_sector (mul_nonneg (pairSpeed16_pos (Fin.pos k) P.hmem.1).le hz.2.1)
      hσ h₀ h₁ h₂ hx hr
  · simp [v,quotient,quadraticSymbol16,hξ]



abbrev localMeasure16 (e : Fin L → Fin d) (i : AllRows16 d L) :=
  (angularFrequencyMeasure d).restrict (retainedRow16 e i)

/-- The open rectangle is independent of the selected signs. -/
theorem Directed.quotient_extension (hs : P.Directed σ S) (hσ : |σ| = 1)
    (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    (hy : y ∈ levelRange d) (hS : ∀ i, MeasurableSet (S i)) (i : AllRows16 d L) :
    ∃ Q : ℂ → Lp ℂ ⊤ (localMeasure16 e i), DifferentiableOn ℂ Q directionBox16 ∧
      ∀ z ∈ directionBox16, (Q z : Ambient d → ℂ) =ᵐ[localMeasure16 e i] P.quotient S t y i z := by
  let p := (S i).indicator (pairPrefactor16 e y i)
  let f := P.quotient S t y i
  let slope := quadraticSlope16 p (P.A t) (P.B t) (P.C t)
  have hc := pairPrefactor16_continuous hd hy e i
  have hp : Measurable p := hc.measurable.indicator (hS i)
  have hθ := trialTheta_smooth.continuous
  have ha : Continuous (P.A t) := by unfold A; fun_prop
  have hb : Continuous (P.B t) := by unfold B; fun_prop
  have hh : Continuous (P.C t) := continuous_const
  have hf (z) : Measurable (f z) := by
    change Measurable (quadraticSymbol16 p (P.A t) (P.B t) (P.C t) z)
    unfold quadraticSymbol16 complexProfile16 profileDen16 phase16
    fun_prop
  have hm (z) : Measurable (slope z) := by
    unfold slope quadraticSlope16
    simp only [complexQ16,complexProfile16,phase16,profileDen16]
    fun_prop
  have ho : IsOpen directionBox16 := isOpen_Ioo.reProdIm isOpen_Ioo
  have hbase : (0:ℂ) ∈ directionBox16 := ⟨by norm_num,by norm_num⟩
  have hbc (ξ) (h : p ξ ≠ 0) : |P.B t ξ| + 4*|P.C t ξ| ≤ 1/2 :=
    hs.B_C hσ hd ht (i := i) (by by_contra hξ; exact h (by simp [p,hξ]))
  have hK := pairPrefactor16_compact hd e y i
  obtain ⟨R,hR⟩ := (hK.mul_right (f' := fun ξ => profile16 (P.A t ξ + 1))).exists_bound_of_continuous
    (hc.mul (continuous_profile16.comp (ha.add continuous_const)))
  have hR₀ := (norm_nonneg _).trans (hR 0)
  have hbd (z : ℂ) (hz : z ∈ directionBox16) (ξ : Ambient d) :
      ‖f z ξ‖ ≤ 2 * R := by
    by_cases hx : p ξ = 0
    · change ‖quadraticSymbol16 p _ _ _ _ _‖ ≤ _
      simp [quadraticSymbol16,hx,hR₀]
    have hx' : ξ ∈ S i := by by_contra hh'; exact hx (by simp [p,hh'])
    have hu := (complexProfile16_norm (phase16_im_bound hz (P.A t ξ) (hbc ξ hx))).trans
      (mul_le_mul_of_nonneg_left (strictMono_profile16.monotone
        (phase16_re_bound hz _ (hbc ξ hx))) (by norm_num))
    have hr := hR ξ
    simp only [Pi.mul_apply,norm_mul,Real.norm_eq_abs,
      abs_of_nonneg (profile16_pos _).le] at hr
    change ‖quadraticSymbol16 p _ _ _ _ _‖ ≤ _
    rw [quadraticSymbol16,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      show p ξ = _ from indicator_of_mem hx' (pairPrefactor16 e y i)]
    linarith [mul_le_mul_of_nonneg_left hu (abs_nonneg (pairPrefactor16 e y i ξ))]
  obtain ⟨Q,hQ,hQ'⟩ := complex_lp_top_holomorphic_restrict (angularFrequencyMeasure d)
    (retainedRow16_open e i).measurableSet ho 0 hbase f slope hf hm
    (fun _ hz ξ _ => quadraticSymbol16_deriv hz (hbc ξ))
    (mul_nonneg (by norm_num) hR₀) (fun z hz ξ _ => hbd z hz ξ)
  exact ⟨Q,hQ,fun z hz => (hQ' z hz).1⟩

end PairLine16

end HighDimPolya.Quantitative
