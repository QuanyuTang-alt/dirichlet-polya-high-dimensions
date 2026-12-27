/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.SectorResolvent
public import HighDimPolya.Quantitative.PairProfile
public import HighDimPolya.Quantitative.LinearPath
import Mathlib.Tactic

/-! # The continued single-row multiplier and its sector bound -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate Topology NNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false


variable {d L : ℕ} {e : Fin L → Fin d} {i : AllRows16 d L} {y t : ℝ}

def singleRate16 (d L : ℕ) (i : AllRows16 d L) :=
  singleSpeed16 L (rowParts16 d L i) * pairKappa16

lemma singleRate16_pos (hd : 0 < d) (hL : 0 < L) (i : AllRows16 d L) :
    0 < singleRate16 d L i :=
  mul_pos (singleSpeed16_pos hL (rowParts16_pos hd i)) pairKappa16_pos

lemma singleRate16_inv (i : AllRows16 d L) :
    (singleRate16 d L i)⁻¹ ≤ 2880000000 * (L:ℝ) * rowCost16 i := by
  rw [singleRate16,singleSpeed16,pairKappa16,mul_inv_rev,inv_inv]
  norm_num
  linarith only [mul_le_mul_of_nonneg_left (rowParts16_cost i) (Nat.cast_nonneg L : (0:ℝ) ≤ L)]

def continuedCut16 (e : Fin L → Fin d) (i : AllRows16 d L) (y : ℝ) (ξ : Ambient d) :=
  rowCut16 e false i ξ / (y * envelope16 (coordinateAverage16 e) ξ)

namespace RowLine16
variable (P : RowLine16 e false i)

def continued16 (t y : ℝ) :=
  quadraticSymbol16 (continuedCut16 e i y) (P.A t) (P.B t) (P.C t)

lemma continued16_real (t y x : ℝ) (ξ : Ambient d) :
    P.continued16 t y x ξ =
      ((P.G t x ξ / (y * envelope16 (coordinateAverage16 e) ξ) : ℝ):ℂ) := by
  rw [continued16,quadraticSymbol16,phase16_real,complexProfile16_real,P.G_eq,
    continuedCut16,← Complex.ofReal_mul]
  congr 1
  ring

lemma cut_bound16 (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    (hy : y ∈ levelRange d) (he : Function.Injective e) (ξ : Ambient d) :
    0 ≤ continuedCut16 e i y ξ ∧ continuedCut16 e i y ξ * profile16 (P.A t ξ) ≤ 1 := by
  have h₀ : P.x₀ ∈ Icc (0:ℝ) 1 := by simpa using P.xmem 0 (by simp)
  have h := trial_envelope_quotient hd ht h₀.1 he (P.mem 0 (by simp)) hy
    (rotationRow16_mem e false i ξ) ξ
  have heq : continuedCut16 e i y ξ * profile16 (P.A t ξ) =
      rotationRow16 e false i ξ * trialSymbol d t (frameShift16 e (P.u 0)) P.x₀ ξ /
        (y * envelope16 (coordinateAverage16 e) ξ) := by
    unfold continuedCut16 A base rowCut16 trialSymbol
    rw [div_mul_eq_mul_div,mul_assoc]
  rw [← heq] at h
  exact ⟨nonneg_of_mul_nonneg_left h.1 (profile16_pos _),h.2⟩


lemma continued16_sector (h : P.Strong) (hd : trialStart ≤ d)
    (ht : |t| ≤ 8 * Real.log (scale d)) (hy : y ∈ levelRange d)
    (he : Function.Injective e) {z : ℂ} (hz : z ∈ parameterBox)
    {ξ : Ambient d} (hξ : ξ ∈ retainedRow16 e i) :
    let u := P.continued16 t y z ξ
    pairKappa16 * ‖u‖^2 ≤ u.re ∧
      (singleRate16 d L i*z.im)*‖u‖^2 ≤ -(1:ℝ)*u.im := by
  have hp : rowCut16 e false i ξ ≠ 0 := (show 0 < rowCut16 e false i ξ from hξ).ne'
  have hr : 0 ≤ singleSpeed16 L (rowParts16 d L i) := by unfold singleSpeed16;positivity
  have h' := P.cut_bound16 hd ht hy he ξ
  rw [singleRate16,mul_right_comm]
  apply (pairProfile16_sector (z := P.Z t z ξ) (mul_nonneg hr hz.2.1) (by norm_num : |(1:ℝ)| = 1)
    _ _ h'.1 h'.2 (phase16_re_bound (parameterBox_subset hz) _ (P.B_C hd ht hp).1)).2
  · simpa using P.strong_phase h hd ht hz hp
  · simpa using (neg_le_abs _).trans (P.im_le hd ht hz hp)


theorem continued16_path (hd : trialStart ≤ d)
    (ht : |t| ≤ 8 * Real.log (scale d)) (hy : y ∈ levelRange d)
    (he : Function.Injective e) :
    ∃ Q : ℂ → Lp ℂ ⊤ ((angularFrequencyMeasure d).restrict (retainedRow16 e i)),
      DifferentiableOn ℂ Q directionBox16 ∧ ∀ z ∈ parameterBox,
      (Q z : Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d).restrict (retainedRow16 e i)]
        P.continued16 t y z := by
  let p := continuedCut16 e i y
  let f := P.continued16 t y
  let slope := quadraticSlope16 p (P.A t) (P.B t) (P.C t)
  have hp : Measurable p := by
    unfold p continuedCut16 rowCut16
    have hb := (rotationRow16_continuous e false i).measurable
    have hz := trialZeta_smooth.continuous.measurable
    have henv := (continuous_envelope16 (continuous_coordinateAverage16 e)).measurable
    fun_prop
  have hθ := trialTheta_smooth.continuous
  have ha : Continuous (P.A t) := by unfold A; fun_prop
  have hb : Continuous (P.B t) := by unfold B; fun_prop
  have hc : Continuous (P.C t) := continuous_const
  have hf (z : ℂ) : Measurable (f z) := by
    change Measurable (quadraticSymbol16 p (P.A t) (P.B t) (P.C t) z)
    unfold quadraticSymbol16 complexProfile16 phase16 profileDen16
    fun_prop
  have hm (z : ℂ) : Measurable (slope z) := by
    unfold slope quadraticSlope16
    simp only [complexQ16,complexProfile16,phase16,profileDen16]
    fun_prop
  have ho : IsOpen directionBox16 := isOpen_Ioo.reProdIm isOpen_Ioo
  have hbase : (0:ℂ) ∈ directionBox16 := ⟨by norm_num,by norm_num⟩
  have hbc (ξ : Ambient d) (hξ : ξ ∈ retainedRow16 e i) :=
    (P.B_C hd ht (show 0 < rowCut16 e false i ξ from hξ).ne').1
  have hbd (z : ℂ) (hz : z ∈ directionBox16) (ξ : Ambient d) (hξ : ξ ∈ retainedRow16 e i) :
      ‖f z ξ‖ ≤ 17 := by
    have h₀ := (mul_le_mul_of_nonneg_left (strictMono_profile16.monotone
      (phase16_re_bound hz _ (hbc ξ hξ))) (by norm_num : (0:ℝ) ≤ 2)).trans
        (profile16_succ (P.A t ξ))
    have h₁ := P.cut_bound16 hd ht hy he ξ
    have h₂ := complexProfile16_norm (phase16_im_bound hz (P.A t ξ) (hbc ξ hξ))
    unfold f continued16
    rw [quadraticSymbol16,norm_mul,Complex.norm_real,Real.norm_of_nonneg h₁.1]
    linarith only [mul_le_mul_of_nonneg_left (h₂.trans h₀) h₁.1,h₁.2]
  obtain ⟨Q,hQ,hfQ⟩ := complex_lp_top_holomorphic_restrict (angularFrequencyMeasure d)
    (retainedRow16_open e i).measurableSet ho 0 hbase f slope hf hm
    (fun _ hz ξ hξ => quadraticSymbol16_deriv hz (fun _ => hbc ξ hξ))
    (by norm_num : (0:ℝ) ≤ 17) hbd
  exact ⟨Q,hQ,fun z hz => (hfQ z (parameterBox_subset hz)).1⟩

end RowLine16

end HighDimPolya.Quantitative
end
end
