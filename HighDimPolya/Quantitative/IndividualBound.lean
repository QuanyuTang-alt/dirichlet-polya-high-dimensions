/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.RowCommutator
import Mathlib.Tactic

/-! # Individual expected count bounds on all rotation rows -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Set Filter MeasureTheory
open scoped Topology Real ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {d L : ℕ} {e : Fin L → Fin d} {s : Bool} {i : AllRows16 d L} {t : ℝ}

private def individualConstant16 :=
  (3*10000000:ℝ)^3 * 5 * 36000000 * rowMass16 * transitionSlope16^2

private lemma individualConstant16_nonneg : 0 ≤ individualConstant16 := by
  have := rowMass16_nonneg
  unfold individualConstant16
  positivity

private lemma individual_budget16 (hd : trialStart ≤ d) (i : AllRows16 d (retainedDim d)) :
    ((rowSpeed16 (retainedDim d) (rowParts16 d (retainedDim d) i) * (1 / (3*scale d)))⁻¹)^3 *
        (5 * individualRowCost16 d (retainedDim d) i) ≤
    (individualConstant16 * 2^2 * 4^6) * (1 + Real.log d)^10 * scale d^25 *
      rowWeight16 d (retainedDim d) i := by
  let L := retainedDim d
  let G := rowGrowth16 d L i
  let m := rowParts16 d L i
  let T := 1+Real.log d
  have hd' := trialLarge_pos hd
  have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast hd'
  have hT : 1 ≤ T := le_add_of_nonneg_right (Real.log_nonneg hd₁)
  have hG : 0 < G := zero_lt_one.trans_le (rowGrowth16_one hd' i)
  have hs : 0 < scale d := by linarith [(trialLarge hd).2.1]
  have hK := individualConstant16_nonneg
  have hm : (m:ℝ) * G⁻¹ ≤ 4 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hG]
    exact rowParts16_le hd' i
  have hL : (L:ℝ) ≤ T^2 := retainedDim_le hd₁
  have h₁ : (L:ℝ)+1 ≤ 2 * T^2 := by linarith [one_le_pow₀ hT (n := 2)]
  calc
    _ = individualConstant16 * scale d^25 * (L:ℝ)^3 * ((L:ℝ)+1)^2 *
        ((m:ℝ) * G⁻¹)^6 * G⁻¹ := by
      change ((rowSpeed16 L m * (1 / (3*scale d)))⁻¹)^3 * (5 * individualRowCost16 d L i) = _
      unfold individualConstant16 rowSpeed16 individualRowCost16 rowLoss16
      rw [mul_inv_rev,inv_inv,one_div,inv_inv]
      change _ * (5 * (36000000 * (transitionSlope16 * (((L:ℝ)+1) * G))^2 *
        (rowMass16 * scale d ^ 22 * (G⁻¹)^9))) = _
      field_simp
    _ ≤ individualConstant16 * scale d^25 * (T^2)^3 * (2 * T^2)^2 *
        (4:ℝ)^6 * rowWeight16 d L i := by
      exact mul_le_mul (mul_le_mul (mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hL 3) (by positivity))
        (pow_le_pow_left₀ (by positivity) h₁ 2) (by positivity) (by positivity))
        (pow_le_pow_left₀ (by positivity) hm 6) (by positivity) (by positivity))
        (rowWeight16_le hd' i) (by positivity) (by positivity)
    _ = _ := by unfold T L; ring

variable {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)]

private lemma rowError16_matches (hd : trialStart ≤ d) (P : RowLine16 e s i)
    {j : Option (Fin d)} {neg : Bool} {z : Draw d} {b : GridBlock (rowParts16 d L i)}
    (hm : P.Matches j neg z b)
    (hg : ∀ x, Continuous (P.G t x)) (h₀ : ∀ x ξ, 0 ≤ P.G t x ξ)
    (h₁ : ∀ x, Integrable (P.G t x) (angularFrequencyMeasure d)) (y : ℝ) (v : UniformBlock) :
    rowError16 hd Ω t y e s i (Function.update z j (sampleBlock (b,orientedBlock neg v))) =
      countError Ω (P.G t (meanSix v)) (hg _) (h₀ _) (h₁ _) y := by
  let w := Function.update z j (sampleBlock (b,orientedBlock neg v))
  change countError Ω (rowSymbol16 e s i t (randomShift e w) (innerParameter w))
    (rowSymbol16_continuous _ _ _ _ _ _) (rowSymbol16_nonneg _ _ _ _ _ _)
    (rowSymbol16_integrable _ _ _ _ _ _ (trialLarge_pos hd)) y = _
  apply countError_congr16
  rw [show randomShift e w = _ from (hm v).1,show innerParameter w = _ from (hm v).2]
  rfl


/-- Uniform expected regularity in the level parameter, including the terminal central
row and every exceptional coordinate. The power ten accounts for two losses in the
rotation cutoff and three in the inverse speed, with L of order log² d. -/
theorem individualEstimate16 : ∃ K : ℝ, 0 ≤ K ∧ IndividualEstimate16 K 10 := by
  obtain ⟨K,hK,havg⟩ := sectorial_count_average
  let C := K * (individualConstant16 * 2^2 * 4^6)
  have hC : 0 ≤ C := by
    have := individualConstant16_nonneg
    unfold C
    positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [rowBudget16,retainedDim_bounds] with d hb hL
  intro hd Ω ho hp hf
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  intro e he t ht y y' hy hy' s i hi
  have hd' := trialLarge_pos hd
  have hL₀ : 0 < retainedDim d := by omega
  have hs := ho.measurableSet
  have hH := quantumHeatScale_pos hd' hs hp hf
  have hS : 0 < scale d := by linarith [(trialLarge hd).2.1]
  have hc := individualRowCost16_nonneg hd' i
  let m := rowParts16 d (retainedDim d) i
  let _ : NeZero m := ⟨(rowParts16_pos hd' i).ne'⟩
  let F := fun r => rowError16 hd Ω t r e s i
  let B := C * (1+Real.log d)^10 * scale d^25 * rowWeight16 d (retainedDim d) i
  let l := 1 / (3*scale d)
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨ι,a,_⟩ := exists_hilbertBasis ℂ (ComplexDomainL2 Ω)
  let : Countable ι := hilbertBasis_countable_of_separable a
  obtain ⟨κ,c,_⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (angularFrequencyMeasure d))
  let : Countable κ := hilbertBasis_countable_of_separable c
  obtain ⟨j,neg,hline⟩ := rowLine16_exists hL₀ hL.2 he hi
  have hord (u v : ℝ) (hu : u ∈ levelRange d) (hv : v ∈ levelRange d) (huv : u ≤ v) :
      |∫ z, F v z - F u z ∂drawLaw d| ≤ B * (v-u) * quantumHeatScale Ω := by
    have hF : Integrable (fun z => F v z-F u z) (drawLaw d) :=
      (rowError16_integrable hd ht hv he hs s i).sub (rowError16_integrable hd ht hu he hs s i)
    refine integral_draw_of_directedCell j m neg hF ?_
    filter_upwards [ae_draw_mem d] with z hz
    intro b
    obtain ⟨P,hp'⟩ := hline z hz b
    obtain ⟨D,hD⟩ := P.sectorial hd hL₀ ht
    have hg (x) : Continuous (P.G t x) := rowSymbol16_continuous _ _ _ _ _ _
    have h₀ (x ξ) : 0 ≤ P.G t x ξ := rowSymbol16_nonneg _ _ _ _ _ _ _
    have h₁ (x) : Integrable (P.G t x) (angularFrequencyMeasure d) :=
      rowSymbol16_integrable _ _ _ _ _ _ hd'
    have hl : 0 < l := by unfold l; positivity
    have hu' : 3*l ≤ u := by
      refine le_trans ?_ hu.1
      unfold l
      field_simp
      exact le_rfl
    have hB : 0 ≤ 5 * individualRowCost16 d (retainedDim d) i * quantumHeatScale Ω := by positivity
    have hA := havg hs D hg h₀ h₁ a c hl hu' huv hB
      (fun q hq => P.Q_energy hd ht hi hL₀ hL.2 he hb hs hp hf _ hq (hD q hq) c)
    refine le_trans (le_of_eq ?_) (hA.trans ?_)
    · refine congrArg (fun x : ℝ => |x|) (integral_congr_ae ?_)
      filter_upwards with r
      exact congrArg₂ (· - ·) (rowError16_matches (Ω := Ω) hd P hp' hg h₀ h₁ v r)
        (rowError16_matches (Ω := Ω) hd P hp' hg h₀ h₁ u r)
    · have hT := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (individual_budget16 hd i) hK) (sub_nonneg.mpr huv)) hH.le
      unfold B C l
      exact le_trans (le_of_eq (by ring)) (hT.trans_eq (by ring))
  rcases le_total y' y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact hord y' y hy' hy h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    have h₀ := hord y y' hy hy' h
    rw [← abs_neg,← integral_neg] at h₀
    simp only [neg_sub] at h₀
    exact h₀

end HighDimPolya.Quantitative
