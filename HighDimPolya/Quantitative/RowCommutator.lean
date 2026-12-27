/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.RowDifference
public import HighDimPolya.Quantitative.HeatFrame
import Mathlib.Tactic

/-! # Uniform Hilbert–Schmidt control of the complex row commutators -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Set Filter MeasureTheory
open scoped Topology Real ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {d L : ℕ} {e : Fin L → Fin d} {s : Bool} {i : AllRows16 d L} {t : ℝ}

lemma rowBudget16 : ∀ᶠ d : ℕ in atTop,
    9*Real.log d ≤ badRate16 * retainedDim d := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (9 / badRate16))] with d h
  have h' : 9 / badRate16 ≤ Real.log d := h
  have hpos := badRate16_pos
  have hx : 0 ≤ Real.log d := le_trans (by positivity) h'
  have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ hpos).mp h') hx
  have hu := mul_le_mul_of_nonneg_left (Nat.le_ceil ((Real.log d)^2)) hpos.le
  unfold retainedDim
  linarith only [hm,hu]

def rowMass16 := (1 + ((2:ℕ).factorial:ℝ)) * (3 * directionMoment16 10 + Real.exp 1)

lemma rowMass16_nonneg : 0 ≤ rowMass16 := by
  have := directionMoment16_nonneg 10
  unfold rowMass16
  positivity

lemma rowMajor16_integral (hd : 16 ≤ d) (hL : 0 < L) (he : Function.Injective e)
    (hb : 9*Real.log d ≤ badRate16 * L) (i : AllRows16 d L) {w : Ambient d} (hw : ‖w‖ = 1) :
    Integrable (rowMajor16 e i w) (angularFrequencyMeasure d) ∧
    (∫ ξ, rowMajor16 e i w ξ ∂angularFrequencyMeasure d) ≤
      rowMass16 * scale d ^ 22 * ((rowGrowth16 d L i)⁻¹)^9 * radialWeylDensity d := by
  have hd' : 0 < d := by omega
  have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast hd'
  obtain ⟨hi,h⟩ := envelope16_moment hd hL e (j := 2) (Or.inr rfl) 2 hw
  have hR : MeasurableSet (rowRegion16 e i) := by
    unfold rowRegion16
    split
    · exact MeasurableSet.univ
    · exact bad16_measurable _
  refine ⟨hi.indicator hR,?_⟩
  have hW := (radialWeylDensity_pos hd').le
  unfold rowMajor16
  rw [integral_indicator hR,rowRegion16]
  split
  · rename_i h₀
    rw [Measure.restrict_univ,h₀,inv_one,one_pow,mul_one]
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (by positivity : 0 ≤ scale d ^ 22)) hW)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le) (by positivity)
  · have hl := Real.log_nonneg hd₁
    have hh := envelope16_bad_moment hd he hL (by linarith) (j := 2) (Or.inr rfl) 2 hw
    have he' : Real.exp (-badRate16 * L) ≤ ((d:ℝ)⁻¹)^9 := by
      rw [neg_mul,Real.exp_neg,inv_pow]
      apply inv_anti₀ (by positivity : (0:ℝ) < (d:ℝ)^9)
      calc
        _ = Real.exp (9 * Real.log d) := by
          simpa [Real.exp_log (show (0:ℝ) < d by positivity)] using
            (Real.exp_natCast_mul 9 (Real.log d)).symm
        _ ≤ _ := Real.exp_le_exp.mpr hb
    have hn : 0 ≤ rowMass16 * scale d ^ 22 := mul_nonneg rowMass16_nonneg (by positivity)
    have hm := rowGrowth16_one hd' i
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (he'.trans
      (pow_le_pow_left₀ (by positivity)
        (inv_anti₀ (by linarith : 0 < rowGrowth16 d L i) (rowGrowth16_le hd' i)) 9)) hn) hW)

lemma rowDirection16 (hd : 0 < d) (v : Ambient d) :
    ∃ w : Ambient d, ‖w‖ = 1 ∧ v = ‖v‖ • w := by
  by_cases hv : v = 0
  · subst v
    exact ⟨EuclideanSpace.single ⟨0,hd⟩ 1,by simp [EuclideanSpace.single],by simp⟩
  exact ⟨‖v‖⁻¹ • v,by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)],(smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v).symm⟩

def individualRowCost16 (d L : ℕ) (i : AllRows16 d L) :=
  36000000 * rowLoss16 d L i ^ 2 *
    (rowMass16 * scale d ^ 22 * ((rowGrowth16 d L i)⁻¹)^9)

lemma individualRowCost16_nonneg (hd : 0 < d) (i : AllRows16 d L) : 0 ≤ individualRowCost16 d L i := by
  have h₀ : 0 < rowGrowth16 d L i := zero_lt_one.trans_le (rowGrowth16_one hd i)
  have := rowMass16_nonneg
  unfold individualRowCost16
  positivity


variable {Ω : Set (Ambient d)}

namespace RowLine16
variable (P : RowLine16 e s i)

lemma Q_lintegral (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    (hi : s = false ∨ i ≠ none) (hL : 0 < L) (hLd : L ≤ d) (he : Function.Injective e)
    (hb : 9*Real.log d ≤ badRate16 * L)
    {z : ℂ} (hz : z ∈ parameterBox) (v : Ambient d) :
    (∫⁻ ξ, ENNReal.ofReal (‖(P.Q t z (ξ-v) - P.Q t z ξ) * domainFourierIndicator Ω v‖^2)
      ∂angularFrequencyMeasure d) ≤
      ENNReal.ofReal (individualRowCost16 d L i * radialWeylDensity d *
        (‖domainFourierIndicator Ω v‖^2 * min 1 (‖v‖^2))) := by
  have hd' := trialLarge_pos hd
  have hd₀ : 16 ≤ d := by
    have h₀ : (16:ℝ) ≤ d := by linarith [(trialLarge hd).1]
    exact_mod_cast h₀
  obtain ⟨w,hw,hv⟩ := rowDirection16 hd' v
  obtain ⟨hM,hM'⟩ := rowMajor16_integral hd₀ hL he hb i hw
  let A := 18000000 * rowLoss16 d L i ^ 2 * min 1 (‖v‖^2)
  let B := ‖domainFourierIndicator Ω v‖^2
  let M := rowMajor16 e i w
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := sq_nonneg _
  have hN : ∀ ξ, 0 ≤ M ξ := rowMajor16_nonneg hd' e i w
  calc
    _ ≤ ∫⁻ ξ, ENNReal.ofReal (A * (M ξ + M (ξ-v)) * B) ∂angularFrequencyMeasure d := by
      refine lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal ?_
      rw [norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (P.Q_diff_sq hd ht hi hLd he hz ξ v hv) hB
    _ = ENNReal.ofReal (A * ((∫ ξ, M ξ ∂angularFrequencyMeasure d) +
        (∫ ξ, M ξ ∂angularFrequencyMeasure d)) * B) := by
      have hM₁ : Integrable (fun ξ => M ξ + M (ξ-v)) (angularFrequencyMeasure d) :=
        hM.add (hM.comp_sub_right v)
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((hM₁.const_mul A).mul_const B)
        (ae_of_all _ fun ξ => mul_nonneg (mul_nonneg hA (add_nonneg (hN ξ) (hN _))) hB),
        integral_mul_const,integral_const_mul,integral_add hM (hM.comp_sub_right v),
        integral_sub_right_eq_self]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add hM' hM') hA) hB).trans_eq ?_
      unfold individualRowCost16 A B
      ring




variable [IsFiniteMeasure (volume.restrict Ω)]

private lemma commutator_energy (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (q : Lp ℂ ∞ (angularFrequencyMeasure d)) {z : ℂ}
    (hq : (q : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] P.Q t z)
    {κ : Type*} [Countable κ] (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (fourierMultiplierCommutator hs q) c =
      ∫⁻ v, ∫⁻ ξ, ENNReal.ofReal
        (‖(P.Q t z (ξ-v) - P.Q t z ξ) * domainFourierIndicator Ω v‖^2)
        ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d := by
  rw [fourierMultiplierCommutator_energy_kernel]
  let μ := angularFrequencyMeasure d
  let f := fun (v ξ : Ambient d) => ENNReal.ofReal
    (‖(P.Q t z (ξ-v) - P.Q t z ξ) * domainFourierIndicator Ω v‖^2)
  have hQ : Measurable (P.Q t z) := by
    have h₀ := (rotationRow16_continuous e s i).measurable
    have h₁ := trialZeta_smooth.continuous.measurable
    have h₂ := trialTheta_smooth.continuous.measurable
    unfold Q quadraticSymbol16 complexProfile16 profileDen16 phase16 A B C rowCut16
    fun_prop
  have hm : Measurable (Function.uncurry f) := by
    have := (domainFourierIndicator_continuous hs hf).measurable
    unfold f Function.uncurry
    fun_prop
  refine Eq.trans ?_ (lintegral_lintegral_swap (μ := μ) (ν := μ) hm.aemeasurable).symm
  apply lintegral_congr_ae
  filter_upwards [hq] with ξ hξ
  let : (angularFrequencyMeasure d).IsNegInvariant := by
    constructor
    change Measure.map Neg.neg (angularFrequencyMeasure d) = _
    rw [angularFrequencyMeasure,Measure.map_smul _ measurable_neg.aemeasurable,
      Measure.map_neg_eq_self]
  have h' := lintegral_sub_left_eq_self (μ := angularFrequencyMeasure d) (fun v => f v ξ) ξ
  refine Eq.trans ?_ h'
  apply lintegral_congr_ae
  filter_upwards [hq] with η hη
  simp [f,hξ,hη]

theorem Q_energy (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    (hi : s = false ∨ i ≠ none) (hL : 0 < L) (hLd : L ≤ d) (he : Function.Injective e)
    (hb : 9*Real.log d ≤ badRate16 * L)
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    (q : Lp ℂ ∞ (angularFrequencyMeasure d)) {z : ℂ} (hz : z ∈ parameterBox)
    (hq : (q : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] P.Q t z)
    {κ : Type*} [Countable κ] (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy (fourierMultiplierCommutator hs q) c ≤
      ENNReal.ofReal (5 * individualRowCost16 d L i * quantumHeatScale Ω) := by
  rw [P.commutator_energy hs hf q hq c]
  refine (lintegral_mono (P.Q_lintegral hd ht hi hL hLd he hb hz)).trans ?_
  have hd' := trialLarge_pos hd
  have hc := individualRowCost16_nonneg hd' i
  have hW := (radialWeylDensity_pos hd').le
  have hI : Integrable (fun v => ‖domainFourierIndicator Ω v‖^2 * min 1 (‖v‖^2))
      (angularFrequencyMeasure d) := by
    apply (integrable_domainFourierIndicator_sq hs hf).mul_bdd (c := 1)
      (by fun_prop)
    filter_upwards with v
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ min 1 (‖v‖^2))]
    exact min_le_left _ _
  rw [← ofReal_integral_eq_lintegral_ofReal (hI.const_mul (individualRowCost16 d L i * radialWeylDensity d))
    (ae_of_all _ fun v => by positivity),integral_const_mul,mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  have h₀ := projectedLoss16_id_scale hd' hs hp hf
  simp only [projectedLoss16,one_pow,one_mul,ContinuousLinearMap.id_apply] at h₀
  exact (mul_le_mul_of_nonneg_left h₀ hc).trans_eq (by ring)

end RowLine16

end HighDimPolya.Quantitative
