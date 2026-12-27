/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.Selection
public import HighDimPolya.Quantitative.RotationEnergy
import Mathlib.Tactic

/-! # Averaged kernel energy at a selected scale -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {e : Fin L → Fin d}

variable {Ω : Set (Ambient d)} {ρ : ℝ}

def atScale16 (e : Fin L → Fin d) (J : PlaneList L) (ρ : ℝ)
    (n : ℕ) (ξ η : Ambient d) : Set (Draw d) :=
  {z | ∃ k i, selected e J ρ n k i ξ η z}

lemma atScale16_measurable (e : Fin L → Fin d) (J : PlaneList L) (ρ : ℝ)
    (n : ℕ) (ξ η : Ambient d) : MeasurableSet (atScale16 e J ρ n ξ η) := by
  unfold atScale16
  simp only [ofPred_exists]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun i =>
    selected_measurable e J ρ n k i measurable_id measurable_const measurable_const

/-- A selected matrix entry on the first L rows and columns, with the
fourth heat difference applied and with all square labels combined. -/
def pickedEntry (e : Fin L → Fin d) (J : PlaneList L) (ρ : ℝ) (n : ℕ)
    (Ω : Set (Ambient d)) (ξ η : Ambient d) (z : Draw d) (i j : Fin L) : ℂ :=
  (atScale16 e J ρ n ξ η).indicator (fun _ =>
    ((1-Real.exp (-projMass e (ξ-η) / ρ^2))^4 : ℝ) *
    rotationKernel16 e Ω (some (firstSlot16 d i)) (some (firstSlot16 d j)) ξ η) z

def pickedEnergy (e : Fin L → Fin d) (J : PlaneList L) (ρ : ℝ) (n : ℕ)
    (Ω : Set (Ambient d)) (ξ η : Ambient d) (z : Draw d) : ℝ :=
  ∑ i, ∑ j, ‖pickedEntry e J ρ n Ω ξ η z i j‖^2

theorem pickedEnergy_le (e : Fin L → Fin d) (J : PlaneList L) (ρ : ℝ) (n : ℕ)
    (Ω : Set (Ambient d)) (ξ v : Ambient d) (z : Draw d) :
    pickedEnergy e J ρ n Ω ξ (ξ-v) z ≤ (atScale16 e J ρ n ξ (ξ-v)).indicator
      (fun _ => filterSquare ρ (projMass e v) * rotationEnergy16 e Ω ξ v) z := by
  unfold pickedEnergy pickedEntry
  by_cases ha : z ∈ atScale16 e J ρ n ξ (ξ-v)
  · simp only [Set.indicator_of_mem ha,sub_sub_self,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,mul_pow,sq_abs,← pow_mul,show 4*2 = 8 by decide,← Finset.mul_sum]
    rw [← rotationKernel16_norm]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
      (filterSquare_bounds (projMass_nonneg e v)).1
    let j := fun a : Fin L => some (firstSlot16 d a)
    have hj : Function.Injective j := fun a b h => Fin.ext (congrArg (fun i : RotationIndex16 d L => i.val) (Option.some.inj h))
    rw [← Finset.sum_image (f := fun l =>
      ‖rotationKernel16 e Ω (some (firstSlot16 d i)) l ξ (ξ-v)‖^2) hj.injOn]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  · simp [ha]

theorem pickedEnergy_mean (hL : 0 < L) (he : Function.Injective e) (J : PlaneList L)
    (hρ : 0 < ρ) (n : ℕ) (Ω : Set (Ambient d)) (ξ v : Ambient d) :
    (∫⁻ z, ENNReal.ofReal (pickedEnergy e J ρ n Ω ξ (ξ-v) z) ∂drawLaw d) ≤
      ENNReal.ofReal (planeLoss L * ((1:ℝ)/2)^(16*n)) *
        ENNReal.ofReal (rotationEnergy16 e Ω ξ v) := by
  refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal
    (pickedEnergy_le e J ρ n Ω ξ v z)).trans ?_
  have hs := atScale16_measurable e J ρ n ξ (ξ-v)
  have hp := selected_probability hL he J hρ ξ (ξ-v) n
  rw [sub_sub_self] at hp
  have hf := (filterSquare_bounds (ρ := ρ) (projMass_nonneg e v)).1
  have hh (s : Set (Draw d)) (f : Draw d → ℝ) (z : Draw d) :
      ENNReal.ofReal (s.indicator f z) = s.indicator (fun w => ENNReal.ofReal (f w)) z := by
    by_cases h : z ∈ s <;> simp [h]
  simp_rw [hh]
  rw [lintegral_indicator hs,lintegral_const,Measure.restrict_apply_univ,mul_comm,
    ENNReal.ofReal_mul hf,← mul_assoc]
  gcongr
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hp)
  rw [ENNReal.ofReal_mul measureReal_nonneg,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact le_rfl

/-- Energy of the union of the disjoint pieces at scale n, integrating the
draw first and using v = ξ - η as the difference variable. -/
theorem pickedEnergy_bound (hd : 16 ≤ d) (hL : 0 < L)
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    (he : Function.Injective e) (hframe : radialWeylDensity d *
      (∫ v, ‖domainFourierIndicator Ω v‖^2 * frameWeight e v ∂angularFrequencyMeasure d) ≤
        5 * (L:ℝ) / d * quantumHeatScale Ω)
    (J : PlaneList L) (hρ : 0 < ρ) (n : ℕ) :
    (∫⁻ v, ∫⁻ ξ, ∫⁻ z, ENNReal.ofReal (pickedEnergy e J ρ n Ω ξ (ξ-v) z)
      ∂drawLaw d ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d) ≤
      ENNReal.ofReal ((planeLoss L * ((1:ℝ)/2)^(16*n)) *
        (rotationEnergyConstant16 * scale d ^ 22 * (L:ℝ)^2 / d * quantumHeatScale Ω)) := by
  have hc : 0 ≤ planeLoss L * ((1:ℝ)/2)^(16*n) := by unfold planeLoss; positivity
  rw [ENNReal.ofReal_mul hc]
  refine le_trans ?_ (mul_le_mul_right (rotationEnergy16_bound hd hL hs hp hf he hframe) _)
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun v => ?_
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  exact lintegral_mono (fun ξ => pickedEnergy_mean hL he J hρ n Ω ξ v)

end HighDimPolya.Quantitative
end
end
