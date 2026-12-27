/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.Parameter
public import HighDimPolya.Quantitative.TrialAverage
import Mathlib.Tactic

/-! # The six independent uniforms for each coordinate and the inner cutoff -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory

open Set Filter Metric
open scoped Classical ENNReal
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

abbrev UniformBlock := Fin 6 → ℝ
abbrev Draw (d : ℕ) := Option (Fin d) → UniformBlock

def uniform16 : Measure ℝ := volume.restrict (Icc 0 1)
def blockLaw : Measure UniformBlock := Measure.pi fun _ => uniform16
def drawLaw (d : ℕ) : Measure (Draw d) := Measure.pi fun _ => blockLaw

instance : IsProbabilityMeasure uniform16 := by
  rw [isProbabilityMeasure_iff,uniform16,Measure.restrict_apply_univ,Real.volume_Icc]
  norm_num

instance : IsProbabilityMeasure blockLaw := by unfold blockLaw; infer_instance
instance (d : ℕ) : IsProbabilityMeasure (drawLaw d) := by unfold drawLaw; infer_instance

def meanSix (u : UniformBlock) := (∑ i, u i) / 6

theorem meanSix_continuous : Continuous meanSix := by unfold meanSix; fun_prop

theorem meanSix_mem {u : UniformBlock} (hu : ∀ i, u i ∈ Icc (0:ℝ) 1) :
    meanSix u ∈ Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (Finset.sum_nonneg (fun i _ => (hu i).1)) (by norm_num),?_⟩
  unfold meanSix
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<6)).mpr
  simpa using (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (hu i).2) : ∑ i, u i ≤ ∑ _ : Fin 6, (1:ℝ))

variable {d L : ℕ}

theorem ae_block_mem : ∀ᵐ u ∂blockLaw, ∀ i, u i ∈ Icc 0 1 := by
  rw [ae_all_iff]
  intro i
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin 6 => uniform16) i).ae
    (ae_restrict_mem measurableSet_Icc)

theorem ae_draw_mem (d : ℕ) :
    ∀ᵐ z ∂drawLaw d, ∀ j, ∀ i, z j i ∈ Icc 0 1 := by
  rw [ae_all_iff]
  intro j
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Option (Fin d) => blockLaw) j).ae ae_block_mem

def randomShift (e : Fin L → Fin d) (z : Draw d) : Ambient d :=
  frameShift16 e (fun j => meanSix (z (some j)))

def innerParameter (z : Draw d) : ℝ := meanSix (z none)

theorem ae_randomShift {e : Fin L → Fin d} (he : Function.Injective e) :
    ∀ᵐ z ∂drawLaw d, ‖randomShift e z‖ < 1/100 ∧ innerParameter z ∈ Icc 0 1 := by
  filter_upwards [ae_draw_mem d] with z hz
  exact ⟨frameShift16_norm he (fun j => meanSix_mem (hz (some j))),meanSix_mem (hz none)⟩

variable {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)]

def errorChange (hd : trialStart ≤ d) (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (t y : ℝ) (e : Fin L → Fin d) (z : Draw d) : ℝ :=
  trialError hd Ω t (randomShift e z) (innerParameter z) (profile16 t) -
    trialError hd Ω t (randomShift e z) (innerParameter z) y

theorem layerDeficit_of_errorChange (hd : trialStart ≤ d)
    (ho : IsOpen Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {t y C : ℝ} (ht : |t| ≤ 8 * Real.log (scale d)) (hw : profile16 t ∈ levelRange d)
    (hy : y ∈ levelRange d) {e : Fin L → Fin d} (he : Function.Injective e)
    (hi : Integrable (errorChange hd Ω t y e) (drawLaw d))
    (hb : |∫ z, errorChange hd Ω t y e z ∂drawLaw d| ≤ C) :
    layerDeficit ho.measurableSet (trialFactor_pos hd ht) y ≤ gap Ω + C :=
  trial_average hd ho hp hf ht hw hy (randomShift e) innerParameter (ae_randomShift he) hi
    ((le_abs_self _).trans hb)

end HighDimPolya.Quantitative
end
end
