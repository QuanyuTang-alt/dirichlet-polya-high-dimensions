/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.TrialCount
public import HighDimPolya.Quantitative.TrialSymbol
import Mathlib.Tactic

/-! # Trial functions and averaging of the count error -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory

open Set Filter Metric
open scoped Classical ENNReal
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} (hd : trialStart ≤ d) {Ω : Set (Ambient d)}
  [IsFiniteMeasure (volume.restrict Ω)]

def trialError (hd : trialStart ≤ d) (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (t : ℝ) (r : Ambient d) (x y : ℝ) :=
  countError Ω (trialSymbol d t r x) (trialSymbol_continuous d t r x)
    (trialSymbol_nonneg d t r x) (trialSymbol_integrable (trialLarge_pos hd) t r x) y

/-- For each trial symbol the *difference* of the two errors has a
deterministic lower bound, independent of the translation. -/
theorem trialError_difference (ho : IsOpen Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {t y : ℝ} (ht : |t| ≤ 8 * Real.log (scale d)) (hw : profile16 t ∈ levelRange d)
    (hy : y ∈ levelRange d) {r : Ambient d} {x : ℝ} (hr : ‖r‖ < 1/100)
    (hx : x ∈ Icc 0 1) :
    layerDeficit ho.measurableSet (trialFactor_pos hd ht) y - gap Ω ≤
      trialError hd Ω t r x (profile16 t) - trialError hd Ω t r x y := by
  have hL : 0 < scale d := by have := trialLarge_pos hd; unfold scale; positivity
  have hy' : 0 < y := (by positivity : 0 < 1 / scale d).trans_le hy.1
  have he : ∀ z ∈ ({profile16 t,y} : Set ℝ), ∀ ξ,
      z ≤ trialSymbol d t r x ξ ↔ z ≤ scaledSymbol16 d (timeFactor d t) (ξ+r) := by
    rintro z (rfl | hz)
    · exact trialSymbol_superlevel hd ht hr hx hw
    · exact trialSymbol_superlevel hd ht hr hx (by rwa [mem_singleton_iff.mp hz])
  obtain ⟨h₁,h₂⟩ := trial_comparisons _ (trialSymbol_continuous d t r x)
    (trialSymbol_nonneg d t r x) (trialSymbol_integrable (trialLarge_pos hd) t r x)
    (trialLarge_pos hd) ho hp hf (trialFactor_pos hd ht) hy' r
    (trialSymbol_tangent hd ht hr hx) (trialSymbol_upper hd ht r hx) he
  unfold trialError
  linarith only [h₁,h₂]

/-- The probability law may be realized on any probability space.
Only the difference of counts needs to be integrable. -/
theorem trial_average {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    (ho : IsOpen Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {t y C : ℝ} (ht : |t| ≤ 8 * Real.log (scale d)) (hw : profile16 t ∈ levelRange d)
    (hy : y ∈ levelRange d) (r : Z → Ambient d) (x : Z → ℝ)
    (hs : ∀ᵐ z ∂μ, ‖r z‖ < 1/100 ∧ x z ∈ Icc 0 1)
    (hi : Integrable (fun z => trialError hd Ω t (r z) (x z) (profile16 t) -
      trialError hd Ω t (r z) (x z) y) μ)
    (hb : (∫ z, trialError hd Ω t (r z) (x z) (profile16 t) -
      trialError hd Ω t (r z) (x z) y ∂μ) ≤ C) :
    layerDeficit ho.measurableSet (trialFactor_pos hd ht) y ≤ gap Ω + C := by
  have hh := integral_mono_ae (integrable_const
    (layerDeficit ho.measurableSet (trialFactor_pos hd ht) y - gap Ω)) hi
    (hs.mono fun z hz => trialError_difference hd ho hp hf ht hw hy hz.1 hz.2)
  rw [integral_const,probReal_univ,one_smul] at hh
  linarith only [hh,hb]

end HighDimPolya.Quantitative
end
end
