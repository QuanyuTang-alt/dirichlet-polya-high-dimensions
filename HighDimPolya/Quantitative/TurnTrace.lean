/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.FourthTrace
public import HighDimPolya.Quantitative.RotationDifference

/-! # Single-rotation estimates for the actual trigonometric cutoffs -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {Ω : Set (Ambient d)}
open scoped ComplexConjugate SchwartzMap

local notation "F₂" => Lp ℂ 2 (angularFrequencyMeasure d)

open scoped ContDiff
variable {L : ℕ}

def rotationAxis16 (a : Fin L → Fin d) (i : RotationIndex16 d L) : Ambient d :=
  if h : i.val < L then axis16 (a ⟨i.val,h⟩)
  else if k : i.val < L+d then axis16 ⟨i.val-L,by omega⟩
  else -axis16 ⟨i.val-L-d,by omega⟩

lemma rotationAxis16_norm (a : Fin L → Fin d) (i : RotationIndex16 d L) :
    ‖rotationAxis16 a i‖ = 1 := by
  unfold rotationAxis16
  split_ifs <;> simp [axis16_norm]

lemma rotationAxis16_inner (a : Fin L → Fin d) (i : RotationIndex16 d L) (ξ : Ambient d) :
    ⟪rotationAxis16 a i,ξ⟫_ℝ = rotationForm16 a i ξ := by
  unfold rotationAxis16 rotationForm16
  split_ifs <;> simp [inner_neg_left,axis16_inner]

lemma rotationAxis16_frame {a : Fin L → Fin d} (ha : Function.Injective a)
    {i : RotationIndex16 d L} (hi : i.val < L) :
    frameProj16 a (rotationAxis16 a i) = rotationAxis16 a i := by
  rw [rotationAxis16,dite_eq_left hi]
  exact frameProj16_axis ha _

namespace RotationCutoff

def entry16 (first sine : Bool) (x : ℝ) : ℂ :=
  if sine then (sin (angle first x):ℂ) else (cos (angle first x):ℂ)

lemma entry16_norm (first sine : Bool) (x : ℝ) : ‖entry16 first sine x‖ ≤ 1 := by
  unfold entry16
  split <;> rw [Complex.norm_real,Real.norm_eq_abs]
  · exact abs_sin_le_one _
  · exact abs_cos_le_one _

lemma entry16_smooth (first sine : Bool) : ContDiff ℝ ∞ (entry16 first sine) := by
  cases sine
  · exact Complex.ofRealCLM.contDiff.comp (angle_smooth first).cos
  · exact Complex.ofRealCLM.contDiff.comp (angle_smooth first).sin

lemma entry16_compact (first sine : Bool) : HasCompactSupport (deriv (entry16 first sine)) := by
  apply hasCompactSupport_deriv_of_constant_tails (entry16 first sine) 0 3
    (entry16 first sine 0) (entry16 first sine 3)
  · intro x hx
    have hx' := angle_rest (f := first) (x := x) (Or.inl (by linarith))
    have h₀ := angle_rest (f := first) (x := 0) (Or.inl (by norm_num))
    simp only [entry16,hx',h₀]
  · intro x hx
    cases first
    · have hx' := angle_turn (f := false) (x := x) (by linarith) (by simp)
      have h₃ := angle_turn (f := false) (x := 3) (by norm_num) (by simp)
      simp only [entry16,hx',h₃]
    · have hx' := angle_rest (f := true) (x := x) (Or.inr ⟨rfl,by linarith⟩)
      have h₃ := angle_rest (f := true) (x := 3) (Or.inr ⟨rfl,by norm_num⟩)
      simp only [entry16,hx',h₃]

def entry16Derivative (first sine : Bool) : 𝓢(ℝ,ℂ) :=
  (entry16_compact first sine).toSchwartzMap
    (contDiff_infty_iff_deriv.mp (entry16_smooth first sine)).2

lemma entry16_hasDerivAt (first sine : Bool) (x : ℝ) :
    HasDerivAt (entry16 first sine) (entry16Derivative first sine x) x :=
  ((contDiff_infty_iff_deriv.mp (entry16_smooth first sine)).1 x).hasDerivAt

end RotationCutoff

def entryCost16 (t : Bool × Bool) := singleCost16 (RotationCutoff.entry16Derivative t.1 t.2)

def turnCost16 := ∑ t, entryCost16 t

lemma entryCost16_nonneg (t : Bool × Bool) : 0 ≤ entryCost16 t := (singleCost16_pos _).le

lemma singleCost16_le_turnCost (first sine : Bool) :
    singleCost16 (RotationCutoff.entry16Derivative first sine) ≤ turnCost16 := by
  change entryCost16 (first,sine) ≤ ∑ t, entryCost16 t
  exact Finset.single_le_sum (f := entryCost16) (fun t _ => entryCost16_nonneg t)
    (Finset.mem_univ (first,sine))

lemma turnCost16_pos : 0 < turnCost16 :=
  (singleCost16_pos _).trans_le (singleCost16_le_turnCost false false)

def turnMask16 (a : Fin L → Fin d) (i : RotationIndex16 d L) (sine : Bool) :
    EndpointUnitMask d where
  weight ξ := RotationCutoff.entry16 (decide (i.val < L)) sine (rotationForm16 a i ξ)
  measurable_weight :=
    ((RotationCutoff.entry16_smooth _ _).continuous.comp (continuous_rotationForm16 a i)).measurable
  norm_le_one _ := RotationCutoff.entry16_norm _ _ _

lemma turnMask16_weight (a : Fin L → Fin d) (i : RotationIndex16 d L) (sine : Bool)
    (ξ : Ambient d) :
    (turnMask16 a i sine).weight ξ =
      RotationCutoff.entry16 (decide (i.val < L)) sine ⟪rotationAxis16 a i,ξ⟫_ℝ := by
  rw [rotationAxis16_inner]
  rfl

lemma turnMask16_cos (a : Fin L → Fin d) (i : RotationIndex16 d L) (ξ : Ambient d) :
    (turnMask16 a i false).weight ξ = (cos ((rotationPlan16 a ξ).angle i) : ℂ) := rfl

lemma turnMask16_sin (a : Fin L → Fin d) (i : RotationIndex16 d L) (ξ : Ambient d) :
    (turnMask16 a i true).weight ξ = (sin ((rotationPlan16 a ξ).angle i) : ℂ) := rfl

theorem turnMask16_single (hd : 0 < d) (hs : MeasurableSet Ω)
    (hp : 0 < volume Ω) (hf : volume Ω < ⊤) (a : Fin L → Fin d)
    (i : RotationIndex16 d L) (sine : Bool) (g f : F₂) :
    extendedTraceNorm (weightedCommutator16 (domainPositionData hs hf) (turnMask16 a i sine) g f)
      ≤ ENNReal.ofReal (turnCost16 * (quantumHeatScale Ω / radialWeylDensity d) * ‖g‖ * ‖f‖) := by
  apply (weightedCommutator16_single hd hs hp hf (rotationAxis16_norm a i)
    (RotationCutoff.entry16_hasDerivAt _ _) (turnMask16_weight a i sine) g f).trans
  apply ENNReal.ofReal_le_ofReal
  gcongr
  · exact div_nonneg (quantumHeatScale_pos hd hs hp hf).le (radialWeylDensity_pos hd).le
  exact singleCost16_le_turnCost _ _

theorem turnMask16_low (hd : 0 < d) (hs : MeasurableSet Ω) (hp : 0 < volume Ω)
    (hf : volume Ω < ⊤) {a : Fin L → Fin d} (ha : SelectedFrame16 a Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (hL : (L:ℝ) ≤ d * ρ^2)
    {i : RotationIndex16 d L} (hi : i.val < L) (sine : Bool) (g f : F₂) :
    extendedTraceNorm (weightedCommutator16 (lowPosition16 a ρ hs hf) (turnMask16 a i sine) g f)
      ≤ ENNReal.ofReal (15 * turnCost16 * ρ * (quantumHeatScale Ω / radialWeylDensity d) * ‖g‖ * ‖f‖) := by
  apply (weightedCommutator16_low hd hs hp hf ha hρ hL (rotationAxis16_norm a i)
    (rotationAxis16_frame ha.1 hi) (RotationCutoff.entry16_hasDerivAt _ _)
    (turnMask16_weight a i sine) g f).trans
  apply ENNReal.ofReal_le_ofReal
  gcongr
  · exact div_nonneg (quantumHeatScale_pos hd hs hp hf).le (radialWeylDensity_pos hd).le
  exact singleCost16_le_turnCost _ _

end HighDimPolya.Quantitative
end
end
