/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.TraceAverage
import Mathlib.Tactic

/-! # Trial functions and inclusive counts after a frequency translation -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory

open Set Filter Metric
open scoped Classical ENNReal
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open scoped InnerProductSpace
variable {d : ℕ} {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)]
  (g : Ambient d → ℝ) (hg : Continuous g) (h₀ : ∀ ξ, 0 ≤ g ξ)
  (h₁ : Integrable g (angularFrequencyMeasure d))

/-- A tangent minorant yields the full inclusive count on the modulated
spectral subspace, including repeated eigenvalues at E. -/
theorem trial_count (ho : IsOpen Ω) (hf : volume Ω < ⊤)
    {E level b M : ℝ} (hlevel : 0 < level) (hb : 0 ≤ b) (r : Ambient d)
    (hu : ∀ ξ, g ξ ≤ M) (ht : ∀ ξ, level - b * (‖ξ + r‖^2 - E) ≤ g ξ) :
    realDirichletCount ho hf E ≤
      compactInclusiveCount (positiveMultiplierCompression Ω g hg h₀ h₁) level := by
  let U := complexDirichletLowSpace ho hf E
  let W := domainModulationIsometry Ω r
  have : FiniteDimensional ℂ U := complexDirichletLowSpace_finiteDimensional ho hf E
  have : FiniteDimensional ℂ (U.map W.toLinearMap) := Module.Finite.map _ _
  rw [← complexDirichletLowSpace_finrank ho hf E,
    (Submodule.equivMapOfInjective W.toLinearMap W.injective U).finrank_eq]
  apply finrank_le_compactInclusiveCount _ (compact_positive_compression Ω g hg h₀ h₁)
    (positiveMultiplierCompression_isPositive _ _ _ _ _).isSelfAdjoint hlevel
  rintro _ ⟨v,hv,rfl⟩
  let u := domainModulation Ω r v
  let F := domainFourierIsometry ho.measurableSet u
  obtain ⟨hi,he⟩ := complexDirichletLowSpace_shifted_fourier_energy ho hf E r v hv
  have hm : Integrable (fun ξ => ‖F ξ‖^2) (angularFrequencyMeasure d) := by
    simpa only [inner_self_eq_norm_sq (𝕜 := ℂ)] using (L2.integrable_inner (𝕜 := ℂ) F F).re
  have hq := hm.bdd_mul hg.aestronglyMeasurable (c := M) (Eventually.of_forall
    fun ξ => by rw [Real.norm_of_nonneg (h₀ ξ)]; exact hu ξ)
  have hle := integral_mono ((hm.const_mul level).sub (hi.const_mul b)) hq (by
    intro ξ
    change level * ‖F ξ‖^2 - b * ((‖ξ+r‖^2-E) * ‖F ξ‖^2) ≤ g ξ * ‖F ξ‖^2
    rw [← mul_assoc,← sub_mul]
    exact mul_le_mul_of_nonneg_right (ht ξ) (sq_nonneg _))
  simp only [Pi.sub_apply] at hle
  rw [integral_sub (hm.const_mul level) (hi.const_mul b),integral_const_mul,
    integral_const_mul,← sq_norm_L2_eq_integral] at hle
  change level * ‖u‖^2 ≤ (⟪positiveMultiplierCompression Ω g hg h₀ h₁ u,u⟫_ℂ).re
  rw [positiveMultiplierCompression_quadratic ho.measurableSet]
  have heq : ‖F‖ = ‖u‖ := (domainFourierIsometry ho.measurableSet).norm_map u
  rw [heq] at hle
  exact (le_sub_iff_add_le.mpr (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hb he))).trans hle

/-- Domination by a translate of the radial symbol gives domination
of the counts at every positive level. -/
theorem trial_count_le {c y : ℝ} (hc : 0 < c) (hy : 0 < y)
    (hs : MeasurableSet Ω) (r : Ambient d) (hu : ∀ ξ, g ξ ≤ scaledSymbol16 d c (ξ+r)) :
    compactInclusiveCount (positiveMultiplierCompression Ω g hg h₀ h₁) y ≤
      compactInclusiveCount (scaledCompression hs hc) y := by
  let A := positiveMultiplierCompression Ω g hg h₀ h₁
  let B := scaledCompression hs hc
  let W := (domainModulationEquiv Ω r).symm
  obtain ⟨V,hV,he,hq⟩ := exists_pairedCompactCountAbove_trial true A
    (compact_positive_compression Ω g hg h₀ h₁)
    (positiveMultiplierCompression_isPositive _ _ _ _ _).isSelfAdjoint hy
  let Y := V.map W.toLinearEquiv.toLinearMap
  have hdim : Module.finrank ℂ V = Module.finrank ℂ Y :=
    (Submodule.equivMapOfInjective W.toLinearEquiv.toLinearMap W.injective V).finrank_eq
  have : FiniteDimensional ℂ Y := Module.Finite.map _ _
  change pairedCompactCountAbove true A y ≤ pairedCompactCountAbove true B y
  rw [← he,hdim]
  apply finrank_le_pairedCompactCountAbove true B (scaledCompression_compact hs hc)
    (scaledCompression_positive hs hc).isSelfAdjoint hy Y
  rintro _ ⟨v,hv,rfl⟩ hn
  change y*‖W v‖^2 ≤ (⟪B (W v), W v⟫_ℂ).re
  rw [W.norm_map]
  have hv' : v ≠ 0 := fun h => hn (by rw [h,map_zero])
  refine (show y*‖v‖^2 ≤ (⟪A v,v⟫_ℂ).re from hq v hv hv').trans ?_
  let F := domainFourierIsometry hs v
  have hm : Integrable (fun ξ => ‖F ξ‖^2) (angularFrequencyMeasure d) := by
    simpa only [inner_self_eq_norm_sq (𝕜 := ℂ)] using (L2.integrable_inner (𝕜 := ℂ) F F).re
  have hg₁ := hm.bdd_mul hg.aestronglyMeasurable (c := profile16 ((d:ℝ)/2)) (Eventually.of_forall
    fun ξ => by rw [Real.norm_of_nonneg (h₀ ξ)]; exact (hu ξ).trans (scaledSymbol16_le hc _))
  have hg₂ := hm.bdd_mul
    ((scaledSymbol16_continuous d c).comp (continuous_id.add (continuous_const (y := r)))).aestronglyMeasurable
    (c := profile16 ((d:ℝ)/2)) (Eventually.of_forall fun ξ => by
      simp only [Function.comp_apply]
      rw [Real.norm_of_nonneg (scaledSymbol16_pos _ _).le]
      exact scaledSymbol16_le hc _)
  unfold A B
  rw [positiveMultiplierCompression_quadratic hs,scaledCompression_eq,
    positiveMultiplierCompression_quadratic hs]
  refine (integral_mono hg₁ hg₂ (fun ξ => mul_le_mul_of_nonneg_right (hu ξ) (sq_nonneg _))).trans_eq ?_
  refine Eq.trans ?_ (integral_add_right_eq_self _ r)
  apply integral_congr_ae
  filter_upwards [(measurePreserving_add_right (angularFrequencyMeasure d) r).quasiMeasurePreserving.ae
    (domainModulation_fourier_coeFn hs (-r) v)] with ξ h
  change scaledSymbol16 d c (ξ+r) * ‖F ξ‖^2 =
    scaledSymbol16 d c (ξ+r) * ‖domainFourierIsometry hs (domainModulation Ω (-r) v) (ξ+r)‖^2
  simp only [h,add_neg_cancel_right,F]

/-- The reference volume in the error of the trial multiplier. -/
def referenceMass (Ω : Set (Ambient d)) (g : Ambient d → ℝ) (y : ℝ) :=
  realVolume Ω * ∫ ξ, {η | y ≤ g η}.indicator (fun _ => (1:ℝ)) ξ ∂angularFrequencyMeasure d

def countError (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]
    (g : Ambient d → ℝ) (hg : Continuous g) (h₀ : ∀ ξ, 0 ≤ g ξ)
    (h₁ : Integrable g (angularFrequencyMeasure d)) (y : ℝ) :=
  (compactInclusiveCount (positiveMultiplierCompression Ω g hg h₀ h₁) y : ℝ) -
    referenceMass Ω g y

omit [IsFiniteMeasure (volume.restrict Ω)] in
theorem referenceMass_eq {c y : ℝ} (r : Ambient d)
    (he : ∀ ξ, y ≤ g ξ ↔ y ≤ scaledSymbol16 d c (ξ+r)) :
    referenceMass Ω g y = referenceMass Ω (scaledSymbol16 d c) y := by
  unfold referenceMass
  congr 1
  refine Eq.trans ?_ (integral_add_right_eq_self _ r)
  apply integral_congr_ae
  filter_upwards with ξ
  simp [Set.indicator,he]

omit [IsFiniteMeasure (volume.restrict Ω)] in
theorem referenceMass_center (hd : 0 < d) {t : ℝ} (ht : 0 < timeFactor d t) :
    referenceMass Ω (scaledSymbol16 d (timeFactor d t)) (profile16 t) =
      weylTerm Ω ((d:ℝ)/2) := by
  have hp : 0 < timeFactor d t ^ ((d:ℝ)/2) := Real.rpow_pos_of_pos ht _
  rw [referenceMass,scaledSymbol16_threshold hd ht (profile16_pos _),layerMass,
    inverse_profile16, ← timeFactor, max_eq_left ht.le,mul_assoc,inv_mul_cancel₀ hp.ne',
    mul_one,radialWeylDensity,weylTerm]
  ring

/-- Two deterministic comparisons. Their difference can be averaged in
the translation parameters before estimating the change of the count. -/
theorem trial_comparisons (hd : 0 < d) (ho : IsOpen Ω) (hp : 0 < volume Ω)
    (hf : volume Ω < ⊤) {t y : ℝ} (hc : 0 < timeFactor d t) (hy : 0 < y)
    (r : Ambient d)
    (ht : ∀ ξ, profile16 t - timeFactor d t * (q16 t * profile16 t) *
      (‖ξ+r‖^2 - (d:ℝ)/2) ≤ g ξ)
    (hu : ∀ ξ, g ξ ≤ scaledSymbol16 d (timeFactor d t) (ξ+r))
    (he : ∀ z ∈ ({profile16 t,y} : Set ℝ), ∀ ξ,
       z ≤ g ξ ↔ z ≤ scaledSymbol16 d (timeFactor d t) (ξ+r)) :
    -gap Ω ≤ countError Ω g hg h₀ h₁ (profile16 t) ∧
    countError Ω g hg h₀ h₁ y ≤ -layerDeficit ho.measurableSet hc y := by
  constructor
  · have hq := trial_count g hg h₀ h₁ ho hf (profile16_pos t)
      (mul_nonneg hc.le (mul_nonneg (q16_pos _).le (profile16_pos _).le)) r
      (fun ξ => (hu ξ).trans (scaledSymbol16_le hc _)) ht
    rw [countError,referenceMass_eq g r (he (profile16 t) (by simp)), referenceMass_center hd hc,
      gap,neg_sub,DirichletPolya.countingFunction_eq hd ho hp hf]
    exact sub_le_sub_right (Nat.cast_le.mpr hq) _
  · have hq := trial_count_le g hg h₀ h₁ hc hy ho.measurableSet r hu
    rw [countError,referenceMass_eq g r (he y (by simp)), layerDeficit_eq _ _ hd hy,neg_sub]
    exact sub_le_sub_right (Nat.cast_le.mpr hq) _

end HighDimPolya.Quantitative
end
end
