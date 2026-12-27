/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.Multiplier
public import HighDimPolya.Quantitative.SmoothTent
public import HighDimPolya.Endpoint.TestTrace
import Mathlib.Tactic

/-! # Free and compressed spectral layers -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory

open Set Filter Metric
open scoped Classical ENNReal
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {Ω : Set (Ambient d)} {c : ℝ}

/-- Free mass minus the inclusive spectral count at one positive level. -/
def layerDeficit (hs : MeasurableSet Ω) (hc : 0 < c) (y : ℝ) :=
  weylTerm Ω ((d:ℝ)/2) * (c ^ ((d:ℝ)/2))⁻¹ * layerMass ((d:ℝ)/2) y -
    (compactInclusiveCount (scaledCompression hs hc) y : ℝ)

/-- The trace is evaluated over positive levels only. -/
def traceDeficit (hs : MeasurableSet Ω) (hc : 0 < c) (h : ℝ → ℝ) :=
  ∫ y in Ioi (0:ℝ), h y * layerDeficit hs hc y

variable (hs : MeasurableSet Ω) (hc : 0 < c)

theorem layerDeficit_eq (hd : 0 < d) {y : ℝ} (hy : 0 < y) :
    layerDeficit hs hc y = realVolume Ω *
      (∫ ξ, {η | y ≤ scaledSymbol16 d c η}.indicator (fun _ => (1:ℝ)) ξ
        ∂angularFrequencyMeasure d) - (compactInclusiveCount (scaledCompression hs hc) y : ℝ) := by
  rw [layerDeficit,scaledSymbol16_threshold hd hc hy,radialWeylDensity,weylTerm]
  ring

def scaledQuantumSymbol (d : ℕ) (hc : 0 < c) : IntegrableQuantumSymbol d where
  val := scaledSymbol16 d c
  meas := (scaledSymbol16_continuous _ _).measurable
  nonneg ξ := (scaledSymbol16_pos c ξ).le
  integrable := scaledSymbol16_integrable _ hc

variable [IsFiniteMeasure (volume.restrict Ω)]

/-- Both terms are absolutely integrable and give the spectral primitive
formula, for tests supported away from zero. -/
theorem traceDeficit_primitive (hd : 0 < d) {h : ℝ → ℝ}
    (hm : Measurable h) (hi : Integrable h) {δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ y, y < δ → h y = 0) :
    Integrable (fun y => h y * layerDeficit hs hc y) ∧
    traceDeficit hs hc h =
      realVolume Ω * (∫ ξ, testPrimitive h (scaledSymbol16 d c ξ) ∂angularFrequencyMeasure d) -
        ∑' i : CompactEigenIndex (scaledCompression hs hc), testPrimitive h i.1.re := by
  let A := scaledCompression hs hc
  let G := fun y => ∫ ξ, {η | y ≤ scaledSymbol16 d c η}.indicator (fun _ => (1:ℝ)) ξ
    ∂angularFrequencyMeasure d
  obtain ⟨hcf,hcp⟩ := compact_count_primitive A (scaledCompression_compact hs hc)
    (scaledCompression_positive hs hc).isSelfAdjoint hi hδ hz
  obtain ⟨hff,hfp⟩ := free_count_primitive (scaledQuantumSymbol d hc) hm hi hδ hz
  change Integrable (fun y => h y * G y) at hff
  change (∫ y, h y * G y) = ∫ ξ, testPrimitive h (scaledSymbol16 d c ξ) ∂angularFrequencyMeasure d at hfp
  have he : (fun y => h y * layerDeficit hs hc y) =
      (fun y => realVolume Ω * (h y * G y) - h y * (compactInclusiveCount A y : ℝ)) := by
    funext y
    by_cases hy : y < δ
    · simp [hz _ hy]
    rw [layerDeficit_eq hs hc hd (hδ.trans_le (le_of_not_gt hy))]
    unfold G A
    ring
  constructor
  · rw [he]
    exact (hff.const_mul _).sub hcf
  rw [traceDeficit,setIntegral_eq_integral_of_forall_compl_eq_zero,he,
    integral_sub (hff.const_mul _) hcf, integral_const_mul,hcp]
  · rw [hfp]
  intro y hy
  rw [hz y ((le_of_not_gt hy).trans_lt hδ),zero_mul]

theorem layerDeficit_integrableOn (hd : 0 < d) {l r : ℝ} (hl : 0 < l) :
    IntegrableOn (layerDeficit hs hc) (Icc l r) := by
  have hn : AntitoneOn (fun y => (compactInclusiveCount (scaledCompression hs hc) y : ℝ))
      (Icc l r) := by
    intro y hy z _ hyz
    exact Nat.cast_le.mpr (compact_count_antitone _ (scaledCompression_compact hs hc)
      (scaledCompression_positive hs hc).isSelfAdjoint (hl.trans_le hy.1) hyz)
  exact ((layerMass_integrableOn (by positivity : 0 < (d:ℝ)/2) (r := r) hl).const_mul
    (weylTerm Ω ((d:ℝ)/2) * (c ^ ((d:ℝ)/2))⁻¹)).sub (hn.integrableOn_isCompact isCompact_Icc)

omit [IsFiniteMeasure (volume.restrict Ω)] in
theorem traceDeficit_restrict {h : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hz : ∀ y ∉ Icc a b, h y = 0) :
    traceDeficit hs hc h = ∫ y in Icc a b, h y * layerDeficit hs hc y := by
  have he : ∀ y ∉ Icc a b, h y * layerDeficit hs hc y = 0 :=
    fun y hy => by rw [hz y hy,zero_mul]
  rw [traceDeficit,setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy => he y fun h => hy (ha.trans_le h.1)),
    setIntegral_eq_integral_of_forall_compl_eq_zero he]

end HighDimPolya.Quantitative
end
end
