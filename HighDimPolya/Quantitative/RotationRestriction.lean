/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.RotationSplit
public import HighDimPolya.Pairing.Sections
import Mathlib.Tactic

/-! # Restriction to parameter-independent frequency sets -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {ι : Type} [Fintype ι]

abbrev RestrictedRows16 (A : ι → Set (Ambient d)) := PiLp 2 (PhysicalShiftBlockSpace A)

def rowRestriction16 (A : ι → Set (Ambient d)) :
    RotationSpace d ι →L[ℂ] RestrictedRows16 A :=
  (PiLp.continuousLinearEquiv 2 ℂ (PhysicalShiftBlockSpace A)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (LpToLpRestrictCLM _ ℂ ℂ (angularFrequencyMeasure d) 2
      (A i)).comp (PiLp.proj 2 (fun _ : ι => RotationL2 d) i))

omit [Fintype ι] in
theorem rowRestriction16_coe (A : ι → Set (Ambient d)) (v : RotationSpace d ι) (i : ι) :
    (rowRestriction16 A v i : Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d).restrict (A i)]
      (v i : Ambient d → ℂ) :=
  LpToLpRestrictCLM_coeFn ℂ (A i) (v i)

def rowCompression16 (A : ι → Set (Ambient d)) (B : RotationSpace d ι →L[ℂ] RotationSpace d ι) :
    RestrictedRows16 A →L[ℂ] RestrictedRows16 A :=
  (rowRestriction16 A).comp (B.comp (adjoint (rowRestriction16 A)))

theorem rowCompression16_add (A : ι → Set (Ambient d))
    (B C : RotationSpace d ι →L[ℂ] RotationSpace d ι) :
    rowCompression16 A (B+C) = rowCompression16 A B + rowCompression16 A C := by
  simp only [rowCompression16,add_comp,comp_add]

theorem rowCompression16_compact (A : ι → Set (Ambient d))
    {B : RotationSpace d ι →L[ℂ] RotationSpace d ι} (hB : IsCompactOperator B) :
    IsCompactOperator (rowCompression16 A B) :=
  (hB.comp_clm (adjoint (rowRestriction16 A))).clm_comp (rowRestriction16 A)

theorem rowCompression16_selfAdjoint (A : ι → Set (Ambient d))
    {B : RotationSpace d ι →L[ℂ] RotationSpace d ι} (hB : IsSelfAdjoint B) :
    IsSelfAdjoint (rowCompression16 A B) := by
  rw [isSelfAdjoint_iff',rowCompression16,adjoint_comp,adjoint_comp,adjoint_adjoint,
    isSelfAdjoint_iff'.mp hB,comp_assoc]

namespace RotationData16

variable [DecidableEq ι] (T : RotationData16 d ι) (A : ι → Set (Ambient d))

def restrictedSymbol (i : ι) : Lp ℂ ⊤ ((angularFrequencyMeasure d).restrict (A i)) :=
  ((unitMultiplier16_mem _ (T.quotient_continuous i).measurable (T.quotient_bound i)).restrict
    (s := A i)).toLp _

theorem restrictedSymbol_coe (i : ι) :
    (T.restrictedSymbol A i : Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d).restrict (A i)]
      fun ξ => (T.quotient i ξ : ℂ) :=
  ((unitMultiplier16_mem _ (T.quotient_continuous i).measurable (T.quotient_bound i)).restrict
    (s := A i)).coeFn_toLp

def restrictedU : RestrictedRows16 A →L[ℂ] RestrictedRows16 A :=
  pairedFiniteBlockDiagonal (blocks := PhysicalShiftBlockSpace A)
    (fun i => boundedMultiplier _ (T.restrictedSymbol A i))

theorem restrictedU_coe (v : RestrictedRows16 A) (i : ι) :
    (T.restrictedU A v i : Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d).restrict (A i)]
      fun ξ => (T.quotient i ξ:ℂ) * v i ξ := by
  filter_upwards [boundedMultiplier_coeFn _ (T.restrictedSymbol A i) (v i),
    T.restrictedSymbol_coe A i] with ξ h₁ h₂
  exact h₁.trans (congrArg (· * v i ξ) h₂)

theorem restrictedU_contract : ‖T.restrictedU A‖ ≤ 1 := by
  refine norm_pairedBlockDiagonal_le (spaces := PhysicalShiftBlockSpace A) _ zero_le_one ?_
  intro i
  apply boundedMultiplier_norm_le _ _ zero_le_one
  filter_upwards [T.restrictedSymbol_coe A i] with ξ h
  rw [h,Complex.norm_real,Real.norm_eq_abs]
  exact T.quotient_bound i ξ

theorem restrictedU_positive_injective (hA : ∀ i, MeasurableSet (A i))
    (hp : ∀ i, ∀ ξ ∈ A i, 0 < T.quotient i ξ) :
    (T.restrictedU A).IsPositive ∧ Function.Injective (T.restrictedU A) := by
  have h (i : ι) : (boundedMultiplier _ (T.restrictedSymbol A i)).IsPositive ∧
      Function.Injective (boundedMultiplier _ (T.restrictedSymbol A i)) := by
    apply boundedMultiplier_positive_injective
    filter_upwards [T.restrictedSymbol_coe A i,ae_restrict_mem (hA i)] with ξ hξ hmem
    exact ⟨_,hp i ξ hmem,hξ⟩
  exact pairedBlockDiagonal_positive_injective (spaces := PhysicalShiftBlockSpace A) _
    (fun i => (h i).1) (fun i => (h i).2)

theorem restrictedU_inner (hA : ∀ i, MeasurableSet (A i))
    (hs : ∀ i, Function.support (T.quotient i) ⊆ A i) (v w : RotationSpace d ι) :
    ⟪rowRestriction16 A v, T.restrictedU A (rowRestriction16 A w)⟫_ℂ = ⟪v,T.U w⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L2.inner_def,L2.inner_def]
  let F : Ambient d → ℂ := fun ξ => ⟪v i ξ,(T.quotient i ξ:ℂ) * w i ξ⟫_ℂ
  have hid : (A i).indicator F = F := by
    funext ξ
    by_cases h : ξ ∈ A i
    · exact Set.indicator_of_mem h _
    · have hz : T.quotient i ξ = 0 := by
        by_contra hn
        exact h (hs i hn)
      simp [Set.indicator_of_notMem h,F,hz]
  refine Eq.trans (b := ∫ ξ in A i, F ξ ∂angularFrequencyMeasure d) ?_ ?_
  · apply integral_congr_ae
    filter_upwards [T.restrictedU_coe A (rowRestriction16 A w) i,rowRestriction16_coe A v i,
      rowRestriction16_coe A w i] with ξ h₁ h₂ h₃
    rw [h₁,h₂,h₃]
  · rw [← integral_indicator (hA i),hid]
    apply integral_congr_ae
    filter_upwards [T.U_coe w i] with ξ h
    rw [h]

def restrictedIndex (B : RestrictedRows16 A →L[ℂ] RestrictedRows16 A) : ℝ :=
  compactInclusiveCount (pairedWeightedOperator (T.restrictedU A) B) 1

theorem restrictedIndex_eq (hA : ∀ i, MeasurableSet (A i))
    (hs : ∀ i, Function.support (T.quotient i) = A i)
    (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]
    (hm : MeasurableSet Ω) (s : Bool) :
    let B := if s then T.S Ω + T.D Ω else T.S Ω
    T.restrictedIndex A (rowCompression16 A B) = T.weightedIndex B := by
  intro B
  let F := (rowRestriction16 A).comp (T.R Ω s)
  have hp (i : ι) (ξ : Ambient d) (hξ : ξ ∈ A i) : 0 < T.quotient i ξ := by
    rw [← hs i,Function.mem_support] at hξ
    exact lt_of_le_of_ne (T.quotient_nonneg i ξ) (Ne.symm hξ)
  have he : F.comp (adjoint F) = rowCompression16 A B := by
    dsimp only [F,B,rowCompression16]
    rw [adjoint_comp,comp_assoc,← comp_assoc (T.R Ω s),T.R_gram Ω s]
  have hi (v w : RotationSource Ω ι) :
      ⟪F v,T.restrictedU A (F w)⟫_ℂ = ∑ i, ⟪T.A Ω s i (v i),T.A Ω s i (w i)⟫_ℂ :=
    (T.restrictedU_inner A hA (fun i => (hs i).subset) _ _).trans (T.gram_inner Ω hm s v w)
  unfold restrictedIndex weightedIndex
  rw [← he,compactInclusiveCount_weighted_gram F (T.restrictedU A)
    (T.restrictedU_positive_injective A hA hp).1 (T.A Ω s) (T.A_compact Ω s) hi zero_lt_one]
  unfold B
  rw [T.weighted_count Ω hm s]
  exact congrArg Nat.cast (Finset.sum_congr rfl fun i _ => T.normalized_count Ω hm s i)

end RotationData16

/-- A reference datum with exactly the given rotation and envelope. Its
operators S and D require neither trial parameters nor a counting level. -/
def envelopeData16 (hd : 0 < d) (e : Fin L → Fin d) :
    RotationData16 d (AllRows16 d L) where
  P := rotationSystem16 e
  continuousSide s i := by
    rw [rotationRow16_sqrt]
    exact Real.continuous_sqrt.comp (rotationRow16_continuous e s i)
  q := envelope16 (coordinateAverage16 e)
  env := envelope16 (coordinateAverage16 e)
  y := 1
  hy := zero_lt_one
  hq := envelope16_nonneg _
  he := envelope16_pos hd _
  cq := continuous_envelope16 (continuous_coordinateAverage16 e)
  ce := continuous_envelope16 (continuous_coordinateAverage16 e)
  iq := integrable_envelope16 e
  ie := integrable_envelope16 e
  hbound ξ := (one_mul _).symm.le

variable {t x y : ℝ} {e : Fin L → Fin d} {u : Fin d → ℝ}
  (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d)) (hx : 0 ≤ x)
  (he : Function.Injective e) (hu : ∀ j, u j ∈ Icc 0 1) (hy : y ∈ levelRange d)
  (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]

local notation "T" => rotationData16 hd ht hx he hu hy
local notation "A" => retainedRow16 e

def restrictedS16 (hd' : 0 < d) (e : Fin L → Fin d) (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] :=
  rowCompression16 (retainedRow16 e) ((envelopeData16 hd' e).S Ω)

def restrictedD16 (hd' : 0 < d) (e : Fin L → Fin d) (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] :=
  rowCompression16 (retainedRow16 e) ((envelopeData16 hd' e).D Ω)

theorem rotationData16_fixed_S :
    (T).S Ω = (envelopeData16 (trialLarge_pos hd) e).S Ω := rfl

theorem rotationData16_fixed_D :
    (T).D Ω = (envelopeData16 (trialLarge_pos hd) e).D Ω := rfl

theorem rotationData16_weight_positive :
    ((T).restrictedU A).IsPositive ∧ Function.Injective ((T).restrictedU A) :=
  (T).restrictedU_positive_injective A (fun i => (retainedRow16_open e i).measurableSet)
    (fun i ξ => (rotationData16_positive_iff hd ht hx he hu hy i ξ).mpr)

/-- Exact counting identity in the smaller Hilbert space, on which the
weight is an injective positive contraction. -/
theorem rotationData16_restricted_split (hs : MeasurableSet Ω) :
    countError Ω _ (trialSymbol_continuous d t (frameShift16 e u) x)
      (trialSymbol_nonneg d t (frameShift16 e u) x)
      (trialSymbol_integrable (trialLarge_pos hd) t (frameShift16 e u) x) y =
    (T).error Ω false none +
      (∑ i : RotationIndex16 d L,
        ((T).error Ω false (some i) - (T).error Ω true (some i))) +
      (T).restrictedIndex A (restrictedS16 (trialLarge_pos hd) e Ω +
        restrictedD16 (trialLarge_pos hd) e Ω) -
      (T).restrictedIndex A (restrictedS16 (trialLarge_pos hd) e Ω) := by
  have h := (T).restrictedIndex_eq A (fun i => (retainedRow16_open e i).measurableSet)
    (rotationData16_support hd ht hx he hu hy) Ω hs
  have hl := h true
  have hr := h false
  simp only [ite_true,Bool.false_eq_true,ite_false,rowCompression16_add] at hl hr
  change (T).restrictedIndex A (restrictedS16 (trialLarge_pos hd) e Ω +
      restrictedD16 (trialLarge_pos hd) e Ω) = _ at hl
  change (T).restrictedIndex A (restrictedS16 (trialLarge_pos hd) e Ω) = _ at hr
  rw [hl,hr,← rotationData16_center hd ht hx he hu hy]
  exact RotationData16.split_error Ω _ hs

end HighDimPolya.Quantitative
end
end
