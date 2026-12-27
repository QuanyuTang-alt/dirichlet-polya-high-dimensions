/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.RotationGram
public import HighDimPolya.Quantitative.TrialCount
public import HighDimPolya.Quantitative.EnvelopeMultiplier
import Mathlib.Tactic

/-! # Exact splitting of the compressed counting error -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

namespace RotationData16

variable (T : RotationData16 d ι) (Ω : Set (Ambient d))

theorem free_cancel :
    (∑ i, referenceMass Ω (T.symbol true i) T.y) =
      ∑ i, referenceMass Ω (T.symbol false i) T.y := by
  let q : IntegrableQuantumSymbol d := ⟨T.q,T.cq.measurable,T.hq,T.iq⟩
  have h (s : Bool) (i : ι) : q.freeCount Ω (T.P.sideWeight s i) T.y =
      referenceMass Ω (T.symbol s i) T.y := by
    unfold IntegrableQuantumSymbol.freeCount referenceMass
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp [IntegrableQuantumSymbol.freeIndicator,Set.indicator,symbol,q,mul_comm]
  simpa only [h] using T.P.sideFreeBalance Ω q T.hy

variable [IsFiniteMeasure (volume.restrict Ω)]

def error (s : Bool) (i : ι) : ℝ :=
  countError Ω _ (T.symbol_continuous s i) (T.symbol_nonneg s i) (T.symbol_integrable s i) T.y

def weightedIndex (B : RotationSpace d ι →L[ℂ] RotationSpace d ι) : ℝ :=
  compactInclusiveCount (pairedWeightedOperator T.U B) 1

theorem sum_error (hs : MeasurableSet Ω) (s : Bool) :
    (∑ i, T.error Ω s i) = T.weightedIndex (if s then T.S Ω + T.D Ω else T.S Ω) -
      ∑ i, referenceMass Ω (T.symbol s i) T.y := by
  unfold error countError weightedIndex
  rw [Finset.sum_sub_distrib,T.weighted_count Ω hs s,Nat.cast_sum]
  rfl

theorem error_balance (hs : MeasurableSet Ω) :
    (∑ i, T.error Ω true i) = (∑ i, T.error Ω false i) +
      T.weightedIndex (T.S Ω + T.D Ω) - T.weightedIndex (T.S Ω) := by
  rw [T.sum_error Ω hs true,T.sum_error Ω hs false,T.free_cancel Ω]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  ring

theorem split_error {κ : Type} [Fintype κ] [DecidableEq κ]
    (U : RotationData16 d (Option κ)) (hs : MeasurableSet Ω) :
    U.error Ω true none = U.error Ω false none +
      (∑ i : κ, (U.error Ω false (some i) - U.error Ω true (some i))) +
      U.weightedIndex (U.S Ω + U.D Ω) - U.weightedIndex (U.S Ω) := by
  have h := U.error_balance Ω hs
  rw [Fintype.sum_option,Fintype.sum_option] at h
  rw [Finset.sum_sub_distrib]
  linear_combination h

end RotationData16

abbrev AllRows16 (d L : ℕ) := Option (RotationIndex16 d L)

def rotationRow16 (e : Fin L → Fin d) (s : Bool) (i : AllRows16 d L) (ξ : Ambient d) :=
  (rotationPlan16 e ξ).stage (if s then 0 else L+2*d) i

theorem rotationRow16_continuous (e : Fin L → Fin d) (s : Bool) (i : AllRows16 d L) :
    Continuous (rotationRow16 e s i) :=
  rotationPlan16_stage e _ i

theorem rotationRow16_mem (e : Fin L → Fin d) (s : Bool) (i : AllRows16 d L) (ξ : Ambient d) :
    rotationRow16 e s i ξ ∈ Icc 0 1 := (rotationPlan16 e ξ).stage_mem _ _

theorem rotationRow16_sqrt (e : Fin L → Fin d) (s : Bool) (i : AllRows16 d L) :
    (rotationSystem16 e).sideWeight s i = fun ξ => Real.sqrt (rotationRow16 e s i ξ) := by
  cases s <;> rfl

theorem rotationRow16_eq (e : Fin L → Fin d) (s : Bool) (i : AllRows16 d L) (ξ : Ambient d) :
    (rotationSystem16 e).sideWeight s i ξ ^ 2 = rotationRow16 e s i ξ := by
  rw [rotationRow16_sqrt]
  exact Real.sq_sqrt (rotationRow16_mem e s i ξ).1

theorem rotationRow16_input (e : Fin L → Fin d) (ξ : Ambient d) :
    rotationRow16 e true none ξ = 1 := rfl

theorem rotationRow16_a (e : Fin L → Fin d) (i : RotationIndex16 d L) (ξ : Ambient d) :
    rotationRow16 e true (some i) ξ = (rotationPlan16 e ξ).a i :=
  (rotationPlan16 e ξ).stage_left i

theorem rotationRow16_b₀ (e : Fin L → Fin d) (ξ : Ambient d) :
    rotationRow16 e false none ξ = (rotationPlan16 e ξ).b₀ := rfl

theorem rotationRow16_b (e : Fin L → Fin d) (i : RotationIndex16 d L) (ξ : Ambient d) :
    rotationRow16 e false (some i) ξ = (rotationPlan16 e ξ).b i :=
  (rotationPlan16 e ξ).stage_right i

def retainedRow16 (e : Fin L → Fin d) (i : AllRows16 d L) : Set (Ambient d) :=
  {ξ | 0 < rotationRow16 e false i ξ * trialZeta (‖ξ‖^2/d)}

theorem retainedRow16_open (e : Fin L → Fin d) (i : AllRows16 d L) :
    IsOpen (retainedRow16 e i) :=
  isOpen_lt continuous_const ((rotationRow16_continuous e false i).mul
    (trialZeta_smooth.continuous.comp ((continuous_norm.pow 2).div_const _)))

def retainedProjection16 (e : Fin L → Fin d) :
    RotationSpace d (AllRows16 d L) →L[ℂ] RotationSpace d (AllRows16 d L) :=
  rowProjection16 (retainedRow16 e) (fun i => (retainedRow16_open e i).measurableSet)

def retainedOperator16 (e : Fin L → Fin d)
    (B : RotationSpace d (AllRows16 d L) →L[ℂ] RotationSpace d (AllRows16 d L)) :=
  (retainedProjection16 e).comp (B.comp (retainedProjection16 e))

variable {t x y : ℝ} {e : Fin L → Fin d} {u : Fin d → ℝ}
  (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d)) (hx : 0 ≤ x)
  (he : Function.Injective e) (hu : ∀ j, u j ∈ Icc 0 1) (hy : y ∈ levelRange d)

def rotationData16 : RotationData16 d (AllRows16 d L) where
  P := rotationSystem16 e
  continuousSide s i := by
    rw [rotationRow16_sqrt]
    exact Real.continuous_sqrt.comp (rotationRow16_continuous e s i)
  q := trialSymbol d t (frameShift16 e u) x
  env := envelope16 (coordinateAverage16 e)
  y := y
  hy := lt_of_lt_of_le (one_div_pos.mpr (by linarith [(trialLarge hd).2.1])) hy.1
  hq := trialSymbol_nonneg d t (frameShift16 e u) x
  he := envelope16_pos (trialLarge_pos hd) (coordinateAverage16 e)
  cq := trialSymbol_continuous d t (frameShift16 e u) x
  ce := continuous_envelope16 (continuous_coordinateAverage16 e)
  iq := trialSymbol_integrable (trialLarge_pos hd) t (frameShift16 e u) x
  ie := integrable_envelope16 e
  hbound ξ := by
    have hy' : 0 < y :=
      lt_of_lt_of_le (one_div_pos.mpr (by linarith [(trialLarge hd).2.1])) hy.1
    have h := (trial_envelope_quotient hd ht hx he hu hy (b := 1) (by simp) ξ).2
    rw [one_mul,div_le_one (mul_pos hy' (envelope16_pos (trialLarge_pos hd) _ _))] at h
    exact h

local notation "T" => rotationData16 hd ht hx he hu hy

theorem rotationData16_symbol (s : Bool) (i : AllRows16 d L) (ξ : Ambient d) :
    (T).symbol s i ξ = rotationRow16 e s i ξ * trialSymbol d t (frameShift16 e u) x ξ := by
  exact congrArg (· * trialSymbol d t (frameShift16 e u) x ξ) (rotationRow16_eq e s i ξ)

theorem rotationData16_quotient (i : AllRows16 d L) (ξ : Ambient d) :
    (T).quotient i ξ = rotationRow16 e false i ξ * trialSymbol d t (frameShift16 e u) x ξ /
      (y * envelope16 (coordinateAverage16 e) ξ) := by
  rw [RotationData16.quotient,rotationData16_symbol]
  rfl

theorem rotationData16_positive_iff (i : AllRows16 d L) (ξ : Ambient d) :
    0 < (T).quotient i ξ ↔ ξ ∈ retainedRow16 e i := by
  have hE := envelope16_pos (trialLarge_pos hd) (coordinateAverage16 e) ξ
  have hy' : 0 < y := (T).hy
  rw [rotationData16_quotient,trialSymbol,← mul_assoc,
    lt_div_iff₀ (mul_pos hy' hE),zero_mul]
  exact mul_pos_iff_of_pos_right (profile16_pos _)

theorem rotationData16_support (i : AllRows16 d L) :
    Function.support ((T).quotient i) = retainedRow16 e i := by
  ext ξ
  rw [Function.mem_support,← rotationData16_positive_iff hd ht hx he hu hy i ξ]
  exact ⟨fun h => lt_of_le_of_ne ((T).quotient_nonneg i ξ) (Ne.symm h),fun h => h.ne'⟩

theorem rotationData16_retain
    (B : RotationSpace d (AllRows16 d L) →L[ℂ] RotationSpace d (AllRows16 d L)) :
    (T).weightedIndex (retainedOperator16 e B) = (T).weightedIndex B := by
  unfold RotationData16.weightedIndex
  rw [retainedOperator16,retainedProjection16,(T).weighted_retain _ _
    (fun i => (rotationData16_support hd ht hx he hu hy i).subset)]

variable (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]

theorem countError_congr16 {g h : Ambient d → ℝ}
    {cg : Continuous g} {ng : ∀ ξ, 0 ≤ g ξ} {ig : Integrable g (angularFrequencyMeasure d)}
    {ch : Continuous h} {nh : ∀ ξ, 0 ≤ h ξ} {ih : Integrable h (angularFrequencyMeasure d)}
    (heq : g = h) :
    countError Ω g cg ng ig y = countError Ω h ch nh ih y := by
  subst h
  rfl

theorem rotationData16_error (s : Bool) (i : AllRows16 d L)
    (hc : Continuous (fun ξ => rotationRow16 e s i ξ * trialSymbol d t (frameShift16 e u) x ξ))
    (hn : ∀ ξ, 0 ≤ rotationRow16 e s i ξ * trialSymbol d t (frameShift16 e u) x ξ)
    (hi : Integrable (fun ξ => rotationRow16 e s i ξ * trialSymbol d t (frameShift16 e u) x ξ)
      (angularFrequencyMeasure d)) :
    (T).error Ω s i = countError Ω _ hc hn hi y := by
  exact countError_congr16 Ω (funext (rotationData16_symbol hd ht hx he hu hy s i))

theorem rotationData16_center :
    (T).error Ω true none =
      countError Ω _ (trialSymbol_continuous d t (frameShift16 e u) x)
        (trialSymbol_nonneg d t (frameShift16 e u) x)
        (trialSymbol_integrable (trialLarge_pos hd) t (frameShift16 e u) x) y := by
  apply countError_congr16
  funext ξ
  rw [rotationData16_symbol,rotationRow16_input,one_mul]

/-- The inclusive trial count error splits exactly into the central term,
the differences on the auxiliary copies, and the change in the weighted
index at level one. In the last two indices only the fixed retained
sets are used. -/
theorem rotationData16_split (hs : MeasurableSet Ω) :
    countError Ω _ (trialSymbol_continuous d t (frameShift16 e u) x)
      (trialSymbol_nonneg d t (frameShift16 e u) x)
      (trialSymbol_integrable (trialLarge_pos hd) t (frameShift16 e u) x) y =
    (T).error Ω false none +
      (∑ i : RotationIndex16 d L,
        ((T).error Ω false (some i) - (T).error Ω true (some i))) +
      (T).weightedIndex (retainedOperator16 e ((T).S Ω) + retainedOperator16 e ((T).D Ω)) -
      (T).weightedIndex (retainedOperator16 e ((T).S Ω)) := by
  have hadd : retainedOperator16 e ((T).S Ω + (T).D Ω) =
      retainedOperator16 e ((T).S Ω) + retainedOperator16 e ((T).D Ω) := by
    simp only [retainedOperator16,add_comp,comp_add]
  rw [← hadd,rotationData16_retain,rotationData16_retain,← rotationData16_center hd ht hx he hu hy]
  exact RotationData16.split_error Ω _ hs

end HighDimPolya.Quantitative
end
end
