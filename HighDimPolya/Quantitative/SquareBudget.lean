/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.SquareCommutator
public import HighDimPolya.Quantitative.TraceAbs

/-! # Trace of the positive absolute commutator for every grid square -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {Ω : Set (Ambient d)}
open scoped ComplexConjugate SchwartzMap

open ContinuousLinearMap

variable {L m : ℕ} {h : ℝ} {a : Fin L → Fin d} {ρ : ℝ}
local notation "Rι" => AllRows16 d L

lemma sqrtEnvelope16Two_norm (hd : 16 ≤ d) (hL : 0 < L) (a : Fin L → Fin d) :
    ‖sqrtEnvelope16Two a‖^2 ≤ turnMass16 d := by
  have he : cutRoot16 a MeasurableSet.univ = sqrtEnvelope16Two a := by
    apply Lp.ext
    filter_upwards [cutRoot16_coe a MeasurableSet.univ,sqrtEnvelope16Two_coeFn a] with ξ h₁ h₂
    rw [h₁,h₂,indicator_of_mem (mem_univ _) _]
  rw [← he]
  exact (pow_le_pow_left₀ (norm_nonneg _) (cutRoot16_norm_le hd hL a MeasurableSet.univ) 2).trans_eq
    (sq_sqrt (turnMass16_nonneg (by omega)))

def squareCost16 := 2 * cellCost16 * turnMassConstant16

lemma squareCost16_pos : 0 < squareCost16 :=
  mul_pos (mul_pos (by norm_num) cellCost16_pos) turnMassConstant16_pos

lemma squareMask16_real (a : Fin L → Fin d) (k j : Fin L) (h : ℝ) (s : Square16 L m) :
    (squareMask16 a k j h s).conjugate = squareMask16 a k j h s := by
  have hh : (fun ξ => conj ((squareMask16 a k j h s).weight ξ)) =
      (squareMask16 a k j h s).weight := by
    funext ξ
    rw [squareMask16_weight,Complex.conj_ofReal]
  unfold EndpointUnitMask.conjugate
  congr 1

lemma restrictMask16_selfAdjoint {e : Set (Ambient d)} (he : MeasurableSet e)
    (A : EndpointUnitMask d) (ha : A.conjugate = A) : IsSelfAdjoint (restrictMask16 he A) := by
  rw [isSelfAdjoint_iff',restrictMask16]
  dsimp only
  rw [adjoint_comp,adjoint_comp,adjoint_adjoint,← EndpointUnitMask.multiplier_conjugate,ha,
    comp_assoc]

lemma squareRow16_selfAdjoint (a : Fin L → Fin d) (k j : Fin L) (h : ℝ) (s : Square16 L m)
    (i : Rι) : IsSelfAdjoint (squareRow16 a k j h s i) := by
  unfold squareRow16
  split
  · exact restrictMask16_selfAdjoint _ _ (squareMask16_real a k j h s)
  · rw [isSelfAdjoint_iff',map_zero]

lemma squareRow16_norm (a : Fin L → Fin d) (k j : Fin L) (h : ℝ) (s : Square16 L m)
    (i : Rι) : ‖squareRow16 a k j h s i‖ ≤ 1 := by
  unfold squareRow16
  split
  · apply (opNorm_comp_le _ _).trans
    have hb {x y : ℝ} (hx : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) : x * y ≤ 1 :=
      (mul_le_mul_of_nonneg_right hx hy).trans ((one_mul y).le.trans hy')
    apply hb _ (norm_nonneg _) _
    · rw [LinearIsometryEquiv.norm_map]
      exact LinearIsometry.norm_toContinuousLinearMap_le _
    · exact (opNorm_comp_le _ _).trans
        (hb (EndpointUnitMask.multiplier_norm_le_one _) (norm_nonneg _)
          (LinearIsometry.norm_toContinuousLinearMap_le _))
  · simp

lemma squareRow16_coe (a : Fin L → Fin d) (k j : Fin L) (h : ℝ) (s : Square16 L m)
    {i : Rι} (hi : i ∈ headRows16 d L) (u : PhysicalShiftBlockSpace (retainedRow16 a) i) :
    (squareRow16 a k j h s i u : Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d).restrict (retainedRow16 a i)]
      fun ξ => (squareCut16 a k j h s ξ:ℂ) * u ξ := by
  rw [squareRow16,ite_eq_left hi]
  simp_rw [← squareMask16_weight]
  exact restrictMask16_coe _ _ _

variable [IsFiniteMeasure (volume.restrict Ω)]

def squareAbsRow16 (hd : 0 < d) (a : Fin L → Fin d) (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (k j : Fin L) (h : ℝ) (s : Square16 L m) (i : Rι) :=
  traceAbs16 (squareCommutator16 hd a Ω k j h s i)

def squareAbs16 (hd : 0 < d) (a : Fin L → Fin d) (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (k j : Fin L) (h : ℝ) (s : Square16 L m) :=
  pairedFiniteBlockDiagonal (blocks := PhysicalShiftBlockSpace (retainedRow16 a))
    (squareAbsRow16 hd a Ω k j h s)

lemma squareAbs16_positive (hd : 0 < d) (a : Fin L → Fin d) (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (k j : Fin L) (h : ℝ) (s : Square16 L m) :
    (squareAbs16 hd a Ω k j h s).IsPositive :=
  pairedFiniteBlockDiagonal_isPositive (spaces := PhysicalShiftBlockSpace (retainedRow16 a))
    _ (fun _ => traceAbs16_positive _)

lemma squareAbs16_selfAdjoint (hd : 0 < d) (a : Fin L → Fin d) (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (k j : Fin L) (h : ℝ) (s : Square16 L m) :
    IsSelfAdjoint (squareAbs16 hd a Ω k j h s) :=
  (squareAbs16_positive hd a Ω k j h s).isSelfAdjoint

lemma squareAbs16_diagonal (hd : 0 < d) (a : Fin L → Fin d) (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (k j : Fin L) (h : ℝ) (s : Square16 L m) (i : Rι) :
    pairedFiniteBlockEntry (squareAbs16 hd a Ω k j h s) i i =
      squareAbsRow16 hd a Ω k j h s i := by
  apply ContinuousLinearMap.ext
  intro u
  rw [piSingle16_entry,squareAbs16,pairedFiniteBlockDiagonal_apply,PiLp.single_eq_same]

lemma squareAbs16_off (hd : 0 < d) (a : Fin L → Fin d) (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (k j : Fin L) (h : ℝ) (s : Square16 L m)
    {i l : Rι} (hil : i ≠ l) :
    pairedFiniteBlockEntry (squareAbs16 hd a Ω k j h s) i l = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  rw [piSingle16_entry,squareAbs16,pairedFiniteBlockDiagonal_apply,PiLp.single_eq_of_ne 2 hil,
    map_zero,zero_apply]

lemma squareAbsRow16_tail (hd : 0 < d) (a : Fin L → Fin d) (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (k j : Fin L) (h : ℝ) (s : Square16 L m)
    {i : Rι} (hi : i ∉ headRows16 d L) :
    squareAbsRow16 hd a Ω k j h s i = 0 := by
  simp [squareAbsRow16,squareCommutator16_tail hd a Ω k j h s hi,traceAbs16]

namespace TurnParameters16
variable (P : TurnParameters16 a Ω ρ)
include P

theorem squareCommutator_trace (hh : 0 < h) (hh' : h ≤ 1) (k j : Fin L) (s : Square16 L m)
    {i : Rι} (hi : i ∈ headRows16 d L) :
    extendedTraceNorm (squareCommutator16 P.pos a Ω k j h s i) ≤
      ENNReal.ofReal (squareCost16 * h⁻¹ * scale d^11 * quantumHeatScale Ω) := by
  have hw := radialWeylDensity_pos P.pos
  have hq := quantumHeatScale_pos P.pos P.hs P.hp P.hf
  have hc := cellCost16_pos
  apply (squareCommutator16_head P.pos a P.hs P.hf k j h s hi).trans
  apply (squareMask16_trace P.pos P.hs P.hp P.hf hh hh' a k j s _ _).trans
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc _ ‖sqrtEnvelope16Two a‖,← sq]
  apply (mul_le_mul_of_nonneg_left (sqrtEnvelope16Two_norm P.hd P.hL a) (by positivity)).trans_eq
  unfold squareCost16 turnMass16
  field_simp

theorem H_head (hh : 0 < h) (hh' : h ≤ 1) (k j : Fin L) (s : Square16 L m)
    {i : Rι} (hi : i ∈ headRows16 d L) :
    extendedTraceNorm (squareAbsRow16 P.pos a Ω k j h s i) ≤
      ENNReal.ofReal (squareCost16 * h⁻¹ * scale d^11 * quantumHeatScale Ω) := by
  have hb := P.squareCommutator_trace hh hh' k j s hi
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ (PhysicalShiftBlockSpace (retainedRow16 a) i)
  have hc := isCompactOperator_of_extendedTraceNorm_finite _ b (hb.trans_lt ENNReal.ofReal_lt_top)
  exact (traceAbs16_trace_le _ hc).trans hb

theorem H_traceClass (hh : 0 < h) (hh' : h ≤ 1) (k j : Fin L) (s : Square16 L m)
    (i l : Rι) : IsTraceClass (pairedFiniteBlockEntry (squareAbs16 P.pos a Ω k j h s) i l) := by
  by_cases hil : i = l
  · subst l
    rw [squareAbs16_diagonal]
    by_cases hi : i ∈ headRows16 d L
    · exact (P.H_head hh hh' k j s hi).trans_lt ENNReal.ofReal_lt_top
    · rw [squareAbsRow16_tail _ _ _ _ _ _ _ hi]
      simp [IsTraceClass,extendedTraceNorm_zero]
  · rw [squareAbs16_off _ _ _ _ _ _ _ hil]
    simp [IsTraceClass,extendedTraceNorm_zero]

theorem H_sum (hh : 0 < h) (hh' : h ≤ 1) (k j : Fin L) (s : Square16 L m) :
    turnTrace16 a (squareAbs16 P.pos a Ω k j h s) ≤
      2 * squareCost16 * (1+(L:ℝ))^3 * scale d^11 * quantumHeatScale Ω * h⁻¹ := by
  let C := squareCost16 * h⁻¹ * scale d^11 * quantumHeatScale Ω
  have hc : 0 ≤ C := by
    have hq := quantumHeatScale_pos P.pos P.hs P.hp P.hf
    have h₀ := squareCost16_pos
    unfold C scale
    positivity
  let H := squareAbs16 P.pos a Ω k j h s
  have hrow (i : Rι) : (∑ l, (rowCost16 i + rowCost16 l) *
      (extendedTraceNorm (pairedFiniteBlockEntry H i l)).toReal) ≤
      if i ∈ headRows16 d L then 2 * C else 0 := by
    unfold H
    rw [Finset.sum_eq_single i]
    · rw [squareAbs16_diagonal]
      by_cases hi : i ∈ headRows16 d L
      · rw [ite_eq_left hi,rowCost16_head hi,one_add_one_eq_two]
        exact mul_le_mul_of_nonneg_left
          (ENNReal.toReal_le_of_le_ofReal hc (P.H_head hh hh' k j s hi)) (by norm_num)
      · rw [ite_eq_right hi,squareAbsRow16_tail _ _ _ _ _ _ _ hi]
        simp [extendedTraceNorm_zero]
    · intro l _ hli
      rw [squareAbs16_off _ _ _ _ _ _ _ (Ne.symm hli)]
      simp [extendedTraceNorm_zero]
    · simp
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)).trans
  simp only [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  have hcard : ((headRows16 d L).card:ℝ) ≤ (1+(L:ℝ))^3 := by
    apply (show ((headRows16 d L).card:ℝ) ≤ L by exact_mod_cast headRows16_card d L).trans
    linarith only [show 0 ≤ (L:ℝ)^3 by positivity,sq_nonneg (L:ℝ),Nat.cast_nonneg (α := ℝ) L]
  apply (mul_le_mul_of_nonneg_right hcard (show 0 ≤ 2 * C by positivity)).trans_eq
  unfold C
  ring

end TurnParameters16
end HighDimPolya.Quantitative
end
end
