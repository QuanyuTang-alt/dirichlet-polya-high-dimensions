/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.SquareSqrt
public import HighDimPolya.Quantitative.GridMajorant

/-! # Positive local multiplication operators on the full retained space -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate Real
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ}
local notation "Rι" => AllRows16 d L

namespace RotationData16
variable (a : Fin L → Fin d) (T : RotationData16 d (AllRows16 d L))
    {A : AllRows16 d L → Set (Ambient d)} (hA : ∀ i, MeasurableSet (A i))

lemma restrictedRoot16_mem (i : Rι) (h : MeasurableSet (A i)) :
    MemLp (fun ξ => (Complex.ofReal ((A i).indicator (fun w => √(T.quotient i w)) ξ))) ⊤
      ((angularFrequencyMeasure d).restrict (retainedRow16 a i)) := by
  apply MemLp.restrict
  refine unitMultiplier16_mem ((A i).indicator (fun w => √(T.quotient i w))) ?_ ?_
  · exact (Real.continuous_sqrt.comp (T.quotient_continuous i)).measurable.indicator h
  · intro ξ
    by_cases hξ : ξ ∈ A i
    · rw [Set.indicator_of_mem hξ (fun w => √(T.quotient i w)),abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr ((le_abs_self _).trans (T.quotient_bound _ _))
    · simp [hξ]

def restrictedRoot16Symbol (i : Rι) :=
  (restrictedRoot16_mem a T (A := A) i (hA i)).toLp _

def restrictedRoot16 :=
  pairedFiniteBlockDiagonal (blocks := PhysicalShiftBlockSpace (retainedRow16 a))
    (fun i => boundedMultiplier _ (restrictedRoot16Symbol a T hA i))

lemma restrictedRoot16Symbol_coe (i : Rι) :
    (restrictedRoot16Symbol a T hA i : Ambient d → ℂ)
      =ᵐ[(angularFrequencyMeasure d).restrict (retainedRow16 a i)]
        fun ξ => (Complex.ofReal ((A i).indicator (fun w => √(T.quotient i w)) ξ)) :=
  (restrictedRoot16_mem a T (A := A) i (hA i)).coeFn_toLp

theorem restrictedRoot16_coe (x : RestrictedRows16 (retainedRow16 a)) (i : Rι) :
    (restrictedRoot16 a T hA x i : Ambient d → ℂ)
      =ᵐ[(angularFrequencyMeasure d).restrict (retainedRow16 a i)]
        fun ξ => (Complex.ofReal ((A i).indicator (fun w => √(T.quotient i w)) ξ)) * x i ξ := by
  rw [restrictedRoot16,pairedFiniteBlockDiagonal_apply]
  filter_upwards [boundedMultiplier_coeFn _ (restrictedRoot16Symbol a T hA i) (x i),
    restrictedRoot16Symbol_coe a T hA i] with ξ hu hv
  rw [hu,hv]

theorem restrictedRoot16_positive : (restrictedRoot16 a T hA).IsPositive := by
  apply pairedFiniteBlockDiagonal_isPositive
  intro i
  refine isPositive_def'.mpr ⟨?_,?_⟩
  · apply boundedMultiplier_isSelfAdjoint_of_real
    filter_upwards [restrictedRoot16Symbol_coe a T hA i] with ξ h
    change conj ((restrictedRoot16Symbol a T hA i) ξ) = _
    rw [h,Complex.conj_ofReal]
  · intro x
    change 0 ≤ RCLike.re
      ⟪boundedMultiplier _ (restrictedRoot16Symbol a T hA i) x,x⟫_ℂ
    rw [L2.inner_def,← integral_re (L2.integrable_inner _ _)]
    apply integral_nonneg_of_ae
    filter_upwards [boundedMultiplier_coeFn _ (restrictedRoot16Symbol a T hA i) x,
      restrictedRoot16Symbol_coe a T hA i] with ξ hu hv
    change 0 ≤ Complex.re ⟪boundedMultiplier _ (restrictedRoot16Symbol a T hA i) x ξ,x ξ⟫_ℂ
    rw [hu,hv,← smul_eq_mul,inner_smul_left,inner_self_eq_norm_sq_to_K,Complex.conj_ofReal]
    change 0 ≤ Complex.re ((Complex.ofReal ((A i).indicator (fun w => √(T.quotient i w)) ξ)) *
      (‖x ξ‖:ℂ)^2)
    rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
    exact mul_nonneg (indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) _) (sq_nonneg _)

theorem restrictedRoot16_norm : ‖restrictedRoot16 a T hA‖ ≤ 1 := by
  apply norm_pairedBlockDiagonal_le _ zero_le_one
  intro i
  apply boundedMultiplier_norm_le _ _ zero_le_one
  filter_upwards [restrictedRoot16Symbol_coe a T hA i] with ξ hv
  rw [hv,Complex.norm_real,Real.norm_eq_abs]
  by_cases hξ : ξ ∈ A i
  · rw [Set.indicator_of_mem hξ (fun w => √(T.quotient i w)),abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr ((le_abs_self _).trans (T.quotient_bound _ _))
  · simp [hξ]

theorem restrictedRoot16_square_coe (x : RestrictedRows16 (retainedRow16 a)) (i : Rι) :
    ((restrictedRoot16 a T hA * restrictedRoot16 a T hA) x i : Ambient d → ℂ)
      =ᵐ[(angularFrequencyMeasure d).restrict (retainedRow16 a i)]
        fun ξ => (Complex.ofReal ((A i).indicator (T.quotient i) ξ)) * x i ξ := by
  rw [ContinuousLinearMap.mul_def,comp_apply]
  filter_upwards [restrictedRoot16_coe a T hA (restrictedRoot16 a T hA x) i,
    restrictedRoot16_coe a T hA x i] with ξ hu hv
  rw [hu,hv,← mul_assoc,← sq,← Complex.ofReal_pow]
  by_cases hξ : ξ ∈ A i
  · rw [Set.indicator_of_mem hξ (fun w => √(T.quotient i w)),Set.indicator_of_mem hξ (T.quotient i),Real.sq_sqrt (T.quotient_nonneg i ξ)]
  · simp [hξ]

set_option synthInstance.maxHeartbeats 120000 in
theorem restrictedRoot16_eq :
    CFC.sqrt (T.restrictedU (retainedRow16 a)) =
      restrictedRoot16 a T (A := fun _ => univ) (fun _ => MeasurableSet.univ) := by
  apply CFC.sqrt_unique _ (nonneg_iff_isPositive.mpr (restrictedRoot16_positive a T _))
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro i
  apply Lp.ext
  filter_upwards [restrictedRoot16_square_coe a T (A := fun _ => univ)
    (fun _ => MeasurableSet.univ) x i,T.restrictedU_coe (retainedRow16 a) x i] with ξ h₁ h₂
  rw [h₁,h₂,indicator_of_mem (mem_univ _) _]

theorem restrictedSqrt16_coe (x : RestrictedRows16 (retainedRow16 a)) (i : Rι) :
    (CFC.sqrt (T.restrictedU (retainedRow16 a)) x i : Ambient d → ℂ)
      =ᵐ[(angularFrequencyMeasure d).restrict (retainedRow16 a i)]
        fun ξ => (√(T.quotient i ξ):ℂ) * x i ξ := by
  rw [restrictedRoot16_eq]
  filter_upwards [restrictedRoot16_coe a T (A := fun _ => univ) (fun _ => MeasurableSet.univ) x i]
    with ξ h
  rw [h,indicator_of_mem (mem_univ _) _]

end RotationData16

def gridZone16 (a : Fin L → Fin d) (J : PlaneList L) (p : GridIndex16 d L) (i : Rι) :=
  {ξ | i ∈ headRows16 d L ∧
    squareCut16 a p.2.1 (J.axis p.2.1 p.2.2.1) (dyadicStep (width d) p.1) p.2.2.2 ξ ≠ 0}

theorem gridZone16_open (a : Fin L → Fin d) (J : PlaneList L) (p : GridIndex16 d L) (i : Rι) :
    IsOpen (gridZone16 a J p i) := by
  by_cases hi : i ∈ headRows16 d L
  · simp only [gridZone16,hi,true_and]
    apply isOpen_ne_fun _ continuous_const
    exact ((cellCut16_continuous _ _).comp (PiLp.continuous_apply 2 (fun _ => ℝ) _)).mul
      ((cellCut16_continuous _ _).comp (PiLp.continuous_apply 2 (fun _ => ℝ) _))
  · simp [gridZone16,hi]

variable (a : Fin L → Fin d) (J : PlaneList L) (T : RotationData16 d (AllRows16 d L))
    (p : GridIndex16 d L)

def gridLocal16 : RestrictedRows16 (retainedRow16 a) →L[ℂ] RestrictedRows16 (retainedRow16 a) :=
  T.restrictedRoot16 a (fun i => (gridZone16_open a J p i).measurableSet)

theorem gridLocal16_positive : (gridLocal16 a J T p).IsPositive :=
  T.restrictedRoot16_positive a _

theorem gridLocal16_selfAdjoint : IsSelfAdjoint (gridLocal16 a J T p) :=
  (gridLocal16_positive a J T p).isSelfAdjoint

theorem gridLocal16_norm : ‖gridLocal16 a J T p‖ ≤ 1 :=
  T.restrictedRoot16_norm a _

theorem gridLocal16_coe (x : RestrictedRows16 (retainedRow16 a)) (i : Rι) :
    (gridLocal16 a J T p x i : Ambient d → ℂ)
      =ᵐ[(angularFrequencyMeasure d).restrict (retainedRow16 a i)]
        fun ξ => (Complex.ofReal ((gridZone16 a J p i).indicator (fun w => √(T.quotient i w)) ξ)) * x i ξ :=
  T.restrictedRoot16_coe a (fun i => (gridZone16_open a J p i).measurableSet) x i

theorem gridLocal16_square_coe (x : RestrictedRows16 (retainedRow16 a)) (i : Rι) :
    ((gridLocal16 a J T p * gridLocal16 a J T p) x i : Ambient d → ℂ)
      =ᵐ[(angularFrequencyMeasure d).restrict (retainedRow16 a i)]
        fun ξ => (Complex.ofReal ((gridZone16 a J p i).indicator (T.quotient i) ξ)) * x i ξ :=
  T.restrictedRoot16_square_coe a (fun i => (gridZone16_open a J p i).measurableSet) x i

theorem gridLocal16_right :
    gridLocal16 a J T p * gridCutoff16 a J p =
      gridCutoff16 a J p * CFC.sqrt (T.restrictedU (retainedRow16 a)) := by
  apply squareK16_localize a p.2.1 (J.axis p.2.1 p.2.2.1) (dyadicStep (width d) p.1) p.2.2.2
    _ _ (fun i ξ => (√(T.quotient i ξ):ℂ)) (fun i ξ =>
      Complex.ofReal ((gridZone16 a J p i).indicator (fun w => √(T.quotient i w)) ξ))
    (T.restrictedSqrt16_coe a) (gridLocal16_coe a J T p)
  intro i hi ξ _ hξ
  rw [indicator_of_mem (show ξ ∈ gridZone16 a J p i from ⟨hi,hξ⟩) _]

private lemma root16_adjoint {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] {K V U : G →L[ℂ] G} (hk : IsSelfAdjoint K) (hv : IsSelfAdjoint V)
    (h : V * K = K * CFC.sqrt U) : K * V = CFC.sqrt U * K := by
  have he := congrArg adjoint h
  have hu : IsSelfAdjoint (CFC.sqrt U) :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg _)).isSelfAdjoint
  rw [ContinuousLinearMap.mul_def,ContinuousLinearMap.mul_def,adjoint_comp,adjoint_comp,
    isSelfAdjoint_iff'.mp hv,isSelfAdjoint_iff'.mp hk,isSelfAdjoint_iff'.mp hu] at he
  exact he

theorem gridLocal16_left :
    gridCutoff16 a J p * gridLocal16 a J T p =
      CFC.sqrt (T.restrictedU (retainedRow16 a)) * gridCutoff16 a J p :=
  root16_adjoint (squareK16_selfAdjoint a p.2.1 (J.axis p.2.1 p.2.2.1)
    (dyadicStep (width d) p.1) p.2.2.2) (gridLocal16_selfAdjoint a J T p)
      (gridLocal16_right a J T p)

theorem gridAbs16_eq (hd : 0 < d) {Ω : Set (Ambient d)}
    [IsFiniteMeasure (volume.restrict Ω)] (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :
    gridAbs16 hd a Ω J p =
      traceAbs16 ((gridCutoff16 a J p).comp (restrictedS16 hd a Ω) -
        (restrictedS16 hd a Ω).comp (gridCutoff16 a J p)) :=
  squareAbs16_eq hd a hs hf p.2.1 (J.axis p.2.1 p.2.2.1) (dyadicStep (width d) p.1) p.2.2.2

end HighDimPolya.Quantitative
end
end
