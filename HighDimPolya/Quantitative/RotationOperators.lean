/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.RotationFrame
import Mathlib.Tactic

/-! # Rotation and positive diagonal operators on sums of frequency spaces -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev RotationL2 (d : ℕ) := Lp ℂ 2 (angularFrequencyMeasure d)
abbrev RotationSpace (d : ℕ) (ι : Type) := PiLp 2 (fun _ : ι => RotationL2 d)
abbrev RotationSource (Ω : Set (Ambient d)) (ι : Type) :=
  PiLp 2 (fun _ : ι => ComplexDomainL2 Ω)

section Multiplier

variable (g : Ambient d → ℝ) (hg : Measurable g) (hb : ∀ ξ, |g ξ| ≤ 1)

include hg hb in
theorem unitMultiplier16_mem : MemLp (fun ξ => (g ξ : ℂ)) ⊤ (angularFrequencyMeasure d) := by
  refine memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp
    hg).aestronglyMeasurable 1 ?_
  filter_upwards with ξ
  simp only [Complex.norm_real,Real.norm_eq_abs]
  exact hb ξ

def unitMultiplier16 : RotationL2 d →L[ℂ] RotationL2 d :=
  boundedMultiplier (angularFrequencyMeasure d) ((unitMultiplier16_mem g hg hb).toLp _)

theorem unitMultiplier16_coe (v : RotationL2 d) :
    (unitMultiplier16 g hg hb v : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (g ξ:ℂ) * v ξ := by
  filter_upwards [boundedMultiplier_coeFn _ ((unitMultiplier16_mem g hg hb).toLp _) v,
    (unitMultiplier16_mem g hg hb).coeFn_toLp] with ξ h₁ h₂
  exact h₁.trans (congrArg (· * v ξ) h₂)

theorem unitMultiplier16_selfAdjoint : IsSelfAdjoint (unitMultiplier16 g hg hb) := by
  apply boundedMultiplier_isSelfAdjoint_of_real
  filter_upwards [(unitMultiplier16_mem g hg hb).coeFn_toLp] with ξ h
  change conj (((unitMultiplier16_mem g hg hb).toLp _) ξ) = _
  rw [h,Complex.conj_ofReal]

theorem unitMultiplier16_positive (hn : ∀ ξ, 0 ≤ g ξ) :
    (unitMultiplier16 g hg hb).IsPositive := by
  refine isPositive_def'.mpr ⟨unitMultiplier16_selfAdjoint g hg hb,fun v => ?_⟩
  change 0 ≤ RCLike.re ⟪unitMultiplier16 g hg hb v,v⟫_ℂ
  rw [L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  apply integral_nonneg_of_ae
  filter_upwards [unitMultiplier16_coe g hg hb v] with ξ h
  change 0 ≤ Complex.re ⟪unitMultiplier16 g hg hb v ξ,v ξ⟫_ℂ
  rw [h,← smul_eq_mul,inner_smul_left,inner_self_eq_norm_sq_to_K,Complex.conj_ofReal]
  change 0 ≤ Complex.re ((g ξ:ℂ) * (‖v ξ‖:ℂ)^2)
  rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
  exact mul_nonneg (hn ξ) (sq_nonneg _)

end Multiplier

structure RotationData16 (d : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] where
  P : FlatPartitionSystem d ι
  continuousSide : ∀ s i, Continuous (P.sideWeight s i)
  q : Ambient d → ℝ
  env : Ambient d → ℝ
  y : ℝ
  hy : 0 < y
  hq : ∀ ξ, 0 ≤ q ξ
  he : ∀ ξ, 0 < env ξ
  cq : Continuous q
  ce : Continuous env
  iq : Integrable q (angularFrequencyMeasure d)
  ie : Integrable env (angularFrequencyMeasure d)
  hbound : ∀ ξ, q ξ ≤ y * env ξ

namespace RotationData16
variable (T : RotationData16 d ι)

theorem entry_bound (i j : ι) (ξ : Ambient d) : |T.P.rotation ξ i j| ≤ 1 := by
  have h := congrArg (fun M : Matrix ι ι ℝ => M i i) (T.P.orthogonal ξ)
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq,← sq] at h
  rw [← sq_le_one_iff_abs_le_one,← h]
  exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

def entry (i j : ι) : RotationL2 d →L[ℂ] RotationL2 d :=
  unitMultiplier16 _ (T.P.rotation_measurable i j) (T.entry_bound i j)

def O : RotationSpace d ι →L[ℂ] RotationSpace d ι :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => RotationL2 d)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => ∑ j, (T.entry i j).comp
      (PiLp.proj 2 (fun _ : ι => RotationL2 d) j))

theorem O_coe (v : RotationSpace d ι) (i : ι) :
    (T.O v i : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => ∑ j, (T.P.rotation ξ i j:ℂ) * v j ξ := by
  change (⇑((∑ j, (T.entry i j).comp (PiLp.proj 2 (fun _ : ι => RotationL2 d) j)) v)) =ᵐ[_] _
  rw [show (∑ j, (T.entry i j).comp (PiLp.proj 2 (fun _ : ι => RotationL2 d) j)) v =
      ∑ j, T.entry i j (v j) from map_sum (ContinuousLinearMap.applyₗ (RotationL2 d)
        (RingHom.id ℂ) v) _ _]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr fun j =>
    unitMultiplier16_coe _ (T.P.rotation_measurable i j) (T.entry_bound i j) (v j)] with ξ h
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => h j


def symbol (s : Bool) (i : ι) (ξ : Ambient d) : ℝ :=
  T.P.sideWeight s i ξ ^ 2 * T.q ξ

theorem symbol_nonneg (s : Bool) (i : ι) (ξ : Ambient d) : 0 ≤ T.symbol s i ξ :=
  mul_nonneg (sq_nonneg _) (T.hq _)

theorem symbol_le (s : Bool) (i : ι) (ξ : Ambient d) : T.symbol s i ξ ≤ T.q ξ :=
  mul_le_of_le_one_left (T.hq ξ)
    ((sq_le_one_iff_abs_le_one _).mpr (T.P.sideWeight_bound s i ξ))

theorem symbol_continuous (s : Bool) (i : ι) : Continuous (T.symbol s i) :=
  ((T.continuousSide s i).pow 2).mul T.cq

theorem symbol_integrable (s : Bool) (i : ι) :
    Integrable (T.symbol s i) (angularFrequencyMeasure d) := by
  refine T.iq.mono' (T.symbol_continuous s i).aestronglyMeasurable ?_
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (T.symbol_nonneg s i ξ)]
  exact T.symbol_le s i ξ

def quotient (i : ι) (ξ : Ambient d) := T.symbol false i ξ / (T.y * T.env ξ)

theorem quotient_continuous (i : ι) : Continuous (T.quotient i) :=
  (T.symbol_continuous false i).div (continuous_const.mul T.ce)
    fun ξ => (mul_pos T.hy (T.he ξ)).ne'

theorem quotient_nonneg (i : ι) (ξ : Ambient d) : 0 ≤ T.quotient i ξ :=
  div_nonneg (T.symbol_nonneg _ _ _) (mul_pos T.hy (T.he ξ)).le

theorem quotient_bound (i : ι) (ξ : Ambient d) : |T.quotient i ξ| ≤ 1 := by
  rw [abs_of_nonneg (T.quotient_nonneg i ξ)]
  exact (div_le_one (mul_pos T.hy (T.he ξ))).mpr
    ((T.symbol_le false i ξ).trans (T.hbound ξ))

def U : RotationSpace d ι →L[ℂ] RotationSpace d ι :=
  pairedFiniteBlockDiagonal (blocks := fun _ : ι => RotationL2 d)
    (fun i => unitMultiplier16 _ (T.quotient_continuous i).measurable (T.quotient_bound i))

theorem U_coe (v : RotationSpace d ι) (i : ι) :
    (T.U v i : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (T.quotient i ξ:ℂ) * v i ξ :=
  unitMultiplier16_coe _ (T.quotient_continuous i).measurable (T.quotient_bound i) (v i)

theorem U_positive : T.U.IsPositive :=
  pairedFiniteBlockDiagonal_isPositive (spaces := fun _ : ι => RotationL2 d) _
    (fun i => unitMultiplier16_positive _ _ _ (T.quotient_nonneg i))

variable (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]

def base : RotationSource Ω ι →L[ℂ] RotationSpace d ι :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => RotationL2 d)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      (positiveMultiplierFactor Ω T.env T.ce (fun ξ => (T.he ξ).le) T.ie).comp
        (PiLp.proj 2 (fun _ : ι => ComplexDomainL2 Ω) i))

theorem base_coe (hs : MeasurableSet Ω) (v : RotationSource Ω ι) (i : ι) :
    (T.base Ω v i : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (Real.sqrt (T.env ξ):ℂ) * domainFourierIsometry hs (v i) ξ :=
  positiveMultiplierFactor_fourier hs T.env T.ce (fun ξ => (T.he ξ).le) T.ie (v i)

def R (s : Bool) : RotationSource Ω ι →L[ℂ] RotationSpace d ι :=
  if s then T.O.comp (T.base Ω) else T.base Ω

def S : RotationSpace d ι →L[ℂ] RotationSpace d ι :=
  (T.base Ω).comp (adjoint (T.base Ω))

def D : RotationSpace d ι →L[ℂ] RotationSpace d ι :=
  T.O.comp ((T.S Ω).comp (adjoint T.O)) - T.S Ω

theorem R_gram (s : Bool) :
    (T.R Ω s).comp (adjoint (T.R Ω s)) = if s then T.S Ω + T.D Ω else T.S Ω := by
  cases s
  · rfl
  · simp only [R,ite_true,D,add_sub_cancel,S,adjoint_comp,comp_assoc]

def act (s : Bool) (ξ : Ambient d) (v : ι → ℂ) (i : ι) : ℂ :=
  if s then ∑ j, (T.P.rotation ξ i j:ℂ) * v j else v i

theorem R_coe (hs : MeasurableSet Ω) (s : Bool) (v : RotationSource Ω ι) (i : ι) :
    (T.R Ω s v i : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (Real.sqrt (T.env ξ):ℂ) *
        T.act s ξ (fun j => domainFourierIsometry hs (v j) ξ) i := by
  cases s
  · exact T.base_coe Ω hs v i
  · refine (T.O_coe (T.base Ω v) i).trans ?_
    filter_upwards [ae_all_iff.mpr (T.base_coe Ω hs v)] with ξ h
    simp only [act,ite_true,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [h j,mul_left_comm]

end RotationData16

section Retain

variable (A : ι → Set (Ambient d)) (hA : ∀ i, MeasurableSet (A i))

omit [Fintype ι] [DecidableEq ι] in
theorem rowMask16_bound (i : ι) (ξ : Ambient d) :
    |(A i).indicator (fun _ => (1:ℝ)) ξ| ≤ 1 := by
  simp only [Set.indicator]
  split <;> norm_num

def rowProjection16 : RotationSpace d ι →L[ℂ] RotationSpace d ι :=
  pairedFiniteBlockDiagonal (blocks := fun _ : ι => RotationL2 d) fun i =>
    unitMultiplier16 _ (measurable_const.indicator (hA i)) (rowMask16_bound A i)

omit [DecidableEq ι] in
theorem rowProjection16_coe (v : RotationSpace d ι) (i : ι) :
    (rowProjection16 A hA v i : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      (A i).indicator (v i : Ambient d → ℂ) := by
  refine (unitMultiplier16_coe _ (measurable_const.indicator (hA i))
    (rowMask16_bound A i) (v i)).trans ?_
  filter_upwards with ξ
  simp only [Set.indicator]
  split <;> simp

omit [DecidableEq ι] in
theorem rowProjection16_idem :
    (rowProjection16 A hA).comp (rowProjection16 A hA) = rowProjection16 A hA := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  apply Lp.ext
  filter_upwards [rowProjection16_coe A hA (rowProjection16 A hA v) i,
    rowProjection16_coe A hA v i] with ξ h₁ h₂
  rw [comp_apply,h₁]
  by_cases h : ξ ∈ A i
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h,h₂,Set.indicator_of_notMem h]

omit [DecidableEq ι] in
theorem rowProjection16_positive : (rowProjection16 A hA).IsPositive := by
  refine pairedFiniteBlockDiagonal_isPositive (spaces := fun _ : ι => RotationL2 d) _
    fun i => unitMultiplier16_positive _ _ _ fun ξ => ?_
  simp only [Set.indicator]
  split <;> norm_num

theorem RotationData16.U_retain (T : RotationData16 d ι)
    (ha : ∀ i, Function.support (T.quotient i) ⊆ A i) :
    T.U.comp (rowProjection16 A hA) = T.U := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  apply Lp.ext
  filter_upwards [T.U_coe (rowProjection16 A hA v) i,
    rowProjection16_coe A hA v i,T.U_coe v i] with ξ h₁ h₂ h₃
  rw [comp_apply,h₁,h₂,h₃]
  by_cases h : ξ ∈ A i
  · rw [Set.indicator_of_mem h]
  · have hz : T.quotient i ξ = 0 := by
      by_contra hn
      exact h (ha i hn)
    rw [hz,Complex.ofReal_zero,zero_mul,zero_mul]

private theorem weighted_retain_aux {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U M B : H →L[ℂ] H) (hU : U.IsPositive) (hM : M.IsPositive)
    (hA : U.comp M = U) :
    pairedWeightedOperator U (M.comp (B.comp M)) = pairedWeightedOperator U B := by
  let W := CFC.sqrt U
  have hw : adjoint W = W := isSelfAdjoint_iff'.mp
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg U)).isSelfAdjoint
  have hm : adjoint M = M := isSelfAdjoint_iff'.mp hM.isSelfAdjoint
  have hsq : W.comp W = U := CFC.sqrt_mul_sqrt_self U (nonneg_iff_isPositive.mpr hU)
  have hleft : W.comp M = W := by
    apply ContinuousLinearMap.ext
    intro v
    have hu : U (M v - v) = 0 := by
      rw [map_sub,← comp_apply,hA,sub_self]
    rw [comp_apply,← sub_eq_zero,← map_sub,← inner_self_eq_zero (𝕜 := ℂ),
      ← adjoint_inner_left,hw,← comp_apply,hsq,hu,inner_zero_left]
  have hright : M.comp W = W := by
    simpa only [adjoint_comp,hm,hw] using congrArg (adjoint (𝕜 := ℂ)) hleft
  change (W.comp M).comp (B.comp (M.comp W)) = W.comp (B.comp W)
  rw [hleft,hright]

theorem RotationData16.weighted_retain (T : RotationData16 d ι)
    (ha : ∀ i, Function.support (T.quotient i) ⊆ A i)
    (B : RotationSpace d ι →L[ℂ] RotationSpace d ι) :
    pairedWeightedOperator T.U ((rowProjection16 A hA).comp (B.comp (rowProjection16 A hA))) =
      pairedWeightedOperator T.U B := by
  exact weighted_retain_aux T.U _ B T.U_positive (rowProjection16_positive A hA)
    (T.U_retain A hA ha)

end Retain

end HighDimPolya.Quantitative
end
end
