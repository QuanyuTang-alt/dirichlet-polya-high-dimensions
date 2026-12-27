/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.RotationOperators
public import HighDimPolya.Center.Roots
import Mathlib.Tactic

/-! # Weighted Gram identity for the two sides of the rotation -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem compact_positive_factor16 (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (g : Ambient d → ℝ)
    (hg : Continuous g) (h₀ : ∀ ξ, 0 ≤ g ξ) (h₁ : Integrable g (angularFrequencyMeasure d)) :
    IsCompactOperator (positiveMultiplierFactor Ω g hg h₀ h₁) := by
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨κ, b, _⟩ := exists_hilbertBasis ℂ (ComplexDomainL2 Ω)
  let : Countable κ := hilbertBasis_countable_of_separable b
  let F := positiveMultiplierFactor Ω g hg h₀ h₁
  apply isCompactOperator_of_hilbertSchmidtEnergy_lt_top F b
  have he : hilbertSchmidtEnergy F b = positiveDiagonalTrace
      ((adjoint F).comp F) b := by
    unfold positiveDiagonalTrace hilbertSchmidtEnergy
    apply tsum_congr
    intro i
    rw [comp_apply,adjoint_inner_left]
    change _ = ENNReal.ofReal (RCLike.re (inner ℂ (F (b i)) (F (b i))))
    rw [inner_self_eq_norm_sq]
  rw [he]
  change positiveDiagonalTrace (positiveMultiplierCompression Ω g hg h₀ h₁) b < ⊤
  rw [positiveMultiplierCompression_trace]
  exact ENNReal.mul_lt_top (by simpa using measure_lt_top (volume.restrict Ω) univ)
    ENNReal.ofReal_lt_top

namespace RotationData16
variable (T : RotationData16 d ι)

theorem normalized_nonneg (s : Bool) (i : ι) (ξ : Ambient d) :
    0 ≤ T.symbol s i ξ / T.y :=
  div_nonneg (T.symbol_nonneg s i ξ) T.hy.le

theorem quotient_eq (i : ι) (ξ : Ambient d) :
    T.quotient i ξ * (Real.sqrt (T.env ξ))^2 = T.symbol false i ξ / T.y := by
  rw [quotient,Real.sq_sqrt (T.he ξ).le,← div_div,div_mul_cancel₀ _ (T.he ξ).ne']

theorem gram_scalar (s : Bool) (ξ : Ambient d) (v w : ι → ℂ) :
    (∑ i, ⟪(Real.sqrt (T.env ξ):ℂ) * T.act s ξ v i,
      (T.quotient i ξ:ℂ) * ((Real.sqrt (T.env ξ):ℂ) * T.act s ξ w i)⟫_ℂ) =
      ∑ i, ⟪(Real.sqrt (T.symbol s i ξ / T.y):ℂ) * v i,
        (Real.sqrt (T.symbol s i ξ / T.y):ℂ) * w i⟫_ℂ := by
  have hl (i : ι) :
      ⟪(Real.sqrt (T.env ξ):ℂ) * T.act s ξ v i,
        (T.quotient i ξ:ℂ) * ((Real.sqrt (T.env ξ):ℂ) * T.act s ξ w i)⟫_ℂ =
        ((T.q ξ / T.y:ℝ):ℂ) * ((T.P.output ξ i:ℂ)^2 * conj (T.act s ξ v i) * T.act s ξ w i) := by
    have h := partitionGram_scalar (T.normalized_nonneg false i ξ)
      (T.quotient_eq i ξ) 1 (T.act s ξ v i) (T.act s ξ w i)
    rw [mul_one] at h
    rw [h]
    simp only [symbol,FlatPartitionSystem.sideWeight,Bool.false_eq_true,ite_false,
      Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_one]
    ring
  have hr (i : ι) :
      ⟪(Real.sqrt (T.symbol s i ξ / T.y):ℂ) * v i,
        (Real.sqrt (T.symbol s i ξ / T.y):ℂ) * w i⟫_ℂ =
        ((T.q ξ / T.y:ℝ):ℂ) * ((T.P.sideWeight s i ξ:ℂ)^2 * conj (v i) * w i) := by
    have h := partitionGram_scalar_sqrt (T.normalized_nonneg s i ξ) 1 (v i) (w i)
    rw [one_mul] at h
    rw [h]
    simp only [symbol,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_one]
    ring
  simp_rw [hl,hr]
  rw [← Finset.mul_sum,← Finset.mul_sum]
  cases s
  · rfl
  · exact congrArg (((T.q ξ / T.y:ℝ):ℂ) * ·) (T.P.rotation_inner ξ v w)

variable (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]

def A (s : Bool) (i : ι) : ComplexDomainL2 Ω →L[ℂ] RotationL2 d :=
  positiveMultiplierFactor Ω (fun ξ => T.symbol s i ξ / T.y)
    ((T.symbol_continuous s i).div_const _) (T.normalized_nonneg s i)
    ((T.symbol_integrable s i).div_const _)

theorem A_coe (hs : MeasurableSet Ω) (s : Bool) (i : ι) (v : ComplexDomainL2 Ω) :
    (T.A Ω s i v : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d]
      fun ξ => (Real.sqrt (T.symbol s i ξ / T.y):ℂ) * domainFourierIsometry hs v ξ :=
  positiveMultiplierFactor_fourier hs _ _ _ _ v

theorem A_compact (s : Bool) (i : ι) : IsCompactOperator (T.A Ω s i) :=
  compact_positive_factor16 Ω _ _ _ _

theorem gram_inner (hs : MeasurableSet Ω) (s : Bool) (v w : RotationSource Ω ι) :
    ⟪T.R Ω s v, T.U (T.R Ω s w)⟫_ℂ = ∑ i, ⟪T.A Ω s i (v i), T.A Ω s i (w i)⟫_ℂ := by
  rw [PiLp.inner_apply]
  simp_rw [L2.inner_def]
  rw [← integral_finsetSum _ (fun i _ =>
    L2.integrable_inner (𝕜 := ℂ) (T.R Ω s v i) (T.U (T.R Ω s w) i)),
    ← integral_finsetSum _ (fun i _ =>
    L2.integrable_inner (𝕜 := ℂ) (T.A Ω s i (v i)) (T.A Ω s i (w i)))]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (T.R_coe Ω hs s v),ae_all_iff.mpr (T.R_coe Ω hs s w),
    ae_all_iff.mpr (T.U_coe (T.R Ω s w)),ae_all_iff.mpr (fun i => T.A_coe Ω hs s i (v i)),
    ae_all_iff.mpr (fun i => T.A_coe Ω hs s i (w i))] with ξ hv hw hu hv' hw'
  refine Eq.trans ?_ ((T.gram_scalar s ξ (fun i => domainFourierIsometry hs (v i) ξ)
    (fun i => domainFourierIsometry hs (w i) ξ)).trans ?_)
  · exact Finset.sum_congr rfl fun i _ => by rw [hu i,hv i,hw i]
  · exact Finset.sum_congr rfl fun i _ => by rw [hv' i,hw' i]

def compression (s : Bool) (i : ι) : ComplexDomainL2 Ω →L[ℂ] ComplexDomainL2 Ω :=
  positiveMultiplierCompression Ω _ (T.symbol_continuous s i) (T.symbol_nonneg s i)
    (T.symbol_integrable s i)

theorem normalized_count (hs : MeasurableSet Ω) (s : Bool) (i : ι) :
    compactInclusiveCount ((adjoint (T.A Ω s i)).comp (T.A Ω s i)) 1 =
      compactInclusiveCount (T.compression Ω s i) T.y := by
  let B := positiveMultiplierFactor Ω _ (T.symbol_continuous s i)
    (T.symbol_nonneg s i) (T.symbol_integrable s i)
  have hb : IsCompactOperator B := compact_positive_factor16 Ω _ _ _ _
  let I := ContinuousLinearMap.id ℂ (ComplexDomainL2 Ω)
  refine compactInclusiveCount_congruence
    ((T.A_compact Ω s i).clm_comp (adjoint (T.A Ω s i))) (positiveMultiplierCompression_isPositive _ _ _ _ _).isSelfAdjoint
    (hb.clm_comp (adjoint B)) (positiveMultiplierCompression_isPositive _ _ _ _ _).isSelfAdjoint
    zero_lt_one T.hy I I (fun _ => rfl) (fun _ => rfl) ?_
  intro u
  change 1 * ‖u‖^2 ≤ (⟪positiveMultiplierCompression Ω (fun ξ => T.symbol s i ξ / T.y)
    ((T.symbol_continuous s i).div_const _) (T.normalized_nonneg s i)
    ((T.symbol_integrable s i).div_const _) u,u⟫_ℂ).re ↔
    T.y * ‖u‖^2 ≤ (⟪T.compression Ω s i u,u⟫_ℂ).re
  rw [one_mul,compression,positiveMultiplierCompression_quadratic hs,
    positiveMultiplierCompression_quadratic hs]
  simp_rw [div_mul_eq_mul_div]
  rw [integral_div,le_div_iff₀ T.hy,mul_comm]

theorem weighted_count (hs : MeasurableSet Ω) (s : Bool) :
    compactInclusiveCount (pairedWeightedOperator T.U
      (if s then T.S Ω + T.D Ω else T.S Ω)) 1 =
      ∑ i, compactInclusiveCount (T.compression Ω s i) T.y := by
  rw [← T.R_gram Ω s]
  exact (compactInclusiveCount_weighted_gram (T.R Ω s) T.U T.U_positive
    (T.A Ω s) (T.A_compact Ω s) (T.gram_inner Ω hs s) zero_lt_one).trans
      (Finset.sum_congr rfl fun i _ => T.normalized_count Ω hs s i)

theorem base_compact : IsCompactOperator (T.base Ω) := by
  let B := positiveMultiplierFactor Ω T.env T.ce (fun ξ => (T.he ξ).le) T.ie
  let f : ι → RotationSource Ω ι → RotationSpace d ι := fun i v =>
    pairedFiniteBlockInclusion (blocks := fun _ : ι => RotationL2 d) i (B (v i))
  have hb : IsCompactOperator B := compact_positive_factor16 Ω _ _ _ _
  have hc (i : ι) : IsCompactOperator (f i) :=
    (hb.comp_clm (PiLp.proj 2 (𝕜 := ℂ) (fun _ : ι => ComplexDomainL2 Ω) i)).clm_comp
      (pairedFiniteBlockInclusion (blocks := fun _ : ι => RotationL2 d) i)
  have hs (s : Finset ι) : IsCompactOperator (∑ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
    | insert i s h ih => rw [Finset.sum_insert h]; exact (hc i).add ih
  have ht : ⇑(T.base Ω) = ∑ i, f i := by
    funext v
    apply PiLp.ext
    intro i
    rw [Finset.sum_apply]
    change _ = (PiLp.proj 2 (𝕜 := ℂ) (fun _ : ι => RotationL2 d) i) (∑ j, f j v)
    rw [map_sum,Fintype.sum_eq_single i]
    · simp only [f,PiLp.proj_apply,pairedFiniteBlockInclusion_apply,PiLp.single_eq_same]
      rfl
    · intro j hj
      simp only [f,PiLp.proj_apply,pairedFiniteBlockInclusion_apply]
      exact @PiLp.single_eq_of_ne 2 ι (fun _ : ι => RotationL2 d)
        (fun a b => Classical.propDecidable (a = b)) _ _ _ hj.symm _
  rw [ht]
  exact hs _

theorem S_compact : IsCompactOperator (T.S Ω) :=
  (T.base_compact Ω).comp_clm (adjoint (T.base Ω))

theorem D_compact : IsCompactOperator (T.D Ω) :=
  (((T.S_compact Ω).comp_clm (adjoint T.O)).clm_comp T.O).sub (T.S_compact Ω)

theorem S_positive : (T.S Ω).IsPositive := isPositive_self_comp_adjoint _

theorem SD_positive : (T.S Ω + T.D Ω).IsPositive := by
  have h := T.R_gram Ω true
  simp only [ite_true] at h
  rw [← h]
  exact isPositive_self_comp_adjoint _

theorem D_selfAdjoint : IsSelfAdjoint (T.D Ω) := by
  simpa only [add_sub_cancel_left] using
    (T.SD_positive Ω).isSelfAdjoint.sub (T.S_positive Ω).isSelfAdjoint

end RotationData16

end HighDimPolya.Quantitative
end
end
