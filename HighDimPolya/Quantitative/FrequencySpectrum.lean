/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.CoordinateHS
public import HighDimPolya.Lift.Comparison
public import HighDimPolya.Resolvent.Compression

/-! # Spectrum of the sandwiched operator and the domain compression -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory ContinuousLinearMap Real Set
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {t : ℝ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hc : 0 < timeFactor d t)

local notation "Hd" => Lp ℂ 2 (angularFrequencyMeasure d)
local notation "G" => boundedMultiplier (angularFrequencyMeasure d) (sqrtG16Top d hc)

lemma sqrtG16Top_memLp_two :
    MemLp (sqrtG16Top d hc : Ambient d → ℂ) 2 (angularFrequencyMeasure d) := by
  apply MemLp.ae_eq (sqrtG16Top_coeFn d hc).symm
  apply (memLp_two_iff_integrable_sq_norm
    (Complex.continuous_ofReal.comp (continuous_g16 d t).sqrt).aestronglyMeasurable).mpr
  simpa only [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    sq_sqrt (g16_pos t _).le] using
    (show Integrable (g16 (d := d) t) (angularFrequencyMeasure d) from scaledSymbol16_integrable d hc)

lemma sqrtG16Top_selfAdjoint : IsSelfAdjoint G := by
  apply boundedMultiplier_isSelfAdjoint_of_real
  filter_upwards [sqrtG16Top_coeFn d hc] with ξ hx
  change star (sqrtG16Top d hc ξ) = _
  rw [hx]
  exact Complex.conj_ofReal _

def frequencyFactor16 : ComplexDomainL2 Ω →L[ℂ] Hd :=
  (G).comp (domainFourierIsometry hs).toContinuousLinearMap

/-- The same positive operator used for the coordinate commutators. -/
abbrev S16 : Hd →L[ℂ] Hd := frequencySandwich16 hs (sqrtG16Top d hc)

lemma S16_factor : S16 hs hc =
    (frequencyFactor16 hs hc).comp (adjoint (frequencyFactor16 hs hc)) := by
  unfold frequencyFactor16
  rw [adjoint_comp,(sqrtG16Top_selfAdjoint hc).adjoint_eq]
  let U := (domainFourierIsometry hs).toContinuousLinearMap
  change ((G).comp (U.comp (adjoint U))).comp G = _
  simp only [comp_assoc,U]

/-- Keep the adjoint calculation independent of the concrete Fourier transform.
The kernel can then check associativity without unfolding the isometry. -/
private lemma factor_of_multiplier_square {A B : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    (U : A →L[ℂ] B) (M R : B →L[ℂ] B)
    (hR : IsSelfAdjoint R) (hM : M = R.comp R) :
    (adjoint U).comp (M.comp U) = (adjoint (R.comp U)).comp (R.comp U) := by
  rw [adjoint_comp, hR.adjoint_eq, hM]
  simp only [comp_assoc]

private lemma scaled_multiplier_square :
    boundedMultiplier (angularFrequencyMeasure d) (scaledTop d hc) = (G).comp G := by
  apply boundedMultiplier_comp_of_ae
  filter_upwards [sqrtG16Top_coeFn d hc, scaledTop_coeFn d hc] with ξ hξ hξ'
  rw [hξ, hξ', ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (g16_pos t ξ).le]
  rfl

lemma scaledCompression_factor : scaledCompression hs hc =
    (adjoint (frequencyFactor16 hs hc)).comp (frequencyFactor16 hs hc) :=
  factor_of_multiplier_square (domainFourierIsometry hs).toContinuousLinearMap
    (boundedMultiplier (angularFrequencyMeasure d) (scaledTop d hc)) G
    (sqrtG16Top_selfAdjoint hc) (scaled_multiplier_square hc)

lemma S16_positive : (S16 hs hc).IsPositive := by
  rw [S16_factor]
  exact isPositive_self_comp_adjoint _

lemma S16_selfAdjoint : IsSelfAdjoint (S16 hs hc) := (S16_positive hs hc).isSelfAdjoint

lemma frequencyFactor16_norm :
    ‖frequencyFactor16 hs hc‖ ≤ √(profile16 ((d:ℝ)/2)) := by
  have h : ‖G‖ ≤ √(profile16 ((d:ℝ)/2)) := by
    apply boundedMultiplier_norm_le _ _ (sqrt_nonneg _)
    filter_upwards [sqrtG16Top_coeFn d hc] with ξ hx
    rw [hx,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _)]
    exact sqrt_le_sqrt (scaledSymbol16_le hc ξ)
  exact (opNorm_comp_le G _).trans ((mul_le_mul h
    (domainFourierIsometry hs).norm_toContinuousLinearMap_le (norm_nonneg _) (sqrt_nonneg _)).trans_eq
      (mul_one _))

lemma S16_norm : ‖S16 hs hc‖ ≤ profile16 ((d:ℝ)/2) := by
  rw [S16_factor]
  apply (opNorm_comp_le _ _).trans
  rw [adjoint.norm_map,← sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) (frequencyFactor16_norm hs hc) 2).trans_eq
    (sq_sqrt (profile16_pos _).le)

variable [IsFiniteMeasure (volume.restrict Ω)]

lemma frequencyFactor16_hs {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω)) :
    hilbertSchmidtEnergy (frequencyFactor16 hs hc) b < ⊤ :=
  boundedDomainFourier_energy_lt_top hs _ (sqrtG16Top_memLp_two hc) b

lemma frequencyFactor16_adjoint_hs {ι : Type*} (b : HilbertBasis ι ℂ Hd) :
    hilbertSchmidtEnergy (adjoint (frequencyFactor16 hs hc)) b < ⊤ := by
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨κ, c, _⟩ := exists_hilbertBasis ℂ (ComplexDomainL2 Ω)
  let : Countable κ := hilbertBasis_countable_of_separable c
  rw [hilbertSchmidtEnergy_adjoint _ c b]
  exact frequencyFactor16_hs hs hc c

lemma frequencyFactor16_compact : IsCompactOperator (frequencyFactor16 hs hc) := by
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨κ, c, _⟩ := exists_hilbertBasis ℂ (ComplexDomainL2 Ω)
  let : Countable κ := hilbertBasis_countable_of_separable c
  exact isCompactOperator_of_hilbertSchmidtEnergy_lt_top _ c (frequencyFactor16_hs hs hc c)

lemma S16_hs {ι : Type*} (b : HilbertBasis ι ℂ Hd) :
    hilbertSchmidtEnergy (S16 hs hc) b < ⊤ := by
  rw [S16_factor]
  exact (hilbertSchmidtEnergy_comp_left _ _ b).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (frequencyFactor16_adjoint_hs hs hc b))

lemma S16_compact : IsCompactOperator (S16 hs hc) := by
  rw [S16_factor]
  exact (frequencyFactor16_compact hs hc).comp_clm _

lemma S16_range (i : CompactEigenIndex (S16 hs hc)) : i.1.re ∈ Icc 0 (profile16 ((d:ℝ)/2)) :=
  ⟨positive_compactEigenIndex_nonneg _ (S16_compact hs hc) (S16_positive hs hc) i,
    (Complex.re_le_norm _).trans ((compactEigenbasis_norm _ (S16_compact hs hc)
      (S16_selfAdjoint hs hc) i).trans (S16_norm hs hc))⟩

theorem S16_summable :
    Summable (fun i : CompactEigenIndex (S16 hs hc) => i.1.re) := by
  let b := compactEigenbasis _ (S16_compact hs hc) (S16_selfAdjoint hs hc)
  let T := frequencyFactor16 hs hc
  apply (hs_summable_columns (adjoint T) b (frequencyFactor16_adjoint_hs hs hc b)).congr
  intro i
  have he : ⟪b i, (S16 hs hc) (b i)⟫_ℂ = i.1 := by
    have hev := compactEigenbasis_eigen _ (S16_compact hs hc) (S16_selfAdjoint hs hc) i
    change (S16 hs hc) (b i) = i.1 • b i at hev
    rw [hev,inner_smul_right,inner_self_eq_norm_sq_to_K,b.orthonormal.norm_eq_one]
    simp
  have h : T (adjoint T (b i)) = S16 hs hc (b i) :=
    DFunLike.congr_fun (S16_factor hs hc).symm _
  have hinner := adjoint_inner_left T (adjoint T (b i)) (b i)
  rw [h,he,inner_self_eq_norm_sq_to_K] at hinner
  change (↑‖adjoint T (b i)‖ : ℂ)^2 = i.1 at hinner
  rw [← Complex.ofReal_pow] at hinner
  exact (Complex.ofReal_re _).symm.trans (congrArg Complex.re hinner)

section Products
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Positive eigenspaces are matched at their own eigenvalue. This retains all
multiplicities even for polynomial tests with no cutoff near zero. -/
def positiveProductEquiv (T : H →L[ℂ] F) (hT : IsCompactOperator T) :
    {i : CompactEigenIndex ((adjoint T).comp T) // 0 < i.1.re} ≃
      {i : CompactEigenIndex (T.comp (adjoint T)) // 0 < i.1.re} := by
  let A := (adjoint T).comp T
  let B := T.comp (adjoint T)
  have hcA : IsCompactOperator A := hT.clm_comp _
  have hcB : IsCompactOperator B := hT.comp_clm _
  have hA : IsSelfAdjoint A := (isPositive_adjoint_comp_self T).isSelfAdjoint
  have hB : IsSelfAdjoint B := (isPositive_self_comp_adjoint T).isSelfAdjoint
  have hne (μ : ℂ) (hμ : 0 < μ.re) : μ ≠ 0 := by
    intro hz
    rw [hz,Complex.zero_re] at hμ
    exact (lt_irrefl _) hμ
  let e (μ : ℂ) (hμ : 0 < μ.re) : compactEigenspaceIndex A μ ≃ compactEigenspaceIndex B μ :=
    compactEigenspaceIndexEquiv A B hcA hA hcB hB hμ μ le_rfl
      (adjointProductEigenspaceEquiv T μ (hne μ hμ))
  exact
    { toFun := fun i => ⟨⟨i.val.1, e i.val.1 i.property i.val.2⟩, i.property⟩
      invFun := fun i => ⟨⟨i.val.1, (e i.val.1 i.property).symm i.val.2⟩, i.property⟩
      left_inv := by
        intro i
        apply Subtype.ext
        simp only [Equiv.symm_apply_apply]
        exact Sigma.eta i.val
      right_inv := by
        intro i
        apply Subtype.ext
        simp only [Equiv.apply_symm_apply]
        exact Sigma.eta i.val }

theorem adjoint_products_trace16 (T : H →L[ℂ] F) (hT : IsCompactOperator T)
    {f : ℝ → ℝ} (h0 : f 0 = 0) :
    (∑' i : CompactEigenIndex ((adjoint T).comp T), f i.1.re) =
      ∑' i : CompactEigenIndex (T.comp (adjoint T)), f i.1.re := by
  have hsA : Function.support (fun i : CompactEigenIndex ((adjoint T).comp T) => f i.1.re) ⊆
      {i | 0 < i.1.re} := by
    intro i hi
    have hn := positive_compactEigenIndex_nonneg _ (hT.clm_comp _) (isPositive_adjoint_comp_self T) i
    exact hn.lt_of_ne (by intro he; exact hi ((congrArg f he.symm).trans h0))
  have hsB : Function.support (fun i : CompactEigenIndex (T.comp (adjoint T)) => f i.1.re) ⊆
      {i | 0 < i.1.re} := by
    intro i hi
    have hn := positive_compactEigenIndex_nonneg _ (hT.comp_clm _) (isPositive_self_comp_adjoint T) i
    exact hn.lt_of_ne (by intro he; exact hi ((congrArg f he.symm).trans h0))
  rw [← tsum_subtype_eq_of_support_subset hsA,← tsum_subtype_eq_of_support_subset hsB]
  exact (positiveProductEquiv T hT).tsum_eq (fun i => f i.val.1.re)

end Products

theorem scaledCompression_S16_trace {f : ℝ → ℝ} (h0 : f 0 = 0) :
    (∑' i : CompactEigenIndex (scaledCompression hs hc), f i.1.re) =
      ∑' i : CompactEigenIndex (S16 hs hc), f i.1.re := by
  rw [scaledCompression_factor hs hc,S16_factor hs hc]
  exact adjoint_products_trace16 _ (frequencyFactor16_compact hs hc) h0

end HighDimPolya.Quantitative
end
end
