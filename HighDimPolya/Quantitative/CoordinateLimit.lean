/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.CyclicDilation
public import HighDimPolya.Quantitative.DilationBridge
public import HighDimPolya.Quantitative.FrequencySpectrum
public import HighDimPolya.Quantitative.L2Paths
import Mathlib.Tactic

/-! # Removing the coordinate cutoffs by Hilbert–Schmidt convergence -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory ContinuousLinearMap Polynomial Filter
open scoped Topology ENNReal lp InnerProductSpace
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {t : ℝ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    (hc : 0 < timeFactor d t)

variable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

omit [Countable ι] in
/-- The Hilbert–Schmidt factors of both realizations of the compressed multiplier. -/
lemma sqrt_projection_HS :
    hilbertSchmidtEnergy ((boundedMultiplier (angularFrequencyMeasure d) (sqrtG16Top d hc)) * (domainFourierProjection hs)) b < ⊤ := by
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨κ, a, _⟩ := exists_hilbertBasis ℂ (ComplexDomainL2 Ω)
  let : Countable κ := hilbertBasis_countable_of_separable a
  let g := (sqrtG16Top_memLp_two hc).toLp _
  have hg : (g : Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d)] sqrtG16Top d hc := (sqrtG16Top_memLp_two hc).coeFn_toLp
  change hilbertSchmidtEnergy (((boundedMultiplier (angularFrequencyMeasure d) (sqrtG16Top d hc))).comp (domainFourierProjection hs)) b < ⊤
  rw [← weightedFourierProjection_eq_bounded hs g _ hg, weightedFourierProjection_energy hs g a b]
  exact ENNReal.mul_lt_top (by simpa using measure_lt_top (volume.restrict Ω) Set.univ)
    ENNReal.ofReal_lt_top

def leftRoot16 := hsOperatorColumns ((boundedMultiplier (angularFrequencyMeasure d) (sqrtG16Top d hc)) * (domainFourierProjection hs)) b (sqrt_projection_HS hs hc b)
def rightRoot16 := hsColumnAdjoint b (leftRoot16 hs hc b)

omit [Countable ι] in
lemma leftRoot16_op : (columnOperator b) (leftRoot16 hs hc b) = (boundedMultiplier (angularFrequencyMeasure d) (sqrtG16Top d hc)) * (domainFourierProjection hs) := columnOperator_hsOperatorColumns _ _ _

omit [Countable ι] in
lemma rightRoot16_op : (columnOperator b) (rightRoot16 hs hc b) = (domainFourierProjection hs) * (boundedMultiplier (angularFrequencyMeasure d) (sqrtG16Top d hc)) := by
  rw [rightRoot16, columnOperator_columnAdjoint, leftRoot16_op]
  change adjoint (((boundedMultiplier (angularFrequencyMeasure d) (sqrtG16Top d hc))).comp (domainFourierProjection hs)) = ((domainFourierProjection hs)).comp (boundedMultiplier (angularFrequencyMeasure d) (sqrtG16Top d hc))
  rw [adjoint_comp, (sqrtG16Top_selfAdjoint hc).adjoint_eq]
  unfold domainFourierProjection
  rw [adjoint_comp, adjoint_adjoint]

omit [Countable ι] in
lemma roots_S16 : (columnOperator b) (leftRoot16 hs hc b) * (columnOperator b) (rightRoot16 hs hc b) = S16 hs hc := by
  have hP : (domainFourierProjection hs) * (domainFourierProjection hs) = (domainFourierProjection hs) := domainFourierProjection_idempotent hs
  rw [leftRoot16_op, rightRoot16_op, mul_assoc, ← mul_assoc (domainFourierProjection hs), hP, ← mul_assoc]
  rfl

lemma root_square16 : (boundedMultiplier (angularFrequencyMeasure d) (sqrtG16Top d hc)) * (boundedMultiplier (angularFrequencyMeasure d) (sqrtG16Top d hc)) = boundedMultiplier (angularFrequencyMeasure d) (M16Top d t) :=
  (boundedMultiplier_comp_of_ae (angularFrequencyMeasure d) (sqrtG16Top d hc) (sqrtG16Top d hc) (M16Top d t) (by
    filter_upwards [sqrtG16Top_coeFn d hc, M16Top_coeFn hc] with ξ hξ hξ'
    rw [hξ, hξ', ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (g16_pos t ξ).le])).symm

local notation "Col" => scalarL2CompressionColumnMap hs b

lemma roots_M16 :
    (columnOperator b) (rightRoot16 hs hc b) * (columnOperator b) (leftRoot16 hs hc b) = (columnOperator b) (Col (M16Two d t)) := by
  rw [leftRoot16_op, rightRoot16_op, ← mul_assoc, mul_assoc (domainFourierProjection hs), root_square16]
  exact ((columnOperator_scalarL2CompressionColumns hs b _).trans
    (scalarL2FrequencyCompression_eq_bounded hs _ _ ((M16Two_coeFn hc).trans
      (M16Top_coeFn hc).symm))).symm

include hc in
lemma col_M16_selfAdjoint : IsSelfAdjoint ((columnOperator b) (Col (M16Two d t))) := by
  rw [← roots_M16 hs hc b, rightRoot16, columnOperator_columnAdjoint]
  exact (isPositive_adjoint_comp_self _).isSelfAdjoint

private def topProd16 (A B : (Lp ℂ ⊤ (angularFrequencyMeasure d))) : (Lp ℂ ⊤ (angularFrequencyMeasure d)) :=
  ((Lp.memLp A).fun_mul (Lp.memLp B) (r := ⊤)).toLp _

private lemma topProd16_coe (A B : (Lp ℂ ⊤ (angularFrequencyMeasure d))) :
    (topProd16 A B : Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d)] fun ξ => A ξ * B ξ :=
  ((Lp.memLp A).fun_mul (Lp.memLp B) (r := ⊤)).coeFn_toLp

lemma roots_weighted16 (A : (Lp ℂ ⊤ (angularFrequencyMeasure d))) (a : (Lp ℂ 2 (angularFrequencyMeasure d)))
    (ha : (a : Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d)] fun ξ => A ξ * (g16 t ξ : ℂ)) :
    (columnOperator b) (rightRoot16 hs hc b) * boundedMultiplier (angularFrequencyMeasure d) A * (columnOperator b) (leftRoot16 hs hc b) =
      (columnOperator b) (Col a) := by
  have htop : (a : Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d)] topProd16 A (M16Top d t) := by
    filter_upwards [ha, topProd16_coe A (M16Top d t), M16Top_coeFn hc] with ξ h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  have hmul : boundedMultiplier (angularFrequencyMeasure d) (topProd16 A (M16Top d t)) =
      boundedMultiplier (angularFrequencyMeasure d) A * boundedMultiplier (angularFrequencyMeasure d) (M16Top d t) :=
    boundedMultiplier_comp_of_ae _ _ _ _ (topProd16_coe _ _)
  have he : (columnOperator b) (Col a) = (domainFourierProjection hs) * boundedMultiplier (angularFrequencyMeasure d) (topProd16 A (M16Top d t)) * (domainFourierProjection hs) :=
    (columnOperator_scalarL2CompressionColumns hs b a).trans
      (scalarL2FrequencyCompression_eq_bounded hs _ _ htop)
  rw [he, hmul, leftRoot16_op, rightRoot16_op, ← root_square16 hc,
    mul_assoc (domainFourierProjection hs) (boundedMultiplier (angularFrequencyMeasure d) (sqrtG16Top d hc)), (multiplier_commute16 (sqrtG16Top d hc) A).eq]
  simp only [mul_assoc]


lemma roots_A16 (j : Fin d) (R : ℝ) :
    (columnOperator b) (rightRoot16 hs hc b) * A16 d R j * (columnOperator b) (leftRoot16 hs hc b) = (columnOperator b) (Col (A16CutTwo t j R)) := by
  apply roots_weighted16 hs hc b (xTop16 d R j)
  filter_upwards [A16CutTwo_coeFn hc j R, xTop16_coeFn d R j] with ξ h₁ h₂
  rw [h₁, h₂, symbolACut16, Complex.ofReal_mul]

lemma roots_B16 (j : Fin d) (R : ℝ) :
    (columnOperator b) (rightRoot16 hs hc b) * B16 d t R j * (columnOperator b) (leftRoot16 hs hc b) = (columnOperator b) (Col (B16CutTwo t j R)) := by
  apply roots_weighted16 hs hc b (yTop16 d t R j)
  filter_upwards [B16CutTwo_coeFn hc j R, yTop16_coeFn d t R j] with ξ h₁ h₂
  rw [h₁, h₂, symbolBCut16, Complex.ofReal_mul]

lemma roots_C16 (j : Fin d) (R : ℝ) :
    (columnOperator b) (rightRoot16 hs hc b) * A16 d R j * B16 d t R j * (columnOperator b) (leftRoot16 hs hc b) =
      (columnOperator b) (Col (C16CutTwo t j R)) := by
  have he : A16 d R j * B16 d t R j =
      boundedMultiplier (angularFrequencyMeasure d) (topProd16 (xTop16 d R j) (yTop16 d t R j)) :=
    (boundedMultiplier_comp_of_ae _ _ _ _ (topProd16_coe _ _)).symm
  rw [mul_assoc _ (A16 d R j), he]
  apply roots_weighted16 hs hc b
  filter_upwards [C16CutTwo_coeFn hc j R, topProd16_coe (xTop16 d R j) (yTop16 d t R j),
    xTop16_coeFn d R j, yTop16_coeFn d t R j] with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, symbolCCut16, Complex.ofReal_mul, Complex.ofReal_mul]


include hc in
lemma movingTrace_pairing16 (q : ℝ[X]) (hq : q.eval 0 = 0) :
    hsColumnTrace b (hsPolynomial b q (Col (M16Two d t))) (Col (M16Two d t)) =
      (movingTrace hs (X * q) t : ℂ) := by
  have hsump (c' : ℝ) (hc' : 0 < c') (he : positiveFactor d t = c') :
      movingTrace hs (X * q) t =
        ∑' i : CompactEigenIndex (scaledCompression hs hc'), (X * q).eval i.1.re := by
    subst c'
    rfl
  have hspec : (∑' i : CompactEigenIndex (scaledCompression hs hc), (X * q).eval i.1.re) =
      ∑' i : CompactEigenIndex (S16 hs hc), (X * q).eval i.1.re :=
    scaledCompression_S16_trace hs hc (f := fun x => (X * q).eval x) (by simp)
  rw [hsump _ hc (positiveFactor_eq hc), hspec, paired_spectral_trace b (S16 hs hc)
    (S16_compact hs hc) (S16_selfAdjoint hs hc) q hq _ _ _
    (roots_S16 hs hc b) (roots_M16 hs hc b), Complex.ofReal_tsum]

lemma compression_translation16 (r : Ambient d) (u : (Lp ℂ 2 (angularFrequencyMeasure d))) (U : (Lp ℂ ⊤ (angularFrequencyMeasure d)))
    (h : (u : Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d)] U) :
    (columnOperator b) (Col (frequencyTranslation d r u)) =
      (frequencyTranslationEquiv d r).conjStarAlgEquiv ((columnOperator b) (Col u)) := by
  have ht : (frequencyTranslation d r u : Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d)] translatedSymbolTop r U := by
    filter_upwards [frequencyTranslation_coeFn r u, translatedSymbolTop_coeFn r U,
      (measurePreserving_add_right (angularFrequencyMeasure d) r).quasiMeasurePreserving.ae h] with ξ h₁ h₂ h₃
    rw [h₁, h₂]
    exact h₃
  change (columnOperator b) (scalarL2CompressionColumns hs b _) =
    (frequencyTranslationEquiv d r).conjStarAlgEquiv ((columnOperator b) (scalarL2CompressionColumns hs b u))
  rw [columnOperator_scalarL2CompressionColumns, columnOperator_scalarL2CompressionColumns,
    scalarL2FrequencyCompression_eq_bounded hs _ _ ht,
    scalarL2FrequencyCompression_eq_bounded hs _ _ h,
    translatedFrequencyCompression_eq_conjugate]


include hc in
theorem translation_variation16 (j : Fin d) (q : ℝ[X]) (hq : q.eval 0 = 0) :
    traceVariation b q (Col (M16Two d t)) (Col (B16Two t j)) (Col (A16Two t j)) (Col (C16Two t j)) =
      (movingTrace hs (X * q) t : ℂ) / 2 := by
  let x := fun r => Col (frequencyTranslation d (shift16 j r) (M16Two d t))
  let z := fun r => Col (frequencyTranslation d (shift16 j r) (A16Two t j))
  have hx : HasDerivAt x ((-2 : ℝ) • Col (B16Two t j)) 0 := by
    rw [← map_smul]
    exact (Col).hasFDerivAt.comp_hasDerivAt 0 (M16Two_translation_hasDerivAt hc j)
  have hz : HasDerivAt z (Col (M16Two d t) - (2 : ℝ) • Col (C16Two t j)) 0 := by
    rw [← map_smul, ← map_sub]
    exact (Col).hasFDerivAt.comp_hasDerivAt 0 (A16Two_translation_hasDerivAt hc j)
  have hx₀ : x 0 = Col (M16Two d t) := by simp [x, frequencyTranslation_zero]
  have hz₀ : z 0 = Col (A16Two t j) := by simp [z, frequencyTranslation_zero]
  rw [← movingTrace_pairing16 hs hc b q hq]
  apply translation_variation_identification b q _ _ _ _ hx hz hx₀ hz₀
  filter_upwards with r
  exact paired_trace_unitary b q hq _ _ _ _ (frequencyTranslationEquiv d (shift16 j r))
    (col_M16_selfAdjoint hs hc b)
    (compression_translation16 hs b _ _ _ ((M16Two_coeFn hc).trans (M16Top_coeFn hc).symm))
    (compression_translation16 hs b _ _ _ ((A16Two_coeFn hc j).trans (A16Top_coeFn hc j).symm))

theorem translation_limit16 (j : Fin d) (q : ℝ[X]) (hq : q.eval 0 = 0) :
    Tendsto (fun R : ℝ => translationPairing (S16 hs hc) (A16 d R j) (B16 d t R j)
      (S16_compact hs hc) (S16_selfAdjoint hs hc) (X * q) b (S16_hs hs hc b))
      atTop (𝓝 (movingTrace hs (X * q) t / 2)) := by
  have hlim := tendsto_traceVariation b q (Col (M16Two d t))
    (((Col).continuous.tendsto _).comp (A16CutTwo_tendsto hc j))
    (((Col).continuous.tendsto _).comp (B16CutTwo_tendsto hc j))
    (((Col).continuous.tendsto _).comp (C16CutTwo_tendsto hc j))
  rw [translation_variation16 hs hc b j q hq] at hlim
  have hd := (Complex.continuous_re.tendsto _).comp hlim
  rw [show (movingTrace hs (X * q) t : ℂ) / 2 = ((movingTrace hs (X * q) t / 2 : ℝ) : ℂ)
      by norm_num, Complex.ofReal_re] at hd
  apply hd.congr'
  filter_upwards with R
  exact (translationPairing_transfer b _ _ _ _ _ _ (commute_A16_B16 d t R j) q hq _ _ _ _ _ _
    (roots_S16 hs hc b) (roots_M16 hs hc b) (roots_A16 hs hc b j R)
    (roots_B16 hs hc b j R) (roots_C16 hs hc b j R)).symm


/-- The limit on the product side is the time derivative contribution of one coordinate. -/
theorem endpoint_limit16 (j : Fin d) (p : ℝ[X]) (hp : p.derivative.eval 0 = 0) :
    Tendsto (fun R : ℝ => endpointPairing (S16 hs hc) (A16 d R j) (B16 d t R j)
      (S16_compact hs hc) (S16_selfAdjoint hs hc) p)
      atTop (𝓝 (hsColumnTrace b (hsPolynomial b p.derivative (Col (M16Two d t)))
        (Col (C16Two t j))).re) := by
  have hlim := tendsto_columnTrace b
    (tendsto_const_nhds (x := hsPolynomial b p.derivative (Col (M16Two d t))))
    (((Col).continuous.tendsto _).comp (C16CutTwo_tendsto hc j))
  apply ((Complex.continuous_re.tendsto _).comp hlim).congr'
  filter_upwards with R
  exact (endpointPairing_transfer b _ _ _ _ _ p hp _ _ _ _
    (roots_S16 hs hc b) (roots_M16 hs hc b) (roots_C16 hs hc b j R)).symm




private lemma scaled_column_sum {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H)
    {d : ℕ} (k : ℝ) (u : ℓ²(ι,H)) (γ : Fin d → ℓ²(ι,H)) :
    (hsColumnTrace b u (k • ∑ j, γ j)).re = k * ∑ j, (hsColumnTrace b u (γ j)).re := by
  unfold hsColumnTrace
  rw [← IsScalarTower.algebraMap_smul ℂ k, inner_smul_right, inner_sum]
  change ((k : ℂ) * _).re = _
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]

private lemma real_of_column_derivative {f : ℝ → ℂ} {w : ℂ} {t : ℝ}
    (h : HasDerivAt f w t) : HasDerivAt (fun s => (f s).re) w.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

private theorem real_column_derivative {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H)
    {t : ℝ} (q : ℝ[X]) (hq : q.eval 0 = 0)
    (x : ℝ → ℓ²(ι,H)) (y : ℓ²(ι,H)) (hf : IsSelfAdjoint (columnOperator b (x t)))
    (hx : HasDerivAt x y t) :
    HasDerivAt (fun s => (hsColumnTrace b (hsPolynomial b q (x s)) (x s)).re)
      (hsColumnTrace b (hsPolynomial b (X * q).derivative (x t)) y).re t := by
  apply real_of_column_derivative
  rw [← traceVariation_diagonal b q hq (x t) y hf]
  exact traceVariation_hasDerivAt b q hx hx

private theorem trace_path_derivative {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H)
    {d : ℕ} {t k : ℝ} (q : ℝ[X]) (hq : q.eval 0 = 0)
    (x : ℝ → ℓ²(ι,H)) (γ : Fin d → ℓ²(ι,H)) (hf : IsSelfAdjoint (columnOperator b (x t)))
    (hx : HasDerivAt x (k • ∑ j, γ j) t)
    (f : ℝ → ℝ) (he : ∀ᶠ s in 𝓝 t, hsColumnTrace b (hsPolynomial b q (x s)) (x s) = (f s : ℂ)) :
    HasDerivAt f (k * ∑ j, (hsColumnTrace b (hsPolynomial b (X * q).derivative (x t)) (γ j)).re)
      t := by
  let u := hsPolynomial b (X * q).derivative (x t)
  change HasDerivAt f (k * ∑ j, (hsColumnTrace b u (γ j)).re) t
  rw [← scaled_column_sum b k u γ]
  refine (real_column_derivative b q hq x _ hf hx).congr_of_eventuallyEq ?_
  filter_upwards [he] with s hs
  exact (congrArg Complex.re hs).symm

set_option maxHeartbeats 1300000 in
include hc in
/-- Differentiate the untruncated trace in the time variable. The factor p cₜ
is exactly the one required by the coordinate product trace. -/
theorem movingTrace_hasDeriv16 (q : ℝ[X]) (hq : q.eval 0 = 0) :
    HasDerivAt (movingTrace hs (X * q))
      ((1 / ((d : ℝ) / 2 * timeFactor d t)) *
        ∑ j, (hsColumnTrace b (hsPolynomial b (X * q).derivative (Col (M16Two d t)))
          (Col (C16Two t j))).re) t := by
  let x := fun s => Col (M16Two d s)
  let γ := fun j => Col (C16Two t j)
  let k := 1 / ((d : ℝ) / 2 * timeFactor d t)
  have hx : HasDerivAt x (k • ∑ j, γ j) t := by
    dsimp only [γ]
    rw [← map_sum, ← map_smul]
    exact (Col).hasFDerivAt.comp_hasDerivAt t (M16Two_time_hasDerivAt hc)
  have hcont : Continuous (timeFactor d) := by unfold timeFactor; fun_prop
  have hnear : ∀ᶠ s in 𝓝 t, hsColumnTrace b (hsPolynomial b q (x s)) (x s) =
      (movingTrace hs (X * q) s : ℂ) := by
    filter_upwards [hcont.continuousAt.eventually (Ioi_mem_nhds hc)] with s hs'
    exact movingTrace_pairing16 hs hs' b q hq
  exact trace_path_derivative b q hq x γ (col_M16_selfAdjoint hs hc b) hx
    (movingTrace hs (X * q)) hnear

set_option maxHeartbeats 2400000 in
/-- The polynomial trace derivative bound with a constant independent of the domain. -/
theorem polynomial_dilation16 :
    ∀ᶠ d : ℕ in atTop, ∀ Ω : Set (Ambient d), ∀ ho : IsOpen Ω,
      0 < volume Ω → volume Ω < ⊤ → ∀ (p : ℝ[X]) (L : ℝ), p.eval 0 = 0 →
      p.derivative.eval 0 = 0 →
      (∀ x ∈ Set.Icc 0 (profile16 ((d : ℝ) / 2)),
        |(X * p).derivative.derivative.derivative.eval x| ≤ L) →
      ∀ s : ℝ, |s| ≤ 8 * Real.log (scale d) → ∃ T' : ℝ,
        HasDerivAt (movingTrace ho.measurableSet p) T' s ∧
        |(d : ℝ) / 2 * movingTrace ho.measurableSet p s - (d : ℝ) / 2 * timeFactor d s * T'| ≤
          coordinate16Constant / 12 * scale d ^ 20 * Real.sqrt d * L * quantumHeatScale Ω := by
  filter_upwards [eventually_ge_atTop 16, scale_tendsto.eventually_ge_atTop 1, time_bounds]
    with d hd hΛ hw
  intro Ω ho hp hf p L hp0 hp' hL t ht
  obtain ⟨hlo, hhi, _⟩ := hw t ht
  have hc : 0 < timeFactor d t := by linarith
  have hd' : 0 < d := by omega
  have hL' : 0 ≤ L :=
    (abs_nonneg _).trans (hL 0 ⟨le_rfl, (profile16_pos _).le⟩)
  have hx : X ∣ p := X_dvd_iff.mpr (by simpa [coeff_zero_eq_eval_zero] using hp0)
  obtain ⟨q, rfl⟩ := hx
  have hq : q.eval 0 = 0 := by simpa [Polynomial.derivative_mul] using hp'
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (angularFrequencyMeasure d))
  let : Countable ι := hilbertBasis_countable_of_separable b
  let hs := ho.measurableSet
  refine ⟨_, movingTrace_hasDeriv16 hs hc b q hq, ?_⟩
  apply polynomial_trace_from_truncations coordinate16Constant_nonneg
    (quantumHeatScale_pos hd' hs hp hf).le
    (l := (atTop : Filter ℝ)) (S16 hs hc) (S16_compact hs hc) (S16_selfAdjoint hs hc)
    (X * q) hL' (S16_range hs hc) (S16_summable hs hc) hL b (S16_hs hs hc b)
    (A16 d) (B16 d t) (commute_A16_B16 d t)
    (coordinate_HS16_X hd hΛ ht hlo hhi hs hp hf hc b)
    (coordinate_HS16_Y hd hΛ ht hlo hhi hs hp hf hc b)
  · have hsum := tendsto_finsetSum Finset.univ
      (fun j _ => translation_limit16 hs hc b j q hq)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show (d : ℝ) * (movingTrace hs (X * q) t / 2) =
        (d : ℝ) / 2 * movingTrace hs (X * q) t by ring] at hsum
    exact hsum
  · have hpos : 0 < (d : ℝ) / 2 * timeFactor d t := by positivity
    rw [← mul_assoc, mul_one_div_cancel hpos.ne', one_mul]
    exact tendsto_finsetSum Finset.univ (fun j _ => endpoint_limit16 hs hc b j (X * q) hp')

/-- The actual estimate required by the reduction for all sufficiently large constants. -/
theorem dilation16 {φ : ℝ → ℝ} (hφ : SmoothingKernel 1 φ) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ B ≥ B₀, ∀ᶠ d : ℕ in atTop,
      ∀ Ω : Set (Ambient d), ∀ ho : IsOpen Ω, 0 < volume Ω → volume Ω < ⊤ →
      ∀ x ∈ levelInterval d, ∀ hc : 0 < centerFactor d x,
        let h := fun y => levelKernel φ d (y - x)
        |centerFactor d x ^ ((d : ℝ) / 2) * traceDeficit ho.measurableSet hc h -
          traceDeficit ho.measurableSet zero_lt_one h| ≤ dilationCost B d * quantumHeatScale Ω :=
  dilation_of_polynomial_estimate _ (div_nonneg coordinate16Constant_nonneg (by norm_num))
    hφ polynomial_dilation16

end HighDimPolya.Quantitative
