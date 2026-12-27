/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.SquareLower
public import HighDimPolya.Moments.Layers
public import HighDimPolya.Frame.Mask

/-! # The compressed multiplier, its discrete spectrum and the square trace bound

The compact spectral decomposition includes the kernel. Every positive
eigenvalue is counted with its geometric multiplicity. The comparison
with the heat deficit uses the Gaussian correlation estimate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory ContinuousLinearMap Set
open scoped InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 700000

lemma radial16_multiplier_isSelfAdjoint (d : ℕ) :
    IsSelfAdjoint (boundedMultiplier (angularFrequencyMeasure d) (radialSymbol16Top d)) := by
  apply boundedMultiplier_isSelfAdjoint_of_real
  filter_upwards [radialSymbol16Top_coeFn d] with ξ hx
  change star (radialSymbol16Top d ξ) = radialSymbol16Top d ξ
  rw [hx]
  change conj (radialSymbol16 d ξ : ℂ) = (radialSymbol16 d ξ : ℂ)
  exact Complex.conj_ofReal _

lemma radial16_compression_isPositive {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] :
    (domainMultiplierCompression hs (radialSymbol16Top d)).IsPositive := by
  rw [← positiveMultiplierCompression_eq_domainMultiplierCompression hs (radialSymbol16 d)
    (radialSymbol16_continuous d) (fun ξ => (radialSymbol16_pos d ξ).le)
    (integrable_radialSymbol16 d) (radialSymbol16Top d) (radialSymbol16Top_coeFn d)]
  exact positiveMultiplierCompression_isPositive _ _ _ _ _

lemma radial16_compression_isSelfAdjoint {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) : IsSelfAdjoint (domainMultiplierCompression hs (radialSymbol16Top d)) :=
  isometric_compression_isSelfAdjoint (domainFourierIsometry hs) _ (radial16_multiplier_isSelfAdjoint d)

lemma radial16_multiplier_inclusion_energy {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω)) :
    hilbertSchmidtEnergy ((boundedMultiplier (angularFrequencyMeasure d) (radialSymbol16Top d)).comp
      (domainFourierIsometry hs).toContinuousLinearMap) b =
      volume Ω * ENNReal.ofReal (‖radialSymbol16Two d‖^2) := by
  rw [← weightedDomainFourier_eq_bounded hs (radialSymbol16Two d) (radialSymbol16Top d)
    (radialSymbol16Two_eq_top d), weightedDomainFourier_energy]

lemma radial16_multiplier_inclusion_energy_lt_top {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω)) :
    hilbertSchmidtEnergy ((boundedMultiplier (angularFrequencyMeasure d) (radialSymbol16Top d)).comp
      (domainFourierIsometry hs).toContinuousLinearMap) b < ⊤ := by
  rw [radial16_multiplier_inclusion_energy hs b]
  exact ENNReal.mul_lt_top (by simpa using measure_lt_top (volume.restrict Ω) univ) ENNReal.ofReal_lt_top

lemma radial16_compression_variance_identity {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι κ : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    2 * ENNReal.ofReal ((∑' i, ‖boundedMultiplier (angularFrequencyMeasure d)
        (radialSymbol16Top d) (domainFourierIsometry hs (b i))‖^2) -
      ∑' i, ‖domainMultiplierCompression hs (radialSymbol16Top d) (b i)‖^2) =
      hilbertSchmidtEnergy (fourierMultiplierCommutator hs (radialSymbol16Top d)) c := by
  have he := compression_variance_energy (domainFourierIsometry hs)
    (boundedMultiplier (angularFrequencyMeasure d) (radialSymbol16Top d)) b
    (radial16_multiplier_inclusion_energy_lt_top hs b)
  have hc := compression_commutator_energy (domainFourierIsometry hs)
    (boundedMultiplier (angularFrequencyMeasure d) (radialSymbol16Top d))
    (radial16_multiplier_isSelfAdjoint d) b c
  change 2 * ENNReal.ofReal ((∑' i, ‖boundedMultiplier (angularFrequencyMeasure d)
    (radialSymbol16Top d) (domainFourierIsometry hs (b i))‖^2) -
    ∑' i, ‖adjoint (domainFourierIsometry hs).toContinuousLinearMap
      (boundedMultiplier (angularFrequencyMeasure d) (radialSymbol16Top d) (domainFourierIsometry hs (b i)))‖^2) = _
  rw [he]
  exact hc.symm

lemma radialSymbol16Two_sq_norm (d : ℕ) :
    ‖radialSymbol16Two d‖^2 = ∫ ξ, radialSymbol16 d ξ^2 ∂angularFrequencyMeasure d := by
  rw [sq_norm_L2_eq_integral]
  apply integral_congr_ae
  filter_upwards [radialSymbol16Two_coeFn d] with ξ hx
  rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma radial16_multiplier_free_trace {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω)) :
    (∑' i, ‖boundedMultiplier (angularFrequencyMeasure d) (radialSymbol16Top d)
      (domainFourierIsometry hs (b i))‖^2) =
      realVolume Ω * ∫ ξ, radialSymbol16 d ξ^2 ∂angularFrequencyMeasure d := by
  have he := radial16_multiplier_inclusion_energy hs b
  rw [hilbertSchmidtEnergy_ofReal_sum _ b (radial16_multiplier_inclusion_energy_lt_top hs b)] at he
  have hf : volume Ω ≠ ⊤ := by
    exact (show volume Ω < ⊤ from by simpa using measure_lt_top (volume.restrict Ω) univ).ne
  have hV : volume Ω = ENNReal.ofReal (realVolume Ω) := by
    rw [realVolume, domainVolume, ENNReal.ofReal_toReal hf]
  rw [hV, ← ENNReal.ofReal_mul (show 0 ≤ realVolume Ω from ENNReal.toReal_nonneg), radialSymbol16Two_sq_norm] at he
  apply (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg (fun _ => sq_nonneg _))
    (mul_nonneg ENNReal.toReal_nonneg (integral_nonneg (fun _ => sq_nonneg _)))).mp
  exact he

lemma radial16_compression_energy_lt_top {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω)) :
    hilbertSchmidtEnergy (domainMultiplierCompression hs (radialSymbol16Top d)) b < ⊤ := by
  have hb := hilbertSchmidtEnergy_comp_left (adjoint (domainFourierIsometry hs).toContinuousLinearMap)
    ((boundedMultiplier (angularFrequencyMeasure d) (radialSymbol16Top d)).comp
      (domainFourierIsometry hs).toContinuousLinearMap) b
  exact hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (radial16_multiplier_inclusion_energy_lt_top hs b))

/-- The positive compression has precisely the manuscript's free
first trace, in any countable domain Hilbert basis. -/
lemma radial16_compression_positive_trace {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω)) :
    positiveDiagonalTrace (domainMultiplierCompression hs (radialSymbol16Top d)) b =
      volume Ω * ENNReal.ofReal (∫ ξ, radialSymbol16 d ξ ∂angularFrequencyMeasure d) := by
  rw [← positiveMultiplierCompression_eq_domainMultiplierCompression hs (radialSymbol16 d)
    (radialSymbol16_continuous d) (fun ξ => (radialSymbol16_pos d ξ).le)
    (integrable_radialSymbol16 d) (radialSymbol16Top d) (radialSymbol16Top_coeFn d)]
  exact positiveMultiplierCompression_trace Ω _ _ _ _ b

/-! ## Eigenvalues of the compact positive compression -/

open Module.End

lemma radial16_compression_isCompactOperator {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] :
    IsCompactOperator (domainMultiplierCompression hs (radialSymbol16Top d)) := by
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ (ComplexDomainL2 Ω)
  let : Countable ι := hilbertBasis_countable_of_separable b
  exact isCompactOperator_of_hilbertSchmidtEnergy_lt_top _ b
    (radial16_compression_energy_lt_top hs b)

def RadialEigenIndex16 {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) :=
  CompactEigenIndex (domainMultiplierCompression hs (radialSymbol16Top d))

def radialEigenbasis16 {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] : HilbertBasis (RadialEigenIndex16 hs) ℂ (ComplexDomainL2 Ω) :=
  compactEigenbasis _ (radial16_compression_isCompactOperator hs) (radial16_compression_isSelfAdjoint hs)

lemma radialEigenbasis16_eigen {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex16 hs) :
    domainMultiplierCompression hs (radialSymbol16Top d) (radialEigenbasis16 hs i) =
      i.1 • radialEigenbasis16 hs i :=
  compactEigenbasis_eigen _ (radial16_compression_isCompactOperator hs) (radial16_compression_isSelfAdjoint hs) i

lemma radialEigenbasis16_norm {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex16 hs) :
    ‖i.1‖ ≤ ‖domainMultiplierCompression hs (radialSymbol16Top d)‖ :=
  compactEigenbasis_norm _ (radial16_compression_isCompactOperator hs) (radial16_compression_isSelfAdjoint hs) i

lemma radialEigenbasis16_real {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex16 hs) : star i.1 = i.1 :=
  compactEigenbasis_conj _ (radial16_compression_isCompactOperator hs) (radial16_compression_isSelfAdjoint hs) i

lemma radialEigenbasis16_nonneg {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex16 hs) : 0 ≤ i.1.re := by
  have hh := (radial16_compression_isPositive hs).re_inner_nonneg_left (radialEigenbasis16 hs i)
  rw [radialEigenbasis16_eigen, inner_smul_left, inner_self_eq_norm_sq_to_K,
    (radialEigenbasis16 hs).orthonormal.norm_eq_one] at hh
  have he : 0 ≤ RCLike.re i.1 := by
    simpa only [map_one, one_pow, mul_one, RCLike.conj_re] using hh
  exact he

instance radialEigenIndex16_countable {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] : Countable (RadialEigenIndex16 hs) := by
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  exact hilbertBasis_countable_of_separable (radialEigenbasis16 hs)

lemma radialEigenbasis16_square_summable {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] : Summable (fun i : RadialEigenIndex16 hs => ‖i.1‖^2) := by
  have he (i : RadialEigenIndex16 hs) : ‖domainMultiplierCompression hs (radialSymbol16Top d)
      (radialEigenbasis16 hs i)‖^2 = ‖i.1‖^2 := by
    rw [radialEigenbasis16_eigen, norm_smul, (radialEigenbasis16 hs).orthonormal.norm_eq_one, mul_one]
  have hh := hs_summable_columns (domainMultiplierCompression hs (radialSymbol16Top d))
    (radialEigenbasis16 hs) (radial16_compression_energy_lt_top hs (radialEigenbasis16 hs))
  exact hh.congr he

/-- The real trace of the square equals the convergent square sum of the
actual eigenvalues, with every geometric multiplicity retained. -/
lemma radialEigenbasis16_square_trace {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    (hsProductTrace (domainMultiplierCompression hs (radialSymbol16Top d))
      (domainMultiplierCompression hs (radialSymbol16Top d)) (radialEigenbasis16 hs)).re =
      ∑' i : RadialEigenIndex16 hs, ‖i.1‖^2 := by
  rw [hsProductTrace_self_re _ _ (radial16_compression_energy_lt_top hs (radialEigenbasis16 hs))]
  apply tsum_congr
  intro i
  rw [radialEigenbasis16_eigen, norm_smul, (radialEigenbasis16 hs).orthonormal.norm_eq_one, mul_one]

lemma radialEigenbasis16_norm_eq_real {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex16 hs) : ‖i.1‖ = i.1.re := by
  have he : (i.1.re : ℂ) = i.1 := Complex.conj_eq_iff_re.mp (radialEigenbasis16_real hs i)
  rw [← he, Complex.norm_real, Real.norm_of_nonneg (radialEigenbasis16_nonneg hs i), Complex.ofReal_re]

lemma radialEigenbasis16_positive_trace {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    (∑' i : RadialEigenIndex16 hs, ENNReal.ofReal i.1.re) =
      volume Ω * ENNReal.ofReal (∫ ξ, radialSymbol16 d ξ ∂angularFrequencyMeasure d) := by
  have hh := radial16_compression_positive_trace hs (radialEigenbasis16 hs)
  have he : positiveDiagonalTrace (domainMultiplierCompression hs (radialSymbol16Top d)) (radialEigenbasis16 hs) =
      ∑' i : RadialEigenIndex16 hs, ENNReal.ofReal i.1.re := by
    unfold positiveDiagonalTrace
    apply tsum_congr
    intro i
    rw [radialEigenbasis16_eigen, inner_smul_left, inner_self_eq_norm_sq_to_K,
      (radialEigenbasis16 hs).orthonormal.norm_eq_one]
    have hx : Complex.re ((starRingEnd ℂ) i.1 * (↑(1:ℝ):ℂ)^2) = i.1.re := by
      change Complex.re ((starRingEnd ℂ) i.1 * (1:ℂ)^2) = i.1.re
      rw [one_pow, mul_one, Complex.conj_re]
    exact congrArg ENNReal.ofReal hx
  exact he.symm.trans hh

lemma radialEigenbasis16_summable {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] : Summable (fun i : RadialEigenIndex16 hs => i.1.re) := by
  have hf : (∑' i : RadialEigenIndex16 hs, ENNReal.ofReal i.1.re) ≠ ⊤ := by
    rw [radialEigenbasis16_positive_trace hs]
    exact (ENNReal.mul_lt_top (by simpa using measure_lt_top (volume.restrict Ω) Set.univ)
      ENNReal.ofReal_lt_top).ne
  have hh := ENNReal.summable_toReal hf
  simpa only [ENNReal.toReal_ofReal (radialEigenbasis16_nonneg hs _)] using hh

lemma radialEigenbasis16_trace {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    (∑' i : RadialEigenIndex16 hs, i.1.re) = realVolume Ω *
      ∫ ξ, radialSymbol16 d ξ ∂angularFrequencyMeasure d := by
  have hh := radialEigenbasis16_positive_trace hs
  rw [← ENNReal.ofReal_tsum_of_nonneg (radialEigenbasis16_nonneg hs) (radialEigenbasis16_summable hs)] at hh
  have hf : volume Ω ≠ ⊤ := by
    exact (show volume Ω < ⊤ from by simpa using measure_lt_top (volume.restrict Ω) Set.univ).ne
  have hV : volume Ω = ENNReal.ofReal (realVolume Ω) := by
    rw [realVolume, domainVolume, ENNReal.ofReal_toReal hf]
  rw [hV, ← ENNReal.ofReal_mul (show 0 ≤ realVolume Ω from ENNReal.toReal_nonneg)] at hh
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg (radialEigenbasis16_nonneg hs))
    (mul_nonneg ENNReal.toReal_nonneg (integral_nonneg (fun ξ => (radialSymbol16_pos d ξ).le)))).mp hh

/-- Counting windows of the compressed multiplier are finite, including
all eigenvectors at the positive threshold. -/
lemma radialEigenbasis16_threshold_finite {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {y : ℝ} (hy : 0 < y) :
    {i : RadialEigenIndex16 hs | y ≤ i.1.re}.Finite := by
  let S := {i : RadialEigenIndex16 hs | y ≤ i.1.re}
  have hS : Summable (fun i : S => i.val.1.re) :=
    (radialEigenbasis16_summable hs).subtype (fun i => i ∈ S)
  have hc : Summable (fun _ : S => y) :=
    hS.of_nonneg_of_le (fun _ => hy.le) (fun i => i.property)
  have : Finite S := Finite.of_summable_const hy hc
  exact Set.finite_coe_iff.mp (inferInstance : Finite S)

lemma radialEigenbasis16_square_summable_real {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] :
    Summable (fun i : RadialEigenIndex16 hs => i.1.re ^ 2) :=
  (radialEigenbasis16_square_summable hs).congr
    fun i => by rw [radialEigenbasis16_norm_eq_real hs i]

/-- The exact lower bound for the square trace loss on the actual
compression spectrum, in every dimension at least four. -/
theorem radialEigenbasis16_second_loss_lower {d : ℕ} (hd : 4 ≤ d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    [IsFiniteMeasure (volume.restrict Ω)] :
    squareMoment ((d:ℝ)/2) * quantumHeatScale Ω ≤
      realVolume Ω * (∫ ξ, radialSymbol16 d ξ^2 ∂angularFrequencyMeasure d) -
        ∑' i : RadialEigenIndex16 hs, i.1.re^2 := by
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨κ, c, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (angularFrequencyMeasure d))
  let : Countable κ := hilbertBasis_countable_of_separable c
  have hh := radial16_commutator_lower hd hs hp hf c
  rw [← radial16_compression_variance_identity hs (radialEigenbasis16 hs) c,
    radial16_multiplier_free_trace hs (radialEigenbasis16 hs)] at hh
  have ht : (∑' i, ‖domainMultiplierCompression hs (radialSymbol16Top d)
      (radialEigenbasis16 hs i)‖^2) = ∑' i : RadialEigenIndex16 hs, i.1.re^2 := by
    apply tsum_congr
    intro i
    rw [radialEigenbasis16_eigen, norm_smul, (radialEigenbasis16 hs).orthonormal.norm_eq_one,
      mul_one, radialEigenbasis16_norm_eq_real]
  have hl : 2 * squareMoment ((d:ℝ)/2) * weylTerm Ω ((d:ℝ)/2) *
      heatDeficit Ω ((d:ℝ)/2) = 2 * (squareMoment ((d:ℝ)/2) * quantumHeatScale Ω) := by
    rw [quantumHeatScale_eq]
    ring
  rw [ht, hl, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat] at hh
  have hcancel := (ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by norm_num : (2:ℝ≥0∞) ≠ ⊤)).mp hh
  have hdim : 2 ≤ (d:ℝ)/2 := by linarith only [show (4:ℝ) ≤ d by exact_mod_cast hd]
  have hj : 0 < squareMoment ((d:ℝ)/2) := by linarith only [squareMoment_lower hdim]
  have hH := quantumHeatScale_pos (by omega : 0 < d) hs hp hf
  have hpos := (ENNReal.ofReal_pos.mpr (mul_pos hj hH)).trans_le hcancel
  exact (ENNReal.ofReal_le_ofReal_iff (ENNReal.ofReal_pos.mp hpos).le).mp hcancel

/-- The normalization of the free square trace is exact. -/
theorem radialEigenbasis16_second_trace_upper {d : ℕ} (hd : 4 ≤ d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    [IsFiniteMeasure (volume.restrict Ω)] :
    (∑' i : RadialEigenIndex16 hs, i.1.re^2) ≤
      squareMoment ((d:ℝ)/2) * (weylTerm Ω ((d:ℝ)/2) - quantumHeatScale Ω) := by
  have h := radialEigenbasis16_second_loss_lower hd hs hp hf
  rw [integral_radialSymbol16_sq_eq hd] at h
  rw [weylTerm_normalized]
  linarith only [h]

end HighDimPolya.Quantitative
end
end
