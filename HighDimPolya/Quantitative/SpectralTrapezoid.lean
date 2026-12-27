/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Scalar.Polynomials
public import HighDimPolya.Quantitative.Dilation
import Mathlib.Tactic

/-! # The spectral trapezoidal estimate for products with a coordinate -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Filter Set Polynomial MeasureTheory
open scoped Topology

/-- The trapezoid error only uses the third derivative on the spectral interval.
The auxiliary primitive gives the exact Peano kernel u(1-u)/2. -/
theorem polynomial_trapezoid {R L x y : ℝ} (p : ℝ[X])
    (h : ∀ z ∈ Icc 0 R, |p.derivative.derivative.derivative.eval z| ≤ L)
    (hx : x ∈ Icc 0 R) (hy : y ∈ Icc 0 R) :
    |scalarDividedDifference p.derivative.eval x y -
      (p.derivative.eval x + p.derivative.eval y) / 2| ≤ L / 12 * (x - y) ^ 2 := by
  by_cases hxy : x = y
  · subst x
    rw [scalarDividedDifference_self, show (p.derivative.eval y + p.derivative.eval y) / 2 =
      p.derivative.eval y by ring, sub_self, abs_zero, sub_self]
    simp
  have hn : x - y ≠ 0 := sub_ne_zero.mpr hxy
  let z := fun u : ℝ => y + u * (x - y)
  let W := fun u : ℝ => p.eval (z u) / (x - y) -
    (u - 1 / 2) * p.derivative.eval (z u) +
      ((u ^ 2 - u) / 2 * (x - y)) * p.derivative.derivative.eval (z u)
  let w := fun u : ℝ => ((u ^ 2 - u) / 2 * (x - y) ^ 2) *
    p.derivative.derivative.derivative.eval (z u)
  have hz (u) : HasDerivAt z (x - y) u := by
    simpa only [one_mul] using (((hasDerivAt_id' u).mul_const (x - y)).const_add y)
  have hw (u : ℝ) : HasDerivAt W (w u) u := by
    have h₁ := (p.hasDerivAt (z u)).comp u (hz u)
    have h₂ := (p.derivative.hasDerivAt (z u)).comp u (hz u)
    have h₃ := (p.derivative.derivative.hasDerivAt (z u)).comp u (hz u)
    have hi := hasDerivAt_id' u
    convert! ((h₁.div_const (x - y)).sub ((hi.sub_const (1 / 2 : ℝ)).mul h₂)).add
      (((((hi.pow 2).sub hi).div_const 2).mul_const (x - y)).mul h₃) using 1
    dsimp only [w, Function.comp_apply, Pi.sub_apply, Pi.pow_apply]
    field_simp
    ring
  have hc : Continuous w := by
    have hc' : Continuous (fun u => p.derivative.derivative.derivative.eval (z u)) :=
      p.derivative.derivative.derivative.continuous.comp (by unfold z; fun_prop)
    unfold w
    exact Continuous.mul (by fun_prop) hc'
  have hi : (∫ u in (0 : ℝ)..1, w u) = W 1 - W 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hw u) (hc.intervalIntegrable 0 1)
  have he : W 1 - W 0 = scalarDividedDifference p.derivative.eval x y -
      (p.derivative.eval x + p.derivative.eval y) / 2 := by
    rw [scalarDividedDifference_eq_quotient p.hasDerivAt p.derivative.continuous hxy]
    dsimp [W, z]
    rw [one_mul, add_sub_cancel, zero_mul, add_zero]
    ring
  have hb : ‖∫ u in (0 : ℝ)..1, w u‖ ≤
      ∫ u in (0 : ℝ)..1, (L / 2 * (x - y) ^ 2) * (u - u ^ 2) := by
    apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_
      ((by fun_prop : Continuous (fun u : ℝ =>
        (L / 2 * (x - y) ^ 2) * (u - u ^ 2))).intervalIntegrable 0 1)
    filter_upwards with u
    intro hu
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    have hn' : u ^ 2 - u ≤ 0 := by nlinarith [hu'.1, hu'.2]
    unfold w
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_nonpos hn',
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg _)]
    apply (mul_le_mul_of_nonneg_left (h _ (scalarInterpolation_mem_Icc hx hy hu'))
      (by have := neg_nonneg.mpr hn'; positivity)).trans_eq
    ring
  rw [hi, he, Real.norm_eq_abs] at hb
  apply hb.trans_eq
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun u : ℝ => u)).intervalIntegrable 0 1)
    ((by fun_prop : Continuous (fun u : ℝ => u ^ 2)).intervalIntegrable 0 1),
    integral_id, integral_pow]
  norm_num
  ring


/-- The cancellation of first-order terms also holds on every repeated eigenvalue. -/
theorem coordinate_coefficient (p : ℝ[X]) (x y : ℝ) :
    (x + y) / 2 * scalarDividedDifference p.derivative.eval x y -
      (x * p.derivative.eval x + y * p.derivative.eval y) / 2 =
    scalarDividedDifference (X * p).derivative.eval x y -
      ((X * p).derivative.eval x + (X * p).derivative.eval y) / 2 := by
  by_cases hxy : x = y
  · subst y
    rw [scalarDividedDifference_self, scalarDividedDifference_self]
    ring
  rw [scalarDividedDifference_eq_quotient p.hasDerivAt p.derivative.continuous hxy,
    scalarDividedDifference_eq_quotient (X * p).hasDerivAt (X * p).derivative.continuous hxy]
  simp only [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
    eval_add, eval_mul, eval_X]
  have hn := sub_ne_zero.mpr hxy
  field_simp
  ring

open scoped InnerProductSpace ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 900000 in
/-- The full spectral error for a bounded pair of coordinates, including the zero eigenspace.
Only commutators need to be Hilbert–Schmidt. -/
theorem coordinate_spectral_error {ι : Type*}
    (M A B : H →L[ℂ] H) (hc : IsCompactOperator M) (hM : IsSelfAdjoint M)
    (p : ℝ[X]) {R L : ℝ} (hL : 0 ≤ L)
    (hr : ∀ i : CompactEigenIndex M, i.1.re ∈ Icc 0 R)
    (h : ∀ z ∈ Icc 0 R, |(X * p).derivative.derivative.derivative.eval z| ≤ L)
    (b : HilbertBasis ι ℂ H)
    (hA : hilbertSchmidtEnergy (M * A - A * M) b < ⊤)
    (hB : hilbertSchmidtEnergy (M * B - B * M) b < ⊤) :
    let err := spectralTrapezoidEntry M A B hc hM (X * p).derivative.eval
    Summable (fun z => ‖err z‖) ∧
      (∑' z, ‖err z‖) ≤ L / 12 *
        (Real.sqrt (hilbertSchmidtEnergy (M * B - B * M) b).toReal *
          Real.sqrt (hilbertSchmidtEnergy (M * A - A * M) b).toReal) := by
  let a := compactEigenbasis M hc hM
  have ha : hilbertSchmidtEnergy (M * A - A * M) a < ⊤ := by
    rwa [← hilbertSchmidtEnergy_basis_independent _ b a]
  have hb : hilbertSchmidtEnergy (M * B - B * M) a < ⊤ := by
    rwa [← hilbertSchmidtEnergy_basis_independent _ b a]
  have ht := hs_matrix_product_absolute_bound (M * B - B * M) (M * A - A * M) a hb ha
  have he (z : CompactEigenIndex M × CompactEigenIndex M) :
      ‖spectralTrapezoidEntry M A B hc hM (X * p).derivative.eval z‖ ≤ L / 12 *
        (‖⟪a z.1, (M * B - B * M) (a z.2)⟫_ℂ‖ * ‖⟪a z.2, (M * A - A * M) (a z.1)⟫_ℂ‖) := by
    unfold a
    rw [spectralTrapezoidEntry, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      compact_commutator_entry, compact_commutator_entry, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_sub_comm z.2.1.re z.1.1.re]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (polynomial_trapezoid (X * p) h (hr z.1) (hr z.2)) (norm_nonneg _)) (norm_nonneg _)).trans_eq
    rw [← sq_abs]
    ring
  have hs := (ht.1.mul_left (L / 12)).of_nonneg_of_le (fun _ => norm_nonneg _) he
  refine ⟨hs, ?_⟩
  have hsum := hs.tsum_le_tsum he (ht.1.mul_left (L / 12))
  rw [tsum_mul_left] at hsum
  have hh := hsum.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ L / 12))
  simpa only [hilbertSchmidtEnergy_basis_independent _ a b] using hh


/-- The coordinate bounds together with the two commutator estimates imply
the polynomial trace inequality, with no further dimension loss. -/
theorem sum_coordinate_errors {d : ℕ} {C L H₀ t T T' : ℝ}
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hH : 0 ≤ H₀)
    (A B : Fin d → ℝ≥0∞) (U : Fin d → ℝ)
    (hA : (∑ j, A j) ≤ ENNReal.ofReal (C * scale d ^ 20 * H₀))
    (hB : (∑ j, B j) ≤ ENNReal.ofReal (C * scale d ^ 20 * (d : ℝ) * H₀))
    (he : ∀ j, |T / 2 - U j| ≤
      L / 12 * (Real.sqrt (B j).toReal * Real.sqrt (A j).toReal))
    (hs : (∑ j, U j) = (d : ℝ) / 2 * timeFactor d t * T') :
    |(d : ℝ) / 2 * T - (d : ℝ) / 2 * timeFactor d t * T'| ≤
      C / 12 * scale d ^ 20 * Real.sqrt d * L * H₀ := by
  have hb := finite_sqrt_energy_product_le B A (by positivity) (by positivity) hB hA
  have eq : ∑ j : Fin d, (T / 2 - U j) =
      (d : ℝ) / 2 * T - (d : ℝ) / 2 * timeFactor d t * T' := by
    rw [Finset.sum_sub_distrib, hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [← eq]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun j _ => he j)).trans
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ L / 12)).trans_eq
  rw [show C * scale d ^ 20 * (d : ℝ) * H₀ * (C * scale d ^ 20 * H₀) =
    (C * scale d ^ 20 * H₀) ^ 2 * (d : ℝ) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  ring


open ContinuousLinearMap

omit [CompleteSpace H] in
/-- A summable spectral weight controls the squares of each matrix column. -/
theorem weighted_columns_summable {ι : Type*} (b : HilbertBasis ι ℂ H)
    (A : H →L[ℂ] H) {w : ι → ℝ} (hw : Summable w) :
    Summable (fun z : ι × ι => |w z.1| * ‖⟪b z.2, A (b z.1)⟫_ℂ‖ ^ 2) := by
  apply (summable_prod_of_nonneg (fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))).2
  refine ⟨fun i => (b.summable_norm_inner_sq (A (b i))).mul_left |w i|, ?_⟩
  simp_rw [tsum_mul_left, b.tsum_norm_inner_sq]
  apply (hw.abs.mul_right (‖A‖ ^ 2)).of_nonneg_of_le (fun _ => by positivity)
  intro i
  have h := A.le_opNorm (b i)
  rw [b.orthonormal.norm_eq_one, mul_one] at h
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (abs_nonneg _)

/-- A trace-class weight replaces separate Hilbert–Schmidt assumptions on the coordinates. -/
theorem weighted_bounded_product (M A B : H →L[ℂ] H)
    (hc : IsCompactOperator M) (hM : IsSelfAdjoint M)
    {w : ℝ → ℝ} (hw : Summable (fun i : CompactEigenIndex M => w i.1.re)) :
    Summable (spectralWeightedProductEntry M A B hc hM w) ∧
    (∑' z, spectralWeightedProductEntry M A B hc hM w z) =
      ∑' i : CompactEigenIndex M, (w i.1.re : ℂ) * ⟪compactEigenbasis M hc hM i,
        B (A (compactEigenbasis M hc hM i))⟫_ℂ := by
  let a := compactEigenbasis M hc hM
  have hs : Summable (spectralWeightedProductEntry M A B hc hM w) := by
    apply ((weighted_columns_summable a (adjoint B) hw).add
      (weighted_columns_summable a A hw)).of_norm_bounded
    intro z
    have he : ‖⟪a z.1, B (a z.2)⟫_ℂ‖ = ‖⟪a z.2, adjoint B (a z.1)⟫_ℂ‖ := by
      rw [← adjoint_inner_left, norm_inner_symm]
    rw [spectralWeightedProductEntry, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    change |w z.1.1.re| * ‖⟪a z.1, B (a z.2)⟫_ℂ‖ * ‖⟪a z.2, A (a z.1)⟫_ℂ‖ ≤ _
    rw [he, mul_assoc, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    nlinarith [sq_nonneg (‖⟪a z.2, adjoint B (a z.1)⟫_ℂ‖ - ‖⟪a z.2, A (a z.1)⟫_ℂ‖)]
  refine ⟨hs, ?_⟩
  rw [hs.tsum_prod]
  apply tsum_congr
  intro i
  have hrow : (∑' j, ⟪a i, B (a j)⟫_ℂ * ⟪a j, A (a i)⟫_ℂ) = ⟪a i, B (A (a i))⟫_ℂ := by
    simpa only [adjoint_inner_left] using a.tsum_inner_mul_inner (adjoint B (a i)) (A (a i))
  change (∑' j, (w i.1.re : ℂ) * ⟪a i, B (a j)⟫_ℂ * ⟪a j, A (a i)⟫_ℂ) = _
  simp_rw [mul_assoc]
  rw [tsum_mul_left, hrow]

/-- Average the two orders of multiplication, using commutation only here. -/
theorem weighted_endpoint (M A B : H →L[ℂ] H) (hc : IsCompactOperator M)
    (hM : IsSelfAdjoint M) (hAB : Commute A B)
    {w : ℝ → ℝ} (hw : Summable (fun i : CompactEigenIndex M => w i.1.re)) :
    Summable (spectralEndpointMeanEntry M A B hc hM w) ∧
    (∑' z, spectralEndpointMeanEntry M A B hc hM w z) =
      ∑' i : CompactEigenIndex M, (w i.1.re : ℂ) * ⟪compactEigenbasis M hc hM i,
        A (B (compactEigenbasis M hc hM i))⟫_ℂ := by
  obtain ⟨hs, hs'⟩ := weighted_bounded_product M A B hc hM hw
  obtain ⟨ht, ht'⟩ := weighted_bounded_product M B A hc hM hw
  let σ := Equiv.prodComm (CompactEigenIndex M) (CompactEigenIndex M)
  have hu : Summable (fun z : CompactEigenIndex M × CompactEigenIndex M =>
      spectralWeightedProductEntry M B A hc hM w (z.2, z.1)) := ht.comp_injective σ.injective
  have he := σ.tsum_eq (spectralWeightedProductEntry M B A hc hM w)
  have he' (i : CompactEigenIndex M) :
      B (A (compactEigenbasis M hc hM i)) = A (B (compactEigenbasis M hc hM i)) :=
    DFunLike.congr_fun hAB.eq.symm _
  simp only [σ, Equiv.prodComm_apply, Prod.swap] at he
  simp_rw [he'] at hs'
  constructor
  · exact ((hs.add hu).div_const 2).congr fun z => (spectralEndpointMeanEntry_eq M A B hc hM w z).symm
  · simp_rw [spectralEndpointMeanEntry_eq]
    rw [tsum_div_const, hs.tsum_add hu, he, hs', ht']
    ring


/-- The operator D represents the polynomial differential in the direction BS + SB.
Pairing its matrix entry with A leaves exactly the scalar trapezoid error. -/
theorem coordinate_entry (M A B D : H →L[ℂ] H) (hc : IsCompactOperator M)
    (hM : IsSelfAdjoint M) (p : ℝ[X])
    (hD : ∀ i j, ⟪compactEigenbasis M hc hM i, D (compactEigenbasis M hc hM j)⟫_ℂ =
      (scalarDividedDifference p.derivative.eval i.1.re j.1.re : ℂ) *
        ⟪compactEigenbasis M hc hM i, (B * M + M * B) (compactEigenbasis M hc hM j)⟫_ℂ)
    (i j : CompactEigenIndex M) :
    ⟪compactEigenbasis M hc hM i, D (compactEigenbasis M hc hM j)⟫_ℂ *
      ⟪compactEigenbasis M hc hM j, A (compactEigenbasis M hc hM i)⟫_ℂ / 2 =
    spectralTrapezoidEntry M A B hc hM (X * p).derivative.eval (i, j) +
      spectralEndpointMeanEntry M A B hc hM (fun x => x * p.derivative.eval x) (i, j) := by
  let a := compactEigenbasis M hc hM
  have hi : i.1 = (i.1.re : ℂ) :=
    (Complex.conj_eq_iff_re.mp (compactEigenbasis_conj M hc hM i)).symm
  have hj : j.1 = (j.1.re : ℂ) :=
    (Complex.conj_eq_iff_re.mp (compactEigenbasis_conj M hc hM j)).symm
  have he : ⟪a i, (B * M + M * B) (a j)⟫_ℂ =
      ((i.1.re + j.1.re : ℝ) : ℂ) * ⟪a i, B (a j)⟫_ℂ := by
    change ⟪a i, B (M (a j)) + M (B (a j))⟫_ℂ = _
    rw [inner_add_right, selfAdjoint_eigen_left_entry M hM (compactEigenbasis_eigen M hc hM i)
      (compactEigenbasis_conj M hc hM i), compactEigenbasis_eigen M hc hM j,
      map_smul, inner_smul_right, hi, hj]
    simp only [Complex.ofReal_re, Complex.ofReal_add]
    ring
  rw [hD, he]
  dsimp only [spectralTrapezoidEntry, spectralEndpointMeanEntry]
  rw [← coordinate_coefficient]
  push_cast
  ring

set_option maxHeartbeats 1100000 in
/-- Polynomial trapezoidal trace estimate for bounded commuting coordinates. -/
theorem coordinate_trace_bound {ι : Type*}
    (M A B D : H →L[ℂ] H) (hc : IsCompactOperator M) (hM : IsSelfAdjoint M)
    (hAB : Commute A B) (p : ℝ[X]) {R L : ℝ} (hL : 0 ≤ L)
    (hr : ∀ i : CompactEigenIndex M, i.1.re ∈ Icc 0 R)
    (htrace : Summable (fun i : CompactEigenIndex M => i.1.re))
    (h : ∀ z ∈ Icc 0 R, |(X * p).derivative.derivative.derivative.eval z| ≤ L)
    (hD : ∀ i j, ⟪compactEigenbasis M hc hM i, D (compactEigenbasis M hc hM j)⟫_ℂ =
      (scalarDividedDifference p.derivative.eval i.1.re j.1.re : ℂ) *
        ⟪compactEigenbasis M hc hM i, (B * M + M * B) (compactEigenbasis M hc hM j)⟫_ℂ)
    (b : HilbertBasis ι ℂ H)
    (hA : hilbertSchmidtEnergy (M * A - A * M) b < ⊤)
    (hB : hilbertSchmidtEnergy (M * B - B * M) b < ⊤) :
    let a := compactEigenbasis M hc hM
    ‖(∑' i, ⟪a i, D (A (a i))⟫_ℂ) / 2 -
      (∑' i : CompactEigenIndex M, ((i.1.re * p.derivative.eval i.1.re : ℝ) : ℂ) *
        ⟪a i, A (B (a i))⟫_ℂ)‖ ≤
      L / 12 * (Real.sqrt (hilbertSchmidtEnergy (M * B - B * M) b).toReal *
        Real.sqrt (hilbertSchmidtEnergy (M * A - A * M) b).toReal) := by
  let a := compactEigenbasis M hc hM
  let w := fun x => x * p.derivative.eval x
  let err := spectralTrapezoidEntry M A B hc hM (X * p).derivative.eval
  let e := spectralEndpointMeanEntry M A B hc hM w
  let f := fun z : CompactEigenIndex M × CompactEigenIndex M =>
    ⟪a z.1, D (a z.2)⟫_ℂ * ⟪a z.2, A (a z.1)⟫_ℂ / 2
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    p.derivative.continuous.continuousOn
  have hw : Summable (fun i : CompactEigenIndex M => w i.1.re) := by
    apply (htrace.mul_right K).of_norm_bounded
    intro i
    dsimp only [w]
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hr i).1]
    exact mul_le_mul_of_nonneg_left (hK _ (hr i)) (hr i).1
  obtain ⟨he, he'⟩ := weighted_endpoint M A B hc hM hAB hw
  have hb := coordinate_spectral_error M A B hc hM p hL hr h b hA hB
  have eq (z) : f z = err z + e z := coordinate_entry M A B D hc hM p hD z.1 z.2
  have hf : Summable f := (hb.1.of_norm.add he).congr fun z => (eq z).symm
  have hrow (i : CompactEigenIndex M) :
      (∑' j, f (i, j)) = ⟪a i, D (A (a i))⟫_ℂ / 2 := by
    simp only [f, tsum_div_const]
    simpa only [adjoint_inner_left] using congrArg (fun u : ℂ => u / 2)
      (a.tsum_inner_mul_inner (adjoint D (a i)) (A (a i)))
  have hf' : (∑' z, f z) = (∑' i, ⟪a i, D (A (a i))⟫_ℂ) / 2 := by
    rw [hf.tsum_prod]
    simp_rw [hrow, tsum_div_const]
  change ‖(∑' i, ⟪a i, D (A (a i))⟫_ℂ) / 2 - _‖ ≤ _
  rw [← hf', ← he', tsum_congr eq, hb.1.of_norm.tsum_add he, add_sub_cancel_right]
  exact (norm_tsum_le_tsum_norm hb.1).trans hb.2


lemma anticommutator_HS {ι : Type*} (M B : H →L[ℂ] H) (b : HilbertBasis ι ℂ H)
    (hs : hilbertSchmidtEnergy M b < ⊤) :
    hilbertSchmidtEnergy (B * M + M * B) b < ⊤ :=
  (hilbertSchmidtEnergy_add_le _ _ b).trans_lt
    (ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr
      ⟨(hilbertSchmidtEnergy_comp_left B M b).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs),
       (hilbertSchmidtEnergy_comp_right M B b b).trans_lt
        (ENNReal.mul_lt_top hs ENNReal.ofReal_lt_top)⟩))

/-- The actual polynomial differential in the coordinate anticommutator direction. -/
def coordinateDifferential {ι : Type*} (M B : H →L[ℂ] H) (p : ℝ[X])
    (b : HilbertBasis ι ℂ H) (hs : hilbertSchmidtEnergy M b < ⊤) : H →L[ℂ] H :=
  columnOperator b (hsPolynomialDifferential b p (hsOperatorColumns M b hs)
    (hsOperatorColumns (B * M + M * B) b (anticommutator_HS M B b hs)))

lemma coordinateDifferential_entry {ι : Type*} (M B : H →L[ℂ] H)
    (hc : IsCompactOperator M) (hM : IsSelfAdjoint M) (p : ℝ[X])
    (b : HilbertBasis ι ℂ H) (hs : hilbertSchmidtEnergy M b < ⊤)
    (i j : CompactEigenIndex M) :
    ⟪compactEigenbasis M hc hM i, coordinateDifferential M B p b hs
      (compactEigenbasis M hc hM j)⟫_ℂ =
    (scalarDividedDifference p.derivative.eval i.1.re j.1.re : ℂ) *
      ⟪compactEigenbasis M hc hM i, (B * M + M * B) (compactEigenbasis M hc hM j)⟫_ℂ := by
  let x := hsOperatorColumns M b hs
  let y := hsOperatorColumns (B * M + M * B) b (anticommutator_HS M B b hs)
  let a := compactEigenbasis M hc hM
  have hx : columnOperator b x = M := columnOperator_hsOperatorColumns _ _ _
  have hy : columnOperator b y = B * M + M * B := columnOperator_hsOperatorColumns _ _ _
  have he (k : CompactEigenIndex M) :
      columnOperator b x (a k) = (k.1.re : ℂ) • a k := by
    rw [hx]
    exact (compactEigenbasis_eigen M hc hM k).trans
      (congrArg (fun c : ℂ => c • a k)
        (Complex.conj_eq_iff_re.mp (compactEigenbasis_conj M hc hM k)).symm)
  have hentry := hsPolynomialDifferential_entry b p x y (hx.symm ▸ hM) (he i) (he j)
  rw [hy] at hentry
  exact hentry

/-- The polynomial trapezoidal inequality with the concrete operator differential. -/
theorem polynomial_coordinate_trace {ι : Type*}
    (M A B : H →L[ℂ] H) (hc : IsCompactOperator M) (hM : IsSelfAdjoint M)
    (hAB : Commute A B) (p : ℝ[X]) {R L : ℝ} (hL : 0 ≤ L)
    (hr : ∀ i : CompactEigenIndex M, i.1.re ∈ Icc 0 R)
    (htrace : Summable (fun i : CompactEigenIndex M => i.1.re))
    (h : ∀ z ∈ Icc 0 R, |(X * p).derivative.derivative.derivative.eval z| ≤ L)
    (b : HilbertBasis ι ℂ H) (hs : hilbertSchmidtEnergy M b < ⊤)
    (hA : hilbertSchmidtEnergy (M * A - A * M) b < ⊤)
    (hB : hilbertSchmidtEnergy (M * B - B * M) b < ⊤) :
    let a := compactEigenbasis M hc hM
    ‖(∑' i, ⟪a i, coordinateDifferential M B p b hs (A (a i))⟫_ℂ) / 2 -
      (∑' i : CompactEigenIndex M, ((i.1.re * p.derivative.eval i.1.re : ℝ) : ℂ) *
        ⟪a i, A (B (a i))⟫_ℂ)‖ ≤
      L / 12 * (Real.sqrt (hilbertSchmidtEnergy (M * B - B * M) b).toReal *
        Real.sqrt (hilbertSchmidtEnergy (M * A - A * M) b).toReal) :=
  coordinate_trace_bound M A B _ hc hM hAB p hL hr htrace h
    (coordinateDifferential_entry M B hc hM p b hs) b hA hB


/-- The real translation trace at a fixed truncation. -/
def translationPairing {ι : Type*} (M A B : H →L[ℂ] H) (hc : IsCompactOperator M)
    (hM : IsSelfAdjoint M) (p : ℝ[X]) (b : HilbertBasis ι ℂ H)
    (hs : hilbertSchmidtEnergy M b < ⊤) : ℝ :=
  let a := compactEigenbasis M hc hM
  Complex.re ((∑' i, ⟪a i, coordinateDifferential M B p b hs (A (a i))⟫_ℂ) / 2)

/-- The real weighted coordinate product trace at a fixed truncation. -/
def endpointPairing (M A B : H →L[ℂ] H) (hc : IsCompactOperator M)
    (hM : IsSelfAdjoint M) (p : ℝ[X]) : ℝ :=
  let a := compactEigenbasis M hc hM
  Complex.re (∑' i : CompactEigenIndex M, ((i.1.re * p.derivative.eval i.1.re : ℝ) : ℂ) *
    ⟪a i, A (B (a i))⟫_ℂ)

set_option maxHeartbeats 1200000 in
/-- Sum the coordinate estimates before taking the cutoff to infinity. Only convergence
of the two traces is needed, so no convergence of the commutator energies is required. -/
theorem polynomial_trace_from_truncations {d : ℕ} {C H₀ t T T' : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H₀) {ι κ : Type*} {l : Filter κ} [l.NeBot]
    (M : H →L[ℂ] H) (hc : IsCompactOperator M) (hM : IsSelfAdjoint M)
    (p : ℝ[X]) {R L : ℝ} (hL : 0 ≤ L)
    (hr : ∀ i : CompactEigenIndex M, i.1.re ∈ Icc 0 R)
    (htrace : Summable (fun i : CompactEigenIndex M => i.1.re))
    (h : ∀ z ∈ Icc 0 R, |(X * p).derivative.derivative.derivative.eval z| ≤ L)
    (b : HilbertBasis ι ℂ H) (hs : hilbertSchmidtEnergy M b < ⊤)
    (A B : κ → Fin d → H →L[ℂ] H)
    (hAB : ∀ r j, Commute (A r j) (B r j))
    (hA : ∀ r, (∑ j, hilbertSchmidtEnergy (M * A r j - A r j * M) b) ≤
      ENNReal.ofReal (C * scale d ^ 20 * H₀))
    (hB : ∀ r, (∑ j, hilbertSchmidtEnergy (M * B r j - B r j * M) b) ≤
      ENNReal.ofReal (C * scale d ^ 20 * (d : ℝ) * H₀))
    (hT : Tendsto (fun r => ∑ j, translationPairing M (A r j) (B r j) hc hM p b hs)
      l (𝓝 ((d : ℝ) / 2 * T)))
    (hU : Tendsto (fun r => ∑ j, endpointPairing M (A r j) (B r j) hc hM p)
      l (𝓝 ((d : ℝ) / 2 * timeFactor d t * T'))) :
    |(d : ℝ) / 2 * T - (d : ℝ) / 2 * timeFactor d t * T'| ≤
      C / 12 * scale d ^ 20 * Real.sqrt d * L * H₀ := by
  apply le_of_tendsto (hT.sub hU).abs
  filter_upwards with r
  let E := fun (Y : H →L[ℂ] H) => hilbertSchmidtEnergy (M * Y - Y * M) b
  have hb := finite_sqrt_energy_product_le (fun j => E (B r j)) (fun j => E (A r j))
    (by positivity) (by positivity) (hB r) (hA r)
  have he (j : Fin d) : |translationPairing M (A r j) (B r j) hc hM p b hs -
      endpointPairing M (A r j) (B r j) hc hM p| ≤
      L / 12 * (Real.sqrt (E (B r j)).toReal * Real.sqrt (E (A r j)).toReal) := by
    have ha' : E (A r j) < ⊤ :=
      ENNReal.lt_top_of_sum_ne_top ((hA r).trans_lt ENNReal.ofReal_lt_top).ne (Finset.mem_univ j)
    have hb' : E (B r j) < ⊤ :=
      ENNReal.lt_top_of_sum_ne_top ((hB r).trans_lt ENNReal.ofReal_lt_top).ne (Finset.mem_univ j)
    dsimp only [translationPairing, endpointPairing]
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans
      (polynomial_coordinate_trace M _ _ hc hM (hAB r j) p hL hr htrace h b hs ha' hb')
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun j _ => he j)).trans
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ L / 12)).trans_eq
  rw [show C * scale d ^ 20 * (d : ℝ) * H₀ * (C * scale d ^ 20 * H₀) =
    (C * scale d ^ 20 * H₀) ^ 2 * (d : ℝ) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  ring

end HighDimPolya.Quantitative
