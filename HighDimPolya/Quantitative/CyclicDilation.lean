/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.SpectralTrapezoid
public import HighDimPolya.Scalar.Product
import Mathlib.Tactic

/-! # Moving the coordinate traces to compressed polynomial traces -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open ContinuousLinearMap Polynomial Filter
open scoped Topology ENNReal lp InnerProductSpace
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H)

local notation "C₂" => ℓ²(ι,H)
local notation "op" => columnOperator b
local notation "mul" => hsColumnProduct b
local notation "tr" => hsColumnTrace b

/-- Differentiate the trace of a polynomial times a second operator. -/
def traceVariation (q : ℝ[X]) (x y z w : C₂) : ℂ :=
  tr (hsPolynomialDifferential b q x y) z + tr (hsPolynomial b q x) w

theorem traceVariation_hasDerivAt (q : ℝ[X]) {x z : ℝ → C₂} {y w : C₂} {u : ℝ}
    (hx : HasDerivAt x y u) (hz : HasDerivAt z w u) :
    HasDerivAt (fun v => tr (hsPolynomial b q (x v)) (z v))
      (traceVariation b q (x u) y (z u) w) u :=
  hsColumnTrace_hasDerivAt b (hsPolynomial_hasDerivAt b q hx) hz

omit [CompleteSpace H] in
lemma intertwine_polynomial (q : ℝ[X]) (U V : H →L[ℂ] H) :
    aeval (U * V) q * U = U * aeval (V * U) q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, add_mul, hp, hq, mul_add]
  | monomial n c =>
    have he : (U * V) ^ n * U = U * (V * U) ^ n := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, mul_assoc, mul_assoc, ← mul_assoc _ U, ih, pow_succ, mul_assoc]
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_smul_comm, he]

/-- The basic cyclic rearrangement, with both exterior factors Hilbert–Schmidt. -/
theorem trace_intertwine (q : ℝ[X]) (hq : q.eval 0 = 0) (x y z : C₂) :
    tr (hsPolynomial b q (mul x y)) (mul x z) =
      tr (hsPolynomial b q (mul y x)) (mul z x) := by
  rw [hsColumnTrace_eq, hsColumnTrace_eq, columnOperator_polynomial, columnOperator_polynomial,
    columnOperator_product, columnOperator_product, columnOperator_product,
    columnOperator_product, hq, zero_smul, sub_zero, sub_zero, ← mul_assoc,
    intertwine_polynomial, mul_assoc]
  let A := aeval (op y * op x) q
  have hh : hilbertSchmidtEnergy (A * op z) b < ⊤ :=
    (hilbertSchmidtEnergy_comp_left A (op z) b).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (columnOperator_HS b z))
  simpa only [A, mul_assoc] using hs_pair_trace_cyclic (op x) (A * op z) b (columnOperator_HS b x) hh

omit [CompleteSpace H] in
lemma affine_derivative (x y : C₂) : HasDerivAt (fun u : ℝ => x + u • y) y 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const y).const_add x

/-- Differentiate cyclicity along three affine Hilbert–Schmidt paths. -/
theorem variation_intertwine (q : ℝ[X]) (hq : q.eval 0 = 0) (x x' y y' z z' : C₂) :
    traceVariation b q (mul x y) (mul x' y + mul x y') (mul x z) (mul x' z + mul x z') =
      traceVariation b q (mul y x) (mul y' x + mul y x') (mul z x) (mul z' x + mul z x') := by
  have hx := affine_derivative x x'
  have hy := affine_derivative y y'
  have hz := affine_derivative z z'
  have hl := traceVariation_hasDerivAt b q (hsColumnProduct_hasDerivAt b hx hy)
    (hsColumnProduct_hasDerivAt b hx hz)
  have hr := traceVariation_hasDerivAt b q (hsColumnProduct_hasDerivAt b hy hx)
    (hsColumnProduct_hasDerivAt b hz hx)
  simp only [zero_smul, add_zero] at hl hr
  apply hl.unique
  apply hr.congr_of_eventuallyEq
  exact Eventually.of_forall fun u => trace_intertwine b q hq (x + u • x') (y + u • y') (z + u • z')


lemma column_trace_summable {κ : Type*} (a : HilbertBasis κ ℂ H) (x y : C₂) :
    Summable (fun i => ⟪a i, (op x * op y) (a i)⟫_ℂ) := by
  have hx : hilbertSchmidtEnergy (adjoint (op x)) a < ⊤ := by
    rw [hilbertSchmidtEnergy_adjoint _ b a]
    exact columnOperator_HS b x
  have hy : hilbertSchmidtEnergy (op y) a < ⊤ := by
    rw [← hilbertSchmidtEnergy_basis_independent _ b a]
    exact columnOperator_HS b y
  change Summable (fun i => ⟪a i, (op x) ((op y) (a i))⟫_ℂ)
  simpa only [adjoint_inner_left] using hs_summable_diagonal (adjoint (op x)) (op y) a hx hy

lemma polynomial_X_differential (q : ℝ[X]) (hq : q.eval 0 = 0) (x y : C₂) :
    hsPolynomialDifferential b (X * q) x y =
      mul (hsPolynomialDifferential b q x y) x + mul (hsPolynomial b q x) y := by
  have he (v : C₂) : hsPolynomial b (X * q) v = mul (hsPolynomial b q v) v := by
    apply columnOperator_injective b
    rw [columnOperator_product, columnOperator_polynomial, columnOperator_polynomial,
      eval_mul, hq, mul_zero, zero_smul, sub_zero, sub_zero, mul_comm X q,
      map_mul, aeval_X]
  have hx := affine_derivative x y
  have hl := hsPolynomial_hasDerivAt b (X * q) hx
  have hr := hsColumnProduct_hasDerivAt b (hsPolynomial_hasDerivAt b q hx) hx
  simp only [zero_smul, add_zero, he] at hl hr
  exact hl.unique hr

/-- Differentiate the product representation for a polynomial with a double zero. -/
lemma variation_times_coordinate {κ : Type*} (a : HilbertBasis κ ℂ H)
    (q : ℝ[X]) (hq : q.eval 0 = 0) (x y z w : C₂) (A : H →L[ℂ] H)
    (hz : op z = op x * A) (hw : op w = op y * A) :
    traceVariation b q x y z w =
      ∑' i, ⟪a i, op (hsPolynomialDifferential b (X * q) x y) (A (a i))⟫_ℂ := by
  rw [traceVariation, hsColumnTrace_basis b _ z a, hsColumnTrace_basis b _ w a,
    ← (column_trace_summable b a _ z).tsum_add (column_trace_summable b a _ w)]
  apply tsum_congr
  intro i
  rw [polynomial_X_differential b q hq, map_add, columnOperator_product,
    columnOperator_product, add_apply, inner_add_right, hz, hw]
  rfl

lemma variation_double (q : ℝ[X]) (x y z w : C₂) :
    traceVariation b q x (y + y) z (w + w) = 2 * traceVariation b q x y z w := by
  rw [← two_smul ℝ y, ← two_smul ℝ w, traceVariation, traceVariation,
    hsPolynomialDifferential_real_smul, hsColumnTrace_real_smul_left, two_smul,
    show tr (hsPolynomial b q x) (w + w) =
      tr (hsPolynomial b q x) w + tr (hsPolynomial b q x) w by
        rw [hsColumnTrace, hsColumnTrace, inner_add_right]]
  push_cast
  ring


def leftHS (A : H →L[ℂ] H) (x : C₂) : C₂ :=
  hsOperatorColumns (A * op x) b ((hilbertSchmidtEnergy_comp_left A (op x) b).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (columnOperator_HS b x)))

def rightHS (x : C₂) (A : H →L[ℂ] H) : C₂ :=
  hsOperatorColumns (op x * A) b ((hilbertSchmidtEnergy_comp_right (op x) A b b).trans_lt
    (ENNReal.mul_lt_top (columnOperator_HS b x) ENNReal.ofReal_lt_top))

lemma op_leftHS (A : H →L[ℂ] H) (x : C₂) :
    op (leftHS b A x) = A * op x := columnOperator_hsOperatorColumns _ _ _

lemma op_rightHS (x : C₂) (A : H →L[ℂ] H) :
    op (rightHS b x A) = op x * A := columnOperator_hsOperatorColumns _ _ _

/-- Move the differential trace to four compressed operators. The unbounded
coordinate factors in the cutoff limit occur only between the two square roots. -/
theorem translationPairing_transfer (S A B : H →L[ℂ] H)
    (hc : IsCompactOperator S) (hS : IsSelfAdjoint S) (hs : hilbertSchmidtEnergy S b < ⊤)
    (hAB : Commute A B) (q : ℝ[X]) (hq : q.eval 0 = 0) (x y m α β γ : C₂)
    (he : op x * op y = S) (hm : op y * op x = op m)
    (hα : op y * A * op x = op α) (hβ : op y * B * op x = op β)
    (hγ : op y * A * B * op x = op γ) :
    translationPairing S A B hc hS (X * q) b hs = (traceVariation b q m β α γ).re := by
  let x' := leftHS b B x
  let y' := rightHS b y B
  let z := rightHS b y A
  let z' := rightHS b y' A
  let s := hsOperatorColumns S b hs
  let u := hsOperatorColumns (B * S + S * B) b (anticommutator_HS S B b hs)
  have hs' : op s = S := columnOperator_hsOperatorColumns _ _ _
  have hu' : op u = B * S + S * B := columnOperator_hsOperatorColumns _ _ _
  have h₁ : mul x y = s := columnOperator_injective b (by rw [columnOperator_product, he, hs'])
  have h₂ : mul x' y + mul x y' = u := by
    apply columnOperator_injective b
    rw [map_add, columnOperator_product, columnOperator_product, hu',
      op_leftHS, op_rightHS, mul_assoc, ← mul_assoc (op x), he]
  have h₃ : op (mul x z) = op s * A := by
    rw [columnOperator_product, op_rightHS, ← mul_assoc, he, hs']
  have h₄ : op (mul x' z + mul x z') = op u * A := by
    rw [← h₂]
    simp only [z, z', map_add, columnOperator_product, op_rightHS, add_mul, mul_assoc]
  have h₅ : mul y x = m := columnOperator_injective b (by rw [columnOperator_product, hm])
  have h₆ : mul y' x + mul y x' = β + β := by
    apply columnOperator_injective b
    rw [map_add, map_add, columnOperator_product, columnOperator_product, op_rightHS,
      op_leftHS, ← mul_assoc (op y), hβ]
  have h₇ : mul z x = α := columnOperator_injective b (by
    rw [columnOperator_product, op_rightHS, hα])
  have h₈ : mul z' x + mul z x' = γ + γ := by
    apply columnOperator_injective b
    rw [map_add, map_add, columnOperator_product, columnOperator_product, op_rightHS,
      op_rightHS, op_rightHS, op_leftHS, mul_assoc (op y) B A, ← hAB.eq, ← mul_assoc (op y),
      ← mul_assoc (op y * A), hγ]
  have ht := variation_intertwine b q hq x x' y y' z z'
  rw [h₁, h₂, h₅, h₆, h₇, h₈, variation_double,
    variation_times_coordinate b (compactEigenbasis S hc hS) q hq s u _ _ A h₃ h₄] at ht
  dsimp only [translationPairing, coordinateDifferential]
  dsimp only [s, u] at ht
  rw [ht, mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)]


local instance : ContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

/-- Move the product trace by the same cyclic rearrangement. -/
theorem endpointPairing_transfer (S A B : H →L[ℂ] H)
    (hc : IsCompactOperator S) (hS : IsSelfAdjoint S) (p : ℝ[X]) (hp : p.derivative.eval 0 = 0)
    (x y m γ : C₂) (he : op x * op y = S) (hm : op y * op x = op m)
    (hγ : op y * A * B * op x = op γ) :
    endpointPairing S A B hc hS p = (tr (hsPolynomial b p.derivative m) γ).re := by
  let z := rightHS b y (A * B)
  have hm' : mul y x = m := columnOperator_injective b (by rw [columnOperator_product, hm])
  have hz : mul z x = γ := by
    apply columnOperator_injective b
    rw [columnOperator_product, op_rightHS, ← mul_assoc (op y), hγ]
  have hzz : op (mul x z) = S * (A * B) := by
    rw [columnOperator_product, op_rightHS, ← mul_assoc (op x), he]
  rw [← hm', ← hz, ← trace_intertwine b p.derivative hp, hsColumnTrace_basis b _ _
    (compactEigenbasis S hc hS), columnOperator_polynomial, hp, zero_smul, sub_zero,
    columnOperator_product, he, ← cfc_polynomial p.derivative S hS, hzz]
  dsimp only [endpointPairing]
  apply congrArg Complex.re
  apply tsum_congr
  intro i
  rw [compact_cfc_product_diagonal S (S * (A * B)) hc hS p.derivative.continuous]
  have hi : i.1 = (i.1.re : ℂ) :=
    (Complex.conj_eq_iff_re.mp (compactEigenbasis_conj S hc hS i)).symm
  let a := compactEigenbasis S hc hS
  change _ = ((p.derivative.eval i.1.re : ℝ) : ℂ) * ⟪a i, S (A (B (a i)))⟫_ℂ
  rw [selfAdjoint_eigen_left_entry S hS (compactEigenbasis_eigen S hc hS i)
    (compactEigenbasis_conj S hc hS i), hi]
  simp only [Complex.ofReal_re, Complex.ofReal_mul]
  ring

/-- The polynomial differential is continuous in its Hilbert–Schmidt direction. -/
theorem continuous_hsDifferential (q : ℝ[X]) (x : C₂) :
    Continuous (fun y => hsPolynomialDifferential b q x y) := by
  have hpow (n : ℕ) : Continuous (fun y => hsPositiveDifferential b x y n) := by
    induction n with
    | zero => exact continuous_id
    | succ n ih =>
      exact ((hsColumnMul b).continuous.clm_apply continuous_const).add
        ((hsColumnMul b x).continuous.comp ih)
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [hsPolynomialDifferential_add]
    exact hp.add hq
  | monomial n c =>
    simp only [hsPolynomialDifferential_monomial]
    cases n with
    | zero => simp [hsReducedDifferential, continuous_const]
    | succ n => exact (hpow n).const_smul c

theorem tendsto_columnTrace {κ : Type*} {l : Filter κ} {x y : κ → C₂} {X₀ Y₀ : C₂}
    (hx : Tendsto x l (𝓝 X₀)) (hy : Tendsto y l (𝓝 Y₀)) :
    Tendsto (fun r => tr (x r) (y r)) l (𝓝 (tr X₀ Y₀)) :=
  (((hsColumnAdjointMap b).continuous.tendsto _).comp hx).inner hy

theorem tendsto_traceVariation {κ : Type*} {l : Filter κ} (q : ℝ[X]) (m : C₂)
    {x y z : κ → C₂} {X₀ Y₀ Z₀ : C₂}
    (hx : Tendsto x l (𝓝 X₀)) (hy : Tendsto y l (𝓝 Y₀)) (hz : Tendsto z l (𝓝 Z₀)) :
    Tendsto (fun r => traceVariation b q m (y r) (x r) (z r)) l
      (𝓝 (traceVariation b q m Y₀ X₀ Z₀)) := by
  exact (tendsto_columnTrace b (((continuous_hsDifferential b q m).tendsto _).comp hy) hx).add
    (tendsto_columnTrace b tendsto_const_nhds hz)

/-- The diagonal divided difference is the derivative, so the direction does not
need to commute with the base operator. -/
theorem traceVariation_diagonal (q : ℝ[X]) (hq : q.eval 0 = 0) (m y : C₂)
    (hm : IsSelfAdjoint (op m)) :
    traceVariation b q m y m y = tr (hsPolynomial b (X * q).derivative m) y := by
  have hc := columnOperator_compact b m
  let a := compactEigenbasis (op m) hc hm
  have hp : (X * q).derivative.eval 0 = 0 := by
    simp [Polynomial.derivative_mul, hq]
  have hcf : cfc (p := IsSelfAdjoint) (X * q).derivative.eval (op m) =
      aeval (op m) (X * q).derivative := cfc_polynomial _ _ hm
  rw [variation_times_coordinate b a q hq m y m y 1 (mul_one _).symm (mul_one _).symm,
    hsColumnTrace_basis b _ _ a, columnOperator_polynomial, hp, zero_smul, sub_zero,
    ← hcf]
  apply tsum_congr
  intro i
  have hi : op m (a i) = (i.1.re : ℂ) • a i :=
    (compactEigenbasis_eigen _ hc hm i).trans
      (congrArg (fun c : ℂ => c • a i)
        (Complex.conj_eq_iff_re.mp (compactEigenbasis_conj _ hc hm i)).symm)
  rw [show (1 : H →L[ℂ] H) (a i) = a i by rfl, hsPolynomialDifferential_entry b (X * q) m y hm hi hi,
    scalarDividedDifference_self, compact_cfc_product_diagonal (op m) (op y) hc hm
      (X * q).derivative.continuous]

/-- Translation invariance identifies the limit of the differentiated pairing. -/
theorem translation_variation_identification (q : ℝ[X]) (m α β γ : C₂)
    {x z : ℝ → C₂} (hx : HasDerivAt x ((-2 : ℝ) • β) 0)
    (hz : HasDerivAt z (m - (2 : ℝ) • γ) 0) (hx₀ : x 0 = m) (hz₀ : z 0 = α)
    (hinv : ∀ᶠ v in 𝓝 (0 : ℝ),
      tr (hsPolynomial b q (x v)) (z v) = tr (hsPolynomial b q m) α) :
    traceVariation b q m β α γ = tr (hsPolynomial b q m) m / 2 := by
  have hd := traceVariation_hasDerivAt b q hx hz
  have he := hd.unique ((hasDerivAt_const (0 : ℝ) (tr (hsPolynomial b q m) α)).congr_of_eventuallyEq hinv)
  rw [hx₀, hz₀, traceVariation, hsPolynomialDifferential_real_smul, hsColumnTrace_real_smul_left,
    two_smul ℝ γ, hsColumnTrace, hsColumnTrace, inner_sub_right, inner_add_right] at he
  push_cast at he
  unfold traceVariation hsColumnTrace
  linear_combination -he / 2


/-- In the trace without coordinate insertions the two factorizations have the
same value, including the full nullspaces of the compact operators. -/
theorem paired_spectral_trace (S : H →L[ℂ] H)
    (hc : IsCompactOperator S) (hS : IsSelfAdjoint S) (q : ℝ[X]) (hq : q.eval 0 = 0)
    (x y m : C₂) (he : op x * op y = S) (hm : op y * op x = op m) :
    tr (hsPolynomial b q m) m =
      ∑' i : CompactEigenIndex S, (((X * q).eval i.1.re : ℝ) : ℂ) := by
  have hm' : mul y x = m := columnOperator_injective b (by rw [columnOperator_product, hm])
  rw [← hm', ← trace_intertwine b q hq, hsColumnTrace_basis b _ _
    (compactEigenbasis S hc hS), columnOperator_polynomial, hq, zero_smul, sub_zero,
    columnOperator_product, he, ← cfc_polynomial q S hS]
  apply tsum_congr
  intro i
  rw [compact_cfc_product_diagonal S S hc hS q.continuous,
    compactEigenbasis_eigen S hc hS i, inner_smul_right, inner_self_eq_norm_sq_to_K,
    (compactEigenbasis S hc hS).orthonormal.norm_eq_one, eval_mul, eval_X]
  have hi : i.1 = (i.1.re : ℂ) :=
    (Complex.conj_eq_iff_re.mp (compactEigenbasis_conj S hc hS i)).symm
  rw [hi]
  simp [mul_comm]


/-- A simultaneous unitary translation leaves the polynomial product trace invariant. -/
theorem paired_trace_unitary (q : ℝ[X]) (hq : q.eval 0 = 0) (x y z w : C₂)
    (U : H ≃ₗᵢ[ℂ] H) (hx : IsSelfAdjoint (op x))
    (hz : op z = U.conjStarAlgEquiv (op x)) (hw : op w = U.conjStarAlgEquiv (op y)) :
    tr (hsPolynomial b q z) w = tr (hsPolynomial b q x) y := by
  have hu := hilbertSchmidt_pair_trace_unitary_conjugate U (op (hsPolynomial b q x)) (op y) b
    (columnOperator_HS b _) (columnOperator_HS b _)
  have he : op (hsPolynomial b q z) = U.conjStarAlgEquiv (op (hsPolynomial b q x)) := by
    rw [columnOperator_polynomial, columnOperator_polynomial, hq, zero_smul, sub_zero,
      sub_zero, hz]
    have hU : IsSelfAdjoint (U.conjStarAlgEquiv (op x)) := hx.map U.conjStarAlgEquiv.toStarAlgHom
    have hf := cfc_unitary_conjugate U (op x) hx q.continuous
    rw [cfc_polynomial q _ hU, cfc_polynomial q _ hx] at hf
    exact hf
  rw [hsColumnTrace_eq, hsColumnTrace_eq, he, hw, ← map_mul]
  exact hu.2

end HighDimPolya.Quantitative
