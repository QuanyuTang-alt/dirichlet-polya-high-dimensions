/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.Dilation
public import HighDimPolya.Scalar.Polynomials
import Mathlib.Tactic

/-! # Polynomial approximation and trace bounds for the dilation estimate -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Filter Set Polynomial
open scoped Topology

/-- The third derivative of the product of X with a polynomial. -/
theorem weighted_polynomial_third (p : ℝ[X]) (x : ℝ) :
    (X * p).derivative.derivative.derivative.eval x =
      3 * p.derivative.derivative.eval x + x * p.derivative.derivative.derivative.eval x := by
  simp only [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, map_add,
    eval_add, eval_mul, eval_X]
  ring

/-- Approximate the third derivative on the spectral interval, then take three
normalized primitives. The bound proportional to x is needed for trace convergence. -/
theorem normalized_C3_polynomial {ψ h u v : ℝ → ℝ}
    (hψ : ∀ x, HasDerivAt ψ (h x) x) (hh : ∀ x, HasDerivAt h (u x) x)
    (hu : ∀ x, HasDerivAt u (v x) x) (hv : Continuous v)
    (hψ0 : ψ 0 = 0) (hh0 : h 0 = 0) (hu0 : u 0 = 0)
    {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ p : ℝ[X], p.eval 0 = 0 ∧ p.derivative.eval 0 = 0 ∧ ∀ x ∈ Icc 0 R,
      |p.eval x - ψ x| ≤ ε * R ^ 2 * x ∧
      |p.derivative.eval x - h x| ≤ ε * R ^ 2 ∧
      |p.derivative.derivative.eval x - u x| ≤ ε * R ∧
      |p.derivative.derivative.derivative.eval x - v x| ≤ ε ∧
      |(X * p).derivative.derivative.derivative.eval x - (3 * u x + x * v x)| ≤ 4 * ε * R := by
  have hz : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, hR⟩
  obtain ⟨q, hq0, hq', hq, _⟩ := exists_normalized_C1_polynomial hu hv hu0 hz hε
  obtain ⟨r, hr0, hr⟩ := exists_normalized_polynomial_primitive q
  obtain ⟨p, hp0, hp⟩ := exists_normalized_polynomial_primitive r
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hc' : Continuous h := continuous_iff_continuousAt.mpr fun x => (hh x).continuousAt
  have hu' (x) (hx : x ∈ Icc 0 R) : |r.derivative.eval x - u x| ≤ ε * R := by
    rw [hr]
    exact (hq x hx).trans (by rw [abs_of_nonneg hx.1]; gcongr; exact hx.2)
  have hh' (x) (hx : x ∈ Icc 0 R) : |p.derivative.eval x - h x| ≤ ε * R ^ 2 := by
    rw [hp]
    apply (scalar_normalized_value_error r hh hc hh0 hr0 hz hx hu').trans
    rw [abs_of_nonneg hx.1, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hx.2 (by positivity)
  refine ⟨p, hp0, by rw [hp, hr0], fun x hx => ⟨?_, hh' x hx, ?_, ?_, ?_⟩⟩
  · simpa [abs_of_nonneg hx.1] using scalar_normalized_value_error p hψ hc' hψ0 hp0 hz hx hh'
  · rw [hp]
    exact hu' x hx
  · rw [hp, hr]
    exact hq' x hx
  · rw [weighted_polynomial_third, hp, show 3 * r.derivative.eval x +
        x * r.derivative.derivative.eval x - (3 * u x + x * v x) =
        3 * (r.derivative.eval x - u x) + x * (r.derivative.derivative.eval x - v x) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_nonneg hx.1]
    calc
      _ ≤ 3 * (ε * R) + R * ε :=
        add_le_add (mul_le_mul_of_nonneg_left (hu' x hx) (by norm_num))
          (mul_le_mul hx.2 (by rw [hr]; exact hq' x hx) (abs_nonneg _) hR)
      _ = _ := by ring


open MeasureTheory

/-- Weighted polynomial error suffices for the free trace even on an infinite measure space. -/
theorem free_trace_error {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ} {ψ : ℝ → ℝ} {R ε : ℝ} {p : ℝ[X]}
    (hg : Integrable g μ) (hψ : Integrable (fun x => ψ (g x)) μ)
    (hr : ∀ᵐ x ∂μ, g x ∈ Icc 0 R)
    (he : ∀ y ∈ Icc 0 R, |p.eval y - ψ y| ≤ ε * y) :
    Integrable (fun x => p.eval (g x)) μ ∧
    |(∫ x, p.eval (g x) ∂μ) - (∫ x, ψ (g x) ∂μ)| ≤ ε * ∫ x, g x ∂μ := by
  let f := fun x => p.eval (g x) - ψ (g x)
  have hm : AEStronglyMeasurable (fun x => p.eval (g x)) μ :=
    p.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable
  have hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ ε * g x := by
    filter_upwards [hr] with x hx
    rw [Real.norm_eq_abs]
    exact he _ hx
  have hf : Integrable f μ := (hg.const_mul ε).mono' (hm.sub hψ.aestronglyMeasurable) hb
  have hp : Integrable (fun x => p.eval (g x)) μ := by
    have hi : Integrable (fun x => (p.eval (g x) - ψ (g x)) + ψ (g x)) μ := hf.add hψ
    simpa only [sub_add_cancel] using hi
  refine ⟨hp, ?_⟩
  rw [← integral_sub hp hψ, ← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hg.const_mul ε) hb

/-- Weighted polynomial error suffices for a summable list of eigenvalues.
The index may include the kernel with arbitrary multiplicity. -/
theorem spectral_trace_error {ι : Type*} {g : ι → ℝ} {ψ : ℝ → ℝ} {R ε : ℝ} {p : ℝ[X]}
    (hg : Summable g) (hψ : Summable (fun i => ψ (g i)))
    (hr : ∀ i, g i ∈ Icc 0 R)
    (he : ∀ y ∈ Icc 0 R, |p.eval y - ψ y| ≤ ε * y) :
    Summable (fun i => p.eval (g i)) ∧
    |(∑' i, p.eval (g i)) - (∑' i, ψ (g i))| ≤ ε * ∑' i, g i := by
  let f := fun i => p.eval (g i) - ψ (g i)
  have hb (i) : ‖f i‖ ≤ ε * g i := by
    rw [Real.norm_eq_abs]
    exact he _ (hr i)
  have hf : Summable f := Summable.of_norm_bounded (hg.mul_left ε) hb
  have hp : Summable (fun i => p.eval (g i)) := by simpa [f] using hf.add hψ
  refine ⟨hp, ?_⟩
  rw [← hp.tsum_sub hψ, ← Real.norm_eq_abs, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hf.norm).trans (hf.norm.tsum_le_tsum hb (hg.mul_left ε))


/-- At a fixed time, the first frequency moment and trace-class summability
give continuity of the defect under weighted polynomial approximation. -/
theorem trace_defect_tendsto {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ} {a : ι → ℝ} {ψ : ℝ → ℝ} {R : ℝ} {P : ℝ → ℝ[X]}
    (hg : Integrable g μ) (hgψ : Integrable (fun x => ψ (g x)) μ)
    (hgr : ∀ᵐ x ∂μ, g x ∈ Icc 0 R)
    (ha : Summable a) (haψ : Summable (fun i => ψ (a i))) (har : ∀ i, a i ∈ Icc 0 R)
    (he : ∀ ε > 0, ∀ y ∈ Icc 0 R, |(P ε).eval y - ψ y| ≤ ε * R ^ 2 * y) :
    Tendsto (fun ε => (∫ x, (P ε).eval (g x) ∂μ) - ∑' i, (P ε).eval (a i))
      (𝓝[>] 0) (𝓝 ((∫ x, ψ (g x) ∂μ) - ∑' i, ψ (a i))) := by
  have hz : Tendsto (fun ε : ℝ => ε * R ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi 0) (tendsto_id (α := ℝ) (x := 𝓝 0))).mul_const (R ^ 2)
  have hfree : Tendsto (fun ε => ∫ x, (P ε).eval (g x) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ x, ψ (g x) ∂μ)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun ε => norm_nonneg _) _ (g := fun ε =>
      ε * R ^ 2 * ∫ x, g x ∂μ)
    · simpa using hz.mul_const (∫ x, g x ∂μ)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [Real.norm_eq_abs]
      exact (free_trace_error hg hgψ hgr (he ε hε)).2
  have hspec : Tendsto (fun ε => ∑' i, (P ε).eval (a i))
      (𝓝[>] 0) (𝓝 (∑' i, ψ (a i))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun ε => norm_nonneg _) _ (g := fun ε =>
      ε * R ^ 2 * ∑' i, a i)
    · simpa using hz.mul_const (∑' i, a i)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [Real.norm_eq_abs]
      exact (spectral_trace_error ha haψ har (he ε hε)).2
  exact hfree.sub hspec


/-- Reduction of the smooth test estimate to the polynomial translation inequality.
The free and compressed traces are an actual integral and a summable spectral series.
Only the two endpoint traces are needed to pass to the limit. -/
theorem smooth_trace_dilation {d : ℕ} (hd : 0 < (d : ℝ)) (hΛ : 1 ≤ scale d)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {ι : ℝ → Type*}
    {g : ℝ → X → ℝ} {a : (s : ℝ) → ι s → ℝ}
    {ψ h u v : ℝ → ℝ} {t C H N R : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hN : 0 ≤ N) (hR : 0 ≤ R)
    (ht : |t| ≤ 8 * Real.log (scale d))
    (hct : ∀ s : ℝ, |s| ≤ 8 * Real.log (scale d) →
      9 / 10 ≤ timeFactor d s ∧ timeFactor d s ≤ 11 / 10 ∧
      timeFactor d s ^ ((d : ℝ) / 2 - 1) ≤ scale d ^ 8)
    (hψ : ∀ x, HasDerivAt ψ (h x) x) (hh : ∀ x, HasDerivAt h (u x) x)
    (hu : ∀ x, HasDerivAt u (v x) x) (hv : Continuous v)
    (hψ0 : ψ 0 = 0) (hh0 : h 0 = 0) (hu0 : u 0 = 0)
    (hU : ∀ x, |u x| ≤ N) (hV : ∀ x, |v x| ≤ N)
    (hs : ∀ x, x ∉ levelRange d → v x = 0)
    (hdata : ∀ s : ℝ, s = t ∨ s = 0 → Integrable (g s) μ ∧
      Integrable (fun x => ψ (g s x)) μ ∧ (∀ᵐ x ∂μ, g s x ∈ Icc 0 R) ∧
      Summable (a s) ∧ Summable (fun i => ψ (a s i)) ∧ (∀ i, a s i ∈ Icc 0 R))
    (hfree : ∀ p : ℝ[X], p.eval 0 = 0 → timeFactor d t ^ ((d : ℝ) / 2) *
      (∫ x, p.eval (g t x) ∂μ) = ∫ x, p.eval (g 0 x) ∂μ)
    (hpoly : ∀ (p : ℝ[X]) (L : ℝ), p.eval 0 = 0 → p.derivative.eval 0 = 0 →
      (∀ x ∈ Icc 0 R, |(Polynomial.X * p).derivative.derivative.derivative.eval x| ≤ L) →
      ∀ s : ℝ, |s| ≤ 8 * Real.log (scale d) → ∃ T' : ℝ,
        HasDerivAt (fun z => ∑' i, p.eval (a z i)) T' s ∧
        |(d : ℝ) / 2 * (∑' i, p.eval (a s i)) - (d : ℝ) / 2 * timeFactor d s * T'| ≤
          C * scale d ^ 20 * Real.sqrt d * L * H) :
    |timeFactor d t ^ ((d : ℝ) / 2) * ((∫ x, ψ (g t x) ∂μ) - ∑' i, ψ (a t i)) -
      ((∫ x, ψ (g 0 x) ∂μ) - ∑' i, ψ (a 0 i))| ≤
        64 * C * scale d ^ 30 * (d : ℝ) ^ (-(1 : ℝ) / 2) * N * H := by
  choose! P hP using fun ε (hε : 0 < ε) =>
    normalized_C3_polynomial hψ hh hu hv hψ0 hh0 hu0 hR hε
  have hlim (s : ℝ) (hs' : s = t ∨ s = 0) :
      Tendsto (fun ε => (∫ x, (P ε).eval (g s x) ∂μ) - ∑' i, (P ε).eval (a s i))
        (𝓝[>] 0) (𝓝 ((∫ x, ψ (g s x) ∂μ) - ∑' i, ψ (a s i))) := by
    obtain ⟨hg, hgψ, hgr, ha, haψ, har⟩ := hdata s hs'
    exact trace_defect_tendsto (P := P) hg hgψ hgr ha haψ har
      (fun ε hε y hy => ((hP ε hε).2.2 y hy).1)
  let L := fun ε : ℝ => 4 * ε * R + (3 + scale d) * N
  have hL : Tendsto L (𝓝[>] 0) (𝓝 ((3 + scale d) * N)) := by
    have hz : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa [L] using ((hz.const_mul 4).mul_const R).add_const ((3 + scale d) * N)
  refine dilation_limit hΛ hC hH hN ht (hlim t (.inl rfl)) (hlim 0 (.inr rfl)) hL ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hL' (x) (hx : x ∈ Icc 0 R) :
      |(Polynomial.X * P ε).derivative.derivative.derivative.eval x| ≤ L ε := by
    have hb := abs_sub_le ((Polynomial.X * P ε).derivative.derivative.derivative.eval x)
      (3 * u x + x * v x) 0
    rw [sub_zero, sub_zero] at hb
    apply hb.trans
    exact add_le_add (((hP ε hε).2.2 x hx).2.2.2.2) (weighted_primitive_third_bound hΛ hN hU hV hs x)
  exact polynomial_dilation (G := fun z => ∫ x, (P ε).eval (g z x) ∂μ) hd ht hct
    (hpoly _ _ (hP ε hε).1 (hP ε hε).2.1 hL') (hfree _ (hP ε hε).1)

end HighDimPolya.Quantitative
