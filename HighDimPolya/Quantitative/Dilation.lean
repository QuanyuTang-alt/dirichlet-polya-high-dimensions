/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.Window
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Quantitative integration of the trace dilation identity -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Filter Set
open scoped Topology

/-- The dilation factor cancels the zeroth-order part of the differential inequality. -/
theorem dilation_derivative {d : ℕ} (hd : 0 < (d : ℝ) / 2)
    {t : ℝ} (hc : 0 < timeFactor d t) {D : ℝ → ℝ} {D' : ℝ} (hD : HasDerivAt D D' t) :
    HasDerivAt (fun s => timeFactor d s ^ ((d : ℝ) / 2) * D s)
      (timeFactor d t ^ ((d : ℝ) / 2 - 1) * (timeFactor d t * D' - D t)) t := by
  have hf : HasDerivAt (timeFactor d) (-(1 / ((d : ℝ) / 2))) t := by
    rw [← zero_sub (1 / ((d : ℝ) / 2))]
    exact
      ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).div_const ((d : ℝ) / 2)))
  have hpow := hf.rpow_const (p := (d : ℝ) / 2) (Or.inl hc.ne')
  convert! hpow.mul hD using 1
  rw [Real.rpow_sub_one hc.ne']
  have hd' : 0 < (d : ℝ) := by linarith
  field_simp
  ring

/-- Integrate the differential inequality between zero and any time in the window. -/
theorem integrated_dilation {d : ℕ} (hd : 0 < (d : ℝ) / 2) {t K : ℝ} {D : ℝ → ℝ}
    (ht : |t| ≤ 8 * Real.log (scale d))
    (hct : ∀ s : ℝ, |s| ≤ 8 * Real.log (scale d) →
      9 / 10 ≤ timeFactor d s ∧ timeFactor d s ≤ 11 / 10 ∧
      timeFactor d s ^ ((d : ℝ) / 2 - 1) ≤ scale d ^ 8)
    (hD : ∀ s : ℝ, |s| ≤ 8 * Real.log (scale d) → ∃ D' : ℝ, HasDerivAt D D' s ∧
      |timeFactor d s * D' - D s| ≤ K) :
    |timeFactor d t ^ ((d : ℝ) / 2) * D t - D 0| ≤ scale d ^ 8 * K * |t| := by
  let A := 8 * Real.log (scale d)
  let F := fun s => timeFactor d s ^ ((d : ℝ) / 2) * D s
  have hF (s : ℝ) (hs : s ∈ Icc (-A) A) :
      ∃ B : ℝ, HasDerivAt F B s ∧ |B| ≤ scale d ^ 8 * K := by
    obtain ⟨D', hD', hbound⟩ := hD s (abs_le.mpr hs)
    obtain ⟨hl, _, hu⟩ := hct s (abs_le.mpr hs)
    have hp : 0 < timeFactor d s := by linarith
    refine ⟨_, dilation_derivative hd hp hD', ?_⟩
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hp.le _)]
    exact mul_le_mul hu hbound (abs_nonneg _) (by positivity)
  have hdiff (s : ℝ) (hs : s ∈ Icc (-A) A) : DifferentiableAt ℝ F s :=
    (hF s hs).choose_spec.1.differentiableAt
  have hderiv (s : ℝ) (hs : s ∈ Icc (-A) A) : ‖deriv F s‖ ≤ scale d ^ 8 * K := by
    obtain ⟨B, hB, hb⟩ := hF s hs
    rwa [hB.deriv, Real.norm_eq_abs]
  have hz : (0 : ℝ) ∈ Icc (-A) A := abs_le.mp (by rw [abs_zero]; exact (abs_nonneg t).trans ht)
  have hm := (convex_Icc (-A) A).norm_image_sub_le_of_norm_deriv_le hdiff hderiv hz (abs_le.mp ht)
  simpa [F, timeFactor, Real.norm_eq_abs] using hm


/-- Start from the polynomial trace inequality with the factor p=d/2, and use
the exact scaling of the free term. The logarithmic loss is kept explicit. -/
theorem polynomial_dilation {d : ℕ} (hd : 0 < (d : ℝ)) {t C H L : ℝ}
    {T G : ℝ → ℝ} (ht : |t| ≤ 8 * Real.log (scale d))
    (hct : ∀ s : ℝ, |s| ≤ 8 * Real.log (scale d) →
      9 / 10 ≤ timeFactor d s ∧ timeFactor d s ≤ 11 / 10 ∧
      timeFactor d s ^ ((d : ℝ) / 2 - 1) ≤ scale d ^ 8)
    (hT : ∀ s : ℝ, |s| ≤ 8 * Real.log (scale d) → ∃ T' : ℝ, HasDerivAt T T' s ∧
      |(d : ℝ) / 2 * T s - (d : ℝ) / 2 * timeFactor d s * T'| ≤
        C * scale d ^ 20 * Real.sqrt d * L * H)
    (hG : timeFactor d t ^ ((d : ℝ) / 2) * G t = G 0) :
    |timeFactor d t ^ ((d : ℝ) / 2) * (G t - T t) - (G 0 - T 0)| ≤
      2 * C * scale d ^ 28 * |t| * (d : ℝ) ^ (-(1 : ℝ) / 2) * L * H := by
  have hp : 0 < (d : ℝ) / 2 := by positivity
  let K := (C * scale d ^ 20 * Real.sqrt d * L * H) / ((d : ℝ) / 2)
  have hD (s : ℝ) (hs : |s| ≤ 8 * Real.log (scale d)) :
      ∃ T' : ℝ, HasDerivAt T T' s ∧ |timeFactor d s * T' - T s| ≤ K := by
    obtain ⟨T', hderiv, hbound⟩ := hT s hs
    refine ⟨T', hderiv, (le_div_iff₀ hp).mpr ?_⟩
    rw [abs_sub_comm, mul_comm, ← abs_of_pos hp, ← abs_mul, mul_sub, ← mul_assoc]
    exact hbound
  rw [mul_sub, hG, show G 0 - timeFactor d t ^ ((d : ℝ) / 2) * T t - (G 0 - T 0) =
    T 0 - timeFactor d t ^ ((d : ℝ) / 2) * T t by ring, abs_sub_comm]
  apply (integrated_dilation hp ht hct hD).trans_eq
  unfold K
  rw [Real.sqrt_eq_rpow, show -(1 : ℝ) / 2 = 1 / 2 - 1 by norm_num,
    Real.rpow_sub_one hd.ne']
  ring


/-- The compact level range gives the extra factor 3 + Λ in the third derivative. -/
theorem weighted_primitive_third_bound {d : ℕ} (hΛ : 1 ≤ scale d) {N : ℝ} (hN : 0 ≤ N)
    {u v : ℝ → ℝ} (hu : ∀ x, |u x| ≤ N) (hv : ∀ x, |v x| ≤ N)
    (hs : ∀ x, x ∉ levelRange d → v x = 0) (x : ℝ) :
    |3 * u x + x * v x| ≤ (3 + scale d) * N := by
  have hp : 0 < scale d := by linarith
  have hx : |x * v x| ≤ scale d * N := by
    by_cases hl : x ∈ levelRange d
    · have hx : 0 ≤ x := le_trans (by positivity : 0 ≤ 1 / scale d) hl.1
      rw [abs_mul, abs_of_nonneg hx]
      exact mul_le_mul hl.2 (hv x) (abs_nonneg _) hp.le
    · rw [hs x hl, mul_zero, abs_zero]
      positivity
  rw [add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  exact add_le_add (mul_le_mul_of_nonneg_left (hu x) (by norm_num)) hx

/-- Pass to the limit in the two traces and the third-derivative bound. -/
theorem dilation_limit {d : ℕ} (hΛ : 1 ≤ scale d) {t C H N : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hN : 0 ≤ N) (ht : |t| ≤ 8 * Real.log (scale d))
    {ι : Type*} {l : Filter ι} [l.NeBot] {A B L : ι → ℝ} {a b : ℝ}
    (hA : Tendsto A l (𝓝 a)) (hB : Tendsto B l (𝓝 b))
    (hL : Tendsto L l (𝓝 ((3 + scale d) * N)))
    (h : ∀ᶠ i in l, |timeFactor d t ^ ((d : ℝ) / 2) * A i - B i| ≤
      2 * C * scale d ^ 28 * |t| * (d : ℝ) ^ (-(1 : ℝ) / 2) * L i * H) :
    |timeFactor d t ^ ((d : ℝ) / 2) * a - b| ≤
      64 * C * scale d ^ 30 * (d : ℝ) ^ (-(1 : ℝ) / 2) * N * H := by
  have hp : 0 < scale d := by linarith
  have ht' : |t| ≤ 8 * scale d := by linarith [Real.log_le_sub_one_of_pos hp]
  have hl := (hA.const_mul (timeFactor d t ^ ((d : ℝ) / 2))).sub hB
  have hr := (hL.const_mul (2 * C * scale d ^ 28 * |t| * (d : ℝ) ^ (-(1 : ℝ) / 2))).mul_const H
  apply (le_of_tendsto_of_tendsto hl.abs hr h).trans
  calc
    _ ≤ 2 * C * scale d ^ 28 * (8 * scale d) * (d : ℝ) ^ (-(1 : ℝ) / 2) *
        (4 * scale d * N) * H := by
      gcongr
      linarith
    _ = _ := by ring

end HighDimPolya.Quantitative
