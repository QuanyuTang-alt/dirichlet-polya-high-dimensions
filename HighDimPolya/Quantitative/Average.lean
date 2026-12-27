/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Integration of a localized counting estimate

The coefficient of the spectral gap is the actual weighted layer mass.
Only the two nonnegative error terms need upper bounds for their weights.
This permits the step before the sign of the spectral gap has been proved.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set

/-- Triangular weight on the interval from l to r. -/
def tent (l r y : ℝ) : ℝ := 2 * min (max (y - l) 0) (max (r - y) 0)

theorem tent_nonneg (l r y : ℝ) : 0 ≤ tent l r y :=
  mul_nonneg (by norm_num) (le_min (le_max_right _ _) (le_max_right _ _))

theorem tent_positive {l r y : ℝ} (hy : y ∈ Ioo l r) : 0 < tent l r y :=
  mul_pos (by norm_num) (lt_min
    ((sub_pos.mpr hy.1).trans_le (le_max_left _ _))
    ((sub_pos.mpr hy.2).trans_le (le_max_left _ _)))

theorem tent_continuous (l r : ℝ) : Continuous (tent l r) :=
  continuous_const.mul (((continuous_id.sub continuous_const).max continuous_const).min
    ((continuous_const.sub continuous_id).max continuous_const))

theorem tent_integrable (l r : ℝ) : IntegrableOn (tent l r) (Icc l r) :=
  (tent_continuous l r).continuousOn.integrableOn_compact isCompact_Icc

theorem tent_le_interval_length {l r y : ℝ} (hy : y ∈ Icc l r) :
    tent l r y ≤ r - l := by
  unfold tent
  rw [max_eq_left (sub_nonneg.mpr hy.1), max_eq_left (sub_nonneg.mpr hy.2)]
  linarith only [min_le_left (y - l) (r - y),min_le_right (y - l) (r - y)]

theorem tent_le_double {l r y : ℝ} (hl : 0 ≤ l) (hy : y ∈ Icc l r) :
    tent l r y ≤ 2 * y := by
  unfold tent
  rw [max_eq_left (sub_nonneg.mpr hy.1)]
  exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (sub_le_self _ hl)) (by norm_num)

/-- Bound for the total mass multiplying the level-independent error. -/
theorem tent_integral_le {l r Λ : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ Λ) :
    (∫ y in Icc l r, tent l r y) ≤ Λ ^ 2 := by
  calc
    _ ≤ ∫ _ in Icc l r, r - l :=
      setIntegral_mono_on (tent_integrable l r)
        (integrableOn_const (isCompact_Icc.measure_ne_top (μ := volume)))
        measurableSet_Icc (fun _ hy => tent_le_interval_length hy)
    _ = (r - l)^2 := by
      rw [setIntegral_const,Real.volume_real_Icc_of_le hlr,smul_eq_mul,pow_two]
    _ ≤ Λ ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr hlr) ((sub_le_self r hl).trans hr) 2

theorem tent_product_integrable {l r : ℝ} {f : ℝ → ℝ} (hf : IntegrableOn f (Icc l r)) :
    IntegrableOn (fun y => tent l r y * f y) (Icc l r) :=
  IntegrableOn.continuousOn_mul (tent_continuous l r).continuousOn hf isCompact_Icc

/-- Strict positivity only requires positivity of the layer density in the
interior of the averaging interval, with nonnegativity at the endpoints. -/
theorem tent_moment_pos {l r : ℝ} {m : ℝ → ℝ} (hlr : l < r)
    (hm : IntegrableOn m (Icc l r))
    (hm0 : ∀ y ∈ Icc l r, 0 ≤ m y) (hmpos : ∀ y ∈ Ioo l r, 0 < m y) :
    0 < ∫ y in Icc l r, tent l r y * m y := by
  have hnn : 0 ≤ᵐ[volume.restrict (Icc l r)] fun y => tent l r y * m y :=
    ae_restrict_of_forall_mem measurableSet_Icc fun y hy =>
      mul_nonneg (tent_nonneg _ _ _) (hm0 y hy)
  apply (setIntegral_pos_iff_support_of_nonneg_ae hnn (tent_product_integrable hm)).2
  refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo l r) ?_)
  · rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlr)
  · intro y hy
    exact ⟨(mul_pos (tent_positive hy) (hmpos y hy)).ne', Ioo_subset_Icc_self hy⟩

/-- The layer-cake integral with weight 2y dominates the localized mass
at every nonnegative density, without requiring monotonicity. -/
theorem tent_moment_le {l r : ℝ} {m : ℝ → ℝ} (hl : 0 < l)
    (hm : IntegrableOn m (Icc l r)) (hm0 : ∀ y ∈ Ioi (0:ℝ), 0 ≤ m y)
    (hJ : IntegrableOn (fun y => 2 * y * m y) (Ioi (0:ℝ))) :
    (∫ y in Icc l r, tent l r y * m y) ≤ ∫ y in Ioi (0:ℝ), 2 * y * m y := by
  have hsub : Icc l r ⊆ Ioi (0:ℝ) := fun _ hy => hl.trans_le hy.1
  refine (setIntegral_mono_on (tent_product_integrable hm) (hJ.mono_set hsub)
    measurableSet_Icc (fun y hy => mul_le_mul_of_nonneg_right (tent_le_double hl.le hy)
      (hm0 y (hsub hy)))).trans ?_
  exact setIntegral_mono_set hJ
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy =>
      mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hy)) (hm0 y hy))
    hsub.eventuallySubset

/-- Integrate the pointwise comparison, retaining the actual coefficient
of the gap even when its sign is unknown. -/
theorem integrated_comparison {S : Set ℝ} {w D m : ℝ → ℝ} {gap a b H J Λ loss : ℝ}
    (hS : MeasurableSet S) (ha : 0 ≤ a) (hb : 0 ≤ b) (hH : 0 ≤ H)
    (hw : ∀ y ∈ S, 0 ≤ w y)
    (hwInt : IntegrableOn w S)
    (hwmInt : IntegrableOn (fun y => w y * m y) S)
    (hwDInt : IntegrableOn (fun y => w y * D y) S)
    (hpoint : ∀ y ∈ S, D y ≤ m y * (gap + a * H) + b * H)
    (hwMass : (∫ y in S, w y) ≤ Λ^2)
    (hwmMass : (∫ y in S, w y * m y) ≤ J)
    (hlower : (J - loss) * H ≤ ∫ y in S, w y * D y) :
    (J - loss) * H ≤ (∫ y in S, w y * m y) * gap + (a * J + b * Λ^2) * H := by
  have h1 : IntegrableOn (fun y => w y * m y * (gap + a * H)) S :=
    Integrable.mul_const hwmInt _
  have h2 : IntegrableOn (fun y => w y * (b * H)) S := Integrable.mul_const hwInt _
  calc
    _ ≤ ∫ y in S, w y * D y := hlower
    _ ≤ ∫ y in S, (w y * m y * (gap + a * H) + w y * (b * H)) := by
      apply setIntegral_mono_on hwDInt (h1.add h2) hS
      intro y hy
      have hh := mul_le_mul_of_nonneg_left (hpoint y hy) (hw y hy)
      rw [mul_add,← mul_assoc] at hh
      exact hh
    _ = (∫ y in S, w y * m y) * (gap + a * H) + (∫ y in S, w y) * (b * H) := by
      rw [integral_add h1 h2, integral_mul_const,integral_mul_const]
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right hwmMass (mul_nonneg ha hH),
        mul_le_mul_of_nonneg_right hwMass (mul_nonneg hb hH)]


/-- Averaging a family of kernels against a triangular weight can be
moved inside the layer integral. The rate argument uses this identity
to pass from localized estimates to a single smoothed trace. -/
theorem average_layers {S Y : Set ℝ} {w f : ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    (hint : Integrable (fun z : ℝ × ℝ => w z.1 * (k z.1 z.2 * f z.2))
      ((volume.restrict S).prod (volume.restrict Y))) :
    (∫ x in S, w x * ∫ y in Y, k x y * f y) =
      ∫ y in Y, (∫ x in S, w x * k x y) * f y := by
  calc
    _ = ∫ x in S, ∫ y in Y, w x * (k x y * f y) := by
      simp_rw [integral_const_mul]
    _ = ∫ y in Y, ∫ x in S, w x * (k x y * f y) :=
      integral_integral_swap (f := fun x y => w x * (k x y * f y)) hint
    _ = _ := by simp_rw [← mul_assoc,integral_mul_const]

/-- Integrated comparison with all estimates on the triangular layer
weight discharged. The layer density is only required to be positive
on the interior of the averaging interval. -/
theorem tent_comparison {l r Λ gap a b H J loss : ℝ} {D m : ℝ → ℝ}
    (hl : 0 < l) (hlr : l < r) (hr : r ≤ Λ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hH : 0 ≤ H)
    (hm : IntegrableOn m (Icc l r)) (hD : IntegrableOn D (Icc l r))
    (hm0 : ∀ y ∈ Ioi (0:ℝ), 0 ≤ m y)
    (hmpos : ∀ y ∈ Ioo l r, 0 < m y)
    (hJInt : IntegrableOn (fun y => 2 * y * m y) (Ioi (0:ℝ)))
    (hJ : (∫ y in Ioi (0:ℝ), 2 * y * m y) = J)
    (hpoint : ∀ y ∈ Icc l r, D y ≤ m y * (gap + a * H) + b * H)
    (hlower : (J - loss) * H ≤ ∫ y in Icc l r, tent l r y * D y) :
    let Jₕ := ∫ y in Icc l r, tent l r y * m y
    0 < Jₕ ∧ Jₕ ≤ J ∧ (J - loss) * H ≤ Jₕ * gap + (a * J + b * Λ^2) * H := by
  have hJₕ := (tent_moment_le hl hm hm0 hJInt).trans_eq hJ
  refine ⟨tent_moment_pos hlr hm (fun y hy => hm0 y (hl.trans_le hy.1)) hmpos,hJₕ,?_⟩
  exact integrated_comparison measurableSet_Icc ha hb hH (fun _ _ => tent_nonneg _ _ _)
    (tent_integrable l r) (tent_product_integrable hm) (tent_product_integrable hD)
    hpoint (tent_integral_le hl.le hlr.le hr) hJₕ hlower

end HighDimPolya.Quantitative
end
end
