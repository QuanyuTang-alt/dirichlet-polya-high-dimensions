/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.Frame
import Mathlib.Tactic

/-! # Translations in the chosen coordinate frame -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory

open Set Filter Metric
open scoped Classical ENNReal
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open scoped InnerProductSpace

variable {d L : ℕ}

/-- The translation has size 1/(10000L) in the selected coordinates
and 1/(10000d) in the others, before multiplying by the random parameters. -/
def frameShift16 (e : Fin L → Fin d) (u : Fin d → ℝ) : Ambient d :=
  WithLp.toLp 2 (fun j => (if j ∈ Finset.univ.image e then u j / L else u j / d) / 10000)

def coordinateAverage16 (e : Fin L → Fin d) (ξ : Ambient d) : ℝ :=
  (∑ i : Fin L, |ξ (e i)|) / L + (∑ j : Fin d, |ξ j|) / d

theorem coordinateAverage16_nonneg (e : Fin L → Fin d) (ξ : Ambient d) :
    0 ≤ coordinateAverage16 e ξ := by unfold coordinateAverage16; positivity

private theorem avg_norm_le {n : ℕ} (e : Fin n → Fin d) (ξ : Ambient d) :
    (∑ i : Fin n, |ξ (e i)|) / n ≤ ‖ξ‖ := by
  by_cases hn : n = 0
  · simp [hn]
  rw [div_le_iff₀ (by positivity : (0:ℝ) < n)]
  calc
    _ ≤ ∑ _ : Fin n, ‖ξ‖ := Finset.sum_le_sum fun i _ => by
      simpa using PiLp.norm_apply_le ξ (e i)
    _ = _ := by simp [mul_comm]

theorem coordinateAverage16_le (e : Fin L → Fin d) (ξ : Ambient d) :
    coordinateAverage16 e ξ ≤ 2 * ‖ξ‖ := by
  rw [coordinateAverage16,two_mul]
  exact add_le_add (avg_norm_le e ξ) (avg_norm_le id ξ)

theorem frameShift16_inner_abs {e : Fin L → Fin d} (he : Function.Injective e)
    {u : Fin d → ℝ} (hu : ∀ j, u j ∈ Icc 0 1) (ξ : Ambient d) :
    |⟪ξ,frameShift16 e u⟫_ℝ| ≤ coordinateAverage16 e ξ / 10000 := by
  let S := Finset.univ.image e
  have h : (∑ j, if j ∈ S then |ξ j| / L else 0) = (∑ i, |ξ (e i)|) / L := by
    rw [← Finset.sum_filter,show Finset.univ.filter (fun j => j ∈ S) = S by ext; simp,
      ← Finset.sum_div,Finset.sum_image he.injOn]
  rw [PiLp.inner_apply,coordinateAverage16,← h,Finset.sum_div,← Finset.sum_add_distrib,
    Finset.sum_div]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  have hj := hu j
  have hn := mul_le_of_le_one_left (abs_nonneg (ξ j)) hj.2
  change |((if j ∈ S then u j / L else u j / d) / 10000) * ξ j| ≤ _
  rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 10000),
    div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  split
  · rw [abs_div,abs_of_nonneg hj.1,abs_of_nonneg (Nat.cast_nonneg _),div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right hn (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · rw [abs_div,abs_of_nonneg hj.1,abs_of_nonneg (Nat.cast_nonneg _),div_mul_eq_mul_div,zero_add]
    exact div_le_div_of_nonneg_right hn (by positivity)

theorem frameShift16_norm {e : Fin L → Fin d} (he : Function.Injective e)
    {u : Fin d → ℝ} (hu : ∀ j, u j ∈ Icc 0 1) : ‖frameShift16 e u‖ < 1/100 := by
  have h := (frameShift16_inner_abs he hu (frameShift16 e u)).trans
    (div_le_div_of_nonneg_right (coordinateAverage16_le e _) (by norm_num))
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at h
  nlinarith

end HighDimPolya.Quantitative
end
end
