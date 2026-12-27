/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.RandomShift
import Mathlib.Tactic

/-! # Exact subdivision of the independent uniform variables -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory

open Set Filter Metric
open scoped Classical ENNReal
set_option maxHeartbeats 310000


def uniformGrid (m : ℕ) : Measure (Fin m) := (m:ℝ≥0∞)⁻¹ • Measure.count

instance (m : ℕ) [NeZero m] : IsProbabilityMeasure (uniformGrid m) := by
  rw [isProbabilityMeasure_iff,uniformGrid,smul_apply,smul_eq_mul,Measure.count_apply_finite
    _ (Set.finite_univ)]
  simp [ENNReal.inv_mul_cancel (by exact_mod_cast (NeZero.ne m) : (m : ℝ≥0∞) ≠ 0) (by finiteness)]

def clipUnit (a : ℝ) := max (min a 1) 0

theorem uniform16_cdf (a : ℝ) : uniform16 (Iic a) = ENNReal.ofReal (clipUnit a) := by
  have he : Iic a ∩ Icc 0 1 = Icc 0 (min a 1) := by
    ext x
    simp only [mem_inter_iff,mem_Iic,mem_Icc,le_min_iff]
    tauto
  rw [uniform16,Measure.restrict_apply measurableSet_Iic,he,Real.volume_Icc,sub_zero,clipUnit]
  simp

theorem clipUnit_decomp (a : ℝ) : clipUnit a = max a 0 - max (a-1) 0 := by
  unfold clipUnit
  rcases le_total a 0 with h|h
  · rw [min_eq_left (by linarith : a ≤ 1),max_eq_right h,
      max_eq_right (by linarith : a-1 ≤ 0),sub_zero]
  rcases le_total a 1 with h'|h'
  · rw [min_eq_left h',max_eq_right (by linarith : a-1 ≤ 0),sub_zero]
  rw [min_eq_right h',max_eq_left zero_le_one,max_eq_left h,max_eq_left (by linarith : 0 ≤ a-1)]
  ring

theorem clipUnit_sum (m : ℕ) (a : ℝ) :
    ∑ i : Fin m, clipUnit (a * m - i.val) = clipUnit a * m := by
  let f := fun n : ℕ => max (a * m - n) 0
  calc
    _ = ∑ i : Fin m, (f i.val - f (i.val + 1)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [clipUnit_decomp]
      unfold f
      push_cast
      ring_nf
    _ = f 0 - f m := by
      rw [Fin.sum_univ_eq_sum_range (fun n => f n - f (n+1)),Finset.sum_range_sub']
    _ = _ := by
      rw [clipUnit_decomp,sub_mul,max_mul_of_nonneg _ _ (Nat.cast_nonneg _),
        max_mul_of_nonneg _ _ (Nat.cast_nonneg _)]
      simp [f,sub_mul]

/-- Resample a point in a cell by an independent uniform residual. -/
def inCell {m : ℕ} (z : Fin m × ℝ) : ℝ := (z.1.val + z.2) / m

theorem inCell_preserving (m : ℕ) [NeZero m] :
    MeasurePreserving inCell ((uniformGrid m).prod uniform16) uniform16 := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast (NeZero.pos m)
  have hc : Measurable (inCell (m := m)) :=
    (((measurable_of_countable (fun i : Fin m => (i.val:ℝ))).comp
      measurable_fst).add measurable_snd).div_const m
  refine ⟨hc,Measure.ext_of_Iic _ _ ?_⟩
  intro a
  rw [Measure.map_apply hc measurableSet_Iic,Measure.prod_apply (hc measurableSet_Iic),
    uniformGrid,lintegral_smul_measure,smul_eq_mul,lintegral_count,tsum_fintype,uniform16_cdf]
  have he (i : Fin m) : Prod.mk i ⁻¹' inCell ⁻¹' Iic a = Iic (a*m - i.val) := by
    ext y
    change ((i.val:ℝ)+y) / m ≤ a ↔ y ≤ a*m-i.val
    rw [div_le_iff₀ hm]
    constructor <;> intro h <;> linarith
  simp_rw [he,uniform16_cdf]
  rw [← ENNReal.ofReal_sum_of_nonneg (f := fun i : Fin m => clipUnit (a*m-i.val)) (fun i _ => le_max_right _ 0),clipUnit_sum,
    ENNReal.ofReal_mul (show 0 ≤ clipUnit a by exact le_max_right _ _),
    ENNReal.ofReal_natCast, mul_left_comm,ENNReal.inv_mul_cancel (by exact_mod_cast NeZero.ne m) (by finiteness),
    mul_one]

abbrev GridBlock (m : ℕ) := Fin 6 → Fin m
def gridBlockLaw (m : ℕ) : Measure (GridBlock m) := Measure.pi fun _ => uniformGrid m

instance (m : ℕ) [NeZero m] : IsProbabilityMeasure (gridBlockLaw m) := by
  unfold gridBlockLaw
  infer_instance

variable {d m : ℕ}

def sampleBlock (z : GridBlock m × UniformBlock) : UniformBlock :=
  fun i => inCell (z.1 i,z.2 i)

theorem sampleBlock_preserving (m : ℕ) [NeZero m] :
    MeasurePreserving sampleBlock ((gridBlockLaw m).prod blockLaw) blockLaw := by
  have hp := measurePreserving_arrowProdEquivProdArrow (Fin m) ℝ (Fin 6)
    (fun _ => uniformGrid m) (fun _ => uniform16)
  exact (measurePreserving_pi
    (fun _ : Fin 6 => (uniformGrid m).prod uniform16) (fun _ => uniform16)
    (f := fun _ => inCell) (fun _ => inCell_preserving m)).comp (hp.symm _)

def gridMean (i : GridBlock m) : ℝ := (∑ j, (i j).val : ℝ) / m / 6

theorem meanSix_sampleBlock (i : GridBlock m) (u : UniformBlock) :
    meanSix (sampleBlock (i,u)) = gridMean i + (m:ℝ)⁻¹ * meanSix u := by
  unfold meanSix gridMean sampleBlock inCell
  simp only [← Finset.sum_div,Finset.sum_add_distrib]
  ring

abbrev GridDraw (d m : ℕ) := Option (Fin d) → GridBlock m

def gridDrawLaw (d m : ℕ) : Measure (GridDraw d m) := Measure.pi fun _ => gridBlockLaw m

instance (d m : ℕ) [NeZero m] : IsProbabilityMeasure (gridDrawLaw d m) := by
  unfold gridDrawLaw
  infer_instance

/-- A grid is used exactly on the specified axes. Unused cell labels
are independent auxiliary variables and have total mass one. -/
def resample (S : Finset (Option (Fin d))) (z : GridDraw d m × Draw d) : Draw d :=
  fun j => if j ∈ S then sampleBlock (z.1 j,z.2 j) else z.2 j

theorem resample_preserving (S : Finset (Option (Fin d))) (m : ℕ) [NeZero m] :
    MeasurePreserving (resample S) ((gridDrawLaw d m).prod (drawLaw d)) (drawLaw d) := by
  have hp := measurePreserving_arrowProdEquivProdArrow (GridBlock m) UniformBlock (Option (Fin d))
    (fun _ => gridBlockLaw m) (fun _ => blockLaw)
  let f : Option (Fin d) → GridBlock m × UniformBlock → UniformBlock :=
    fun j z => if j ∈ S then sampleBlock z else z.2
  have h (j) : MeasurePreserving (f j) ((gridBlockLaw m).prod blockLaw) blockLaw := by
    by_cases hj : j ∈ S
    · simp only [f,hj,ite_true]
      exact sampleBlock_preserving m
    · simp only [f,hj,ite_false]
      exact measurePreserving_snd
  exact (measurePreserving_pi _ _ h).comp (hp.symm _)

theorem integral_resample (S : Finset (Option (Fin d))) (m : ℕ) [NeZero m]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Draw d → E} (hF : Integrable F (drawLaw d)) :
    (∫ z, F z ∂drawLaw d) =
      ∫ i, ∫ z, F (resample S (i,z)) ∂drawLaw d ∂gridDrawLaw d m := by
  have h := resample_preserving S m
  have hm : AEStronglyMeasurable F (Measure.map (resample S) ((gridDrawLaw d m).prod (drawLaw d))) :=
    h.map_eq.symm ▸ hF.aestronglyMeasurable
  have he := integral_map h.measurable.aemeasurable hm
  rw [h.map_eq] at he
  exact he.trans (integral_prod _ ((h.integrable_comp hF.aestronglyMeasurable).mpr hF))

theorem uniform16_halfOpen : ∀ᵐ u ∂uniform16, u ∈ Ico (0:ℝ) 1 := by
  unfold uniform16
  rw [← Measure.restrict_congr_set Ico_ae_eq_Icc]
  exact ae_restrict_mem measurableSet_Ico

theorem drawLaw_halfOpen (d : ℕ) :
    ∀ᵐ z ∂drawLaw d, ∀ j, ∀ i, z j i ∈ Ico (0:ℝ) 1 := by
  rw [ae_all_iff]
  intro j
  refine (Measure.quasiMeasurePreserving_eval (fun _ : Option (Fin d) => blockLaw) j).ae
    (show ∀ᵐ z ∂blockLaw, ∀ i, z i ∈ Ico (0:ℝ) 1 from ?_)
  rw [ae_all_iff]
  intro i
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin 6 => uniform16) i).ae uniform16_halfOpen

theorem inCell_floor (i : Fin m) {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) :
    ⌊(m:ℝ) * inCell (i,u)⌋₊ = i.val := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast i.pos
  unfold inCell
  rw [mul_div_cancel₀ _ hm.ne',Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) hu.1)]
  exact ⟨le_add_of_nonneg_right hu.1,by linarith [hu.2]⟩

/-- Coarser labels are already fixed by a fine cell. -/
theorem inCell_floor_coarse (a b : ℕ) (i : Fin m) (hab : m = a*b)
    {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) :
    ⌊(a:ℝ) * inCell (i,u)⌋₊ = i.val / b := by
  have hb : 0 < b := Nat.pos_of_ne_zero (by
    intro h
    have : m = 0 := by simp [hab,h]
    exact i.pos.ne' this)
  have he : (a:ℝ) * inCell (i,u) = (m:ℝ) * inCell (i,u) / b := by
    rw [eq_div_iff (by positivity : (b:ℝ) ≠ 0),show (m:ℝ) = a * (b:ℝ) by exact_mod_cast hab]
    ring
  rw [he,Nat.floor_div_natCast,inCell_floor i hu]

theorem residual_identity (S : Finset (Option (Fin d))) {j : Option (Fin d)} (hj : j ∈ S)
    (i : GridDraw d m) (z : Draw d) :
    meanSix (resample S (i,z) j) = gridMean (i j) + (m:ℝ)⁻¹ * meanSix (z j) := by
  simp only [resample,hj,ite_true,meanSix_sampleBlock]

/-- Simultaneous agreement of the rounded variables on every coarser grid. -/
theorem rounded_coordinates (S : Finset (Option (Fin d))) (i : GridDraw d m) :
    ∀ᵐ z ∂drawLaw d, ∀ j ∈ S, ∀ k : Fin 6, ∀ a b : ℕ, m = a*b →
      ⌊(a:ℝ) * resample S (i,z) j k⌋₊ = (i j k).val / b := by
  filter_upwards [drawLaw_halfOpen d] with z hz
  intro j hj k a b hab
  simp only [resample,hj,ite_true,sampleBlock]
  exact inCell_floor_coarse a b (i j k) hab (hz j k)

end HighDimPolya.Quantitative
end
end
