/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.Subdivision
import Mathlib.Tactic

/-! # Conditional sampling in one signed coordinate -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Set Filter MeasureTheory
open scoped Topology Real ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

def orientedUnit (neg : Bool) (x : ℝ) := if neg then 1-x else x

def orientedBlock (neg : Bool) (v : UniformBlock) : UniformBlock :=
  fun j => orientedUnit neg (v j)

lemma orientedUnit_preserving (neg : Bool) :
    MeasurePreserving (orientedUnit neg) uniform16 uniform16 := by
  cases neg
  · exact MeasurePreserving.id _
  have hn : MeasurePreserving (fun x : ℝ => -x) volume volume := by
    refine ⟨measurable_id.neg,?_⟩
    simp
  have h : MeasurePreserving (fun x : ℝ => 1-x) volume volume :=
    (measurePreserving_add_left volume 1).comp hn
  have hr := h.restrict_preimage (s := Icc 0 1) measurableSet_Icc
  rw [preimage_const_sub_Icc,sub_self,sub_zero] at hr
  exact hr

lemma orientedBlock_preserving (neg : Bool) :
    MeasurePreserving (orientedBlock neg) blockLaw blockLaw :=
  measurePreserving_pi (fun _ : Fin 6 => uniform16) (fun _ => uniform16)
    (f := fun _ => orientedUnit neg) (fun _ => orientedUnit_preserving neg)

lemma meanSix_orientedBlock (neg : Bool) (v : UniformBlock) :
    meanSix (orientedBlock neg v) = orientedUnit neg (meanSix v) := by
  cases neg
  · rfl
  · simp [meanSix,orientedBlock,orientedUnit,Finset.sum_sub_distrib]
    ring

variable {d m : ℕ}

def directedCell (i : GridBlock m) (neg : Bool) (x : ℝ) :=
  gridMean i + (m:ℝ)⁻¹ * orientedUnit neg x

lemma meanSix_directedCell (i : GridBlock m) (neg : Bool) (v : UniformBlock) :
    meanSix (sampleBlock (i, orientedBlock neg v)) = directedCell i neg (meanSix v) := by
  rw [meanSix_sampleBlock,meanSix_orientedBlock,directedCell]

lemma directedCell_mem [NeZero m] (i : GridBlock m) (neg : Bool) {x : ℝ} (hx : x ∈ Icc 0 1) :
    directedCell i neg x ∈ Icc 0 1 := by
  have he : x = meanSix (fun _ => x) := by simp [meanSix]
  rw [he, ← meanSix_directedCell]
  apply meanSix_mem
  intro j
  have ho : orientedUnit neg x ∈ Icc 0 1 := by
    cases neg
    · exact hx
    · exact ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  have h : ((i j).val:ℝ) + 1 ≤ m := by exact_mod_cast (i j).isLt
  change (((i j).val:ℝ)+orientedUnit neg x) / m ∈ Icc 0 1
  exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) ho.1) (by positivity),
    (div_le_one (Nat.cast_pos.mpr (NeZero.pos m) : (0:ℝ) < m)).mpr (by linarith [ho.2])⟩

theorem redraw_preserving (j : Option (Fin d)) :
    MeasurePreserving (fun p : Draw d × UniformBlock => Function.update p.1 j p.2)
      ((drawLaw d).prod blockLaw) (drawLaw d) := by
  let f := fun p : Draw d × UniformBlock => Function.update p.1 j p.2
  let F := fun p : Draw d × Draw d => (p.1,p.2 j)
  have hF : MeasurePreserving F ((drawLaw d).prod (drawLaw d)) ((drawLaw d).prod blockLaw) :=
    (MeasurePreserving.id _).prod (measurePreserving_eval (α := fun _ => UniformBlock)
      (fun _ => blockLaw) j)
  let g (k : Option (Fin d)) (v : UniformBlock × UniformBlock) := if k = j then v.2 else v.1
  have hg (k : Option (Fin d)) : MeasurePreserving (g k) (blockLaw.prod blockLaw) blockLaw := by
    by_cases h : k = j
    · simp only [g,h,ite_true]
      exact measurePreserving_snd
    · simp only [g,h,ite_false]
      exact measurePreserving_fst
  have he := measurePreserving_arrowProdEquivProdArrow UniformBlock UniformBlock (Option (Fin d))
    (fun _ => blockLaw) (fun _ => blockLaw)
  have hmap : MeasurePreserving (f ∘ F) ((drawLaw d).prod (drawLaw d)) (drawLaw d) := by
    have hh := (measurePreserving_pi _ _ hg).comp (he.symm _)
    convert hh using 1 <;> try rfl
    ext p k
    by_cases h : k = j
    · subst k
      simp [f,F,g]
      rfl
    · simp [f,F,g,h]
      rfl
  refine ⟨measurable_update',?_⟩
  change Measure.map f _ = _
  rw [← hF.map_eq,Measure.map_map measurable_update' hF.measurable]
  exact hmap.map_eq

/-- An estimate uniform in every frozen coordinate and every cell
passes to the exact original product law. The reflected parameter,
when used, is reflected before taking the six-fold average. -/
theorem integral_draw_of_directedCell (j : Option (Fin d)) (m : ℕ) [NeZero m] (neg : Bool)
    {F : Draw d → ℝ} (hF : Integrable F (drawLaw d)) {M : ℝ}
    (hM : ∀ᵐ z ∂drawLaw d, ∀ i : GridBlock m,
      |∫ v, F (Function.update z j (sampleBlock (i, orientedBlock neg v))) ∂blockLaw| ≤ M) :
    |∫ z, F z ∂drawLaw d| ≤ M := by
  let ν := (gridBlockLaw m).prod blockLaw
  let P := fun q : GridBlock m × UniformBlock => sampleBlock (q.1,orientedBlock neg q.2)
  let R := fun p : Draw d × (GridBlock m × UniformBlock) => Function.update p.1 j (P p.2)
  have hp : MeasurePreserving P ν blockLaw :=
    (sampleBlock_preserving m).comp ((MeasurePreserving.id _).prod (orientedBlock_preserving neg))
  have hr : MeasurePreserving R ((drawLaw d).prod ν) (drawLaw d) :=
    (redraw_preserving j).comp ((MeasurePreserving.id _).prod hp)
  have hm : AEStronglyMeasurable F (Measure.map R ((drawLaw d).prod ν)) := by
    rw [hr.map_eq]
    exact hF.aestronglyMeasurable
  have hi := (hr.integrable_comp hF.aestronglyMeasurable).mpr hF
  change Integrable (fun p => F (R p)) _ at hi
  have he := integral_map hr.measurable.aemeasurable hm
  rw [hr.map_eq] at he
  rw [he, integral_prod _ hi,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := M) ?_).trans (by simp)
  filter_upwards [hi.prod_right_ae,hM] with z hz hM'
  rw [integral_prod _ hz]
  refine (norm_integral_le_of_norm_le_const (C := M) ?_).trans (by simp)
  exact ae_of_all _ (fun i => by rw [Real.norm_eq_abs]; exact hM' i)

end HighDimPolya.Quantitative
