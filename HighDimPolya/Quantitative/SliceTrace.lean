/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.SliceOperator
public import HighDimPolya.Quantitative.ScaleBudget
import Mathlib.Tactic

/-! # Expected Hilbert–Schmidt energy of the localized operators -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {e : Fin L → Fin d}

variable {Ω : Set (Ambient d)}
open scoped InnerProductSpace

private lemma triple_cost16 (f : Draw d → Ambient d → Ambient d → ℝ≥0∞)
    (hm : Measurable (fun p : Draw d × Ambient d × Ambient d => f p.1 p.2.1 p.2.2)) :
    (∫⁻ z, ∫⁻ ξ, ∫⁻ η, f z ξ η ∂angularFrequencyMeasure d
      ∂angularFrequencyMeasure d ∂drawLaw d) =
    (∫⁻ v, ∫⁻ ξ, ∫⁻ z, f z ξ (ξ-v) ∂drawLaw d
      ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d) := by
  let μ := angularFrequencyMeasure d
  have h : Measurable (fun p : (Draw d × Ambient d) × Ambient d => f p.1.1 p.1.2 p.2) :=
    hm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have h₁ : Measurable (fun p : Draw d × Ambient d => ∫⁻ η, f p.1 p.2 η ∂μ) :=
    h.lintegral_prod_right
  have h₂ (ξ : Ambient d) : Measurable (fun p : Draw d × Ambient d => f p.1 ξ p.2) :=
    hm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have h₃ : Measurable (fun p : Ambient d × Ambient d => ∫⁻ z, f z p.2 (p.2-p.1) ∂drawLaw d) := by
    apply Measurable.lintegral_prod_right
    exact hm.comp (measurable_snd.prodMk
      (measurable_fst.snd.prodMk (measurable_fst.snd.sub measurable_fst.fst)))
  let : μ.IsNegInvariant := by
    constructor
    change Measure.map Neg.neg μ = _
    unfold μ angularFrequencyMeasure
    rw [Measure.map_smul _ measurable_neg.aemeasurable,Measure.map_neg_eq_self]
  rw [lintegral_lintegral_swap (f := fun z ξ => ∫⁻ η, f z ξ η ∂μ) h₁.aemeasurable,
    lintegral_lintegral_swap (f := fun v ξ => ∫⁻ z, f z ξ (ξ-v) ∂drawLaw d) h₃.aemeasurable]
  refine lintegral_congr fun ξ => ?_
  rw [lintegral_lintegral_swap (f := fun z η => f z ξ η) (h₂ ξ).aemeasurable]
  exact (lintegral_sub_left_eq_self (μ := μ) (fun η => ∫⁻ z, f z ξ η ∂drawLaw d) ξ).symm

private lemma sum3_integral16 {α β : Type} [Fintype α] [MeasurableSpace β]
    (μ : Measure β) {f : α → β → ℝ≥0∞}
    (h : ∀ i, Measurable (f i)) :
    (∑ i, ∫⁻ x, f i x ∂μ) = ∫⁻ x, ∑ i, f i x ∂μ :=
  (lintegral_finsetSum _ (fun i _ => h i)).symm

private lemma sum3_double16 {α : Type} [Fintype α]
    (f : α → Ambient d → Ambient d → ℝ≥0∞)
    (hf : ∀ i, Measurable (Function.uncurry (f i))) :
    (∑ i, ∫⁻ ξ, ∫⁻ η, f i ξ η ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d) =
    ∫⁻ ξ, ∫⁻ η, ∑ i, f i ξ η ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d := by
  rw [sum3_integral16 _ (f := fun i ξ => ∫⁻ η, f i ξ η ∂angularFrequencyMeasure d)
    (fun i => (hf i).lintegral_prod_right)]
  exact lintegral_congr fun ξ => sum3_integral16 _ (f := fun i => f i ξ)
    fun i => (hf i).comp measurable_prodMk_left

abbrev RowPiece16 (d L n : ℕ) := Piece16 L (gridSize d n) × Fin L × Fin L

def sliceEnergyOp16 (T : KernelFamily16 e Ω) (J : PlaneList L) (n : ℕ)
    (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (z : Draw d)
    {ι : Fin L → Type*} [∀ j, Countable (ι j)]
    (b : ∀ j, HilbertBasis (ι j) ℂ (Lp ℂ 2 (rowMeasure16 e j))) : ℝ≥0∞ :=
  ∑ p : RowPiece16 d L n,
    hilbertSchmidtEnergy (sliceKernel16 T J (width d) n p.1 hs hf z p.2.1 p.2.2).op (b p.2.2)

/-- The operator estimate respects both the restriction of the input and
the restriction of the output to the active multiplier supports. -/
theorem sliceEnergyOp16_bound (T : KernelFamily16 e Ω) (J : PlaneList L) (n : ℕ)
    (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) {ι : Fin L → Type*} [∀ j, Countable (ι j)]
    (b : ∀ j, HilbertBasis (ι j) ℂ (Lp ℂ 2 (rowMeasure16 e j))) :
    (∫⁻ z, sliceEnergyOp16 T J n hs hf z b ∂drawLaw d) ≤ scaleEnergy16 e J Ω n := by
  let g := fun (p : RowPiece16 d L n) z ξ η =>
    ENNReal.ofReal (‖sliceEntry16 e J (width d) n p.1 Ω ξ η z p.2.1 p.2.2‖^2)
  let f := fun z ξ η => ∑ p, g p z ξ η
  have hm : Measurable (fun r : Draw d × Ambient d × Ambient d => f r.1 r.2.1 r.2.2) :=
    Finset.measurable_fun_sum _ fun p _ =>
      ((sliceEntry16_measurable e J (width d) n p.1 hs hf p.2.1 p.2.2
        measurable_fst measurable_snd.fst measurable_snd.snd).norm.pow_const 2).ennreal_ofReal
  have eq : scaleEnergy16 e J Ω n =
      ∫⁻ v, ∫⁻ ξ, ∫⁻ z, f z ξ (ξ-v) ∂drawLaw d
        ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d := by
    unfold scaleEnergy16 f g
    simp only [
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    simp only [RowPiece16,Fintype.sum_prod_type]
  rw [eq,← triple_cost16 f hm]
  apply lintegral_mono
  intro z
  have hg (p) : Measurable (Function.uncurry (g p z)) :=
    ((sliceEntry16_measurable e J (width d) n p.1 hs hf p.2.1 p.2.2
      measurable_const measurable_fst measurable_snd).norm.pow_const 2).ennreal_ofReal
  refine le_trans ?_ (sum3_double16 (fun p => g p z) hg).le
  refine Finset.sum_le_sum fun p _ => ?_
  rw [IntegralKernel16.energy]
  apply lintegral_mono' Measure.restrict_le_self
  intro ξ
  exact setLIntegral_le_lintegral _ _

end HighDimPolya.Quantitative
end
end
