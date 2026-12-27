/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.MaskedKernel
public import HighDimPolya.Quantitative.RotationKernel
import Mathlib.Tactic

/-! # The integral operators of the selected kernel pieces -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {e : Fin L → Fin d}

open scoped InnerProductSpace ComplexConjugate

variable {Ω : Set (Ambient d)}

abbrev firstRow16 (d : ℕ) (i : Fin L) : AllRows16 d L := some (firstSlot16 d i)

abbrev rowMeasure16 (e : Fin L → Fin d) (i : Fin L) :=
  (angularFrequencyMeasure d).restrict (retainedRow16 e (firstRow16 d i))

def firstKernel16 (e : Fin L → Fin d) (Ω : Set (Ambient d)) (i j : Fin L) :=
  rotationKernel16 e Ω (firstRow16 d i) (firstRow16 d j)

lemma sliceEntry16_le {m : ℕ} (e : Fin L → Fin d) (J : PlaneList L)
    (ρ : ℝ) (n : ℕ) (p : Piece16 L m) (Ω : Set (Ambient d))
    (ξ η : Ambient d) (z : Draw d) (i j : Fin L) :
    ‖sliceEntry16 e J ρ n p Ω ξ η z i j‖ ≤ ‖firstKernel16 e Ω i j ξ η‖ := by
  by_cases ha : slice16 e J ρ n p ξ η z
  · have ha' : z ∈ atScale16 e J ρ n ξ η := ⟨_,_,ha.1⟩
    rw [sliceEntry16,ite_eq_left ha,pickedEntry,Set.indicator_of_mem ha',norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_pow]
    have hm := projMass_nonneg e (ξ-η)
    have h : Real.exp (-projMass e (ξ-η)/ρ^2) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (by constructor <;> linarith [Real.exp_pos (-projMass e (ξ-η)/ρ^2)]))
  simp [sliceEntry16,ha]

theorem sliceEntry16_measurable {m : ℕ} (e : Fin L → Fin d) (J : PlaneList L)
    (ρ : ℝ) (n : ℕ) (p : Piece16 L m) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (i j : Fin L) {X : Type} [MeasurableSpace X] {z : X → Draw d}
    {ξ η : X → Ambient d} (hz : Measurable z) (hx : Measurable ξ) (hy : Measurable η) :
    Measurable fun a => sliceEntry16 e J ρ n p Ω (ξ a) (η a) (z a) i j := by
  have h₁ := slice16_measurable e J ρ n p hz hx hy
  have h₂ : Measurable (fun a => projMass e (ξ a - η a)) :=
    Finset.measurable_fun_sum _ (fun l _ => (coordinate_measurable (hx.sub hy) (e l)).pow_const 2)
  have h₃ := (rotationKernel16_continuous e hs hf (firstRow16 d i) (firstRow16 d j)).measurable.comp
    (hx.prodMk hy)
  have h₄ : Measurable (fun a =>
      (((1-Real.exp (-projMass e (ξ a-η a) / ρ^2))^4 : ℝ):ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_const.sub (h₂.neg.div_const _).exp).pow_const 4)
  convert (Measurable.indicator (h₄.mul h₃) h₁) using 1
  funext a
  by_cases h : slice16 e J ρ n p (ξ a) (η a) (z a)
  · have hu : z a ∈ atScale16 e J ρ n (ξ a) (η a) := ⟨_,_,h.1⟩
    rw [sliceEntry16,ite_eq_left h,pickedEntry,Set.indicator_of_mem hu,Set.indicator_of_mem (show a ∈ {t | slice16 e J ρ n p (ξ t) (η t) (z t)} from h)]
    rfl
  simp [h,sliceEntry16]

def KernelFamily16 (e : Fin L → Fin d) (Ω : Set (Ambient d)) :=
  ∀ i j : Fin L, IntegralKernel16 (rowMeasure16 e i) (rowMeasure16 e j) (firstKernel16 e Ω i j)

theorem exists_kernelFamily16 [IsFiniteMeasure (volume.restrict Ω)]
    (hd : 16 ≤ d) (hL : 0 < L) (hs : MeasurableSet Ω) (hp : 0 < volume Ω)
    (hf : volume Ω < ⊤) (he : Function.Injective e) (hframe : radialWeylDensity d *
      (∫ v, ‖domainFourierIndicator Ω v‖^2 * frameWeight e v ∂angularFrequencyMeasure d) ≤
        5 * (L:ℝ) / d * quantumHeatScale Ω) :
    Nonempty (KernelFamily16 e Ω) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let A := retainedRow16 e
  have hd' : 0 < d := by omega
  let T := envelopeData16 hd' e
  have hex (j : AllRows16 d L) := exists_hilbertBasis ℂ (PhysicalShiftBlockSpace A j)
  choose κ b _ using hex
  let : ∀ j, Countable (κ j) := fun j => hilbertBasis_countable_of_separable (b j)
  have hbound := restrictedD16_first_energy hd' e hs hd hL hp hf he hframe b
  have hfin := ENNReal.sum_lt_top.mp (hbound.trans_lt ENNReal.ofReal_lt_top)
  constructor
  intro i j
  refine ⟨T.differenceRow Ω A (firstRow16 d i) (firstRow16 d j),?_,
    rotationKernel16_coe hd' e hs _ _⟩
  exact kernel_memLp_of_hilbertSchmidtEnergy_lt_top _ _ (b (firstRow16 d j)) _
    (T.differenceRow_continuous Ω A (rotationSystem16_continuous e) _ _).aestronglyMeasurable
    (T.difference_entry_coe Ω A hs _ _)
    (ENNReal.sum_lt_top.mp (hfin i (Finset.mem_univ _)) _ (Finset.mem_univ _))

def sliceKernel16 (T : KernelFamily16 e Ω) (J : PlaneList L)
    (ρ : ℝ) (n : ℕ) {m : ℕ} (p : Piece16 L m) (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (z : Draw d) (i j : Fin L) :
    IntegralKernel16 (rowMeasure16 e i) (rowMeasure16 e j)
      (fun ξ η => sliceEntry16 e J ρ n p Ω ξ η z i j) := by
  apply Classical.choice
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (rowMeasure16 e j))
  let : Countable ι := hilbertBasis_countable_of_separable b
  exact ((T i j).restrict_entries b
    (sliceEntry16_measurable e J ρ n p hs hf i j measurable_const measurable_fst measurable_snd)
    (fun ξ η => sliceEntry16_le e J ρ n p Ω ξ η z i j))

end HighDimPolya.Quantitative
end
end
