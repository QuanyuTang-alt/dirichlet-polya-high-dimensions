/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.TurnProduct

/-! # Exact kernel of the telescoped rotation block -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {Ω : Set (Ambient d)}
open scoped ComplexConjugate SchwartzMap

local notation "F₂" => Lp ℂ 2 (angularFrequencyMeasure d)
local notation "ν₂" => Measure.prod (angularFrequencyMeasure d) (angularFrequencyMeasure d)


def BlockRep16 (r : SignedPositionData d) (g f : F₂) (T : F₂ →L[ℂ] F₂)
    (m : Ambient d × Ambient d → ℂ) : Prop :=
  ∀ u v : F₂, Integrable (fun p => m p * pairKernel16 r g f u v p) ν₂ ∧
    ⟪v,T u⟫_ℂ = ∫ p, m p * pairKernel16 r g f u v p ∂ν₂

variable {r : SignedPositionData d} {g f : Lp ℂ 2 (angularFrequencyMeasure d)} {T U : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d)}
  {m m' : Ambient d × Ambient d → ℂ}

lemma BlockRep16.add (h : BlockRep16 r g f T m) (h' : BlockRep16 r g f U m') :
    BlockRep16 r g f (T+U) (fun p => m p + m' p) := by
  intro u v
  obtain ⟨hi,ht⟩ := h u v
  obtain ⟨hj,hu⟩ := h' u v
  simp_rw [add_mul]
  exact ⟨hi.add hj,by rw [add_apply,inner_add_right,ht,hu,integral_add hi hj]⟩

lemma BlockRep16.sub (h : BlockRep16 r g f T m) (h' : BlockRep16 r g f U m') :
    BlockRep16 r g f (T-U) (fun p => m p - m' p) := by
  intro u v
  obtain ⟨hi,ht⟩ := h u v
  obtain ⟨hj,hu⟩ := h' u v
  simp_rw [sub_mul]
  exact ⟨hi.sub hj,by rw [sub_apply,inner_sub_right,ht,hu,integral_sub hi hj]⟩

lemma BlockRep16.sum {ι : Type} [Fintype ι] {S : ι → F₂ →L[ℂ] F₂}
    {b : ι → Ambient d × Ambient d → ℂ} (h : ∀ i, BlockRep16 r g f (S i) (b i)) :
    BlockRep16 r g f (∑ i, S i) (fun p => ∑ i, b i p) := by
  intro u v
  have hi := fun i (_ : i ∈ Finset.univ) => (h i u v).1
  simp_rw [Finset.sum_mul]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [sum_apply,inner_sum,integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun i _ => (h i u v).2

lemma BlockRep16.congr (h : BlockRep16 r g f T m) (he : ∀ p, m p = m' p) :
    BlockRep16 r g f T m' := funext he ▸ h

lemma BlockRep16.unique (h : BlockRep16 r g f T m) (h' : BlockRep16 r g f U m) : T = U := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  exact fun v => (h u v).2.trans (h' u v).2.symm

lemma BlockRep16.masked (r : SignedPositionData d) (g f : F₂) (A B : EndpointUnitMask d) :
    BlockRep16 r g f (r.fourierProduct (A.conjugate.multiplier g) (B.multiplier f))
      (fun p => A.weight p.1 * B.weight p.2) := by
  intro u v
  have h := pairKernel16_masked r A B g f u v
  refine ⟨(pairKernel16_integrable _ _ _ _ _).congr h,?_⟩
  rw [r.fourierProduct_double_kernel]
  exact integral_congr_ae h

lemma BlockRep16.commutator (r : SignedPositionData d) (g f : F₂) (A B M : EndpointUnitMask d) :
    BlockRep16 r g f (weightedCommutator16 r M (A.conjugate.multiplier g) (B.multiplier f))
      (fun p => (M.weight p.1 - M.weight p.2) * (A.weight p.1 * B.weight p.2)) := by
  intro u v
  have hk := pairKernel16_masked r A B g f u v
  have hm : Measurable (fun p : Ambient d × Ambient d => M.weight p.1 - M.weight p.2) :=
    (M.measurable_weight.comp measurable_fst).sub (M.measurable_weight.comp measurable_snd)
  have hb : ∀ᵐ p : Ambient d × Ambient d ∂ν₂, ‖M.weight p.1 - M.weight p.2‖ ≤ 2 :=
    ae_of_all _ fun p => (norm_sub_le _ _).trans (by linarith [M.norm_le_one p.1,M.norm_le_one p.2])
  simp only [mul_assoc (_ - _) (_ * _) (pairKernel16 _ _ _ _ _ _)]
  refine ⟨?_,?_⟩
  · exact ((pairKernel16_integrable _ _ _ _ _).congr hk).bdd_mul hm.aestronglyMeasurable hb
  · rw [weightedCommutator16_inner]
    apply integral_congr_ae
    filter_upwards [hk] with p hp
    rw [hp]

variable {L : ℕ}
local notation "Rι" => Option (RotationIndex16 d L)

def pieceBlock16 (r : SignedPositionData d) (a : Fin L → Fin d) (n : ℕ)
    (j : RotationIndex16 d L) (i k : Rι) (g f : F₂) (sine : Bool) (b c : Rι) :=
  weightedCommutator16 r (turnMask16 a j sine)
    ((tailMask16 a n (j.val+1) i b).conjugate.multiplier g)
    ((tailMask16 a n j.val k c).multiplier f)

def turnBlock16 (r : SignedPositionData d) (a : Fin L → Fin d) (n : ℕ)
    (j : RotationIndex16 d L) (i k : Rι) (g f : F₂) :=
  pieceBlock16 r a n j i k g f false none none -
    pieceBlock16 r a n j i k g f true none (some j) +
    pieceBlock16 r a n j i k g f true (some j) none +
    pieceBlock16 r a n j i k g f false (some j) (some j)

def defectBlock16 (r : SignedPositionData d) (a : Fin L → Fin d)
    (i k : Rι) (g f : F₂) :=
  (∑ j : Rι, r.fourierProduct
    ((tailMask16 a (L+2*d) 0 i j).conjugate.multiplier g)
    ((tailMask16 a (L+2*d) 0 k j).multiplier f)) -
  if i = k then r.fourierProduct g f else 0

lemma pieceBlock16_rep (r : SignedPositionData d) (a : Fin L → Fin d) (n : ℕ)
    (j : RotationIndex16 d L) (i k : Rι) (g f : F₂) (sine : Bool) (b c : Rι) :
    BlockRep16 r g f (pieceBlock16 r a n j i k g f sine b c)
      (fun p => ((rotationPlan16 a p.1).piece16 (rotationPlan16 a p.2) n j i k sine b c:ℂ)) := by
  simp_rw [piece16_factor a n j i k sine b c]
  exact BlockRep16.commutator _ _ _ _ _ _

lemma turnBlock16_rep (r : SignedPositionData d) (a : Fin L → Fin d) (n : ℕ)
    (j : RotationIndex16 d L) (i k : Rι) (g f : F₂) :
    BlockRep16 r g f (turnBlock16 r a n j i k g f)
      (fun p => ((rotationPlan16 a p.1).turn16 (rotationPlan16 a p.2) n j i k:ℂ)) := by
  have h := pieceBlock16_rep r a n j i k g f
  simp only [RotationPlan.turn16,Complex.ofReal_add,Complex.ofReal_sub]
  exact (((h false none none).sub (h true none (some j))).add (h true (some j) none)).add
    (h false (some j) (some j))

lemma diagonal16_rep (r : SignedPositionData d) (i k : Rι) (g f : F₂) :
    BlockRep16 r g f (if i = k then r.fourierProduct g f else 0)
      (fun _ => if i = k then 1 else 0) := by
  intro u v
  by_cases h : i = k
  · simp only [h,ite_true,one_mul]
    exact ⟨pairKernel16_integrable _ _ _ _ _,r.fourierProduct_double_kernel _ _ _ _⟩
  · simp [h]

theorem defectBlock16_rep (r : SignedPositionData d) (a : Fin L → Fin d)
    (i k : Rι) (g f : F₂) :
    BlockRep16 r g f (defectBlock16 r a i k g f)
      (fun p => ((rotationPlan16 a p.1).defect16 (rotationPlan16 a p.2) (L+2*d) i k:ℂ)) := by
  have h := BlockRep16.sum (fun j => BlockRep16.masked r g f
    (tailMask16 a (L+2*d) 0 i j) (tailMask16 a (L+2*d) 0 k j))
  apply (h.sub (diagonal16_rep r i k g f)).congr
  intro p
  simp only [RotationPlan.defect16,Matrix.sub_apply,Matrix.one_apply,tailMask16,RotationPlan.tail16,
    show ∀ t : RotationPlan (L+2*d), t.product 0 = 1 from fun _ => rfl,
    Matrix.transpose_one,Matrix.mul_one]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,
    Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_mul,apply_ite Complex.ofReal,
    Complex.ofReal_one,Complex.ofReal_zero]

theorem defectBlock16_sum (r : SignedPositionData d) (a : Fin L → Fin d)
    (i k : Rι) (g f : F₂) {n : ℕ} (hn : n ≤ L+2*d)
    (h : ∀ p q : RotationPlan (L+2*d), p.defect16 q (L+2*d) i k = p.defect16 q n i k) :
    defectBlock16 r a i k g f =
      ∑ j : Fin n, turnBlock16 r a n (Fin.castLE hn j) i k g f := by
  apply (defectBlock16_rep r a i k g f).unique
  apply (BlockRep16.sum (fun j => turnBlock16_rep r a n (Fin.castLE hn j) i k g f)).congr
  intro p
  rw [h,RotationPlan.defect16_sum _ _ hn,Complex.ofReal_sum]

end HighDimPolya.Quantitative
end
end
