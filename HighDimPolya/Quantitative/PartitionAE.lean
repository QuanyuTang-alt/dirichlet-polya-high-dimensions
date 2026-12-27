/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.SliceTrace
import Mathlib.Tactic

/-! # Almost sure disjoint expansion of all retained entries -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {e : Fin L → Fin d}

variable {Ω : Set (Ambient d)} {ρ : ℝ} {J : PlaneList L} {ξ η : Ambient d} {z : Draw d}

abbrev Slice16 (d L : ℕ) := Σ n, Piece16 L (gridSize d n)

def activePair16 (e : Fin L → Fin d) (ξ η : Ambient d) : Prop :=
  inFrameBox e ξ ∧ inFrameBox e η ∧ 0 < projMass e (ξ-η)

def fullSlice16 (e : Fin L → Fin d) (J : PlaneList L)
    (p : Slice16 d L) (ξ η : Ambient d) (z : Draw d) : Prop :=
  slice16 e J (width d) p.1 p.2 ξ η z

theorem fullSlice_unique {p q : Slice16 d L}
    (hp : fullSlice16 e J p ξ η z) (hq : fullSlice16 e J q ξ η z) : p = q := by
  rcases p with ⟨n,p⟩
  rcases q with ⟨m,q⟩
  obtain rfl : n = m := (selected_unique hp.1 hq.1).1
  exact congrArg (Sigma.mk n) (slice16_unique hp hq)

theorem fullSlice_exists_ae (hL : 0 < L) (he : Function.Injective e)
    (J : PlaneList L) (hw : 0 < width d) :
    ∀ᵐ z ∂drawLaw d, ∀ᵐ p ∂(angularFrequencyMeasure d).prod (angularFrequencyMeasure d),
      activePair16 e p.1 p.2 → ∃ q, fullSlice16 e J q p.1 p.2 z := by
  let P := fun (z : Draw d) (p : Ambient d × Ambient d) =>
    activePair16 e p.1 p.2 → ∃ q, fullSlice16 e J q p.1 p.2 z
  have hm : MeasurableSet {r : Draw d × Ambient d × Ambient d | P r.1 r.2} := by
    unfold P activePair16 inFrameBox
    have h₁ (k) := coordinate_measurable
      (show Measurable (fun r : Draw d × Ambient d × Ambient d => r.2.1) from measurable_snd.fst)
      (e k)
    have h₂ (k) := coordinate_measurable
      (show Measurable (fun r : Draw d × Ambient d × Ambient d => r.2.2) from measurable_snd.snd)
      (e k)
    apply MeasurableSet.imp
    · simp only [ofPred_and,ofPred_forall]
      exact (MeasurableSet.iInter fun k => measurableSet_le (h₁ k).abs measurable_const).inter
        ((MeasurableSet.iInter fun k => measurableSet_le (h₂ k).abs measurable_const).inter
          (measurableSet_lt measurable_const
            (Finset.measurable_fun_sum _ (fun k _ => ((h₁ k).sub (h₂ k)).pow_const 2))))
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun q => slice16_measurable e J (width d) _ q.2
      measurable_fst measurable_snd.fst measurable_snd.snd
  apply (Measure.ae_ae_comm hm).mpr
  filter_upwards with p
  by_cases hp : activePair16 e p.1 p.2
  · filter_upwards [selected_ae hL he J hw hp.1 hp.2.1 hp.2.2] with z hz
    obtain ⟨n,k,i,hi⟩ := hz
    have hh : 0 < dyadicStep (width d) n := by unfold dyadicStep; positivity
    have h : z ∈ atScale16 e J (width d) n p.1 p.2 := ⟨k,i,hi⟩
    obtain ⟨q,hq⟩ := slice16_exists hh
      (show (dyadicStep (width d) n)⁻¹ = (gridSize d n:ℝ) from dyadicStep_inv_nat _ _) h
    exact fun _ => ⟨⟨n,q⟩,hq⟩
  · exact ae_of_all _ fun _ h => (hp h).elim

def residualKernel16 (e : Fin L → Fin d) (Ω : Set (Ambient d))
    (i j : Fin L) (ξ η : Ambient d) : ℂ :=
  if inFrameBox e ξ ∧ inFrameBox e η then
    ((1-Real.exp (-projMass e (ξ-η) / width d^2))^4 : ℝ) * firstKernel16 e Ω i j ξ η
  else 0

lemma residualKernel16_inactive (Ω : Set (Ambient d)) (i j : Fin L)
    (h : ¬activePair16 e ξ η) : residualKernel16 e Ω i j ξ η = 0 := by
  unfold residualKernel16
  split
  next hh =>
    have hu := le_antisymm (not_lt.mp (fun ht => h ⟨hh.1,hh.2,ht⟩)) (projMass_nonneg e (ξ-η))
    simp [hu]
  · rfl

lemma fullSlice_entry (e : Fin L → Fin d) (J : PlaneList L)
    (p : Slice16 d L) (Ω : Set (Ambient d)) (ξ η : Ambient d) (z : Draw d) (i j : Fin L) :
    sliceEntry16 e J (width d) p.1 p.2 Ω ξ η z i j =
      if fullSlice16 e J p ξ η z then residualKernel16 e Ω i j ξ η else 0 := by
  by_cases h : fullSlice16 e J p ξ η z
  · have ha : z ∈ atScale16 e J (width d) p.1 ξ η := ⟨_,_,h.1⟩
    rw [ite_eq_left h,residualKernel16,ite_eq_left ⟨h.1.1,h.1.2.1⟩]
    unfold fullSlice16 at h
    rw [sliceEntry16,ite_eq_left h,pickedEntry,Set.indicator_of_mem ha]
    rfl
  rw [ite_eq_right h]
  unfold fullSlice16 at h
  rw [sliceEntry16,ite_eq_right h]

/-- Simultaneous summation for the entries, their norms and their squares. -/
theorem fullSlice_hasSum {G : Type*} [AddCommMonoid G] [TopologicalSpace G]
    [ContinuousAdd G] (f : ℂ → G) (hf : f 0 = 0)
    (hp : activePair16 e ξ η → ∃ q, fullSlice16 e J q ξ η z)
    (Ω : Set (Ambient d)) (i j : Fin L) :
    HasSum (fun p : Slice16 d L => f (sliceEntry16 e J (width d) p.1 p.2 Ω ξ η z i j))
      (f (residualKernel16 e Ω i j ξ η)) := by
  simp_rw [fullSlice_entry]
  by_cases h : activePair16 e ξ η
  · obtain ⟨q,hq⟩ := hp h
    have hz (p : Slice16 d L) (hne : p ≠ q) :
        f (if fullSlice16 e J p ξ η z then residualKernel16 e Ω i j ξ η else 0) = 0 := by
      rw [ite_eq_right (fun h => hne (fullSlice_unique h hq)),hf]
    simpa only [ite_eq_left hq] using hasSum_single q hz
  simp [residualKernel16_inactive Ω i j h,hf]

end HighDimPolya.Quantitative
end
end
