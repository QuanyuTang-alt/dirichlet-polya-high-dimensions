/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.GridSquares
import Mathlib.Tactic

/-! # The disjoint pieces of the retained kernel -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {e : Fin L → Fin d}

variable {ρ : ℝ} {n m : ℕ} {ξ η : Ambient d} {J : PlaneList L} {z : Draw d}

abbrev Piece16 (L m : ℕ) := Fin L × Fin 16 × Square16 L m × Square16 L m

def slice16 (e : Fin L → Fin d) (J : PlaneList L) (ρ : ℝ) (n : ℕ)
    (p : Piece16 L m) (ξ η : Ambient d) (z : Draw d) : Prop :=
  selected e J ρ n p.1 p.2.1 ξ η z ∧
    inSquare16 e p.1 (J.axis p.1 p.2.1) (dyadicStep ρ n) p.2.2.1 ξ ∧
    inSquare16 e p.1 (J.axis p.1 p.2.1) (dyadicStep ρ n) p.2.2.2 η

theorem slice16_unique {p q : Piece16 L m}
    (hp : slice16 e J ρ n p ξ η z) (hq : slice16 e J ρ n q ξ η z) : p = q := by
  rcases p with ⟨k,i,a,b⟩
  rcases q with ⟨l,r,c,f⟩
  obtain ⟨_,rfl,rfl⟩ := selected_unique hp.1 hq.1
  obtain rfl := inSquare16_unique hp.2.1 hq.2.1
  obtain rfl := inSquare16_unique hp.2.2 hq.2.2
  rfl

theorem slice16_exists (hh : 0 < dyadicStep ρ n) (hm : (dyadicStep ρ n)⁻¹ = (m:ℝ))
    (hz : z ∈ atScale16 e J ρ n ξ η) : ∃ p : Piece16 L m, slice16 e J ρ n p ξ η z := by
  obtain ⟨k,i,hi⟩ := hz
  obtain ⟨a,ha⟩ := inSquare16_exists hh hm hi.1 k (J.axis k i)
  obtain ⟨b,hb⟩ := inSquare16_exists hh hm hi.2.1 k (J.axis k i)
  exact ⟨(k,i,a,b),hi,ha,hb⟩

theorem slice16_measurable (e : Fin L → Fin d) (J : PlaneList L) (ρ : ℝ) (n : ℕ)
    (p : Piece16 L m) {X : Type} [MeasurableSpace X] {z : X → Draw d}
    {ξ η : X → Ambient d} (hz : Measurable z) (hx : Measurable ξ) (hy : Measurable η) :
    MeasurableSet {t | slice16 e J ρ n p (ξ t) (η t) (z t)} := by
  have hu {w : X → Ambient d} (hw : Measurable w) (i) (a : Cell16 L m) :
      MeasurableSet {t | belongs16 (dyadicStep ρ n) a (w t (e i))} :=
    measurableSet_eq_fun ((((measurable_const.add
      (coordinate_measurable hw (e i))).mul_const 16).div_const _).nat_floor) measurable_const
  unfold slice16 inSquare16
  simp only [ofPred_and]
  exact (selected_measurable e J ρ n p.1 p.2.1 hz hx hy).inter
    (((hu hx _ _).inter (hu hx _ _)).inter ((hu hy _ _).inter (hu hy _ _)))

theorem slice16_conditioning (e : Fin L → Fin d) (J : PlaneList L)
    (i : GridDraw d (gridSize d n)) :
    ∀ᵐ z ∂drawLaw d, ∀ (p : Piece16 L (gridSize d n)) (ξ η : Ambient d),
      slice16 e J (width d) n p ξ η (resample (frameCoordinates e) (i,z)) ↔
      slice16 e J (width d) n p ξ η (coarseDraw i) := by
  filter_upwards [selected_coarse e J i] with z hz
  intro p ξ η
  exact and_congr (hz _ _ _ _) Iff.rfl

def sliceEntry16 (e : Fin L → Fin d) (J : PlaneList L) (ρ : ℝ) (n : ℕ)
    (p : Piece16 L m) (Ω : Set (Ambient d)) (ξ η : Ambient d) (z : Draw d) (i j : Fin L) : ℂ :=
  if slice16 e J ρ n p ξ η z then pickedEntry e J ρ n Ω ξ η z i j else 0

theorem sliceEntry16_cut (e : Fin L → Fin d) (J : PlaneList L)
    (hh : 0 < dyadicStep ρ n) (p : Piece16 L m) (Ω : Set (Ambient d))
    (ξ η : Ambient d) (z : Draw d) (i j : Fin L) :
    (squareCut16 e p.1 (J.axis p.1 p.2.1) (dyadicStep ρ n) p.2.2.1 ξ:ℂ) *
      sliceEntry16 e J ρ n p Ω ξ η z i j *
      (squareCut16 e p.1 (J.axis p.1 p.2.1) (dyadicStep ρ n) p.2.2.2 η:ℂ) =
    sliceEntry16 e J ρ n p Ω ξ η z i j := by
  unfold sliceEntry16
  split
  next h => rw [squareCut16_one hh h.1.1 h.2.1,squareCut16_one hh h.1.2.1 h.2.2]; simp
  · simp

theorem sliceEntry16_sum {G : Type} [AddCommMonoid G] (f : ℂ → G) (hf : f 0 = 0)
    (e : Fin L → Fin d) (J : PlaneList L)
    (hh : 0 < dyadicStep ρ n) (hm : (dyadicStep ρ n)⁻¹ = (m:ℝ)) (Ω : Set (Ambient d))
    (ξ η : Ambient d) (z : Draw d) (i j : Fin L) :
    ∑ p : Piece16 L m, f (sliceEntry16 e J ρ n p Ω ξ η z i j) =
      f (pickedEntry e J ρ n Ω ξ η z i j) := by
  by_cases hz : z ∈ atScale16 e J ρ n ξ η
  · obtain ⟨p,hp⟩ := slice16_exists hh hm hz
    rw [Finset.sum_eq_single p]
    · simp only [sliceEntry16,hp,ite_true]
    · intro q _ hq
      have hu : ¬slice16 e J ρ n q ξ η z := fun h => hq (slice16_unique h hp)
      simp [sliceEntry16,hu,hf]
    · simp
  · simp [sliceEntry16,pickedEntry,hz,hf]

/-- The selected pieces are disjoint, hence their squared matrix norms add exactly. -/
theorem sliceEnergy16_sum (e : Fin L → Fin d) (J : PlaneList L)
    (hh : 0 < dyadicStep ρ n) (hm : (dyadicStep ρ n)⁻¹ = (m:ℝ)) (Ω : Set (Ambient d))
    (ξ η : Ambient d) (z : Draw d) :
    (∑ p : Piece16 L m, ∑ i, ∑ j, ‖sliceEntry16 e J ρ n p Ω ξ η z i j‖^2) =
      pickedEnergy e J ρ n Ω ξ η z := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ =>
    sliceEntry16_sum (fun x => ‖x‖^2) (by simp) e J hh hm Ω ξ η z i j

theorem pieces16 (hd : 16 ≤ d) (hL : 0 < L) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    (he : Function.Injective e) (hframe : radialWeylDensity d *
      (∫ v, ‖domainFourierIndicator Ω v‖^2 * frameWeight e v ∂angularFrequencyMeasure d) ≤
        5 * (L:ℝ) / d * quantumHeatScale Ω)
    (J : PlaneList L) (hρ : 0 < ρ) (hm : (dyadicStep ρ n)⁻¹ = (m:ℝ)) :
    (∫⁻ v, ∫⁻ ξ, ∫⁻ z, ENNReal.ofReal
      (∑ p : Piece16 L m, ∑ i, ∑ j, ‖sliceEntry16 e J ρ n p Ω ξ (ξ-v) z i j‖^2)
      ∂drawLaw d ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d) ≤
      ENNReal.ofReal ((planeLoss L * ((1:ℝ)/2)^(16*n)) *
        (rotationEnergyConstant16 * scale d ^ 22 * (L:ℝ)^2 / d * quantumHeatScale Ω)) := by
  simp_rw [sliceEnergy16_sum e J (by unfold dyadicStep; positivity : 0 < dyadicStep ρ n) hm]
  exact pickedEnergy_bound hd hL hs hp hf he hframe J hρ n

/-- Recover the full retained entry on the frame box. -/
theorem pickedEntry_sum_ae (hL : 0 < L) (he : Function.Injective e)
    (J : PlaneList L) (hρ : 0 < ρ) (Ω : Set (Ambient d))
    (hx : inFrameBox e ξ) (hy : inFrameBox e η) :
    ∀ᵐ z ∂drawLaw d, ∀ i j, HasSum (fun n => pickedEntry e J ρ n Ω ξ η z i j)
      (((1-Real.exp (-projMass e (ξ-η) / ρ^2))^4 : ℝ) *
        rotationKernel16 e Ω (some (firstSlot16 d i)) (some (firstSlot16 d j)) ξ η) := by
  by_cases hp : 0 < projMass e (ξ-η)
  · filter_upwards [selected_ae hL he J hρ hx hy hp] with z hz
    obtain ⟨n,k,b,hb⟩ := hz
    intro i j
    have hs : z ∈ atScale16 e J ρ n ξ η := ⟨k,b,hb⟩
    have h0 (m : ℕ) (hm : m ≠ n) : pickedEntry e J ρ m Ω ξ η z i j = 0 := by
      apply Set.indicator_of_notMem
      rintro ⟨l,a,ha⟩
      exact hm (selected_unique ha hb).1
    simpa only [pickedEntry,Set.indicator_of_mem hs] using hasSum_single n h0
  · have h0 := le_antisymm (not_lt.mp hp) (projMass_nonneg e (ξ-η))
    filter_upwards with z i j
    simp [pickedEntry,h0]

end HighDimPolya.Quantitative
end
end
