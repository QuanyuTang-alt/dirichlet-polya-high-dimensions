/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.TurnRestriction

/-! # Mass bounds for the actual endpoints of the rotation blocks -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {Ω : Set (Ambient d)}
open scoped ComplexConjugate SchwartzMap

open ContinuousLinearMap

variable {L : ℕ} {a : Fin L → Fin d}

def headRows16 (d L : ℕ) : Finset (AllRows16 d L) :=
  Finset.univ.image (fun j : Fin L => some (firstSlot16 d j))

lemma headRows16_card (d L : ℕ) : (headRows16 d L).card ≤ L :=
  Finset.card_image_le.trans (by simp)

lemma headRows16_iff (i : AllRows16 d L) : i ∈ headRows16 d L ↔
    ∃ j : RotationIndex16 d L, i = some j ∧ j.val < L := by
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨firstSlot16 d j,rfl,j.isLt⟩
  · rintro ⟨j,rfl,hj⟩
    exact Finset.mem_image.mpr ⟨⟨j.val,hj⟩,Finset.mem_univ _,rfl⟩

def rowCost16 (i : AllRows16 d L) : ℝ := if i = none ∨ i ∈ headRows16 d L then 1 else d

lemma rowCost16_nonneg (i : AllRows16 d L) : 0 ≤ rowCost16 i := by unfold rowCost16;split <;> positivity

lemma rowCost16_le (hd : 0 < d) (i : AllRows16 d L) : rowCost16 i ≤ d := by
  unfold rowCost16
  split
  · exact_mod_cast hd
  · exact le_rfl

lemma rowCost16_head {i : AllRows16 d L} (hi : i ∈ headRows16 d L) : rowCost16 i = 1 :=
  ite_eq_left (Or.inr hi)

lemma retainedRow16_bad (a : Fin L → Fin d) {i : AllRows16 d L} (hi : i ∉ headRows16 d L) :
    retainedRow16 a i ⊆ bad16 a := by
  intro ξ hξ
  by_contra hb
  have h := rotationPlan16_off_bad a ξ hb
  change 0 < rotationRow16 a false i ξ * _ at hξ
  cases i with
  | none => simp [rotationRow16_b₀,h.1] at hξ
  | some j =>
    have hj : L ≤ j.val := le_of_not_gt fun hj => hi ((headRows16_iff _).mpr ⟨j,rfl,hj⟩)
    simp [rotationRow16_b,(h.2 j hj).2] at hξ

def turnMassConstant16 := 2*(3*directionMoment16 10 + exp 1 + 2*directionMoment16 1)

lemma turnMassConstant16_pos : 0 < turnMassConstant16 := by
  have h := directionMoment16_nonneg 10
  have h' := directionMoment16_nonneg 1
  unfold turnMassConstant16
  positivity

def turnMass16 (d : ℕ) := turnMassConstant16 * scale d ^ 11 * radialWeylDensity d

lemma turnMass16_nonneg (hd : 0 < d) : 0 ≤ turnMass16 d := by
  have hc := turnMassConstant16_pos
  have hw := radialWeylDensity_pos hd
  unfold turnMass16 scale
  positivity

def decay16 (L : ℕ) := exp (-(badRate16 * L)/2)

lemma decay16_pos (L : ℕ) : 0 < decay16 L := exp_pos _

lemma decay16_sq (L : ℕ) : decay16 L ^ 2 = exp (-badRate16 * L) := by
  rw [decay16,sq,← exp_add]
  congr 1
  ring

lemma cutRoot16_moment (a : Fin L → Fin d) {s : Set (Ambient d)} (hs : MeasurableSet s)
    (v : Ambient d) :
    ‖cutRoot16 a hs‖^2 ≤ ∫ ξ in s, envelopeMoment16 a 1 0 v ξ ∂angularFrequencyMeasure d := by
  rw [cutRoot16_norm_sq]
  simp only [envelopeMoment16,pow_one,pow_zero,integral_mul_const]
  have h : 0 ≤ ∫ ξ in s, envelope16 (coordinateAverage16 a) ξ ∂angularFrequencyMeasure d :=
    integral_nonneg fun _ => envelope16_nonneg _ _
  linarith

lemma cutRoot16_norm_le (hd : 16 ≤ d) (hL : 0 < L) (a : Fin L → Fin d)
    {s : Set (Ambient d)} (hs : MeasurableSet s) :
    ‖cutRoot16 a hs‖ ≤ √(turnMass16 d) := by
  let v := axis16 (⟨0,by omega⟩ : Fin d)
  have hv : ‖v‖ = 1 := axis16_norm _
  obtain ⟨hi,hb⟩ := envelope16_moment hd hL a (Or.inl rfl) 0 hv
  apply Real.le_sqrt_of_sq_le
  apply (cutRoot16_moment a hs v).trans
  apply (setIntegral_le_integral hi (ae_of_all _ (envelopeMoment16_nonneg (by omega) a 1 0 v))).trans
  apply hb.trans
  unfold turnMass16 turnMassConstant16
  norm_num
  have h₁ := (radialWeylDensity_pos (show 0 < d by omega)).le
  have h₂ := directionMoment16_nonneg 1
  have h₃ : 0 ≤ scale d := by unfold scale;positivity
  gcongr
  linarith [exp_pos 1]

lemma cutRoot16_norm_small (hd : 16 ≤ d) (hL : 0 < L) (ha : Function.Injective a)
    (hb : log d ≤ badRate16 * L) {s : Set (Ambient d)} (hs : MeasurableSet s)
    (h : s ⊆ bad16 a ∨ s ⊆ large16 a) :
    ‖cutRoot16 a hs‖ ≤ decay16 L * √(turnMass16 d) := by
  let v := axis16 (⟨0,by omega⟩ : Fin d)
  have hv : ‖v‖ = 1 := axis16_norm _
  have hi := (envelope16_moment hd hL a (Or.inl rfl) 0 hv).1
  have hm := ae_of_all (angularFrequencyMeasure d)
    (envelopeMoment16_nonneg (show 0 < d by omega) a 1 0 v)
  apply le_of_sq_le_sq _ (mul_nonneg (decay16_pos _).le (sqrt_nonneg _))
  rw [mul_pow,decay16_sq,sq_sqrt (turnMass16_nonneg (by omega))]
  apply (cutRoot16_moment a hs v).trans
  have he := (exp_pos (-badRate16 * L)).le
  have hw := (radialWeylDensity_pos (show 0 < d by omega)).le
  have hh : 0 ≤ scale d := by unfold scale;positivity
  have hc (C : ℝ) (hC : C ≤ turnMassConstant16) :
      C * scale d ^ 11 * exp (-badRate16 * L) * radialWeylDensity d ≤
      exp (-badRate16 * L) * turnMass16 d := by
    unfold turnMass16
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (pow_nonneg hh 11)) he) hw).trans_eq
    ring
  rcases h with h|h
  · apply (setIntegral_mono_set hi.integrableOn (hm.filter_mono ae_restrict_le) (Eventually.of_forall fun _ hx => h hx)).trans
    apply (envelope16_bad_moment hd ha hL hb (Or.inl rfl) 0 hv).trans
    norm_num only [Nat.factorial_zero,Nat.cast_one,Nat.mul_one]
    apply hc
    unfold turnMassConstant16
    linarith [directionMoment16_nonneg 1]
  · apply (setIntegral_mono_set hi.integrableOn (hm.filter_mono ae_restrict_le) (Eventually.of_forall fun _ hx => h hx)).trans
    apply (envelope16_large_moment hd a hL (Or.inl rfl) 0 hv).trans
    norm_num only [Nat.factorial_zero,Nat.cast_one,Nat.mul_one]
    apply hc
    unfold turnMassConstant16
    linarith [exp_pos 1]

end HighDimPolya.Quantitative
end
end
