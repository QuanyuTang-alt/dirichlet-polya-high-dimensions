/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.Probability
public import HighDimPolya.Quantitative.Window
import Mathlib.Tactic

/-! # The determinant test in sixteen coordinate planes -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {e : Fin L → Fin d}

def projMass (e : Fin L → Fin d) (v : Ambient d) : ℝ := ∑ i, v (e i)^2

lemma projMass_nonneg (e : Fin L → Fin d) (v : Ambient d) :
    0 ≤ projMass e v := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma projMass_axis (hp : 0 < L) (e : Fin L → Fin d) (v : Ambient d) :
    ∃ k : Fin L, projMass e v ≤ (L:ℝ) * v (e k)^2 := by
  have := NeZero.of_pos hp
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin L => v (e i)^2) Finset.univ_nonempty
  exact ⟨k, by simpa [projMass] using (Finset.sum_le_sum hk)⟩

def planeDet (k j : Fin d) (ξ η r : Ambient d) : ℝ :=
  (ξ k + r k) * (η j + r j) - (ξ j + r j) * (η k + r k)

lemma planeDet_eq (k j : Fin d) (ξ η r : Ambient d) :
    planeDet k j ξ η r = (ξ k - η k)*(η j + r j) - (ξ j - η j)*(η k + r k) := by
  unfold planeDet
  ring

lemma randomShift_frame (e : Fin L → Fin d) (z : Draw d) (k : Fin L) :
    randomShift e z (e k) = meanSix (z (some (e k))) / L / 10000 := by
  simp [randomShift,frameShift16]

/-- The determinant in each test plane has the same slope in the
non-shared coordinate, conditionally on the shared coordinate. -/
theorem frame_strip_bound (he : Function.Injective e) (k : Fin L) (j : Fin 16 → Fin L)
    (hj : Function.Injective j) (hne : ∀ i, j i ≠ k) (ξ η : Ambient d)
    (hk : ξ (e k) - η (e k) ≠ 0) {R : ℝ} (hR : 0 ≤ R) :
    (drawLaw d).real {z | ∀ i, |planeDet (e k) (e (j i)) ξ η (randomShift e z)| ≤ R} ≤
      (12*(R/|(ξ (e k) - η (e k)) / L / 10000|)) ^ 16 := by
  have hL : 0 < L := Fin.pos k
  let s := (ξ (e k) - η (e k)) / L / 10000
  let f : Option (Fin d) → UniformBlock → ℝ
    | .some l => fun u => (ξ (e k) - η (e k))*η l -
        (ξ l - η l)*(η (e k)+meanSix u / L / 10000)
    | .none => fun _ => 0
  have hf (a) : Measurable (f a) := by
    cases a
    · exact measurable_const
    · dsimp [f]
      have hm := meanSix_continuous.measurable
      fun_prop
  let r := fun i => some (e (j i))
  have hs : s ≠ 0 := by unfold s; exact div_ne_zero (div_ne_zero hk (by positivity)) (by norm_num)
  have h := sixteen_strips (some (e k)) r
    (fun _ _ h => hj (he (Option.some.inj h)))
    (fun i h => hne i (he (Option.some.inj h))) f hf hs R
  rw [measureReal_def]
  have h' := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity)] at h'
  apply le_trans _ h'
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
  intro z hz i
  have hi := hz i
  rw [planeDet_eq,randomShift_frame,randomShift_frame] at hi
  dsimp [s,f,r]
  convert hi using 2
  ring

/-- Square of the fourth difference multiplier. -/
def filterSquare (ρ m : ℝ) : ℝ := (1-Real.exp (-m / ρ^2))^8

lemma filterSquare_bounds {ρ m : ℝ} (hm : 0 ≤ m) :
    0 ≤ filterSquare ρ m ∧ filterSquare ρ m ≤ 1 ∧ filterSquare ρ m ≤ (m/ρ^2)^8 := by
  have hu : Real.exp (-m / ρ^2) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
  have hl := Real.add_one_le_exp (-m / ρ^2)
  rw [neg_div] at hl hu
  unfold filterSquare
  rw [neg_div]
  exact ⟨by positivity, pow_le_one₀ (by linarith) (by linarith [Real.exp_pos (-(m / ρ^2))]),
    pow_le_pow_left₀ (by linarith) (by linarith) _⟩

/-- Loss allowed for the determinant test, polynomial in the size of the frame. -/
def planeLoss (L : ℕ) : ℝ := (3840000*(L:ℝ)^3)^16

private lemma filter_cancel {ρ m a : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    (hm : 0 ≤ m) (ha : a ≠ 0) (hx : m ≤ (L:ℝ)*a^2) (n : ℕ) :
    (12 * (32 * L * dyadicStep ρ n / |a / L / 10000|))^16 * filterSquare ρ m ≤
      planeLoss L * ((1:ℝ)/2)^(16*n) := by
  have h₁ : (1:ℝ) ≤ L := by exact_mod_cast hL
  have h₂ : m ≤ ((L:ℝ)*|a|)^2 := by
    rw [mul_pow,sq_abs]
    exact hx.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
  have h₃ : filterSquare ρ m ≤ ((L:ℝ)*|a|/ρ)^16 := by
    refine (filterSquare_bounds hm).2.2.trans ?_
    rw [show 16 = 2*8 by decide, pow_mul,div_pow _ _ 2]
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right h₂ (sq_nonneg _)) _
  apply le_trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
  rw [← mul_pow,planeLoss,Nat.mul_comm 16 n,pow_mul,← mul_pow,abs_div,abs_div,
    abs_of_pos (by positivity : (0:ℝ) < L),abs_of_pos (by norm_num : (0:ℝ) < 10000)]
  apply le_of_eq
  congr 1
  unfold dyadicStep
  have h₄ := abs_pos.mpr ha
  field_simp
  ring

/-- A bound for any event on which all the unrounded determinants are small.
The Fourier multiplier absorbs the small denominator uniformly in the pair. -/
theorem plane_probability (he : Function.Injective e) (k : Fin L) (j : Fin 16 → Fin L)
    (hj : Function.Injective j) (hne : ∀ i, j i ≠ k) (ξ η : Ambient d)
    (hx : projMass e (ξ-η) ≤ (L:ℝ) * (ξ (e k)-η (e k))^2)
    {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) (E : Set (Draw d))
    (hE : ∀ᵐ z ∂drawLaw d, z ∈ E → ∀ i,
      |planeDet (e k) (e (j i)) ξ η (randomShift e z)| ≤ 32 * L * dyadicStep ρ n) :
    (drawLaw d).real E * filterSquare ρ (projMass e (ξ-η)) ≤
      planeLoss L * ((1:ℝ)/2)^(16*n) := by
  have hL := Fin.pos k
  have hm := projMass_nonneg e (ξ-η)
  by_cases ha : ξ (e k)-η (e k) = 0
  · rw [ha] at hx
    have hz : projMass e (ξ-η) = 0 := le_antisymm (by simpa using hx) hm
    simp [filterSquare,hz]
    unfold planeLoss
    positivity
  have hr : 0 ≤ 32 * L * dyadicStep ρ n := by unfold dyadicStep; positivity
  refine le_trans ?_ (filter_cancel hL hρ hm ha hx n)
  apply mul_le_mul_of_nonneg_right _ (filterSquare_bounds hm).1
  refine le_trans ?_ (frame_strip_bound he k j hj hne ξ η ha hr)
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hE)

end HighDimPolya.Quantitative
end
end
