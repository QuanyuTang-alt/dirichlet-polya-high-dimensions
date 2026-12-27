/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.RotationProduct
import Mathlib.Tactic

/-! # Two families of smooth masks and the intervening rotation angles -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Set Real
open scoped ContDiff
set_option maxHeartbeats 800000

namespace RotationCutoff

/-- Smooth rise from zero on the left of a to one on the right of b. -/
def rise (a b x : ℝ) := smoothTransition ((x-a)/(b-a))

@[fun_prop] theorem rise_smooth (a b : ℝ) : ContDiff ℝ ∞ (rise a b) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem rise_mem (a b x : ℝ) : rise a b x ∈ Icc 0 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem rise_zero {a b x : ℝ} (hab : a < b) (hx : x ≤ a) : rise a b x = 0 :=
  smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hab.le))

theorem rise_one {a b x : ℝ} (hab : a < b) (hx : b ≤ x) : rise a b x = 1 :=
  smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hab)).mpr (by linarith))

/-- The upper cutoff is present just on the first L coordinates. -/
def gate (first : Bool) (a b c d x : ℝ) :=
  rise a b x * (if first then rise (-d) (-c) (-x) else 1)

@[fun_prop] theorem gate_smooth (first : Bool) (a b c d : ℝ) :
    ContDiff ℝ ∞ (gate first a b c d) := by
  unfold gate
  cases first <;> simp <;> fun_prop

theorem gate_mem (first : Bool) (a b c d x : ℝ) : gate first a b c d x ∈ Icc 0 1 := by
  have h : (if first then rise (-d) (-c) (-x) else 1) ∈ Icc (0:ℝ) 1 := by
    split
    · exact rise_mem _ _ _
    · simp
  exact ⟨mul_nonneg (rise_mem _ _ _).1 h.1,
    (mul_le_of_le_one_right (rise_mem _ _ _).1 h.2).trans (rise_mem _ _ _).2⟩

theorem gate_one {f : Bool} {a b c d x : ℝ} (hab : a < b) (hcd : c < d)
    (hx : b ≤ x) (hx' : f = true → x ≤ c) : gate f a b c d x = 1 := by
  unfold gate
  rw [rise_one hab hx,one_mul]
  split
  · exact rise_one (by linarith) (neg_le_neg (hx' (by assumption)))
  · rfl

theorem gate_zero {f : Bool} {a b c d x : ℝ} (hab : a < b) (hcd : c < d)
    (hx : x ≤ a ∨ (f = true ∧ d ≤ x)) : gate f a b c d x = 0 := by
  unfold gate
  rcases hx with h | ⟨hf,h⟩
  · rw [rise_zero hab h,zero_mul]
  · rw [ite_eq_left hf,rise_zero (by linarith : -d < -c) (neg_le_neg h),mul_zero]

def phi (f : Bool) (x : ℝ) := 1 - gate f (1/16) (1/8) 1 2 x
def theta (f : Bool) (x : ℝ) := gate f (5/128) (6/128) (5/2) (11/4) x
def parameter (f : Bool) (x : ℝ) := 1/2 - gate f (6/128) (7/128) (9/4) (5/2) x
def angle (f : Bool) (x : ℝ) := flatSplitAngle 0 1 (parameter f x)

@[fun_prop] theorem phi_smooth (f : Bool) : ContDiff ℝ ∞ (phi f) := by unfold phi; fun_prop
@[fun_prop] theorem theta_smooth (f : Bool) : ContDiff ℝ ∞ (theta f) := gate_smooth _ _ _ _ _
@[fun_prop] theorem parameter_smooth (f : Bool) : ContDiff ℝ ∞ (parameter f) := by
  unfold parameter
  fun_prop
@[fun_prop] theorem angle_smooth (f : Bool) : ContDiff ℝ ∞ (angle f) :=
  (contDiff_flatSplitAngle 0 1).comp (parameter_smooth f)

theorem phi_mem (f : Bool) (x : ℝ) : phi f x ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr (gate_mem _ _ _ _ _ _).2,sub_le_self _ (gate_mem _ _ _ _ _ _).1⟩

theorem theta_mem (f : Bool) (x : ℝ) : theta f x ∈ Icc 0 1 := gate_mem _ _ _ _ _ _

variable {f : Bool} {x : ℝ}

theorem phi_zero (hx : 1/8 ≤ x) (hx' : f = true → x ≤ 1) : phi f x = 0 := by
  rw [phi,gate_one (by norm_num) (by norm_num) hx hx',sub_self]

theorem phi_one (hx : x ≤ 1/16 ∨ (f = true ∧ 2 ≤ x)) : phi f x = 1 := by
  rw [phi,gate_zero (by norm_num) (by norm_num) hx,sub_zero]

theorem theta_zero (hx : x ≤ 5/128 ∨ (f = true ∧ 11/4 ≤ x)) : theta f x = 0 :=
  gate_zero (by norm_num) (by norm_num) hx

theorem theta_one (hx : 6/128 ≤ x) (hx' : f = true → x ≤ 5/2) : theta f x = 1 :=
  gate_one (by norm_num) (by norm_num) hx hx'

theorem angle_turn (hx : 7/128 ≤ x) (hx' : f = true → x ≤ 9/4) : angle f x = π/2 := by
  unfold angle parameter
  rw [gate_one (by norm_num) (by norm_num) hx hx']
  exact flatSplitAngle_low (by norm_num) (by norm_num)

theorem angle_rest (hx : x ≤ 6/128 ∨ (f = true ∧ 5/2 ≤ x)) : angle f x = 0 := by
  unfold angle parameter
  rw [gate_zero (by norm_num) (by norm_num) hx]
  exact flatSplitAngle_high (by norm_num) (by norm_num)

theorem turn (h : phi f x ≠ 1) : angle f x = π/2 := by
  apply angle_turn
  · by_contra! hc
    exact h (phi_one (Or.inl (by linarith)))
  · intro hf
    by_contra! hc
    exact h (phi_one (Or.inr ⟨hf,by linarith⟩))

theorem rest (h : theta f x ≠ 1) : angle f x = 0 := by
  by_cases h₁ : x ≤ 6/128
  · exact angle_rest (Or.inl h₁)
  have h₂ : ¬(f = true → x ≤ 5/2) := fun he => h (theta_one (le_of_not_ge h₁) he)
  push Not at h₂
  exact angle_rest (Or.inr ⟨h₂.1,h₂.2.le⟩)


theorem theta_support (f : Bool) :
    tsupport (theta f) ⊆ {x | 1/32 < x ∧ (f = true → x < 3)} := by
  have h : Function.support (theta f) ⊆
      Ici (5/128) ∩ {x | f = true → x ≤ 11/4} := by
    intro x hx
    constructor
    · exact le_of_not_gt fun h => hx (theta_zero (Or.inl h.le))
    · exact fun hf => le_of_not_gt fun h => hx (theta_zero (Or.inr ⟨hf,h.le⟩))
  have hc : IsClosed (Ici (5/128:ℝ) ∩ {x | f = true → x ≤ 11/4}) := by
    cases f
    · simp [isClosed_Ici]
    · simpa using! (isClosed_Ici.inter isClosed_Iic : IsClosed (Ici (5/128:ℝ) ∩ Iic (11/4)))
  intro x hx
  have hh := closure_minimal h hc hx
  exact ⟨lt_of_lt_of_le (by norm_num : (1:ℝ)/32 < 5/128) hh.1,
    fun hf => lt_of_le_of_lt (hh.2 hf) (by norm_num)⟩

theorem angle_turn_support (f : Bool) {x : ℝ}
    (hx : x ∈ tsupport (fun y => 1 - phi f y)) :
    angle f x = π/2 := by
  have hs : Function.support (fun y => 1 - phi f y) ⊆ {y | angle f y = π/2} := by
    intro y hy
    apply turn
    exact fun h => hy (by simp [h])
  exact closure_minimal hs (isClosed_eq (angle_smooth f).continuous continuous_const) hx

theorem central_angle_compact : HasCompactSupport (angle true) := by
  refine exists_compact_iff_hasCompactSupport.mp ⟨Icc (0:ℝ) 3,isCompact_Icc,?_⟩
  intro x hx
  apply angle_rest
  by_cases h : x ≤ 6/128
  · exact Or.inl h
  · exact Or.inr ⟨rfl,le_of_not_gt fun hc => hx ⟨by linarith,by linarith⟩⟩

theorem central_angle_lipschitz :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |angle true x - angle true y| ≤ C * |x-y| := by
  have h := contDiff_infty_iff_deriv.mp (angle_smooth true)
  obtain ⟨C,hC⟩ := central_angle_compact.deriv.exists_bound_of_continuous h.2.continuous
  refine ⟨C,(norm_nonneg _).trans (hC 0),fun x y => ?_⟩
  simpa only [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => h.1 z) (fun z _ => hC z) (mem_univ y) (mem_univ x)

end RotationCutoff
end HighDimPolya.Quantitative
end
end
