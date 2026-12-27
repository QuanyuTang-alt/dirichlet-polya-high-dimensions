/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.Profile
public import HighDimPolya.Quantitative.Window
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Level volumes of the exponential profile -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
set_option maxHeartbeats 1200000

/-- Free superlevel volume in units of the Weyl ball at energy p. -/
def layerMass (p y : ℝ) := max (1 - profileInverse16 y / p) 0 ^ p

theorem layerMass_nonneg (p y : ℝ) : 0 ≤ layerMass p y := by
  unfold layerMass
  positivity

theorem layerMass_antitone {p : ℝ} (hp : 0 < p) :
    AntitoneOn (layerMass p) (Ioi 0) := by
  intro x hx y hy hxy
  have he : profileInverse16 x ≤ profileInverse16 y := by
    rw [← strictMono_profile16.le_iff_le,profile16_inverse hx,profile16_inverse hy]
    exact hxy
  exact Real.rpow_le_rpow (le_max_right _ _) (max_le_max
    (sub_le_sub_left (div_le_div_of_nonneg_right he hp.le) _) le_rfl) hp.le

theorem layerMass_integrableOn {p l r : ℝ} (hp : 0 < p) (hl : 0 < l) :
    IntegrableOn (layerMass p) (Icc l r) :=
  AntitoneOn.integrableOn_isCompact isCompact_Icc <|
    (layerMass_antitone hp).mono fun _ hy => hl.trans_le hy.1

theorem layerMass_at_level :
    ∀ᶠ d : ℕ in atTop, ∀ y ∈ levelInterval d,
      0 < layerMass ((d : ℝ)/2) y ∧
      layerMass ((d : ℝ)/2) y = timeFactor d (profileInverse16 y) ^ ((d : ℝ)/2) := by
  filter_upwards [scale_tendsto.eventually_ge_atTop 17, window_bounds, time_bounds,
    scale_estimates 0] with d hL hw ht hs
  intro y hy
  have h := hw.2.2.2 y hy y (by rw [sub_self,abs_zero]; exact hs.1.le)
  have hp : 0 < timeFactor d (profileInverse16 y) :=
    (by norm_num : (0:ℝ) < 9/10).trans_le (ht _ (profileInverse16_bound hL h.1 h.2)).1
  unfold layerMass
  unfold timeFactor at hp
  rw [max_eq_left hp.le]
  exact ⟨Real.rpow_pos_of_pos hp _,rfl⟩

end HighDimPolya.Quantitative
end
end
