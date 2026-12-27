/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.PairMultipliers
public import HighDimPolya.Quantitative.GridPairPath
import Mathlib.Tactic

/-! # Simultaneous signed continuations associated to a selected grid pair -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Set Filter MeasureTheory
open scoped Topology Real ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {d L : ℕ} {e : Fin L → Fin d} {k j : Fin L} {t h y l r σ : ℝ} {u : PlaneVelocity}
  {i : AllRows16 d L}

local notation "H" => RestrictedRows16 (retainedRow16 e)

variable (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    (hy : y ∈ levelRange d) (he : Function.Injective e) (J : PlaneList L)
    (p : Slice16 d L) (i : GridDraw d (gridSize d p.1)) {z : Draw d}

def GridMultiplierLine16 (z : Draw d) (q : GridIndex16 d L) (u : PlaneVelocity)
    (a b l r σ : ℝ) : Prop :=
  ∃ V : ℂ → H →L[ℂ] H,
    (∀ x ∈ Icc l r, V x = gridLocalSquare16 hd ht hy he J q
      (planeSample16 e J p i z (u.a*x+a,u.b*x+b))) ∧
    DifferentiableOn ℂ V directionBox16 ∧
    ∀ w ∈ Icc l r ×ℂ Icc 0 1,
      RowSector16 (V w) σ (pairGamma16 L (dyadicStep (width d) p.1) w.im) pairKappa16

private theorem gridPairSector16_one (hz : ∀ j k, z j k ∈ Icc (0:ℝ) 1)
    (hh : dyadicStep (width d) p.1 ∈ Ioc (0:ℝ) 1) (hσ : |σ| = 1)
    {q : GridIndex16 d L} {a b : ℝ} (hlr : l ≤ r)
    (hs : Icc l r ⊆ lineSection16 u a b)
    (hdir : (gridPairPath16 he J p i hz hh hlr hs).Directed σ (gridZone16 e J q)) :
    GridMultiplierLine16 hd ht hy he J p i z q u a b l r σ := by
  obtain ⟨V,hV,hV',hV''⟩ := hdir.extension hσ hd ht hy he
  exact ⟨V,fun x hx => (hV' x hx).trans
    (gridPairPath16_real hd ht hy he J p i hz hh hlr hs q hx),hV,hV''⟩

theorem gridPairSector16 (hz : ∀ j k, z j k ∈ Icc (0:ℝ) 1)
    (hh : dyadicStep (width d) p.1 ∈ Ioc (0:ℝ) 1)
    (hs : ∃ ξ η, fullSlice16 e J p ξ η (coarseDraw i))
    {σ τ : ℝ} (hσ : |σ| = 1) (hτ : |τ| = 1) :
    ∃ u : PlaneVelocity, ∀ a b l r : ℝ, l ≤ r → Icc l r ⊆ lineSection16 u a b →
      GridMultiplierLine16 hd ht hy he J p i z (gridPair16 p).1 u a b l r σ ∧
      GridMultiplierLine16 hd ht hy he J p i z (gridPair16 p).2 u a b l r τ := by
  obtain ⟨ξ,η,hξη⟩ := hs
  obtain ⟨u,h₁,h₂⟩ := selected_directions hξη.1 hh (coarseDraw_mem i) hσ hτ
  refine ⟨u,?_⟩
  intro a b l r hlr hsec
  have hnear := fun {x} (hx : x ∈ Icc l r) => gridPairPath16_near he J p i hz hh hlr hsec hx
  constructor
  · apply gridPairSector16_one hd ht hy he J p i hz hh hσ hlr hsec
    intro x hx k w hw
    exact squareCut16_direction hh.1 hξη.1.1 hξη.2.1 h₁ w
      (frameShift16 e ((gridPairPath16 he J p i hz hh hlr hsec).param x)) hw.2 (hnear hx)
  · apply gridPairSector16_one hd ht hy he J p i hz hh hτ hlr hsec
    intro x hx k w hw
    exact squareCut16_direction hh.1 hξη.1.2.1 hξη.2.2 h₂ w
      (frameShift16 e ((gridPairPath16 he J p i hz hh hlr hsec).param x)) hw.2 (hnear hx)

end HighDimPolya.Quantitative
