/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.GridLines
import Mathlib.Tactic

/-! # Integration of the individual grid energies with a dimension-independent constant -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {e : Fin L → Fin d}


open GridInstance16

lemma planeCost16_factor (C : ℝ) (hC : 0 ≤ C) (p : Slice16 d L)
    (E : ℝ≥0∞) (hE : E ≠ ⊤) :
    ENNReal.ofReal (C * (E.toReal * chordCost16 p ^ 2) / gridWeight16 (gridPair16 p).1 ^ 2) =
      ENNReal.ofReal (C * 7200000^2 * (L:ℝ)^2 * (dyadicStep (width d) p.1)⁻¹^12) * E := by
  rw [← ENNReal.ofReal_toReal hE]
  rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg,← ENNReal.ofReal_mul (by positivity)]
  refine congrArg ENNReal.ofReal ?_
  simp only [chordCost16,gridWeight16,gridPair16,div_eq_mul_inv,← inv_pow]
  ring

lemma gridSize16_ne {n : ℕ} (hw : 0 < width d) : NeZero (gridSize d n) := by
  have he : (0:ℝ) < gridSize d n := by
    rw [show (gridSize d n:ℝ) = (dyadicStep (width d) n)⁻¹ from (dyadicStep_inv_nat d n).symm]
    unfold dyadicStep
    positivity
  exact ⟨(show 0 < gridSize d n by exact_mod_cast he).ne'⟩


theorem gridPieceEstimate16 : ∃ A : ℝ, 0 ≤ A ∧ GridPieceEstimate16 A := by
  obtain ⟨C,hC,havg⟩ := fourAverage16
  refine ⟨C * 7200000^2,by positivity,Eventually.of_forall ?_⟩
  intro d hd Ω _ e he G t ht y hy ι _ b K δ hδ p
  let u := pairedBlockBasis b
  let X := (gridPair16 p).1
  let Y := (gridPair16 p).2
  have : NeZero (gridSize d p.1) := gridSize16_ne G.P.hρ
  refine ⟨G.gridPieceCost16_measurable hd ht hy he hδ p b K,?_⟩
  rw [lintegral_congr_ae (G.gridPieceCost16_ae_eq hd ht hy he hδ p b K)]
  let j := some (e p.2.1)
  let k := some (e (G.J.axis p.2.1 p.2.2.1))
  refine conditioned_cost16 K G.J G.P.hs G.P.hf p j k _
    (fun R z => G.fixedCost16 hd ht hy he u p R z δ) (fun R => hilbertSchmidtEnergy R u)
    (fun _ => G.fixedCost16_measurable hd ht hy he hδ u p _) ?_
  intro i z hz R
  have hr : hilbertSchmidtEnergy R u < ⊤ :=
    sliceBlock16_finite K G.J G.P.hs G.P.hf b _ _
  by_cases hR : R = 0
  · simp only [hR,G.fixedCost16_zero,lintegral_zero]
    exact bot_le
  have hs := sliceBlock16_witness K G.J G.P.hs G.P.hf (coarseDraw i) p hR
  let F (s r : ℝ) (w : ℝ × ℝ) :=
    pairTrace16 u hr (G.planeRes16 hd ht hy he p i z X δ s w)
      (G.planeRes16 hd ht hy he p i z Y δ r w)
  let E := fun w : UniformBlock × UniformBlock =>
    G.fixedCost16 hd ht hy he u p R (planeBlocks16 e G.J p i z w.1 w.2) δ
  have h₁ := fourTrace16_line u hr
    (G.planeRes16_continuous hd ht hy he hδ p i z X)
    (G.planeRes16_continuous hd ht hy he hδ p i z Y)
    (G.planeRes16_pair hd ht hy he hδ p i hz hs)
  have hb := havg F E ((hilbertSchmidtEnergy R u).toReal * chordCost16 p^2)
    (gridWeight16 X) (by positivity) (gridWeight16_pos G.P.hρ X)
    h₁ (G.planeTrace16_gram hd ht hy he hδ u p i hz hr)
  exact hb.trans_eq (planeCost16_factor C hC p _ hr.ne)

end HighDimPolya.Quantitative
end
end
