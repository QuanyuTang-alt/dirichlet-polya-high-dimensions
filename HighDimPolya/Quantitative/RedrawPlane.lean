/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.ConditionalDraw
public import HighDimPolya.Quantitative.SliceData
public import HighDimPolya.Quantitative.FourAverage
import Mathlib.Tactic

/-! # Conditional integration over the two redrawn coordinates -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {e : Fin L → Fin d}


def redrawTwo16 (j k : Option (Fin d)) (z : Draw d) (w : UniformBlock × UniformBlock) :=
  Function.update (Function.update z j w.1) k w.2

theorem lintegral_redraw16 (j : Option (Fin d)) (F : Draw d → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂drawLaw d) =
      ∫⁻ z, ∫⁻ v, F (Function.update z j v) ∂blockLaw ∂drawLaw d := by
  have h := redraw_preserving j
  rw [← h.map_eq,lintegral_map hF h.measurable,h.map_eq]
  exact lintegral_prod (fun p : Draw d × UniformBlock => F (Function.update p.1 j p.2))
    (hF.comp h.measurable).aemeasurable

theorem lintegral_redrawTwo16 (j k : Option (Fin d)) (F : Draw d → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂drawLaw d) =
      ∫⁻ z, ∫⁻ w, F (redrawTwo16 j k z w) ∂planeLaw16 ∂drawLaw d := by
  have hg : Measurable fun z => ∫⁻ v, F (Function.update z k v) ∂blockLaw :=
    by apply Measurable.lintegral_prod_right; exact hF.comp (redraw_preserving k).measurable
  rw [lintegral_redraw16 k F hF,lintegral_redraw16 j _ hg]
  refine lintegral_congr fun z => ?_
  have h : Measurable (redrawTwo16 j k z) :=
    (redraw_preserving k).measurable.comp
      (((redraw_preserving j).measurable.comp (measurable_const.prodMk measurable_fst)).prodMk
        measurable_snd)
  exact (lintegral_prod (fun w => F (redrawTwo16 j k z w)) (hF.comp h).aemeasurable).symm


theorem lintegral_resample16 (S : Finset (Option (Fin d))) (m : ℕ) [NeZero m]
    (F : Draw d → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂drawLaw d) =
      ∫⁻ i, ∫⁻ z, F (resample S (i,z)) ∂drawLaw d ∂gridDrawLaw d m := by
  have h := resample_preserving S m
  rw [← h.map_eq,lintegral_map hF h.measurable,h.map_eq]
  exact lintegral_prod (fun p => F (resample S p)) (hF.comp h.measurable).aemeasurable

variable {Ω : Set (Ambient d)}
local notation "H" => RestrictedRows16 (retainedRow16 e)

theorem conditioned_cost16 (T : KernelFamily16 e Ω) (J : PlaneList L)
    (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (p : Slice16 d L) [NeZero (gridSize d p.1)]
    (j k : Option (Fin d)) (C : ℝ)
    (f : (H →L[ℂ] H) → Draw d → ℝ≥0∞) (m : (H →L[ℂ] H) → ℝ≥0∞)
    (hm : ∀ z, Measurable (f (sliceBlock16 T J hs hf z p)))
    (h : ∀ (i : GridDraw d (gridSize d p.1)) (z : Draw d), (∀ a b, z a b ∈ Icc 0 1) →
      let R := sliceBlock16 T J hs hf (coarseDraw i) p
      (∫⁻ w, f R (resample (frameCoordinates e) (i,redrawTwo16 j k z w)) ∂planeLaw16) ≤
        ENNReal.ofReal C * m R) :
    (∫⁻ z, f (sliceBlock16 T J hs hf z p) z ∂drawLaw d) ≤
      ENNReal.ofReal C * (∫⁻ z, m (sliceBlock16 T J hs hf z p) ∂drawLaw d) := by
  have hm₁ := sliceBlock16_measurable T J hs hf p f hm
  have hm₂ := sliceBlock16_measurable T J hs hf p (fun R _ => m R) (fun _ => measurable_const)
  let S := frameCoordinates e
  rw [lintegral_resample16 S (gridSize d p.1) _ hm₁,
    lintegral_resample16 S (gridSize d p.1) _ hm₂,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun i => ?_
  let R := sliceBlock16 T J hs hf (coarseDraw i) p
  have h₁ : ∀ᵐ z ∂drawLaw d, sliceBlock16 T J hs hf (resample S (i,z)) p = R :=
    sliceBlock16_resample T J hs hf p i
  rw [lintegral_congr_ae (h₁.mono (fun z hz =>
    congrArg (fun X => f X (resample S (i,z))) hz)),
    lintegral_congr_ae (h₁.mono (fun _ hz => congrArg m hz))]
  have h₂ : Measurable fun z => f R (resample S (i,z)) :=
    (hm _).comp ((resample_preserving S _).measurable.comp measurable_prodMk_left)
  rw [lintegral_redrawTwo16 j k _ h₂,lintegral_const,measure_univ,mul_one]
  refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal C * m R) ?_).trans_eq
    (by rw [lintegral_const,measure_univ,mul_one])
  filter_upwards [ae_draw_mem d] with z hz
  exact h i z hz

end HighDimPolya.Quantitative
end
end
