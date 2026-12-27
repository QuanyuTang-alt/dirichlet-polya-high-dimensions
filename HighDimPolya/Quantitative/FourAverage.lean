/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.LineAverage
public import HighDimPolya.Quantitative.ResolventAverage
import Mathlib.Tactic

/-! # Combining the four signed two-coordinate averages -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false


abbrev planeLaw16 := blockLaw.prod blockLaw

def meanPair16 (w : UniformBlock × UniformBlock) := (meanSix w.1,meanSix w.2)

lemma meanPair16_continuous : Continuous meanPair16 :=
  (meanSix_continuous.comp continuous_fst).prodMk (meanSix_continuous.comp continuous_snd)

lemma meanPair16_integrable {F : ℝ × ℝ → ℂ} (h : Continuous F) :
    Integrable (fun w => F (meanPair16 w)) planeLaw16 := by
  have hc : IsCompact (blockCube ×ˢ blockCube) := blockCube_compact.prod blockCube_compact
  have hm : ∀ᵐ w ∂planeLaw16, w ∈ blockCube ×ˢ blockCube := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_block_mem,
      Measure.quasiMeasurePreserving_snd.ae ae_block_mem] with w hw hv
    exact ⟨hw,hv⟩
  rw [← Measure.restrict_eq_self_of_ae_mem hm]
  exact
    ((h.comp meanPair16_continuous).continuousOn.integrableOn_compact hc)

def fourValues16 (f : ℝ → ℝ → ℂ) := f (-1) (-1) - f (-1) 1 - (f 1 (-1) - f 1 1)

theorem fourValues16_norm {C : ℝ} (f : ℝ → ℝ → ℂ)
    (h : ∀ s t : ℝ, |s| = 1 → |t| = 1 → ‖f s t‖ ≤ C) :
    ‖fourValues16 f‖ ≤ 4*C := by
  refine (norm_sub_le _ _).trans ?_
  have h₁ : |(-1:ℝ)| = 1 := by norm_num
  exact (add_le_add ((norm_sub_le _ _).trans (add_le_add (h _ _ h₁ h₁) (h _ _ h₁ abs_one)))
    ((norm_sub_le _ _).trans (add_le_add (h _ _ abs_one h₁) (h _ _ abs_one abs_one)))).trans_eq
      (by ring)

theorem fourAverage16 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : ℝ → ℝ → ℝ × ℝ → ℂ) (E : UniformBlock × UniformBlock → ℝ≥0∞)
      (M t : ℝ), 0 ≤ M → 0 < t →
      (∀ s r : ℝ, |s| = 1 → |r| = 1 → Continuous (F s r) ∧ ∃ u, LineBound16 (F s r) u M) →
      (∀ᵐ w ∂planeLaw16, E w ≠ ⊤ ∧ fourValues16 (fun s r => F s r (meanPair16 w)) =
        -4 * (t:ℂ)^2 * ((E w).toReal:ℂ)) →
      (∫⁻ w, E w ∂planeLaw16) ≤ ENNReal.ofReal (C*M / t^2) := by
  obtain ⟨C,hc,havg⟩ := planeAverage16
  refine ⟨C,hc,?_⟩
  intro F E M t hm ht hF he
  let f (s r : ℝ) (w) := F s r (meanPair16 w)
  have hi (s r) (hs : |s| = 1) (hr : |r| = 1) : Integrable (f s r) planeLaw16 :=
    meanPair16_integrable (hF _ _ hs hr).1
  have hb (s r) (hs : |s| = 1) (hr : |r| = 1) :
      ‖∫ w, f s r w ∂planeLaw16‖ ≤ C*M := by
    obtain ⟨hc,u,hu⟩ := hF _ _ hs hr
    rw [integral_prod _ (hi _ _ hs hr)]
    exact havg hc hu hm
  let g := fun w => fourValues16 (fun s r => f s r w)
  have hn : |(-1:ℝ)| = 1 := by norm_num
  have hp : |(1:ℝ)| = 1 := abs_one
  have hi₁ : Integrable (fun w => f (-1) (-1) w - f (-1) 1 w) planeLaw16 := (hi _ _ hn hn).sub (hi _ _ hn hp)
  have hi₂ : Integrable (fun w => f 1 (-1) w - f 1 1 w) planeLaw16 := (hi _ _ hp hn).sub (hi _ _ hp hp)
  have hg : Integrable g planeLaw16 := hi₁.sub hi₂
  have hg' : ‖∫ w, g w ∂planeLaw16‖ ≤ 4*(C*M) := by
    unfold g fourValues16
    rw [integral_sub hi₁ hi₂,integral_sub (hi _ _ hn hn) (hi _ _ hn hp),
      integral_sub (hi _ _ hp hn) (hi _ _ hp hp)]
    exact fourValues16_norm (fun s r => ∫ w, f s r w ∂planeLaw16) hb
  have hreal : (fun w => (E w).toReal) =ᵐ[planeLaw16]
      (fun w => (g w).re / (-4*t^2)) := by
    filter_upwards [he] with w hw
    have h₀ : g w = -4 * (t:ℂ)^2 * ((E w).toReal:ℂ) := hw.2
    rw [h₀,← Complex.ofReal_pow]
    simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    norm_num
    field_simp
  have hE : Integrable (fun w => (E w).toReal) planeLaw16 :=
    (hg.re.div_const _).congr hreal.symm
  have hEq : E =ᵐ[planeLaw16] (fun w => ENNReal.ofReal ((E w).toReal)) :=
    he.mono fun _ hw => (ENNReal.ofReal_toReal hw.1).symm
  rw [lintegral_congr_ae hEq,← ofReal_integral_eq_lintegral_ofReal hE
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg),integral_congr_ae hreal,integral_div,
    show (∫ w, (g w).re ∂planeLaw16) = (∫ w, g w ∂planeLaw16).re from integral_re hg]
  apply ENNReal.ofReal_le_ofReal
  have h₁ := (abs_le.mp ((Complex.abs_re_le_norm _).trans hg')).1
  rw [neg_mul,div_neg,← neg_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg t)]

end HighDimPolya.Quantitative
end
end
