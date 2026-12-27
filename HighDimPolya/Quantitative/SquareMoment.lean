/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.Layers
public import HighDimPolya.Quantitative.GaussianMoment
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # The square moment and its dimension-independent lower bound -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
set_option maxHeartbeats 1200000

def squareMoment (p : ℝ) := ∫ y in Ioi (0:ℝ), 2 * y * layerMass p y

theorem profile16_image : profile16 '' univ = Ioi 0 := by
  ext y
  exact ⟨by rintro ⟨x,_,rfl⟩; exact profile16_pos x,
    fun hy => ⟨profileInverse16 y,mem_univ _,profile16_inverse hy⟩⟩

private theorem layer_change (p : ℝ) :
    (fun x => (q16 x * profile16 x) • (2 * profile16 x * layerMass p (profile16 x))) =
    (fun x => k16 x * max (1-x/p) 0 ^ p) := by
  ext x
  rw [smul_eq_mul,layerMass,inverse_profile16,k16]
  ring

theorem squareMoment_integrable {p : ℝ} (hp : 2 ≤ p) :
    IntegrableOn (fun y => 2 * y * layerMass p y) (Ioi 0) := by
  rw [← profile16_image, integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    MeasurableSet.univ (fun x _ => (hasDerivAt_profile16 x).hasDerivWithinAt)
    (strictMono_profile16.monotone.monotoneOn _), layer_change, integrableOn_univ]
  simpa only [sub_zero] using k16_weighted_integrable_p (a := 0) le_rfl hp

theorem squareMoment_eq (p : ℝ) :
    squareMoment p = ∫ x : ℝ, k16 x * max (1-x/p) 0 ^ p := by
  rw [squareMoment,← profile16_image, integral_image_eq_integral_deriv_smul_of_monotoneOn
    MeasurableSet.univ (fun x _ => (hasDerivAt_profile16 x).hasDerivWithinAt)
    (strictMono_profile16.monotone.monotoneOn _), layer_change, setIntegral_univ]

theorem squareMoment_lower {p : ℝ} (hp : 2 ≤ p) : 1 / 578 ≤ squareMoment p := by
  have hp' : 0 < p := by linarith
  have hu : Icc (1/34:ℝ) (1/17) ⊆ Ioi 0 :=
    fun _ hy => lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/34) hy.1
  have hi := squareMoment_integrable hp
  calc
    _ = ∫ _ in Icc (1/34:ℝ) (1/17), (1/17:ℝ) := by
      rw [setIntegral_const,Real.volume_real_Icc,smul_eq_mul]; norm_num
    _ ≤ ∫ y in Icc (1/34:ℝ) (1/17), 2 * y * layerMass p y := by
      apply setIntegral_mono_on (integrableOn_const (by finiteness))
        (hi.mono_set hu) measurableSet_Icc
      intro y hy
      have hv : profile16 0 = 1/17 := by norm_num [profile16]
      have hl : layerMass p (profile16 0) ≤ layerMass p y := layerMass_antitone hp' (hu hy) (profile16_pos 0) (hy.2.trans_eq hv.symm)
      have he : layerMass p (profile16 0) = 1 := by
        rw [layerMass,inverse_profile16]; norm_num
      rw [he] at hl
      nlinarith [hy.1]
    _ ≤ _ := by
      apply setIntegral_mono_set hi _ (Eventually.of_forall hu)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hy)) (layerMass_nonneg p y)

end HighDimPolya.Quantitative
end
end
