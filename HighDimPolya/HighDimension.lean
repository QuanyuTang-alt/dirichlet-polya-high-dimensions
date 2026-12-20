/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Endpoint.Cover
public import HighDimPolya.Forms.Order
import Mathlib.Tactic

/-! # The Dirichlet Pólya inequality in sufficiently high dimension

We first rule out a failure of the counting bound at the normalized energy.
The same test gives incompatible lower and upper estimates for the integral
of its derivative against the scalar trace loss. All choices up to this
point depend only on the desired coefficient. Scaling gives every energy,
and applying the inclusive count with coefficient one half gives strictness.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 170000

theorem eventually_no_counting_failure {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ d : ℕ in atTop, ∀ Ω : Set (Ambient d), ∀ ho : IsOpen Ω,
      0 < volume Ω → ∀ hf : volume Ω < ⊤, ¬ CountingFailure c ho hf := by
  let a := (1+c)/2
  have ha : 0 < a := by unfold a; linarith
  have ha' : a < 1 := by unfold a; linarith
  have hca : c < a := by unfold a; linarith
  let η := (1-a)*profileSquareMass/5
  have hη : 0 < η := div_pos (mul_pos (sub_pos.mpr ha') profileSquareMass_pos) (by norm_num)
  obtain ⟨B,hB,hb⟩ := testRamp_bound
  obtain ⟨r,R,hr,hrR,hcost⟩ := exists_moment_scales B hη
  have ht := global_testEstimate hca (momentTest r R) (momentTest_compact hr hrR)
    (momentTest_smooth r R) (momentTest_nonneg hr hrR)
    (fun _ hy => hr.trans_le (momentTest_support hr hrR hy).1)
  obtain ⟨D,hD⟩ := radialDp_layer_lower_epsilon hη
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop 4,ht.bound η hη] with d hd hd' hupper
  intro Ω ho hp hf hbad
  have hlower := hD d hd Ω ho.measurableSet hp hf
  have hcut := momentTest_error hB hb hr hrR hd' ho.measurableSet hp hf
  have hup := (hupper Ω ho hp hf hbad).trans
    (add_le_add (mul_le_mul_of_nonneg_left (momentTest_weight hr hrR) ha.le) le_rfl)
  have hgap : 5*η = (1-a)*profileSquareMass := by unfold η; ring
  linarith only [hlower,hcut,hcost,hup,hgap,hη]

/-- Main theorem. The threshold depends only on c. The count is inclusive,
with eigenspace multiplicities, for the Dirichlet form on the given open set. -/
theorem dirichlet_counting_bound (c : ℝ) (hc : 0 < c) (hc' : c < 1) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ Ω : Set (Ambient d), ∀ ho : IsOpen Ω,
      ∀ _hp : 0 < volume Ω, ∀ hf : volume Ω < ⊤, ∀ E : ℝ, 0 < E →
        (realDirichletCount ho hf E : ℝ) ≤ (1 - c * heatDeficit Ω E) * weylTerm Ω E := by
  apply eventually_atTop.mp
  filter_upwards [eventually_gt_atTop 0,eventually_no_counting_failure hc hc'] with d hd h
  exact fun _ ho hp hf _ he => counting_of_normalized hd h ho hp hf he

/-- Strict Pólya inequality, with the manuscript's one-based index j.
The spectral enumeration in the library starts at zero. -/
theorem strict_dirichlet_polya :
    ∃ D : ℕ, ∃ hD : 0 < D, ∀ d : ℕ, ∀ hd : D ≤ d,
      ∀ Ω : Set (Ambient d), ∀ ho : IsOpen Ω, ∀ hp : 0 < volume Ω, ∀ hf : volume Ω < ⊤,
      ∀ j : ℕ, 1 ≤ j →
        4*Real.pi^2*((j:ℝ)/(unitBallVolume d*realVolume Ω))^(2/(d:ℝ)) <
          realDirichletEigenvalue (hD.trans_le hd) ho (nonempty_of_measure_ne_zero hp.ne') hf (j-1) := by
  obtain ⟨D,hD⟩ := exists_strict_threshold_of_half_counting
    (dirichlet_counting_bound (1/2) (by norm_num) (by norm_num))
  refine ⟨max D 1,by omega,?_⟩
  intro d hd
  exact hD d ((le_max_left D 1).trans hd) (by omega)

end HighDimPolya

end
end
