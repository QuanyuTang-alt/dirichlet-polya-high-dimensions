/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.GridBound
public import HighDimPolya.Quantitative.GridCosts

/-! # Integrating the two contributions before removing regularization -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set ContinuousLinearMap Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {e : Fin L → Fin d} {Ω : Set (Ambient d)}
  [IsFiniteMeasure (volume.restrict Ω)] {δ t y : ℝ}
local notation "H" => RestrictedRows16 (retainedRow16 e)

namespace GridInstance16
variable (G : GridInstance16 e Ω) (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    (hy : y ∈ levelRange d) (he : Function.Injective e) {κ : Type*}

theorem grid_integral16 (u : HilbertBasis κ ℂ H) (K : KernelFamily16 e Ω)
    (hδ : 0 < δ) (hw : width d * δ ≤ 1/2) {W E : ℝ} (hE : 0 ≤ E)
    (h₁ : Integrable (G.gridWindow16 hd ht hy he hδ) (drawLaw d) ∧
      (∫ z, G.gridWindow16 hd ht hy he hδ z ∂drawLaw d) ≤ W)
    (h₂ : AEMeasurable (G.gridPencilCost16 u K hd ht hy he hδ) (drawLaw d) ∧
      (∫⁻ z, G.gridPencilCost16 u K hd ht hy he hδ z ∂drawLaw d) ≤ ENNReal.ofReal E) :
    (∫ z, |indexChange16 hd Ω ht hy he z| ∂drawLaw d) ≤
      4 * width d * W + 400 / width d ^ 2 * E := by
  have hf := (h₂.2.trans_lt ENNReal.ofReal_lt_top).ne
  have ha := ae_lt_top' h₂.1 hf
  have hi := integrable_toReal_of_lintegral_ne_top h₂.1 hf
  have hi₁ := h₁.1.const_mul (4 * width d)
  have hi₂ := hi.const_mul (400 / width d ^ 2)
  have hw₀ := G.P.hρ
  apply (integral_mono_ae (indexChange16_integrable hd ht hy he G.P.hs).abs
    (hi₁.add hi₂) ?_).trans
  · simp only [Pi.add_apply,integral_add hi₁ hi₂,integral_const_mul,integral_toReal h₂.1 ha]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁.2 (by positivity))
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hE h₂.2) (by positivity))
  · filter_upwards [G.grid_bound_ae16 hd ht hy he hδ u K hw,ha] with z hz hfz
    exact hz hfz

theorem grid_remove_delta16 (u : HilbertBasis κ ℂ H) (K : KernelFamily16 e Ω)
    {W E b : ℝ} (hE : 0 ≤ E)
    (h₁ : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ hδ : 0 < δ,
      Integrable (G.gridWindow16 hd ht hy he hδ) (drawLaw d) ∧
      (∫ z, G.gridWindow16 hd ht hy he hδ z ∂drawLaw d) ≤ W + b * δ)
    (h₂ : ∀ δ : ℝ, ∀ hδ : 0 < δ,
      AEMeasurable (G.gridPencilCost16 u K hd ht hy he hδ) (drawLaw d) ∧
      (∫⁻ z, G.gridPencilCost16 u K hd ht hy he hδ z ∂drawLaw d) ≤ ENNReal.ofReal E) :
    (∫ z, |indexChange16 hd Ω ht hy he z| ∂drawLaw d) ≤
      4 * width d * W + 400 / width d ^ 2 * E := by
  have hi : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hc : Tendsto (fun δ : ℝ => 4 * width d * (W + b * δ) + 400 / width d ^ 2 * E)
      (𝓝[>] 0) (𝓝 (4 * width d * W + 400 / width d ^ 2 * E)) := by
    simpa using (((hi.const_mul b).const_add W).const_mul (4 * width d)).add_const
      (400 / width d ^ 2 * E)
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, width d * δ < 1/2 :=
    (hi.const_mul (width d)).eventually (gt_mem_nhds (by norm_num))
  apply ge_of_tendsto hc
  filter_upwards [h₁,hsmall,self_mem_nhdsWithin] with δ hw hl hδ
  exact G.grid_integral16 hd ht hy he u K hδ hl.le hE (hw hδ) (h₂ δ hδ)

end GridInstance16

private theorem gridCombine16 {A B ℓ w s q : ℝ} {k l : ℕ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hl : 1 ≤ ℓ) (hw : 0 < w) (hs : 1 ≤ s) (hq : 0 ≤ q) :
    4 * w * (A * ℓ^k * s^11 * q) + 400 / w^2 * (B * ℓ^l * s^22 * w^3 * q) ≤
      (4*A + 400*B) * ℓ^(max k l) * s^22 * w * q := by
  have hs' := zero_lt_one.trans_le hs
  have hl' := zero_lt_one.trans_le hl
  calc
    _ ≤ 4 * w * (A * ℓ^(max k l) * s^22 * q) +
        400 / w^2 * (B * ℓ^(max k l) * s^22 * w^3 * q) := by
      gcongr
      · exact le_max_left _ _
      · norm_num
      · exact le_max_right _ _
    _ = _ := by field_simp

/-- Both estimates use the same unshifted grid and the same positive majorant. -/
theorem costEstimate16_of_grid {A B : ℝ} {k l : ℕ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hW : GridWindowEstimate16 A k) (hE : GridEnergyEstimate16 B l) :
    CostEstimate16 (4*A + 400*B) (max k l) := by
  filter_upwards [hW,hE,retainedDim_bounds,turn_parameters16,gridBudget16_eventually,
    scale_estimates 1] with d hw he hL hp hg hs
  intro hd Ω ho hm hf
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  intro e hinj hframe t ht y hy
  let P := hp Ω ho.measurableSet hm hf e ⟨hinj,hframe⟩
  obtain ⟨J⟩ := planeList_exists hL.1
  obtain ⟨M,hM⟩ := P.exists_gridMajorant J hg
  let G : GridInstance16 e Ω := ⟨P,J,hg,M,hM⟩
  obtain ⟨K⟩ := exists_kernelFamily16 P.hd P.hL P.hs P.hp P.hf hinj hframe
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have hb (i) := exists_hilbertBasis ℂ (PhysicalShiftBlockSpace (retainedRow16 e) i)
  choose κ u _ using hb
  let : ∀ i, Countable (κ i) := fun i => hilbertBasis_countable_of_separable (u i)
  obtain ⟨b,hwindow⟩ := hw hd Ω e hinj G t ht y hy
  have henergy := he hd Ω e hinj G t ht y hy (fun i => ↥(κ i)) u K
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by have := P.hd; omega)
  have hlog := Real.log_nonneg hd'
  have hq := quantumHeatScale_pos P.pos P.hs P.hp P.hf
  have hρ := P.hρ
  have hs' := zero_lt_one.trans_le hs.2.1
  exact (G.grid_remove_delta16 hd ht hy hinj (pairedBlockBasis u) K
    (E := B * (1 + Real.log d)^l * scale d^22 * width d^3 * quantumHeatScale Ω)
    (by positivity) hwindow henergy).trans
      (gridCombine16 hA hB (le_add_of_nonneg_right hlog) hρ hs.2.1 hq.le)

end HighDimPolya.Quantitative
end
end
