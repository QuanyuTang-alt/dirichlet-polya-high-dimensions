/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.CoordinateHS
public import HighDimPolya.Scalar.Differentiation

/-! # Dominated convergence and differentiation for real symbols in complex L² -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 600000

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

theorem l2_symbol_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (F : ι → Lp ℂ 2 μ) (G : Lp ℂ 2 μ) (f : ι → X → ℝ) (g B : X → ℝ)
    (hF : ∀ᶠ z in l, (F z : X → ℂ) =ᵐ[μ] fun x => (f z x : ℂ))
    (hG : (G : X → ℂ) =ᵐ[μ] fun x => (g x : ℂ))
    (hB : Integrable (fun x => B x ^ 2) μ)
    (hb : ∀ᶠ z in l, ∀ x, |f z x - g x| ≤ B x)
    (ht : ∀ x, Tendsto (fun z => f z x) l (𝓝 (g x))) :
    Tendsto F l (𝓝 G) := by
  have he : ∀ᶠ z in l, (fun x => ‖(F z - G) x‖^2) =ᵐ[μ] fun x => (f z x - g x)^2 := by
    filter_upwards [hF] with z hz
    filter_upwards [Lp.coeFn_sub (F z) G, hz, hG] with x hs hx hg
    rw [hs,Pi.sub_apply,hx,hg,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hi : Tendsto (fun z => ∫ x, (f z x - g x)^2 ∂μ) l (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := μ)
      (F := fun z => fun x => (f z x - g x)^2) (f := fun _ => (0:ℝ)) (fun x => B x ^ 2)
      (by
        filter_upwards [he] with z hz
        exact (((Lp.stronglyMeasurable (F z-G)).norm.pow 2).aestronglyMeasurable).congr hz)
      (by
        filter_upwards [hb] with z hz
        exact ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hz x) 2)
      hB (ae_of_all _ fun x => by
        simpa only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)] using
          (((ht x).sub_const (g x)).pow 2))
    simpa only [integral_zero] using h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply (show Tendsto (fun z => √(∫ x, (f z x - g x)^2 ∂μ)) l (𝓝 0) from
    by simpa only [sqrt_zero] using hi.sqrt).congr'
  filter_upwards [he] with z hz
  rw [← integral_congr_ae hz,← sq_norm_L2_eq_integral,sqrt_sq (norm_nonneg _)]

/-- A common square-integrable derivative majorant on a neighborhood is sufficient. -/
theorem l2_symbol_hasDerivAt (F : ℝ → Lp ℂ 2 μ) (D : Lp ℂ 2 μ) (f f' : ℝ → X → ℝ)
    (B : X → ℝ) (u : ℝ) {R : ℝ} (hR : 0 < R)
    (hF : ∀ z ∈ Metric.ball u R, (F z : X → ℂ) =ᵐ[μ] fun x => (f z x : ℂ))
    (hD : (D : X → ℂ) =ᵐ[μ] fun x => (f' u x : ℂ))
    (hB : Integrable (fun x => B x ^ 2) μ)
    (hd : ∀ z ∈ Metric.ball u R, ∀ x, HasDerivAt (fun w => f w x) (f' z x) z)
    (hb : ∀ z ∈ Metric.ball u R, ∀ x, |f' z x| ≤ B x) :
    HasDerivAt F D u := by
  have hu := Metric.mem_ball_self (x := u) hR
  have hne : ∀ᶠ z in 𝓝[≠] u, z ∈ Metric.ball u R :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds u hR)
  rw [hasDerivAt_iff_tendsto_slope]
  refine l2_symbol_tendsto μ (slope F u) D (fun z x => slope (fun w => f w x) u z)
    (f' u) (fun x => 2 * B x) ?_ hD ?_ ?_ ?_
  · filter_upwards [hne] with z hz
    rw [slope_def_module]
    filter_upwards [Lp.coeFn_smul (z-u)⁻¹ (F z-F u), Lp.coeFn_sub (F z) (F u),
      hF z hz,hF u hu] with x h₁ h₂ h₃ h₄
    rw [h₁,Pi.smul_apply,h₂,Pi.sub_apply,h₃,h₄,slope_def_module,smul_eq_mul,
      Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_sub]
  · simp only [mul_pow]
    exact hB.const_mul _
  · filter_upwards [hne,self_mem_nhdsWithin] with z hz hzu
    intro x
    have h : |slope (fun w => f w x) u z| ≤ B x := by
      have hm := (convex_ball u R).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun w => f w x) (f' := fun w => f' w x)
        (fun w hw => (hd w hw x).hasDerivWithinAt)
        (fun w hw => by rw [Real.norm_eq_abs]; exact hb w hw x) hu hz
      rw [slope_def_field,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hzu))]
      simpa only [Real.norm_eq_abs] using hm
    exact (abs_sub _ _).trans (by linarith only [h,hb u hu x])
  · exact fun x => hasDerivAt_iff_tendsto_slope.mp (hd u hu x)

end HighDimPolya.Quantitative
end
end
