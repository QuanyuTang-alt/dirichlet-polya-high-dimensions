/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.PartitionAE
import Mathlib.Tactic

/-! # Matrix elements of the selected Hilbert–Schmidt kernels -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false


open scoped InnerProductSpace ComplexConjugate
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
  {k : X → Y → ℂ}

omit [SFinite μ] in
theorem IntegralKernel16.memLp (T : IntegralKernel16 μ ν k)
    (hm : Measurable (Function.uncurry k)) : MemLp (Function.uncurry k) 2 (μ.prod ν) := by
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  refine ⟨hm.aestronglyMeasurable.norm.pow 2,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _),
    lintegral_prod _ (hm.norm.pow_const 2).ennreal_ofReal.aemeasurable]
  have hl := (memLp_two_iff_integrable_sq_norm T.lp.aestronglyMeasurable).mp T.lp
  have hh := (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).mp hl.2
  refine lt_of_eq_of_lt (lintegral_congr fun x => ?_) hh
  rw [ofReal_sq_norm_L2]
  apply lintegral_congr_ae
  filter_upwards [T.coe x] with y hy
  rw [hy,RCLike.norm_conj]
  rfl

def kernelForm16 (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) (k : X → Y → ℂ)
    (p : X × Y) : ℂ := conj (u p.1) * (k p.1 p.2 * v p.2)

omit [SFinite μ] in
theorem IntegralKernel16.integrable (T : IntegralKernel16 μ ν k)
    (hm : Measurable (Function.uncurry k)) (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
    Integrable (kernelForm16 u v k) (μ.prod ν) := by
  let a := fun p : X × Y => conj (u p.1) * v p.2
  have h : MemLp a 2 (μ.prod ν) := by
    have h₁ : StronglyMeasurable a := (Complex.continuous_conj.comp_stronglyMeasurable
      ((Lp.stronglyMeasurable u).comp_measurable (measurable_fst (β := Y)))).mul
        ((Lp.stronglyMeasurable v).comp_measurable measurable_snd)
    rw [memLp_two_iff_integrable_sq_norm h₁.aestronglyMeasurable]
    simp only [a,norm_mul,RCLike.norm_conj,mul_pow]
    exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)).mul_prod
      ((memLp_two_iff_integrable_sq_norm (Lp.memLp v).aestronglyMeasurable).mp (Lp.memLp v))
  refine (h.integrable_mul (T.memLp hm)).congr (ae_of_all _ fun p => ?_)
  simp only [Pi.mul_apply,a,kernelForm16]
  change conj (u p.1) * v p.2 * k p.1 p.2 = _
  ring

theorem IntegralKernel16.form (T : IntegralKernel16 μ ν k) (hm : Measurable (Function.uncurry k))
    (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
    ⟪u,T.op v⟫_ℂ = ∫ p, kernelForm16 u v k p ∂μ.prod ν := by
  rw [integral_prod _ (T.integrable hm u v),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [T.eval v] with x hx
  rw [hx,RCLike.inner_apply,mul_comm]
  exact (integral_const_mul _ _).symm

variable {d L : ℕ} {e : Fin L → Fin d} {Ω : Set (Ambient d)}

theorem sliceForm_hasSum16 (T : KernelFamily16 e Ω)
    (hL : 0 < L) (he : Function.Injective e) (J : PlaneList L) (hw : 0 < width d)
    (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (i j : Fin L) :
    ∀ᵐ z ∂drawLaw d, ∀ (u : Lp ℂ 2 (rowMeasure16 e i)) (v : Lp ℂ 2 (rowMeasure16 e j)),
      HasSum (fun p : Slice16 d L =>
        ⟪u,(sliceKernel16 T J (width d) p.1 p.2 hs hf z i j).op v⟫_ℂ)
        (∫ r, kernelForm16 u v (residualKernel16 e Ω i j) r
          ∂(rowMeasure16 e i).prod (rowMeasure16 e j)) := by
  filter_upwards [fullSlice_exists_ae hL he J hw] with z hz
  intro u v
  let μ := (rowMeasure16 e i).prod (rowMeasure16 e j)
  let f := fun (p : Slice16 d L) (ξ η : Ambient d) => sliceEntry16 e J (width d) p.1 p.2 Ω ξ η z i j
  have hm (p) : Measurable (Function.uncurry (f p)) :=
    sliceEntry16_measurable e J _ _ _ hs hf _ _ measurable_const measurable_fst measurable_snd
  have hz' : ∀ᵐ r ∂μ, activePair16 e r.1 r.2 → ∃ q, fullSlice16 e J q r.1 r.2 z := by
    rw [show μ = _ from Measure.prod_restrict _ _]
    exact ae_restrict_of_ae hz
  have hdom := (T i j).integrable (rotationKernel16_continuous e hs hf _ _).measurable u v
  let g (p : Slice16 d L) := kernelForm16 u v (f p)
  have heq (p : Slice16 d L) :
      ⟪u,(sliceKernel16 T J (width d) p.1 p.2 hs hf z i j).op v⟫_ℂ = ∫ r, g p r ∂μ :=
    IntegralKernel16.form _ (hm p) u v
  simp_rw [heq]
  have hg (p) : Integrable (g p) μ :=
    (sliceKernel16 T J (width d) p.1 p.2 hs hf z i j).integrable (hm p) u v
  have hb (r : Ambient d × Ambient d)
      (h : activePair16 e r.1 r.2 → ∃ q, fullSlice16 e J q r.1 r.2 z) :
      HasSum (fun p => ‖g p r‖) ‖kernelForm16 u v (residualKernel16 e Ω i j) r‖ :=
    fullSlice_hasSum (fun w => ‖conj (u r.1) * (w * v r.2)‖) (by simp) h Ω i j
  refine hasSum_integral_of_dominated_convergence (fun p r => ‖g p r‖)
    (fun p => (hg p).1) (fun _ => ae_of_all _ fun _ => le_rfl)
    (hz'.mono fun r h => (hb r h).summable) ?_ ?_
  · have h₁ : AEStronglyMeasurable (fun r => ∑' p, ‖g p r‖) μ :=
      .tsum (fun p => (hg p).aestronglyMeasurable.norm)
    refine hdom.norm.mono' h₁ ?_
    filter_upwards [hz'] with r h
    rw [(hb r h).tsum_eq,Real.norm_of_nonneg (norm_nonneg _)]
    by_cases ha : activePair16 e r.1 r.2
    · obtain ⟨q,hq⟩ := h ha
      have hl := sliceEntry16_le e J (width d) q.1 q.2 Ω r.1 r.2 z i j
      rw [fullSlice_entry,ite_eq_left hq] at hl
      simp only [kernelForm16,norm_mul]
      gcongr
    simp [kernelForm16,residualKernel16_inactive Ω i j ha]
    positivity
  · filter_upwards [hz'] with r h
    exact fullSlice_hasSum (fun w => conj (u r.1)*(w*v r.2)) (by simp) h Ω i j

end HighDimPolya.Quantitative
end
end
