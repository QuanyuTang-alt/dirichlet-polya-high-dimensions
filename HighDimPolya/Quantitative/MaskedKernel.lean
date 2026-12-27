/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.Slices
import Mathlib.Tactic

/-! # Measurable restrictions of Hilbert–Schmidt kernels -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false


open scoped InnerProductSpace ComplexConjugate
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite ν]

/-- Joint measurability implies strong measurability of the L² sections.
The countable basis is only needed on the input space. -/
lemma measurable_sections16 {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 ν))
    (u : X → Lp ℂ 2 ν) {f : X → Y → ℂ}
    (hf : Measurable (Function.uncurry f)) (hu : ∀ x, (u x : Y → ℂ) =ᵐ[ν] f x) :
    StronglyMeasurable u := by
  have h (i) : StronglyMeasurable (fun x => (b.repr (u x)) i) := by
    have eq : (fun x => (b.repr (u x)) i) =
        fun x => ∫ y, ⟪(b i : Y → ℂ) y,f x y⟫_ℂ ∂ν := by
      funext x
      rw [b.repr_apply_apply,L2.inner_def]
      exact integral_congr_ae ((hu x).mono (fun _ h => by dsimp; rw [h]))
    rw [eq]
    apply StronglyMeasurable.integral_prod_right
    have hb : StronglyMeasurable (fun p : X × Y => (b i : Y → ℂ) p.2) :=
      (Lp.stronglyMeasurable _).comp_measurable measurable_snd
    exact hb.inner (𝕜 := ℂ) hf.stronglyMeasurable
  have eq : u = fun x => ∑' i, (b.repr (u x)) i • b i :=
    funext fun x => (b.hasSum_repr (u x)).tsum_eq.symm
  rw [eq]
  exact StronglyMeasurable.tsum (fun i => (h i).smul stronglyMeasurable_const)

lemma masked_sections16 {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 ν))
    {u : X → Lp ℂ 2 ν} (hu : MemLp u 2 μ)
    {f : X → Y → ℂ} (hf : Measurable (Function.uncurry f))
    (hd : ∀ x, ∀ᵐ y ∂ν, ‖f x y‖ ≤ ‖(u x : Y → ℂ) y‖) :
    ∃ g : X → Lp ℂ 2 ν, MemLp g 2 μ ∧ ∀ x, (g x : Y → ℂ) =ᵐ[ν] f x := by
  have hm (x) : MemLp (f x) 2 ν :=
    (Lp.memLp (u x)).mono
      (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (hd x)
  let g := fun x => (hm x).toLp (f x)
  have he (x) : (g x : Y → ℂ) =ᵐ[ν] f x := (hm x).coeFn_toLp
  refine ⟨g,hu.mono (measurable_sections16 b g hf he).aestronglyMeasurable ?_,he⟩
  filter_upwards with x
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [he x,hd x] with y hy hy'
  rwa [hy]

/-- Row representation of a scalar kernel, with no arbitrary choice of a
representative for the output. -/
structure IntegralKernel16 (μ : Measure X) (ν : Measure Y) (k : X → Y → ℂ) where
  sectionFn : X → Lp ℂ 2 ν
  lp : MemLp sectionFn 2 μ
  coe : ∀ x, (sectionFn x : Y → ℂ) =ᵐ[ν] fun y => conj (k x y)

variable {k : X → Y → ℂ}
def IntegralKernel16.op (T : IntegralKernel16 μ ν k) :=
  l2KernelEvaluation μ T.sectionFn T.lp

omit [SFinite ν] in
theorem IntegralKernel16.eval (T : IntegralKernel16 μ ν k) (v : Lp ℂ 2 ν) :
    (T.op v : X → ℂ) =ᵐ[μ] fun x => ∫ y, k x y * v y ∂ν := by
  refine (l2KernelEvaluation_coeFn _ _ _ v).trans ?_
  filter_upwards with x
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [T.coe x] with y hy
  simp only [hy,RCLike.inner_apply,Complex.conj_conj,mul_comm]

omit [SFinite ν] in
theorem IntegralKernel16.energy (T : IntegralKernel16 μ ν k) {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) :
    hilbertSchmidtEnergy T.op b = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖k x y‖^2) ∂ν ∂μ := by
  rw [op,l2KernelEvaluation_hilbertSchmidtEnergy]
  refine lintegral_congr fun x => ?_
  rw [ofReal_sq_norm_L2]
  apply lintegral_congr_ae
  filter_upwards [T.coe x] with y hy
  rw [hy,RCLike.norm_conj]

theorem IntegralKernel16.restrict_entries (T : IntegralKernel16 μ ν k)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 ν))
    {g : X → Y → ℂ} (hg : Measurable (Function.uncurry g))
    (hle : ∀ x y, ‖g x y‖ ≤ ‖k x y‖) : Nonempty (IntegralKernel16 μ ν g) := by
  have hc : Measurable (Function.uncurry (fun x y => conj (g x y))) :=
    Complex.continuous_conj.measurable.comp hg
  obtain ⟨v,hv,he⟩ := masked_sections16 b T.lp hc (fun x => (T.coe x).mono
    fun y hy => by rw [hy,RCLike.norm_conj,RCLike.norm_conj]; exact hle _ _)
  exact ⟨⟨v,hv,he⟩⟩

end HighDimPolya.Quantitative
end
end
