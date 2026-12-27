/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.PencilTrace
import Mathlib.Tactic

/-! # An extended nonnegative cost for the full array of localized operators -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false


open ContinuousLinearMap Module
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H} {a δ : ℝ}

variable {S T V K D : H →L[ℂ] H}


variable {ι κ : Type*}
open scoped Topology

lemma energy16_hasSum (u : HilbertBasis κ ℂ H) (M : H →L[ℂ] H)
    (hm : hilbertSchmidtEnergy M u < ⊤) :
    HasSum (fun i => ‖adjoint M (u i)‖^2) (hilbertSchmidtEnergy M u).toReal := by
  rw [← hilbertSchmidtEnergy_adjoint M u u] at hm ⊢
  rw [hilbertSchmidtEnergy_toReal_eq_tsum _ _ hm]
  apply Summable.hasSum
  exact (ENNReal.summable_toReal hm.ne).congr fun i => ENNReal.toReal_ofReal (sq_nonneg _)

def pencilCost16 (u : HilbertBasis κ ℂ H) (M : ι → ι → H →L[ℂ] H) :=
  ∑' p : ι × ι, hilbertSchmidtEnergy (M p.1 p.2) u

lemma pencilCost16_le (u : HilbertBasis κ ℂ H) (M : ι → ι → H →L[ℂ] H)
    (hf : pencilCost16 u M < ⊤) :
    (∀ i j, HasSum (fun k => ‖adjoint (M i j) (u k)‖^2)
      (hilbertSchmidtEnergy (M i j) u).toReal) ∧
    ∀ s : Finset ι, ∑ i ∈ s, ∑ j ∈ s, (hilbertSchmidtEnergy (M i j) u).toReal ≤
      (pencilCost16 u M).toReal := by
  let f (p : ι × ι) := hilbertSchmidtEnergy (M p.1 p.2) u
  have hh (p) : f p < ⊤ := lt_of_le_of_lt (le_tsum f p) hf
  refine ⟨fun i j => energy16_hasSum u _ (hh (i,j)),fun s => ?_⟩
  have h := ENNReal.toReal_mono hf.ne (sum_le_tsum (f := f) (s ×ˢ s))
  rw [ENNReal.toReal_sum (fun p _ => (hh p).ne),Finset.sum_product] at h
  exact h

def liftedPieces16 (V : ι → H →L[ℂ] H) (R : ι → ι → H →L[ℂ] H) (i j : ι) :=
  V i * R i j * V j

theorem liftedPieces16_tendsto (K V : ι → H →L[ℂ] H) (R : ι → ι → H →L[ℂ] H)
    (hT : IsSelfAdjoint T) (hv : ∀ i, IsSelfAdjoint (V i))
    (hc : ∀ i, V i*K i = K i*T)
    (hr : ∀ x : H, Tendsto (fun s : Finset ι => ∑ i ∈ s, ∑ j ∈ s, ⟪R i j (K j x),K i x⟫_ℂ)
      atTop (𝓝 ⟪A x,x⟫_ℂ)) (x : H) :
    Tendsto (fun s : Finset ι =>
      ∑ i ∈ s, ∑ j ∈ s, ⟪liftedPieces16 V R i j (K j x),K i x⟫_ℂ) atTop
      (𝓝 ⟪(T*A*T) x,x⟫_ℂ) := by
  rw [sandwich_inner16 hT]
  refine (hr (T x)).congr fun s => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change _ = ⟪V i (R i j (V j (K j x))),K i x⟫_ℂ
  rw [← adjoint_inner_right (V i),isSelfAdjoint_iff'.mp (hv i),
    show V j (K j x) = K j (T x) from DFunLike.congr_fun (hc j) x,
    show V i (K i x) = K i (T x) from DFunLike.congr_fun (hc i) x]

end HighDimPolya.Quantitative
end
end
