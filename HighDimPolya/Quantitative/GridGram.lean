/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.GridPiece
public import HighDimPolya.Quantitative.GridInverse
public import HighDimPolya.Quantitative.SliceSupport
import Mathlib.Tactic

/-! # Signed trace representation and measurability of a grid energy -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {e : Fin L → Fin d}


open ContinuousLinearMap
open scoped InnerProductSpace Topology
variable {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)]
variable {δ t y : ℝ}
local notation "H" => RestrictedRows16 (retainedRow16 e)
namespace GridInstance16
variable (G : GridInstance16 e Ω)
  (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d)) (hy : y ∈ levelRange d)
  (he : Function.Injective e) (hδ : 0 < δ)

variable {κ : Type*} (b : HilbertBasis κ ℂ (RestrictedRows16 (retainedRow16 e)))
  (p : Slice16 d L)
local notation "X₁" => Prod.fst (gridPair16 p)
local notation "X₂" => Prod.snd (gridPair16 p)
local notation "R₀" => H →L[ℂ] H

def sliceFour16 (R : R₀) (hr : hilbertSchmidtEnergy R b < ⊤) (z : Draw d) (δ : ℝ) :=
  fourTrace16 b hr (fun σ => G.localRes16 hd ht hy he X₁ z σ δ)
    (fun σ => G.localRes16 hd ht hy he X₂ z σ δ)

def fixedCost16 (R : R₀) (z : Draw d) (δ : ℝ) : ℝ≥0∞ :=
  if hr : hilbertSchmidtEnergy R b < ⊤ then
    ENNReal.ofReal ((G.sliceFour16 hd ht hy he b p R hr z δ).re / (-4 * gridWeight16 X₁ ^ 2))
  else 0

include hδ in
theorem fixedCost16_measurable (R : R₀) :
    Measurable fun z => G.fixedCost16 hd ht hy he b p R z δ := by
  unfold fixedCost16
  by_cases hr : hilbertSchmidtEnergy R b < ⊤
  · simp only [dite_eq_left hr]
    have hc : Continuous (fun z => G.sliceFour16 hd ht hy he b p R hr z δ) := by
      refine fourTrace16_continuous b hr (X := fun z σ => G.localRes16 hd ht hy he X₁ z σ δ)
        (Y := fun z σ => G.localRes16 hd ht hy he X₂ z σ δ) ?_ ?_
      · exact fun _ h => G.localRes16_continuous hd ht hy he hδ X₁ h
      · exact fun _ h => G.localRes16_continuous hd ht hy he hδ X₂ h
    exact (hc.re.measurable.div_const _).ennreal_ofReal
  simp only [dite_eq_right hr]
  exact measurable_const


def fixedBlock16 (R : R₀) (T : RotationData16 d (AllRows16 d L)) :=
  weightedBlock16 (G.gridColumn16 T hδ)
    (liftedPieces16 (gridLocal16 e G.J T) (fun _ _ => R)) X₁ X₂

include hδ in
theorem sliceFour16_eq {R : R₀} (hr : hilbertSchmidtEnergy R b < ⊤)
    {z : Draw d} (hz : ∀ j k, z j k ∈ Icc (0:ℝ) 1) :
    let E := hilbertSchmidtEnergy (G.fixedBlock16 hδ p R (gridDraw16 hd ht hy he hz)) b
    E < ⊤ ∧ G.sliceFour16 hd ht hy he b p R hr z δ =
      -4 * (gridWeight16 X₁:ℂ)^2 * (E.toReal:ℂ) := by
  intro E
  let T := gridDraw16 hd ht hy he hz
  have h₁ := weightedBlock16_gram b (G.gridColumn16 T hδ) (gridLocal16 e G.J T)
    (fun _ _ => R) X₁ X₂ (gridLocal16_selfAdjoint _ _ _ _) hr
  have h₂ := pairTrace16_signed b hr (fun σ => G.localRes16 hd ht hy he X₁ z σ δ)
    (fun σ => G.localRes16 hd ht hy he X₂ z σ δ)
    (G.localRes16_difference hd ht hy he hδ X₁ hz) (G.localRes16_difference hd ht hy he hδ X₂ hz)
  exact ⟨h₁.1,h₂.symm.trans (congrArg (-4 * (gridWeight16 X₁:ℂ)^2 * ·) h₁.2)⟩

include hδ in
theorem fixedCost16_eq {R : R₀} (hr : hilbertSchmidtEnergy R b < ⊤)
    {z : Draw d} (hz : ∀ j k, z j k ∈ Icc (0:ℝ) 1) :
    G.fixedCost16 hd ht hy he b p R z δ =
      hilbertSchmidtEnergy (G.fixedBlock16 hδ p R (gridDraw16 hd ht hy he hz)) b := by
  obtain ⟨hfin,hg⟩ := G.sliceFour16_eq hd ht hy he hδ b p hr hz
  have ht₀ := gridWeight16_pos G.P.hρ X₁
  have ht' : 4 * gridWeight16 X₁ ^ 2 ≠ 0 := by
    exact mul_ne_zero (by norm_num) (by positivity)
  rw [fixedCost16,dite_eq_left hr,hg,← Complex.ofReal_pow]
  simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  norm_num
  rw [mul_div_cancel_left₀ _ ht',ENNReal.ofReal_toReal hfin.ne]


theorem fixedCost16_gram {R : R₀} (hr : hilbertSchmidtEnergy R b < ⊤)
    {z : Draw d} (hz : ∀ j k, z j k ∈ Icc (0:ℝ) 1) (hδ : 0 < δ) :
    let E := G.fixedCost16 hd ht hy he b p R z δ
    E ≠ ⊤ ∧ G.sliceFour16 hd ht hy he b p R hr z δ =
      -4 * (gridWeight16 X₁:ℂ)^2 * (E.toReal:ℂ) := by
  obtain ⟨hfin,hg⟩ := G.sliceFour16_eq hd ht hy he hδ b p hr hz
  dsimp only
  rw [G.fixedCost16_eq hd ht hy he hδ b p hr hz]
  exact ⟨hfin.ne,hg⟩

lemma fixedCost16_zero (z : Draw d) (δ : ℝ) :
    G.fixedCost16 hd ht hy he b p 0 z δ = 0 := by
  have h0 : hilbertSchmidtEnergy (0:R₀) b < ⊤ := by simp [hilbertSchmidtEnergy]
  simp [fixedCost16,h0,sliceFour16,fourTrace16,fourValues16,pairTrace16_apply,hsProductTrace]

variable {ι : AllRows16 d L → Type*} [∀ i, Countable (ι i)]
  (u : ∀ i, HilbertBasis (ι i) ℂ (PhysicalShiftBlockSpace (retainedRow16 e) i))

theorem gridPieceCost16_ae_eq (K : KernelFamily16 e Ω) :
    G.gridPieceCost16 (pairedBlockBasis u) K hd ht hy he hδ p =ᵐ[drawLaw d]
      fun z => G.fixedCost16 hd ht hy he (pairedBlockBasis u) p
        (sliceBlock16 K G.J G.P.hs G.P.hf z p) z δ := by
  filter_upwards [ae_draw_mem d] with z hz
  rw [gridPieceCost16,dite_eq_left hz,G.fixedCost16_eq hd ht hy he hδ _ _
    (sliceBlock16_finite K G.J G.P.hs G.P.hf u z p) hz]
  simp only [fixedBlock16,weightedBlock16,liftedPieces16,gridR16_pair]

theorem gridPieceCost16_measurable (K : KernelFamily16 e Ω) :
    AEMeasurable (G.gridPieceCost16 (pairedBlockBasis u) K hd ht hy he hδ p) (drawLaw d) := by
  refine AEMeasurable.congr ?_ (G.gridPieceCost16_ae_eq hd ht hy he hδ p u K).symm
  exact (sliceBlock16_measurable K G.J G.P.hs G.P.hf p
    (fun R z => G.fixedCost16 hd ht hy he (pairedBlockBasis u) p R z δ)
    (fun _ => G.fixedCost16_measurable hd ht hy he hδ _ p _)).aemeasurable

end GridInstance16

end HighDimPolya.Quantitative
end
end
