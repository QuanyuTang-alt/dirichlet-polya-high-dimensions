/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.GridPiece
public import HighDimPolya.Quantitative.SliceGram

/-! # Reindexing the pencil energy by grid scale and summing the slice estimates -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set ContinuousLinearMap Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {e : Fin L → Fin d} {Ω : Set (Ambient d)}
  [IsFiniteMeasure (volume.restrict Ω)] {δ t y : ℝ}

namespace GridInstance16
variable (G : GridInstance16 e Ω)

theorem gridPencilCost16_series {κ : Type*}
    (u : HilbertBasis κ ℂ (RestrictedRows16 (retainedRow16 e))) (K : KernelFamily16 e Ω)
    (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    (hy : y ∈ levelRange d) (he : Function.Injective e) (hδ : 0 < δ) :
    G.gridPencilCost16 u K hd ht hy he hδ =
      fun z => ∑' p : Slice16 d L, G.gridPieceCost16 u K hd ht hy he hδ p z := by
  funext z
  by_cases hz : ∀ j k, z j k ∈ Icc 0 1
  · rw [gridPencilCost16,dite_eq_left hz,gridPencilCostAt16,pencilCost16]
    simp_rw [gridPieceCost16,dite_eq_left hz]
    symm
    apply gridPair16_injective.tsum_eq (f := fun p : GridIndex16 d L × GridIndex16 d L =>
      hilbertSchmidtEnergy (weightedBlock16 (G.gridColumn16 (gridDraw16 hd ht hy he hz) hδ)
        (liftedPieces16 (gridLocal16 e G.J (gridDraw16 hd ht hy he hz))
          (gridR16 K G.J G.P.hs G.P.hf z)) p.1 p.2) u)
    rintro ⟨i,j⟩ hij
    by_contra hn
    apply hij
    simp [weightedBlock16,liftedPieces16,gridR16_zero K G.J G.P.hs G.P.hf z hn,
      hilbertSchmidtEnergy]
  · simp only [gridPencilCost16,gridPieceCost16,dite_eq_right hz,tsum_zero]

private theorem sum_lintegral16_le {ι X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) (f : ι → X → ℝ≥0∞) :
    (∑ i ∈ s, ∫⁻ x, f i x ∂μ) ≤ ∫⁻ x, ∑ i ∈ s, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

variable {κ : AllRows16 d L → Type} [∀ i, Countable (κ i)]
    (b : ∀ i, HilbertBasis (κ i) ℂ (PhysicalShiftBlockSpace (retainedRow16 e) i))
    (K : KernelFamily16 e Ω)

theorem slice_average16_le (n : ℕ) :
    (∑ p : Piece16 L (gridSize d n), ∫⁻ z, hilbertSchmidtEnergy
      (sliceBlock16 K G.J G.P.hs G.P.hf z ⟨n,p⟩) (pairedBlockBasis b) ∂drawLaw d) ≤
        scaleEnergy16 e G.J Ω n :=
  (sum_lintegral16_le Finset.univ (fun p z => hilbertSchmidtEnergy
    (sliceBlock16 K G.J G.P.hs G.P.hf z ⟨n,p⟩) (pairedBlockBasis b))).trans
      (sliceBlock16_average K G.J G.P.hs G.P.hf b n)

theorem slice_sum16_le (A : ℝ) :
    (∑' p : Slice16 d L, ENNReal.ofReal (A * (L:ℝ)^2 * (dyadicStep (width d) p.1)⁻¹^12) *
      ∫⁻ z, hilbertSchmidtEnergy (sliceBlock16 K G.J G.P.hs G.P.hf z p) (pairedBlockBasis b)
        ∂drawLaw d) ≤
      ∑' n, ENNReal.ofReal (A * (L:ℝ)^2 * (dyadicStep (width d) n)⁻¹^12) *
        scaleEnergy16 e G.J Ω n := by
  rw [tsum_sigma (β := fun n => Piece16 L (gridSize d n))
    (fun n p => ENNReal.ofReal (A * (L:ℝ)^2 * (dyadicStep (width d) n)⁻¹^12) *
      ∫⁻ z, hilbertSchmidtEnergy (sliceBlock16 K G.J G.P.hs G.P.hf z ⟨n,p⟩) (pairedBlockBasis b)
        ∂drawLaw d)]
  apply tsum_le_tsum
  intro n
  dsimp only
  rw [tsum_fintype,← Finset.mul_sum]
  exact mul_le_mul_right (G.slice_average16_le b K n) _

theorem gridEnergy16_total {A : ℝ} (hA : 0 ≤ A) (hu : 1 ≤ (d:ℝ) * width d ^ 15) :
    (∑' p : Slice16 d L, ENNReal.ofReal (A * (L:ℝ)^2 * (dyadicStep (width d) p.1)⁻¹^12) *
      ∫⁻ z, hilbertSchmidtEnergy (sliceBlock16 K G.J G.P.hs G.P.hf z p) (pairedBlockBasis b)
        ∂drawLaw d) ≤ ENNReal.ofReal
      ((16/15)*A*(L:ℝ)^2 * pairConstant16 L * scale d^22 * width d^3 * quantumHeatScale Ω) := by
  apply (G.slice_sum16_le b K A).trans
  have hw := G.P.hρ
  have hp : 0 ≤ A*(L:ℝ)^2*width d^2 := by positivity
  have he := weighted_energy16 G.P.hd G.P.hL G.P.hs G.P.hp G.P.hf G.P.ha.1 G.P.ha.2 G.J hw hu
  apply le_trans _ ((mul_le_mul_right he (ENNReal.ofReal (A*(L:ℝ)^2*width d^2))).trans_eq ?_)
  · rw [← ENNReal.tsum_mul_left]
    apply le_of_eq
    apply tsum_congr
    intro n
    rw [← mul_assoc,← ENNReal.ofReal_mul hp]
    congr 2
    field_simp
  · rw [← ENNReal.ofReal_mul hp]
    congr 1
    ring

end GridInstance16

def gridEnergyConstant16 (A : ℝ) := (16/15)*A*(3840000^16 * rotationEnergyConstant16)

theorem gridEnergyConstant16_nonneg {A : ℝ} (hA : 0 ≤ A) :
    0 ≤ gridEnergyConstant16 A := by
  have hc := rotationEnergyConstant16_nonneg
  unfold gridEnergyConstant16
  positivity

private theorem gridEnergy16_arithmetic {A q : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q)
    (hd : 1 ≤ (d:ℝ)) (hw : 0 < width d) (hs : 1 ≤ scale d) :
    (16/15)*A*(retainedDim d:ℝ)^2 * pairConstant16 (retainedDim d) * scale d^22 * width d^3 * q ≤
      gridEnergyConstant16 A * (1 + Real.log d)^104 * scale d^22 * width d^3 * q := by
  have hq' := pairConstant16_nonneg (retainedDim d)
  have hs' := zero_lt_one.trans_le hs
  have hl := Real.log_nonneg hd
  have hc := rotationEnergyConstant16_nonneg
  calc
    _ ≤ (16/15)*A*((1 + Real.log d)^2)^2 *
        (3840000^16 * rotationEnergyConstant16 * (1+Real.log d)^100) * scale d^22 * width d^3 * q := by
      gcongr
      · exact retainedDim_le hd
      · exact pairConstant16_log hd
    _ = _ := by unfold gridEnergyConstant16; ring

theorem gridEnergyEstimate16_of_piece {A : ℝ} (hA : 0 ≤ A) (h : GridPieceEstimate16 A) :
    GridEnergyEstimate16 (gridEnergyConstant16 A) 104 := by
  filter_upwards [h,scale_estimates 1] with d hp hs
  intro hd Ω _ e he G t ht y hy κ _ b K δ hδ
  have hpiece := hp hd Ω e he G t ht y hy κ b K δ hδ
  have hmeas := fun p => (hpiece p).1
  dsimp only
  rw [G.gridPencilCost16_series]
  refine ⟨AEMeasurable.tsum hmeas,?_⟩
  rw [lintegral_tsum hmeas]
  apply (tsum_le_tsum (fun p => (hpiece p).2)).trans
  apply (G.gridEnergy16_total b K hA hs.2.2.1).trans
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast trialLarge_pos hd
  exact ENNReal.ofReal_le_ofReal (gridEnergy16_arithmetic hA
    (quantumHeatScale_pos G.P.pos G.P.hs G.P.hp G.P.hf).le hd' hs.1 hs.2.1)

end HighDimPolya.Quantitative
end
end
