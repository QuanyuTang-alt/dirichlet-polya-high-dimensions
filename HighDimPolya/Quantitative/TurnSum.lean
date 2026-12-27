/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.TurnBudget

/-! # Sum over all blocks in the weighted trace norm -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {Ω : Set (Ambient d)}
open scoped ComplexConjugate SchwartzMap

open ContinuousLinearMap

variable {L : ℕ} {a : Fin L → Fin d} {ρ : ℝ}
local notation "Rι" => AllRows16 d L

def turnSumCost16 := 130 * (4 * turnCost16 * turnMassConstant16)

lemma turnSumCost16_pos : 0 < turnSumCost16 :=
  mul_pos (by norm_num) (mul_pos (mul_pos (by norm_num) turnCost16_pos) turnMassConstant16_pos)

def turnTrace16 (a : Fin L → Fin d)
    (T : RestrictedRows16 (retainedRow16 a) →L[ℂ] RestrictedRows16 (retainedRow16 a)) :=
  ∑ i, ∑ k, (rowCost16 i + rowCost16 k) * (extendedTraceNorm (pairedFiniteBlockEntry T i k)).toReal

lemma head_sum16 (C : ℝ) :
    (∑ i : Rι, ∑ k : Rι, if i ∈ headRows16 d L then
      (if k ∈ headRows16 d L then C else 0) else 0) = ((headRows16 d L).card:ℝ)^2 * C := by
  have hi (i : Rι) : (∑ k : Rι, if i ∈ headRows16 d L then
      (if k ∈ headRows16 d L then C else 0) else 0) =
        if i ∈ headRows16 d L then ((headRows16 d L).card:ℝ) * C else 0 := by
    by_cases h : i ∈ headRows16 d L
    · simp only [h,ite_true,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
    · simp [h]
  simp only [hi,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,sq,mul_assoc]

lemma sum_budget16 {C t : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hd : 0 < d) (hL : L ≤ d) (hδ : (d:ℝ)^4 * decay16 L ≤ t)
    (q : Rι → Rι → ℝ)
    (hh : ∀ i k, i ∈ headRows16 d L → k ∈ headRows16 d L → q i k ≤ 17 * t * L * C)
    (ho : ∀ i k, ¬(i ∈ headRows16 d L ∧ k ∈ headRows16 d L) →
      q i k ≤ (↑(L+2*d):ℝ) * decay16 L * C) :
    (∑ i, ∑ k, (rowCost16 i + rowCost16 k) * q i k) ≤
      130 * (1 + (L:ℝ))^3 * C * t := by
  let H := 34 * t * L * C
  let Z := 2 * d * (↑(L+2*d):ℝ) * decay16 L * C
  have hδp := decay16_pos L
  have hz : 0 ≤ Z := by unfold Z;positivity
  have hH : 0 ≤ H := by unfold H;positivity
  have hi (i k : Rι) : (rowCost16 i + rowCost16 k) * q i k ≤
      (if i ∈ headRows16 d L then (if k ∈ headRows16 d L then H else 0) else 0) + Z := by
    by_cases h : i ∈ headRows16 d L ∧ k ∈ headRows16 d L
    · rw [ite_eq_left h.1,ite_eq_left h.2,rowCost16_head h.1,rowCost16_head h.2]
      exact ((mul_le_mul_of_nonneg_left (hh _ _ h.1 h.2)
        (by norm_num : (0:ℝ) ≤ 1+1)).trans_eq (by unfold H;ring : (1+1)*(17*t*L*C)=H)).trans
        (le_add_of_nonneg_right hz)
    · apply le_add_of_nonneg_of_le (by split_ifs <;> first | exact hH | exact le_rfl)
      have hc : rowCost16 i + rowCost16 k ≤ 2 * d := by
        rw [two_mul];exact add_le_add (rowCost16_le hd _) (rowCost16_le hd _)
      apply (mul_le_mul_of_nonneg_left (ho i k h)
        (add_nonneg (rowCost16_nonneg _) (rowCost16_nonneg _))).trans
      exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by unfold Z;ring)
  apply (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k _ => hi i k))).trans
  simp only [Finset.sum_add_distrib,head_sum16,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hc : (Fintype.card (AllRows16 d L):ℝ) ≤ 4*d := by
    norm_cast
    simp only [AllRows16,RotationIndex16,Fintype.card_option,Fintype.card_fin]
    omega
  have hm : (↑(L+2*d):ℝ) ≤ 3*d := by norm_cast;omega
  have h₁ : ((headRows16 d L).card:ℝ)^2 * H ≤ 34 * t * L^3 * C := by
    apply (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (show ((headRows16 d L).card:ℝ) ≤ L by
        exact_mod_cast headRows16_card d L) 2) hH).trans_eq
    unfold H
    ring
  have h₂ : (Fintype.card (AllRows16 d L):ℝ) * (Fintype.card (AllRows16 d L) * Z) ≤
      96 * t * C := by
    calc
      _ ≤ (4*d) * (4*d * (2*d*(3*d) * decay16 L * C)) := by unfold Z;gcongr
      _ = 96 * ((d:ℝ)^4 * decay16 L) * C := by ring
      _ ≤ _ := by gcongr
  apply (add_le_add h₁ h₂).trans
  have hp : 34 * (L:ℝ)^3 + 96 ≤ 130 * (1 + (L:ℝ))^3 := by
    linarith only [show 0 ≤ (L:ℝ)^3 by positivity, sq_nonneg (L:ℝ),Nat.cast_nonneg (α := ℝ) L]
  exact (by ring : 34*t*L^3*C + 96*t*C = (34*(L:ℝ)^3+96)*C*t).le.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hC) ht)

namespace TurnParameters16
variable (P : TurnParameters16 a Ω ρ) [IsFiniteMeasure (volume.restrict Ω)]
include P

theorem D_traceClass (i k : AllRows16 d L) :
    IsTraceClass (pairedFiniteBlockEntry (restrictedD16 P.pos a Ω) i k) := by
  by_cases h : i ∈ headRows16 d L ∧ k ∈ headRows16 d L
  · exact (P.D_head h.1 h.2).trans_lt ENNReal.ofReal_lt_top
  · exact (P.D_tail h).trans_lt ENNReal.ofReal_lt_top

theorem F_traceClass (i k : AllRows16 d L) :
    IsTraceClass (pairedFiniteBlockEntry (smallPerturbation16 P.pos a ρ P.hs P.hf) i k) := by
  by_cases h : i ∈ headRows16 d L ∧ k ∈ headRows16 d L
  · exact (P.F_head h.1 h.2).trans_lt ENNReal.ofReal_lt_top
  · exact (P.F_tail h).trans_lt ENNReal.ofReal_lt_top

theorem D_sum :
    turnTrace16 a (restrictedD16 P.pos a Ω) ≤
      turnSumCost16 * (1+(L:ℝ))^3 * scale d^11 * quantumHeatScale Ω := by
  have hc := P.cost_pos
  have h₀ := decay16_pos L
  unfold turnTrace16
  apply (sum_budget16 hc.le zero_le_one P.pos P.hLd (P.hdecay.trans P.hρ₁)
    (fun i k => (extendedTraceNorm (pairedFiniteBlockEntry (restrictedD16 P.pos a Ω) i k)).toReal)
    ?_ ?_).trans_eq
  · unfold turnSumCost16 traceCost16
    ring
  · intro i k hi hk
    apply (ENNReal.toReal_le_of_le_ofReal (by positivity) (P.D_head hi hk)).trans
    gcongr
    linarith
  · intro i k h
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (P.D_tail h)

theorem F_sum :
    turnTrace16 a (smallPerturbation16 P.pos a ρ P.hs P.hf) ≤
      turnSumCost16 * (1+(L:ℝ))^3 * scale d^11 * quantumHeatScale Ω * ρ := by
  have hc := P.cost_pos
  have hr := P.hρ
  have h₀ := decay16_pos L
  unfold turnTrace16
  apply (sum_budget16 hc.le hr.le P.pos P.hLd P.hdecay
    (fun i k => (extendedTraceNorm (pairedFiniteBlockEntry
      (smallPerturbation16 P.pos a ρ P.hs P.hf) i k)).toReal)
    ?_ ?_).trans_eq
  · unfold turnSumCost16 traceCost16
    ring
  · intro i k hi hk
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (P.F_head hi hk)
  · intro i k h
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (P.F_tail h)

end TurnParameters16
end HighDimPolya.Quantitative
end
end
