/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.TurnSplit

/-! # Pointwise trace budgets for the perturbation and its small part -/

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
local notation "F₂" => Lp ℂ 2 (angularFrequencyMeasure d)
local notation "Rι" => AllRows16 d L

def traceCost16 (Ω : Set (Ambient d)) :=
  4 * turnCost16 * turnMassConstant16 * scale d ^ 11 * quantumHeatScale Ω

lemma traceCost16_pos (hd : 0 < d) (hs : MeasurableSet Ω)
    (hp : 0 < volume Ω) (hf : volume Ω < ⊤) : 0 < traceCost16 Ω := by
  have ha := turnCost16_pos
  have hb := turnMassConstant16_pos
  have hc := quantumHeatScale_pos hd hs hp hf
  unfold traceCost16 scale
  positivity

lemma rootCost16_le (hd : 0 < d) (hs : MeasurableSet Ω)
    (hp : 0 < volume Ω) (hf : volume Ω < ⊤) {n c x y : ℝ} (hn : 0 ≤ n)
    (hc : 0 ≤ c) {g f : F₂} (hg : ‖g‖ ≤ x * √(turnMass16 d)) (hfy : ‖f‖ ≤ y * √(turnMass16 d)) :
    4*n * (c * turnCost16 * (quantumHeatScale Ω / radialWeylDensity d)) * ‖g‖ * ‖f‖ ≤
      n * c * x * y * traceCost16 Ω := by
  have hw := radialWeylDensity_pos hd
  have hq := quantumHeatScale_pos hd hs hp hf
  have ht := turnCost16_pos
  rw [mul_assoc _ ‖g‖]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul hg hfy (norm_nonneg _) ((norm_nonneg _).trans hg)) (by positivity)).trans_eq
  rw [mul_mul_mul_comm x,← sq,sq_sqrt (turnMass16_nonneg hd)]
  unfold traceCost16 turnMass16
  field_simp

lemma entryPart16_scale (hd : 0 < d) (hs : MeasurableSet Ω)
    (hp : 0 < volume Ω) (hf : volume Ω < ⊤) {n : ℕ} (hn : n ≤ L+2*d) {i k : Rι}
    (he : ∀ p q : RotationPlan (L+2*d), p.defect16 q (L+2*d) i k = p.defect16 q n i k)
    {c x y : ℝ} (hc : 0 ≤ c) {r : SignedPositionData d}
    (h : TurnBound16 r a n (c * turnCost16 * (quantumHeatScale Ω / radialWeylDensity d)))
    {g f : F₂} (hg : ‖g‖ ≤ x * √(turnMass16 d)) (hfy : ‖f‖ ≤ y * √(turnMass16 d)) :
    extendedTraceNorm (entryPart16 r a i k g f) ≤
      ENNReal.ofReal (n * c * x * y * traceCost16 Ω) := by
  have hw := radialWeylDensity_pos hd
  have hq := quantumHeatScale_pos hd hs hp hf
  have ht := turnCost16_pos
  apply (entryPart16_trace_le _ _ _ _ _ _).trans
  apply (h.block (by positivity) hn i k he g f).trans
  exact ENNReal.ofReal_le_ofReal (rootCost16_le hd hs hp hf (by positivity) hc hg hfy)

lemma head_defect16 {i k : Rι} (hi : i ∈ headRows16 d L) (hk : k ∈ headRows16 d L)
    (p q : RotationPlan (L+2*d)) :
    p.defect16 q (L+2*d) i k = p.defect16 q L i k := by
  obtain ⟨i,rfl,hi₀⟩ := (headRows16_iff _).mp hi
  obtain ⟨k,rfl,hk₀⟩ := (headRows16_iff _).mp hk
  exact p.defect16_first q (by omega) hi₀ hk₀

structure TurnParameters16 (a : Fin L → Fin d) (Ω : Set (Ambient d)) (ρ : ℝ) : Prop where
  hd : 16 ≤ d
  hL : 0 < L
  hLd : L ≤ d
  hs : MeasurableSet Ω
  hp : 0 < volume Ω
  hf : volume Ω < ⊤
  ha : SelectedFrame16 a Ω
  hρ : 0 < ρ
  hρ₁ : ρ ≤ 1
  hscale : (L:ℝ) ≤ d * ρ^2
  hbad : log d ≤ badRate16 * L
  hdecay : (d:ℝ)^4 * decay16 L ≤ ρ

namespace TurnParameters16
variable (P : TurnParameters16 a Ω ρ)
include P

lemma pos : 0 < d := by have := P.hd;omega

lemma cost_pos : 0 < traceCost16 Ω := traceCost16_pos P.pos P.hs P.hp P.hf

lemma decay_le : decay16 L ≤ ρ := by
  have hd : (1:ℝ) ≤ d := by exact_mod_cast P.pos
  exact (le_mul_of_one_le_left (decay16_pos _).le (one_le_pow₀ hd)).trans P.hdecay

lemma domain (n : ℕ) :
    TurnBound16 (domainPositionData P.hs P.hf) a n
      (1 * turnCost16 * (quantumHeatScale Ω / radialWeylDensity d)) := by
  rw [one_mul]
  exact domainPosition16_turn_bound P.pos P.hs P.hp P.hf a n

lemma low :
    TurnBound16 (lowPosition16 a ρ P.hs P.hf) a L
      (15*ρ * turnCost16 * (quantumHeatScale Ω / radialWeylDensity d)) := by
  rw [mul_right_comm (15:ℝ) ρ]
  exact lowPosition16_turn_bound P.pos P.hs P.hp P.hf P.ha P.hρ P.hscale

lemma full (i : Rι) : ‖fullRoot16 a i‖ ≤ 1 * √(turnMass16 d) := by
  rw [one_mul]
  exact cutRoot16_norm_le P.hd P.hL _ _

lemma near (i : Rι) : ‖nearRoot16 a i‖ ≤ 1 * √(turnMass16 d) := by
  rw [one_mul]
  exact cutRoot16_norm_le P.hd P.hL _ _

lemma far (i : Rι) : ‖farRoot16 a i‖ ≤ decay16 L * √(turnMass16 d) :=
  cutRoot16_norm_small P.hd P.hL P.ha.1 P.hbad _ (Or.inr inter_subset_right)

lemma tail {i : Rι} (hi : i ∉ headRows16 d L) :
    ‖fullRoot16 a i‖ ≤ decay16 L * √(turnMass16 d) :=
  cutRoot16_norm_small P.hd P.hL P.ha.1 P.hbad _ (Or.inl (retainedRow16_bad a hi))

variable [IsFiniteMeasure (volume.restrict Ω)]

lemma D_head {i k : Rι} (hi : i ∈ headRows16 d L) (hk : k ∈ headRows16 d L) :
    extendedTraceNorm (pairedFiniteBlockEntry (restrictedD16 P.pos a Ω) i k) ≤
      ENNReal.ofReal (L * traceCost16 Ω) := by
  rw [restrictedD16_entryPart P.pos a P.hs P.hf]
  simpa only [mul_one] using entryPart16_scale P.pos P.hs P.hp P.hf
    (Nat.le_add_right _ _) (head_defect16 hi hk) zero_le_one (P.domain L) (P.full i) (P.full k)

lemma D_tail {i k : Rι} (h : ¬ (i ∈ headRows16 d L ∧ k ∈ headRows16 d L)) :
    extendedTraceNorm (pairedFiniteBlockEntry (restrictedD16 P.pos a Ω) i k) ≤
      ENNReal.ofReal ((↑(L+2*d):ℝ) * decay16 L * traceCost16 Ω) := by
  rw [restrictedD16_entryPart P.pos a P.hs P.hf]
  by_cases hi : i ∈ headRows16 d L
  · simpa only [mul_one] using entryPart16_scale P.pos P.hs P.hp P.hf
      (i := i) (k := k) le_rfl (fun _ _ => rfl) zero_le_one (P.domain (L+2*d))
      (P.full i) (P.tail (fun hk => h ⟨hi,hk⟩))
  · simpa only [mul_one] using entryPart16_scale P.pos P.hs P.hp P.hf
      (i := i) (k := k) le_rfl (fun _ _ => rfl) zero_le_one (P.domain (L+2*d))
      (P.tail hi) (P.full k)

lemma F_head {i k : Rι} (hi : i ∈ headRows16 d L) (hk : k ∈ headRows16 d L) :
    extendedTraceNorm (pairedFiniteBlockEntry (smallPerturbation16 P.pos a ρ P.hs P.hf) i k) ≤
      ENNReal.ofReal (17 * ρ * L * traceCost16 Ω) := by
  have hr := P.hρ
  have hc := P.cost_pos
  have hδ := decay16_pos L
  have h₁ := entryPart16_scale P.pos P.hs P.hp P.hf
    (Nat.le_add_right _ _) (head_defect16 hi hk) zero_le_one (P.domain L) (P.far i) (P.full k)
  have h₂ := entryPart16_scale P.pos P.hs P.hp P.hf
    (Nat.le_add_right _ _) (head_defect16 hi hk) zero_le_one (P.domain L) (P.near i) (P.far k)
  have h₃ := entryPart16_scale P.pos P.hs P.hp P.hf
    (Nat.le_add_right _ _) (head_defect16 hi hk) (by positivity) P.low (P.near i) (P.near k)
  rw [smallPerturbation16_head _ _ _ _ _ hi hk]
  apply (extendedTraceNorm_add_le _ _).trans
  apply (add_le_add ((extendedTraceNorm_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left P.decay_le
    (Nat.cast_nonneg (α := ℝ) L)) hc.le]

lemma F_tail {i k : Rι} (h : ¬ (i ∈ headRows16 d L ∧ k ∈ headRows16 d L)) :
    extendedTraceNorm (pairedFiniteBlockEntry (smallPerturbation16 P.pos a ρ P.hs P.hf) i k) ≤
      ENNReal.ofReal ((↑(L+2*d):ℝ) * decay16 L * traceCost16 Ω) := by
  rw [smallPerturbation16_tail _ _ _ _ _ h]
  exact P.D_tail h

end TurnParameters16
end HighDimPolya.Quantitative
end
end
