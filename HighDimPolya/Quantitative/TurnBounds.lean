/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.TurnBlock

/-! # Trace estimates for the full and leading rotation blocks -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {Ω : Set (Ambient d)}
open scoped ComplexConjugate SchwartzMap

local notation "F₂" => Lp ℂ 2 (angularFrequencyMeasure d)

variable {L : ℕ}
local notation "Rι" => Option (RotationIndex16 d L)

def TurnBound16 (r : SignedPositionData d) (a : Fin L → Fin d) (n : ℕ) (C : ℝ) : Prop :=
  ∀ j : RotationIndex16 d L, j.val < n → ∀ (sine : Bool) (g f : F₂),
    extendedTraceNorm (weightedCommutator16 r (turnMask16 a j sine) g f) ≤
      ENNReal.ofReal (C * ‖g‖ * ‖f‖)

variable {a : Fin L → Fin d} {r : SignedPositionData d} {n : ℕ} {C : ℝ}

lemma TurnBound16.piece (h : TurnBound16 r a n C) (hC : 0 ≤ C)
    {j : RotationIndex16 d L} (hj : j.val < n) (i k : Rι) (g f : F₂)
    (sine : Bool) (b c : Rι) :
    extendedTraceNorm (pieceBlock16 r a n j i k g f sine b c) ≤
      ENNReal.ofReal (C * ‖g‖ * ‖f‖) := by
  apply (h j hj sine _ _).trans
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul (mul_le_mul_of_nonneg_left (mask16_norm_le _ _) hC)
    (mask16_norm_le _ _) (norm_nonneg _) (by positivity)

lemma TurnBound16.turn (h : TurnBound16 r a n C) (hC : 0 ≤ C)
    {j : RotationIndex16 d L} (hj : j.val < n) (i k : Rι) (g f : F₂) :
    extendedTraceNorm (turnBlock16 r a n j i k g f) ≤
      ENNReal.ofReal (4*C * ‖g‖ * ‖f‖) := by
  have hp := h.piece hC hj i k g f
  have h₁ := (extendedTraceNorm_sub_le _ _).trans
    (add_le_add (hp false none none) (hp true none (some j)))
  have h₂ := (extendedTraceNorm_add_le _ _).trans
    (add_le_add h₁ (hp true (some j) none))
  apply ((extendedTraceNorm_add_le _ _).trans
    (add_le_add h₂ (hp false (some j) (some j)))).trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

theorem TurnBound16.block (h : TurnBound16 r a n C) (hC : 0 ≤ C)
    (hn : n ≤ L+2*d) (i k : Rι)
    (he : ∀ p q : RotationPlan (L+2*d), p.defect16 q (L+2*d) i k = p.defect16 q n i k)
    (g f : F₂) :
    extendedTraceNorm (defectBlock16 r a i k g f) ≤
      ENNReal.ofReal (4*n*C * ‖g‖ * ‖f‖) := by
  rw [defectBlock16_sum r a i k g f hn he]
  apply (extendedTraceNorm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun j _ => h.turn hC
    (j := Fin.castLE hn j) j.isLt i k g f)).trans_eq
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  congr 1
  ring

theorem TurnBound16.first (h : TurnBound16 r a L C) (hC : 0 ≤ C)
    {i k : RotationIndex16 d L} (hi : i.val < L) (hk : k.val < L) (g f : F₂) :
    extendedTraceNorm (defectBlock16 r a (some i) (some k) g f) ≤
      ENNReal.ofReal (4*L*C * ‖g‖ * ‖f‖) :=
  h.block hC (by omega) _ _ (fun p q => p.defect16_first q (by omega) hi hk) g f

lemma domainPosition16_turn_bound (hd : 0 < d) (hs : MeasurableSet Ω) (hp : 0 < volume Ω)
    (hf : volume Ω < ⊤) (a : Fin L → Fin d) (n : ℕ) :
    TurnBound16 (domainPositionData hs hf) a n
      (turnCost16 * (quantumHeatScale Ω / radialWeylDensity d)) :=
  fun j _ => turnMask16_single hd hs hp hf a j

lemma lowPosition16_turn_bound (hd : 0 < d) (hs : MeasurableSet Ω) (hp : 0 < volume Ω)
    (hf : volume Ω < ⊤) (ha : SelectedFrame16 a Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (hL : (L:ℝ) ≤ d * ρ^2) :
    TurnBound16 (lowPosition16 a ρ hs hf) a L
      (15 * turnCost16 * ρ * (quantumHeatScale Ω / radialWeylDensity d)) :=
  fun _ hj => turnMask16_low hd hs hp hf ha hρ hL hj

theorem defectBlock16_domain (hd : 0 < d) (hs : MeasurableSet Ω) (hp : 0 < volume Ω)
    (hf : volume Ω < ⊤) (a : Fin L → Fin d) (i k : Rι) (g f : F₂) :
    extendedTraceNorm (defectBlock16 (domainPositionData hs hf) a i k g f) ≤
      ENNReal.ofReal (4*↑(L+2*d)*(turnCost16 * (quantumHeatScale Ω / radialWeylDensity d)) * ‖g‖ * ‖f‖) :=
  (domainPosition16_turn_bound hd hs hp hf a _).block
    (mul_nonneg turnCost16_pos.le
      (div_nonneg (quantumHeatScale_pos hd hs hp hf).le (radialWeylDensity_pos hd).le))
    le_rfl i k (fun _ _ => rfl) g f

theorem defectBlock16_domain_first (hd : 0 < d) (hs : MeasurableSet Ω) (hp : 0 < volume Ω)
    (hf : volume Ω < ⊤) (a : Fin L → Fin d)
    {i k : RotationIndex16 d L} (hi : i.val < L) (hk : k.val < L) (g f : F₂) :
    extendedTraceNorm (defectBlock16 (domainPositionData hs hf) a (some i) (some k) g f) ≤
      ENNReal.ofReal (4*L*(turnCost16 * (quantumHeatScale Ω / radialWeylDensity d)) * ‖g‖ * ‖f‖) :=
  (domainPosition16_turn_bound hd hs hp hf a L).first
    (mul_nonneg turnCost16_pos.le
      (div_nonneg (quantumHeatScale_pos hd hs hp hf).le (radialWeylDensity_pos hd).le))
    hi hk g f

theorem defectBlock16_low_first (hd : 0 < d) (hs : MeasurableSet Ω) (hp : 0 < volume Ω)
    (hf : volume Ω < ⊤) (ha : SelectedFrame16 a Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (hL : (L:ℝ) ≤ d * ρ^2)
    {i k : RotationIndex16 d L} (hi : i.val < L) (hk : k.val < L) (g f : F₂) :
    extendedTraceNorm (defectBlock16 (lowPosition16 a ρ hs hf) a (some i) (some k) g f) ≤
      ENNReal.ofReal (4*L*(15 * turnCost16 * ρ * (quantumHeatScale Ω / radialWeylDensity d)) *
        ‖g‖ * ‖f‖) :=
  (lowPosition16_turn_bound hd hs hp hf ha hρ hL).first
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) turnCost16_pos.le) hρ.le)
      (div_nonneg (quantumHeatScale_pos hd hs hp hf).le (radialWeylDensity_pos hd).le))
    hi hk g f

theorem defectBlock16_add (r s q : SignedPositionData d) (hq : ∀ x, q.value x = r.value x + s.value x)
    (a : Fin L → Fin d) (i k : Rι) (g f : F₂) :
    defectBlock16 q a i k g f = defectBlock16 r a i k g f + defectBlock16 s a i k g f := by
  simp only [defectBlock16,r.fourierProduct_add s q hq,Finset.sum_add_distrib]
  split_ifs <;> abel

theorem defectBlock16_high_split (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (a : Fin L → Fin d) (ρ : ℝ) (i k : Rι) (g f : F₂) :
    defectBlock16 (domainPositionData hs hf) a i k g f =
      defectBlock16 (highPosition16 a ρ hs hf) a i k g f +
      defectBlock16 (lowPosition16 a ρ hs hf) a i k g f :=
  defectBlock16_add _ _ _ (highPosition16_split a ρ hs hf) _ _ _ _ _

end HighDimPolya.Quantitative
end
end
