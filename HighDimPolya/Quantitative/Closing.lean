/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.StatementBridge
public import HighDimPolya.Quantitative.Scales
public import HighDimPolya.Quantitative.Average
public import HighDimPolya.Quantitative.SquareMoment
import Mathlib.Tactic

/-! # Quantitative reduction from the trace estimates to the Dirichlet count

The averaging and scaling arguments keep the heat scale, even when it is
arbitrarily small. -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped ENNReal
set_option maxHeartbeats 1200000

def gap {d : ℕ} (Ω : Set (Ambient d)) : ℝ :=
  weylTerm Ω ((d : ℝ)/2) - (DirichletPolya.countingFunction Ω ((d : ℝ)/2) : ℝ)

/-- The earlier fixed-coefficient theorem supplies the sign before
passing from the weighted layer mass to the full square moment. -/
theorem eventually_gap_nonneg :
    ∀ᶠ d : ℕ in atTop, ∀ Ω : Set (Ambient d), IsOpen Ω →
      0 < volume Ω → volume Ω < ⊤ → 0 ≤ gap Ω := by
  obtain ⟨D,hD⟩ := dirichlet_counting_bound (1/2) (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop D, eventually_gt_atTop 0] with d hd h
  intro Ω ho hp hf
  have hu := hD d hd Ω ho hp hf ((d:ℝ)/2) (by positivity)
  have hH := quantumHeatScale_pos h ho.measurableSet hp hf
  rw [quantumHeatScale_eq] at hH
  rw [gap,DirichletPolya.countingFunction_eq h ho hp hf]
  linarith only [hu,hH]

def levelCost (B : ℝ) (k d : ℕ) : ℝ :=
  B * ((1 + Real.log d) ^ k * scale d ^ 25 * width d)

def dilationCost (B : ℝ) (d : ℕ) : ℝ :=
  B * (scale d ^ 30 * (d : ℝ)^(-(1:ℝ)/2) * (width d)⁻¹ ^ 3)

theorem costs (B : ℝ) (hB : 0 < B) (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, 0 ≤ levelCost B k d ∧ 0 ≤ dilationCost B d ∧
      levelCost B k d ≤ B * rate d ∧ dilationCost B d * scale d ^ 2 ≤ B * rate d := by
  filter_upwards [scale_estimates k, eventually_ge_atTop 1] with d hs hd
  obtain ⟨hw,hL,_,ha,hb,_⟩ := hs
  have hl := Real.log_nonneg (show 1 ≤ (d:ℝ) by exact_mod_cast hd)
  have hL' : 0 < scale d := by linarith
  refine ⟨by unfold levelCost; positivity,by unfold dilationCost; positivity,
    mul_le_mul_of_nonneg_left ha hB.le,?_⟩
  calc
    _ = B * (scale d ^ 32 * (d : ℝ)^(-(1:ℝ)/2) * (width d)⁻¹ ^ 3) := by
      unfold dilationCost
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hB.le

/-- Absorb the errors using a lower bound for the square moment. -/
theorem close_gap {B r H G J Jₕ a b L : ℝ}
    (hB : 0 < B) (hr : 0 ≤ r) (hH : 0 ≤ H) (hG : 0 ≤ G)
    (hj : 1 ≤ B * J) (hjh : Jₕ ≤ J)
    (ha : a ≤ B * r) (hb : b * L ^ 2 ≤ B * r)
    (h : (J - B * r) * H ≤ Jₕ * G + (a * J + b * L ^ 2) * H) :
    (1 - (B + 2 * B ^ 2) * r) * H ≤ G := by
  have hJ : 0 < J := pos_of_mul_pos_right (zero_lt_one.trans_le hj) hB.le
  apply (mul_le_mul_iff_of_pos_left hJ).mp
  have h1 := mul_le_mul_of_nonneg_right hjh hG
  have h2 := mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right ha hJ.le) hb) hH
  have h3 := mul_le_mul_of_nonneg_right hj (show 0 ≤ B * r * H by positivity)
  linarith only [h,h1,h2,h3]

theorem combine_at_level {M D D₀ G H a b : ℝ} (hM : 0 ≤ M)
    (hlevel : D ≤ G + a * H) (hdilate : |M * D - D₀| ≤ b * H) :
    D₀ ≤ M * (G + a * H) + b * H := by
  linarith only [(abs_le.mp hdilate).1, mul_le_mul_of_nonneg_left hlevel hM]

/-- Transfer an estimate at d/2 to every positive energy. -/
theorem deficit_at_energy {d : ℕ} (hd : 0 < d) {c : ℝ}
    (h : ∀ Ω : Set (Ambient d), IsOpen Ω → 0 < volume Ω → volume Ω < ⊤ →
      c * quantumHeatScale Ω ≤ gap Ω)
    (Ω : Set (Ambient d)) (ho : IsOpen Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    (E : ℝ) (hE : 0 < E) :
    DirichletPolya.weyl Ω E - (DirichletPolya.countingFunction Ω E : ℝ) ≥
      c * DirichletPolya.alpha Ω E * DirichletPolya.weyl Ω E := by
  have hn : ∀ s : Set (Ambient d), ∀ hs : IsOpen s, 0 < volume s →
      ∀ ht : volume s < ⊤, ¬ CountingFailure c hs ht := by
    intro s hs hv ht
    have H := h s hs hv ht
    rw [gap,DirichletPolya.countingFunction_eq hd hs hv ht] at H
    unfold CountingFailure
    linarith only [H]
  have hx := counting_of_normalized hd hn ho hp hf hE
  rw [DirichletPolya.countingFunction_eq hd ho hp hf]
  change weylTerm Ω E - _ ≥ c * heatDeficit Ω E * weylTerm Ω E
  linarith only [hx]

/-- The level comparison, dilation estimate and integrated lower bound
suffice for a power saving. Both trace functions are explicit arguments,
so the three estimates can be proved independently. -/
theorem deficit_of_trace_estimates
    (B : ℝ) (hB : 578 ≤ B) (k : ℕ)
    (D D₀ : {d : ℕ} → Set (Ambient d) → ℝ → ℝ)
    (hcount : ∀ᶠ d : ℕ in atTop, ∀ Ω : Set (Ambient d), IsOpen Ω →
      0 < volume Ω → volume Ω < ⊤ → ∀ y ∈ levelInterval d,
        D Ω y ≤ gap Ω + levelCost B k d * quantumHeatScale Ω)
    (hdilate : ∀ᶠ d : ℕ in atTop, ∀ Ω : Set (Ambient d), IsOpen Ω →
      0 < volume Ω → volume Ω < ⊤ → ∀ y ∈ levelInterval d,
        |layerMass ((d:ℝ)/2) y * D Ω y - D₀ Ω y| ≤ dilationCost B d * quantumHeatScale Ω)
    (hsquare : ∀ᶠ d : ℕ in atTop, ∀ Ω : Set (Ambient d), IsOpen Ω →
      0 < volume Ω → volume Ω < ⊤ → IntegrableOn (D₀ Ω) (levelInterval d) ∧
        (squareMoment ((d:ℝ)/2) - B * rate d) * quantumHeatScale Ω ≤
          ∫ y in levelInterval d, tent (leftLevel d) (rightLevel d) y * D₀ Ω y) :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ Ω : Set (Ambient d),
      IsOpen Ω → 0 < volume Ω → volume Ω < ⊤ → ∀ E : ℝ, 0 < E →
      DirichletPolya.weyl Ω E - (DirichletPolya.countingFunction Ω E : ℝ) ≥
        (1 - C * (d : ℝ) ^ (-(1:ℝ)/1024)) * DirichletPolya.alpha Ω E *
          DirichletPolya.weyl Ω E := by
  have hB' : 0 < B := by linarith
  refine ⟨B + 2 * B ^ 2, by positivity, eventually_atTop.mp ?_⟩
  filter_upwards [hcount,hdilate,hsquare,costs B hB' k,eventually_gap_nonneg,
    eventually_ge_atTop 4,window_bounds,layerMass_at_level] with d hc hd hs he hg hd₄ hw hm
  have hd' : 0 < d := by omega
  have hdim : (4:ℝ) ≤ d := by exact_mod_cast hd₄
  have hp : 2 ≤ (d:ℝ)/2 := by linarith
  apply deficit_at_energy hd'
  intro Ω ho hv hf
  obtain ⟨ha,hb,ha',hb'⟩ := he
  have hH := (quantumHeatScale_pos hd' ho.measurableSet hv hf).le
  have hj : 1 ≤ B * squareMoment ((d:ℝ)/2) := by
    have h := mul_le_mul hB (squareMoment_lower hp) (by norm_num) hB'.le
    linarith only [h]
  obtain ⟨hi,hl⟩ := hs Ω ho hv hf
  obtain ⟨_,hjh,ht⟩ := tent_comparison hw.1 hw.2.1 hw.2.2.1 ha hb hH
    (layerMass_integrableOn (by linarith : 0 < (d:ℝ)/2) hw.1) hi
    (fun y _ => layerMass_nonneg _ y)
    (fun y hy => (hm y (Ioo_subset_Icc_self hy)).1) (squareMoment_integrable hp)
    (show _ = squareMoment ((d:ℝ)/2) from rfl)
    (fun y hy => combine_at_level (layerMass_nonneg _ y) (hc Ω ho hv hf y hy)
      (hd Ω ho hv hf y hy)) hl
  exact close_gap hB' (by positivity) hH (hg Ω ho hv hf) hj hjh ha' hb' ht

end HighDimPolya.Quantitative
end
end
