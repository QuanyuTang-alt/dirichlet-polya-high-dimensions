/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.RotationAverage
public import HighDimPolya.Quantitative.Variation
import Mathlib.Tactic

/-! # The individual and rotation index estimates imply the trial-count variation bound -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

def rowWeight16 (d L : ℕ) : AllRows16 d L → ℝ
  | none => 1
  | some i => if i.val < L then 1 else (d:ℝ)⁻¹

def IndividualEstimate16 (B : ℝ) (k : ℕ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ hd : trialStart ≤ d, ∀ Ω : Set (Ambient d), IsOpen Ω →
    0 < volume Ω → ∀ hf : volume Ω < ⊤,
    letI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
    ∀ e : Fin (retainedDim d) → Fin d, Function.Injective e →
    ∀ t : ℝ, |t| ≤ 8 * Real.log (scale d) →
    ∀ y y' : ℝ, y ∈ levelRange d → y' ∈ levelRange d →
    ∀ s : Bool, ∀ i : AllRows16 d (retainedDim d), (s = false ∨ i ≠ none) →
      |∫ z, rowError16 hd Ω t y e s i z - rowError16 hd Ω t y' e s i z ∂drawLaw d| ≤
        B * (1 + Real.log d)^k * scale d^25 * rowWeight16 d (retainedDim d) i *
          |y-y'| * quantumHeatScale Ω

def CostEstimate16 (B : ℝ) (k : ℕ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ hd : trialStart ≤ d, ∀ Ω : Set (Ambient d), IsOpen Ω →
    0 < volume Ω → ∀ hf : volume Ω < ⊤,
    letI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
    ∀ e : Fin (retainedDim d) → Fin d, ∀ he : Function.Injective e,
    radialWeylDensity d * (∫ v, ‖domainFourierIndicator Ω v‖^2 * frameWeight e v
      ∂angularFrequencyMeasure d) ≤ 5 * (retainedDim d:ℝ) / d * quantumHeatScale Ω →
    ∀ t : ℝ, ∀ ht : |t| ≤ 8 * Real.log (scale d), ∀ y : ℝ, ∀ hy : y ∈ levelRange d,
      (∫ z, |indexChange16 hd Ω ht hy he z| ∂drawLaw d) ≤
        B * (1 + Real.log d)^k * scale d^22 * width d * quantumHeatScale Ω

variable {d L : ℕ}

theorem rowWeight16_sum (hd : 0 < d) (L : ℕ) :
    (∑ i : RotationIndex16 d L, rowWeight16 d L (some i)) = (L:ℝ) + 2 := by
  rw [Fin.sum_univ_add]
  have h (i : Fin L) : rowWeight16 d L (some (Fin.castAdd (2*d) i)) = 1 :=
    ite_eq_left i.isLt
  have h' (i : Fin (2*d)) : rowWeight16 d L (some (Fin.natAdd L i)) = (d:ℝ)⁻¹ :=
    ite_eq_right (show ¬ L+i.val < L by omega)
  simp only [h,h',Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  push_cast
  rw [mul_assoc,mul_inv_cancel₀ (by positivity : (d:ℝ) ≠ 0),mul_one]

private theorem split_change_bound (hd : 0 < d) (f g : Bool → AllRows16 d L → ℝ)
    {A B C x y : ℝ}
    (h : ∀ s i, (s = false ∨ i ≠ none) → |f s i - g s i| ≤ A * rowWeight16 d L i)
    (hx : |x| ≤ B) (hy : |y| ≤ C) :
    |(f false none + (∑ i, (f false (some i) - f true (some i))) + x) -
      (g false none + (∑ i, (g false (some i) - g true (some i))) + y)| ≤
      (2 * L + 5 : ℝ) * A + (B + C) := by
  rw [add_sub_add_comm,add_sub_add_comm (f false none),← Finset.sum_sub_distrib]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sub _ _).trans (add_le_add hx hy)))
  refine (abs_add_le _ _).trans ?_
  have h₀ := h false none (Or.inl rfl)
  rw [rowWeight16,mul_one] at h₀
  have hi (i : RotationIndex16 d L) :
      |(f false (some i)-f true (some i)) - (g false (some i)-g true (some i))| ≤
        2*A * rowWeight16 d L (some i) := by
    rw [sub_sub_sub_comm,mul_assoc,two_mul]
    exact (abs_sub _ _).trans (add_le_add (h _ _ (Or.inl rfl)) (h _ _ (Or.inr (by simp))))
  refine (add_le_add h₀ ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => hi i))).trans_eq ?_
  rw [← Finset.mul_sum,rowWeight16_sum hd]
  ring

theorem errorChange_bound16 (hd : trialStart ≤ d) {Ω : Set (Ambient d)}
    [IsFiniteMeasure (volume.restrict Ω)] (hs : MeasurableSet Ω)
    {e : Fin L → Fin d} (he : Function.Injective e) {t y : ℝ}
    (ht : |t| ≤ 8 * Real.log (scale d)) (hw : profile16 t ∈ levelRange d) (hy : y ∈ levelRange d)
    {A B C : ℝ} (h : ∀ s i, (s = false ∨ i ≠ none) →
      |∫ z, rowError16 hd Ω t (profile16 t) e s i z - rowError16 hd Ω t y e s i z ∂drawLaw d|
        ≤ A * rowWeight16 d L i)
    (h₁ : (∫ z, |indexChange16 hd Ω ht hw he z| ∂drawLaw d) ≤ B)
    (h₂ : (∫ z, |indexChange16 hd Ω ht hy he z| ∂drawLaw d) ≤ C) :
    |∫ z, errorChange hd Ω t y e z ∂drawLaw d| ≤ (2 * L + 5 : ℝ) * A + (B + C) := by
  unfold errorChange
  rw [integral_sub (trialError_integrable hd hs ht hw he) (trialError_integrable hd hs ht hy he),
    trialError_mean_split16 hd ht hw he hs,trialError_mean_split16 hd ht hy he hs]
  refine split_change_bound (trialLarge_pos hd)
    (fun s i => ∫ z, rowError16 hd Ω t (profile16 t) e s i z ∂drawLaw d)
    (fun s i => ∫ z, rowError16 hd Ω t y e s i z ∂drawLaw d) ?_ ?_ ?_
  · intro s i hsi
    rw [← integral_sub (rowError16_integrable hd ht hw he hs s i)
      (rowError16_integrable hd ht hy he hs s i)]
    exact h s i hsi
  · exact (show |∫ z, indexChange16 hd Ω ht hw he z ∂drawLaw d| ≤
      ∫ z, |indexChange16 hd Ω ht hw he z| ∂drawLaw d by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ := drawLaw d) (indexChange16 hd Ω ht hw he)).trans h₁
  · exact (show |∫ z, indexChange16 hd Ω ht hy he z ∂drawLaw d| ≤
      ∫ z, |indexChange16 hd Ω ht hy he z| ∂drawLaw d by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ := drawLaw d) (indexChange16 hd Ω ht hy he)).trans h₂

private theorem levelCost_bounds16 {l k : ℕ} {A B H Δ : ℝ} (hd : 0 < d)
    (hs : 17 ≤ scale d) (hH : 0 ≤ H) (hΔ : |Δ| ≤ width d) :
    (2 * (retainedDim d:ℝ) + 5) * (A * (1 + Real.log d)^k * scale d^25 * |Δ| * H) +
      (B * (1 + Real.log d)^l * scale d^22 * width d * H +
      B * (1 + Real.log d)^l * scale d^22 * width d * H) ≤
      levelCost (7*|A|+2*|B|) (k+l+2) d * H := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hx : 1 ≤ 1 + Real.log d := le_add_of_nonneg_right (Real.log_nonneg hd')
  have hw := (abs_nonneg Δ).trans hΔ
  have hg : 2 * (retainedDim d:ℝ) + 5 ≤ 7 * (1 + Real.log d)^2 := by
    linarith [retainedDim_le hd',one_le_pow₀ hx (n := 2)]
  have h₁ : (2 * (retainedDim d:ℝ) + 5) * (A * (1 + Real.log d)^k * scale d^25 * |Δ| * H) ≤
      7 * (1 + Real.log d)^2 * (|A| * (1 + Real.log d)^(k+l) * scale d^25 * width d * H) := by
    apply le_trans (b := (2*(retainedDim d:ℝ)+5) *
      (|A| * (1 + Real.log d)^k * scale d^25 * |Δ| * H))
    · gcongr
      exact le_abs_self _
    gcongr
    omega
  have h₂ : B * (1 + Real.log d)^l * scale d^22 * width d * H ≤
      |B| * (1 + Real.log d)^(k+l+2) * scale d^25 * width d * H := by
    apply le_trans (b := |B| * (1 + Real.log d)^l * scale d^22 * width d * H)
    · gcongr
      exact le_abs_self _
    have hh : 1 ≤ scale d := by linarith
    gcongr <;> omega
  refine (add_le_add h₁ (add_le_add h₂ h₂)).trans_eq ?_
  unfold levelCost
  rw [pow_add _ (k+l)]
  ring

theorem variationEstimate16 {A B : ℝ} {k l : ℕ}
    (ha : IndividualEstimate16 A k) (hb : CostEstimate16 B l) :
    VariationEstimate (7*|A| + 2*|B|) (k+l+2) := by
  filter_upwards [ha,hb,window_bounds,scale_tendsto.eventually_ge_atTop 17]
    with d hA hB hw hL
  intro hd Ω ho hp hf
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  intro e he hframe t y hcenter hy
  have hρ := (abs_nonneg _).trans hy
  have h₀ := hw.2.2.2 _ hcenter _ (by rw [sub_self,abs_zero]; exact hρ)
  have h₁ := hw.2.2.2 _ hcenter y hy
  have ht := profileInverse16_bound hL h₀.1 h₀.2
  rw [inverse_profile16] at ht
  have hD := trialLarge_pos hd
  have hH := (quantumHeatScale_pos hD ho.measurableSet hp hf).le
  have hi := hA hd Ω ho hp hf e he t ht (profile16 t) y h₀ h₁
  have hc := hB hd Ω ho hp hf e he hframe t ht
  refine le_trans ?_ (levelCost_bounds16 (A := A) (B := B) (k := k) (l := l) hD hL hH hy)
  refine errorChange_bound16 hd ho.measurableSet he ht h₀ h₁ ?_ (hc _ h₀) (hc _ h₁)
  intro s i hsi
  refine (hi s i hsi).trans_eq ?_
  rw [abs_sub_comm]
  ring

end HighDimPolya.Quantitative
end
end
