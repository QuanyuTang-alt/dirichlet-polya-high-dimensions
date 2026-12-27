/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.BoundaryAverage
public import HighDimPolya.Quantitative.Directions
import Mathlib.Tactic

/-! # Uniform fourth derivative bounds along lines through the residual square -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false



def FourDerivatives16 (f : ℝ → ℝ) (C : ℝ) : Prop :=
  ContDiff ℝ 4 f ∧ 0 ≤ C ∧ ∀ k ≤ 4, ∀ x, |iteratedDeriv k f x| ≤ C

variable {f g : ℝ → ℝ} {A B : ℝ}

theorem FourDerivatives16.mul (hf : FourDerivatives16 f A) (hg : FourDerivatives16 g B) :
    FourDerivatives16 (f*g) (16*A*B) := by
  obtain ⟨hf,ha,h₁⟩ := hf
  obtain ⟨hg,hb,h₂⟩ := hg
  refine ⟨hf.mul hg,by positivity,fun k hk x => ?_⟩
  have hk' : (k : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hk
  rw [iteratedDeriv_mul (hf.of_le hk' |>.contDiffAt) (hg.of_le hk' |>.contDiffAt)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i:ℝ) * A * B := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      gcongr
      · exact h₁ _ (by omega) _
      · exact h₂ _ (by omega) _
    _ ≤ _ := by
      rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
      gcongr
      exact_mod_cast (show 2^k ≤ 16 by interval_cases k <;> norm_num)

theorem FourDerivatives16.line (hf : FourDerivatives16 f A)
    {v : ℝ} (hv : |v| ≤ 1) (a : ℝ) :
    FourDerivatives16 (fun x => f (v*x+a)) A := by
  obtain ⟨hf,ha,h⟩ := hf
  refine ⟨hf.comp (by fun_prop),ha,fun k hk x => ?_⟩
  have h₁ : ContDiff ℝ (k : WithTop ℕ∞) (fun y => f (y+a)) :=
    (hf.of_le (by exact_mod_cast hk)).comp (by fun_prop)
  change |iteratedDeriv k (fun x => (fun y => f (y+a)) (v*x)) x| ≤ A
  rw [iteratedDeriv_comp_const_mul h₁,iteratedDeriv_comp_add_const,abs_mul,abs_pow]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hv)).trans (h k hk _)

def lineDensity16 (u : PlaneVelocity) (a b x : ℝ) :=
  meanSixDensity x * meanSixDensity (u.a*x+a) * meanSixDensity (u.b*x+b)

theorem lineDensity16_uniform :
    ∃ C, ∀ u a b, FourDerivatives16 (lineDensity16 u a b) C := by
  obtain ⟨C,hC,h⟩ := meanSix_derivatives_bounded
  have h₁ : FourDerivatives16 meanSixDensity C := ⟨meanSixDensity_smooth,hC,h⟩
  refine ⟨16*(16*C*C)*C,fun u a b => ?_⟩
  have ha : |u.a| ≤ 1 := by linarith [u.unit,abs_nonneg u.b]
  have hb : |u.b| ≤ 1 := by linarith [u.unit,abs_nonneg u.a]
  exact (h₁.mul (h₁.line ha a)).mul (h₁.line hb b)


def lineSection16 (u : PlaneVelocity) (a b : ℝ) :=
  Icc (0:ℝ) 1 ∩ ((fun x => u.a*x+a) ⁻¹' Icc 0 1 ∩ (fun x => u.b*x+b) ⁻¹' Icc 0 1)

theorem lineSection16_compact (u : PlaneVelocity) (a b : ℝ) :
    IsCompact (lineSection16 u a b) :=
  isCompact_Icc.inter_right ((isClosed_Icc.preimage (by fun_prop)).inter
    (isClosed_Icc.preimage (by fun_prop)))

lemma affine_OrdConnected16 (v a : ℝ) :
    OrdConnected ((fun x => v*x+a) ⁻¹' Icc 0 1) := by
  rcases le_total 0 v with hv|hv
  · exact ordConnected_Icc.preimage_mono fun _ _ h =>
      add_le_add_left (mul_le_mul_of_nonneg_left h hv) _
  · exact ordConnected_Icc.preimage_anti fun _ _ h =>
      add_le_add_left (mul_le_mul_of_nonpos_left h hv) _

theorem lineSection16_interval (u : PlaneVelocity) (a b : ℝ) (h : (lineSection16 u a b).Nonempty) :
    ∃ l r, l ≤ r ∧ r-l ≤ 1 ∧ lineSection16 u a b = Icc l r := by
  have hc := lineSection16_compact u a b
  obtain ⟨l,hl⟩ := hc.exists_isLeast h
  obtain ⟨r,hr⟩ := hc.exists_isGreatest h
  have ho : OrdConnected (lineSection16 u a b) :=
    ordConnected_Icc.inter ((affine_OrdConnected16 _ _).inter (affine_OrdConnected16 _ _))
  exact ⟨l,r,hl.2 hr.1,by linarith [hl.1.1.1,hr.1.1.2],
    Set.Subset.antisymm (fun _ hx => ⟨hl.2 hx,hr.2 hx⟩) (ho.out hl.1 hr.1)⟩

lemma meanSixDensity16_mem {x : ℝ} (hx : meanSixDensity x ≠ 0) : x ∈ Icc (0:ℝ) 1 :=
  meanSixDensity_support (subset_tsupport _ hx)

theorem lineDensity16_support (u : PlaneVelocity) (a b : ℝ) :
    tsupport (lineDensity16 u a b) ⊆ lineSection16 u a b := by
  refine closure_minimal ?_ (lineSection16_compact _ _ _).isClosed
  intro x h
  rw [Function.mem_support,lineDensity16] at h
  exact ⟨meanSixDensity16_mem (left_ne_zero_of_mul (left_ne_zero_of_mul h)),
    meanSixDensity16_mem (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    meanSixDensity16_mem (right_ne_zero_of_mul h)⟩

end HighDimPolya.Quantitative
end
end
