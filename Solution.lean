/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya

/-! The counting bounds, strict Pólya inequality and facts about the min–max
and counting definitions. All proofs use the Dirichlet operator constructed
from the closed form. The statement-only Challenge is not imported. -/

@[expose] public section
noncomputable section
namespace DirichletPolya
open MeasureTheory
open scoped ENNReal

/-- For each fixed fraction c strictly between zero and one, the relative
counting deficit is at least c times the normalized loss of free heat content.
The same dimension threshold works for every domain and every positive energy. -/
theorem counting_bound (c : ℝ) (hc : 0 < c) (hc' : c < 1) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ Ω : Set (Space d),
      IsOpen Ω → 0 < volume Ω → volume Ω < ⊤ → ∀ E : ℝ, 0 < E →
        (countingFunction Ω E : ℝ) ≤ (1 - c * alpha Ω E) * weyl Ω E := by
  obtain ⟨D,hD⟩ := HighDimPolya.dirichlet_counting_bound c hc hc'
  refine ⟨max D 1,fun d hd Ω ho hp hf E he => ?_⟩
  have hd' : 0 < d := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right D 1).trans hd)
  rw [countingFunction_eq hd' ho hp hf]
  exact hD d ((le_max_left D 1).trans hd) Ω ho hp hf E he

/-- Strict Dirichlet Pólya inequality for all positive indices and all
finite-volume open sets of positive volume in sufficiently high dimension. -/
theorem strict_polya :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ Ω : Set (Space d),
      IsOpen Ω → 0 < volume Ω → volume Ω < ⊤ → ∀ j : ℕ, 1 ≤ j →
        4 * Real.pi ^ 2 * ((j : ℝ) / (omega d * vol Ω)) ^ (2 / (d : ℝ)) < eigenvalue Ω j := by
  obtain ⟨D,hD,h⟩ := HighDimPolya.strict_dirichlet_polya
  refine ⟨D,fun d hd Ω ho hp hf j hj => ?_⟩
  have he := eigenvalue_eq (hD.trans_le hd) ho hp hf (j-1)
  rw [Nat.sub_add_cancel hj] at he
  rw [he]
  exact h d hd Ω ho hp hf j hj

/-- In every positive dimension the min–max levels have actual positive
minima, every bounded-above spectral interval contains finitely many indices,
and the normalized free heat loss is strictly between zero and one. -/
theorem spectral_data (d : ℕ) (hd : 0 < d) (Ω : Set (Space d))
    (ho : IsOpen Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤) :
    (∀ j : ℕ, 1 ≤ j → 0 < eigenvalue Ω j ∧ IsLeast (trialLevels Ω j) (eigenvalue Ω j)) ∧
    (∀ E : ℝ, {n : ℕ | eigenvalue Ω (n + 1) ≤ E}.Finite) ∧
    (∀ E : ℝ, 0 < E → 0 < alpha Ω E ∧ alpha Ω E < 1) := by
  refine ⟨?_,?_,fun _ he => HighDimPolya.heatDeficit_bounds hd ho.measurableSet hp hf he⟩
  · rintro (_ | n) hj
    · exact (Nat.not_succ_le_zero 0 hj).elim
    rw [eigenvalue_eq hd ho hp hf,trialLevels_eq_Ici hd ho hp hf]
    exact ⟨HighDimPolya.dirichletMode_energy_pos hd ho hf _,isLeast_Ici⟩
  · intro E
    rw [counted_indices hd ho hp hf]
    exact Set.finite_Iio _

/-- Theorem 1 of the v16 manuscript. A single positive constant and a
single dimension threshold work for all domains and all positive energies. -/
theorem quantitative_counting_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ Ω : Set (Space d),
      IsOpen Ω → 0 < volume Ω → volume Ω < ⊤ → ∀ E : ℝ, 0 < E →
      weyl Ω E - (countingFunction Ω E : ℝ) ≥
        (1 - C * (d : ℝ) ^ (-(1 : ℝ) / 1024)) * alpha Ω E * weyl Ω E := by
  exact HighDimPolya.Quantitative.deficit16

/-- The earlier counting bound of Xiang He, Quanyu Tang
and Zuoqin Wang. The constants and the dimension threshold are absolute. -/
theorem main_theorem :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ Ω : Set (Space d),
      IsOpen Ω → 0 < volume Ω → volume Ω < ⊤ → ∀ E : ℝ, 0 < E →
      (countingFunction Ω E : ℝ) ≤
        weyl Ω E - (1 - C * (d : ℝ) ^ (-γ)) * alpha Ω E * weyl Ω E := by
  obtain ⟨C, hC, D, h⟩ := quantitative_counting_bound
  refine ⟨C, 1 / 1024, hC, by norm_num, D, ?_⟩
  intro d hd Ω ho hp hf E he
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  simpa only [neg_div] using h d hd Ω ho hp hf E he

/-- Theorem 1, equation (1.2), of draft v19 with the exponent specified in
the manuscript's Lean formalization section. The error at the threshold
is strictly less than one. -/
theorem main_theorem_v19 :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, 0 < d₀ ∧
      C * (d₀ : ℝ) ^ (-(1 : ℝ) / 1024) < 1 ∧
      ∀ d ≥ d₀, ∀ Ω : Set (Space d), IsOpen Ω → 0 < volume Ω → volume Ω < ⊤ →
      ∀ E : ℝ, 0 < E → 1 - (countingFunction Ω E : ℝ) / weyl Ω E ≥
        (1 - C * (d : ℝ) ^ (-(1 : ℝ) / 1024)) * alpha Ω E := by
  obtain ⟨C, hC, D, bound⟩ := quantitative_counting_bound
  have small := HighDimPolya.Quantitative.rate_tendsto.const_mul C
  rw [mul_zero] at small
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (small.eventually (gt_mem_nhds (zero_lt_one' ℝ)))
  let D₀ := max K (max D 1)
  have hm : max D 1 ≤ D₀ := le_max_right _ _
  refine ⟨C, hC, D₀, Nat.zero_lt_one.trans_le ((le_max_right _ _).trans hm),
    hK D₀ (le_max_left _ _), ?_⟩
  intro d hd Ω ho hp hf E he
  have hW : 0 < weyl Ω E :=
    div_pos (mul_pos (mul_pos (HighDimPolya.realVolume_pos hp hf)
      (HighDimPolya.unitBallVolume_pos d)) (Real.rpow_pos_of_pos he _))
      (pow_pos (mul_pos (by norm_num) Real.pi_pos) _)
  have hb := bound d (((le_max_left _ _).trans hm).trans hd) Ω ho hp hf E he
  have h := (le_div_iff₀ hW).mpr hb
  rw [sub_div, div_self hW.ne'] at h
  exact h

end DirichletPolya
