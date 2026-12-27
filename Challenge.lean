/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # The Dirichlet Pólya inequality in sufficiently high dimension

We use the closed Dirichlet form on a finite-volume open subset of Euclidean
space. Recording values and first derivatives in one product of L² spaces
makes the boundary condition precise even for unbounded or irregular sets.
The min–max definition below counts multiplicities. Its agreement with the
eigenvalues of the Dirichlet operator is proved in the solution.
-/

@[expose] public section
noncomputable section
namespace DirichletPolya
open MeasureTheory
open scoped ENNReal ContDiff

/-- Euclidean d-space with the standard inner product and Lebesgue measure. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- One whole-space L² slot for the zero-extended function, followed by d
whole-space L² slots for its weak partial derivatives. -/
abbrev Jet (d : ℕ) :=
  PiLp 2 (fun _ : Fin (d + 1) => Lp ℝ 2 (volume : Measure (Space d)))

/-- The graph realization of H¹₀(Ω), obtained by completing smooth compactly
supported functions in the norm squared equal to mass plus Dirichlet energy. -/
def formDomain {d : ℕ} (Ω : Set (Space d)) : Set (Jet d) :=
  closure {u | ∃ f : Space d → ℝ,
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω ∧
    (⇑(u 0) =ᵐ[volume] f) ∧
    ∀ i : Fin d, ⇑(u i.succ) =ᵐ[volume] fun x =>
      fderiv ℝ f x (EuclideanSpace.single i 1)}

/-- Energies E for which a finite-dimensional real subspace of H¹₀(Ω)
of dimension at least j satisfies the Rayleigh bound at E on every vector. -/
def trialLevels {d : ℕ} (Ω : Set (Space d)) (j : ℕ) : Set ℝ :=
  {E | ∃ V : Submodule ℝ (Jet d), (V : Set (Jet d)) ⊆ formDomain Ω ∧
    FiniteDimensional ℝ V ∧ j ≤ Module.finrank ℝ V ∧
    ∀ u ∈ V, (∑ i : Fin d, ‖u i.succ‖ ^ 2) ≤ E * ‖u 0‖ ^ 2}

/-- The j-th Dirichlet eigenvalue, in increasing order with repetitions,
given by the Courant–Fischer formula for j ≥ 1. -/
def eigenvalue {d : ℕ} (Ω : Set (Space d)) (j : ℕ) : ℝ :=
  sInf (trialLevels Ω j)

/-- The inclusive count N(E). Index n enumerates the eigenvalue at j = n + 1. -/
def countingFunction {d : ℕ} (Ω : Set (Space d)) (E : ℝ) : ℕ :=
  {n : ℕ | eigenvalue Ω (n + 1) ≤ E}.ncard

/-- Lebesgue volume V of the open set, as a real number. -/
def vol {d : ℕ} (Ω : Set (Space d)) : ℝ := (volume Ω).toReal

/-- Lebesgue volume ω_d of the open Euclidean unit ball. -/
def omega (d : ℕ) : ℝ := vol (Metric.ball (0 : Space d) 1)

/-- The Weyl term W(E) with angular-frequency normalization. -/
def weyl {d : ℕ} (Ω : Set (Space d)) (E : ℝ) : ℝ :=
  vol Ω * omega d * E ^ ((d : ℝ) / 2) / (2 * Real.pi) ^ d

/-- The free Euclidean heat kernel at time t > 0. -/
def gaussian {d : ℕ} (t : ℝ) (z : Space d) : ℝ :=
  (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * t))

/-- Normalized loss α_E of the free heat content of Ω at time d/(8E). -/
def alpha {d : ℕ} (Ω : Set (Space d)) (E : ℝ) : ℝ :=
  1 - (∫ x in Ω, ∫ y in Ω, gaussian ((d : ℝ) / (8 * E)) (x - y)) / vol Ω

/-- For each fixed fraction c strictly between zero and one, the relative
counting deficit is at least c times the normalized loss of free heat content.
The same dimension threshold works for every domain and every positive energy. -/
theorem counting_bound (c : ℝ) (hc : 0 < c) (hc' : c < 1) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ Ω : Set (Space d),
      IsOpen Ω → 0 < volume Ω → volume Ω < ⊤ → ∀ E : ℝ, 0 < E →
        (countingFunction Ω E : ℝ) ≤ (1 - c * alpha Ω E) * weyl Ω E := by
  sorry

/-- Strict Dirichlet Pólya inequality for all positive indices and all
finite-volume open sets of positive volume in sufficiently high dimension. -/
theorem strict_polya :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ Ω : Set (Space d),
      IsOpen Ω → 0 < volume Ω → volume Ω < ⊤ → ∀ j : ℕ, 1 ≤ j →
        4 * Real.pi ^ 2 * ((j : ℝ) / (omega d * vol Ω)) ^ (2 / (d : ℝ)) < eigenvalue Ω j := by
  sorry

/-- In every positive dimension the min–max levels have actual positive
minima, every bounded-above spectral interval contains finitely many indices,
and the normalized free heat loss is strictly between zero and one. -/
theorem spectral_data (d : ℕ) (hd : 0 < d) (Ω : Set (Space d))
    (ho : IsOpen Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤) :
    (∀ j : ℕ, 1 ≤ j → 0 < eigenvalue Ω j ∧ IsLeast (trialLevels Ω j) (eigenvalue Ω j)) ∧
    (∀ E : ℝ, {n : ℕ | eigenvalue Ω (n + 1) ≤ E}.Finite) ∧
    (∀ E : ℝ, 0 < E → 0 < alpha Ω E ∧ alpha Ω E < 1) := by
  sorry

/-- Theorem 1 of the v16 manuscript. A single positive constant and a
single dimension threshold work for all domains and all positive energies. -/
theorem quantitative_counting_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ Ω : Set (Space d),
      IsOpen Ω → 0 < volume Ω → volume Ω < ⊤ → ∀ E : ℝ, 0 < E →
      weyl Ω E - (countingFunction Ω E : ℝ) ≥
        (1 - C * (d : ℝ) ^ (-(1 : ℝ) / 1024)) * alpha Ω E * weyl Ω E := by
  sorry

/-- The earlier counting bound of Xiang He, Quanyu Tang
and Zuoqin Wang. The constants and the dimension threshold are absolute. -/
theorem main_theorem :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ Ω : Set (Space d),
      IsOpen Ω → 0 < volume Ω → volume Ω < ⊤ → ∀ E : ℝ, 0 < E →
      (countingFunction Ω E : ℝ) ≤
        weyl Ω E - (1 - C * (d : ℝ) ^ (-γ)) * alpha Ω E * weyl Ω E := by
  sorry

/-- Theorem 1, equation (1.2), of draft v19 with the exponent specified in
the manuscript's Lean formalization section. The error at the threshold
is strictly less than one. -/
theorem main_theorem_v19 :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, 0 < d₀ ∧
      C * (d₀ : ℝ) ^ (-(1 : ℝ) / 1024) < 1 ∧
      ∀ d ≥ d₀, ∀ Ω : Set (Space d), IsOpen Ω → 0 < volume Ω → volume Ω < ⊤ →
      ∀ E : ℝ, 0 < E → 1 - (countingFunction Ω E : ℝ) / weyl Ω E ≥
        (1 - C * (d : ℝ) ^ (-(1 : ℝ) / 1024)) * alpha Ω E := by
  sorry

end DirichletPolya
