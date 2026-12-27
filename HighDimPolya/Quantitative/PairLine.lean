/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.PairProfile
public import HighDimPolya.Quantitative.GridLocal
public import HighDimPolya.Quantitative.GridSquares
public import HighDimPolya.Quantitative.LineAverage
import Mathlib.Tactic

/-! # Real affine conditioning lines and their signed derivatives -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Set Filter MeasureTheory
open scoped Topology Real ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {d L : ℕ} {e : Fin L → Fin d} {k j : Fin L} {t h y l r σ : ℝ} {u : PlaneVelocity}
  {i : AllRows16 d L}

/-- A conditioning line in the two residual coordinates. Its angular shift is
affine even outside the segment on which the residuals lie in the unit square. -/
structure PairLine16 (e : Fin L → Fin d) (k j : Fin L) (h : ℝ) (u : PlaneVelocity)
    (l r : ℝ) where
  inner : ℝ
  inner_nonneg : 0 ≤ inner
  param : ℝ → Fin d → ℝ
  param_mem : ∀ x ∈ Icc l r, ∀ i, param x i ∈ Icc 0 1
  speed : Ambient d
  speed_norm : ‖speed‖ ≤ 1/10000
  affine : ∀ x : ℝ, frameShift16 e (param x) = frameShift16 e (param 0) + x • speed
  velocity : ∀ ξ : Ambient d, ⟪ξ,speed⟫_ℝ = h / (10000 * L) * u.dot (ξ (e k)) (ξ (e j))
  hmem : h ∈ Ioc (0:ℝ) 1
  nonempty : l ≤ r
  subunit : Icc l r ⊆ Icc (0:ℝ) 1

def pairSpeed16 (L : ℕ) (h : ℝ) := h^2/(100000*(L:ℝ))

def pairGamma16 (L : ℕ) (h u : ℝ) := pairSpeed16 L h * u * pairKappa16

lemma pairSpeed16_pos (hL : 0 < L) (hh : 0 < h) : 0 < pairSpeed16 L h := by
  unfold pairSpeed16
  positivity

lemma pairGamma16_pos (hL : 0 < L) (hh : 0 < h) {u : ℝ} (hu : 0 < u) :
    0 < pairGamma16 L h u :=
  mul_pos (mul_pos (pairSpeed16_pos hL hh) hu) pairKappa16_pos

namespace PairLine16

variable (P : PairLine16 e k j h u l r)

/-- The sign requirement is imposed only where the retained multiplier is active. -/
def Directed (σ : ℝ) (S : AllRows16 d L → Set (Ambient d)) :=
  ∀ (x : ℝ), x ∈ Icc l r → ∀ i, ∀ ξ ∈ S i,
    let w := ξ + frameShift16 e (P.param x)
    h/2 ≤ σ*u.dot (w (e k)) (w (e j)) ∧ σ*u.dot (w (e k)) (w (e j)) ≤ 4*L

def A (t : ℝ) (ξ : Ambient d) :=
  t - timeFactor d t * (‖ξ+frameShift16 e (P.param 0)‖^2 - (d:ℝ)/2 +
    P.inner * trialTheta (‖ξ‖^2/d))

def B (t : ℝ) (ξ : Ambient d) :=
  timeFactor d t * (2 * ⟪ξ+frameShift16 e (P.param 0),P.speed⟫_ℝ)

def C (t : ℝ) (_ : Ambient d) := timeFactor d t * ‖P.speed‖^2

def Z (t : ℝ) (z : ℂ) (ξ : Ambient d) :=
  phase16 (P.A t ξ) (P.B t ξ) (P.C t ξ) z

lemma real_argument (t x : ℝ) (ξ : Ambient d) :
    P.A t ξ - P.B t ξ*x - P.C t ξ*x^2 =
    t - timeFactor d t * (‖ξ+frameShift16 e (P.param x)‖^2 - (d:ℝ)/2 +
      P.inner * trialTheta (‖ξ‖^2/d)) := by
  unfold A B C
  rw [P.affine x,← add_assoc,norm_add_sq_real (ξ+_),real_inner_smul_right,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

lemma phase_velocity (t x : ℝ) (ξ : Ambient d) :
    let w := ξ + frameShift16 e (P.param x)
    P.B t ξ + 2 * P.C t ξ * x =
      2 * timeFactor d t * (h / (10000 * L)) * u.dot (w (e k)) (w (e j)) := by
  intro w
  calc
    _ = 2 * timeFactor d t * ⟪w,P.speed⟫_ℝ := by
      unfold w B C
      rw [P.affine x,← add_assoc,inner_add_left _ (x • P.speed),real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      ring
    _ = _ := by rw [P.velocity]; ring

variable {P} {S : AllRows16 d L → Set (Ambient d)} {ξ : Ambient d}

lemma Directed.slope (hs : P.Directed σ S) (hd : trialStart ≤ d)
    (ht : |t| ≤ 8 * Real.log (scale d)) (hξ : ξ ∈ S i)
    {x : ℝ} (hx : x ∈ Icc l r) :
    8 * pairSpeed16 L h ≤ σ*(P.B t ξ + 2*P.C t ξ*x) ∧
    σ*(P.B t ξ + 2*P.C t ξ*x) ≤ 1/100 := by
  let w := ξ + frameShift16 e (P.param x)
  obtain ⟨h₀,h₁⟩ := hs x hx i ξ hξ
  obtain ⟨hc,hd'⟩ := (trialLarge hd).2.2.2 t ht
  have hL : (0:ℝ) < L := by exact_mod_cast Fin.pos k
  have hh := P.hmem.1
  have hx' : 0 ≤ 2*timeFactor d t * (h/(10000*L)) :=
    mul_nonneg (by linarith) (by positivity)
  rw [P.phase_velocity,show σ*(2*timeFactor d t*(h/(10000*L))*u.dot (w (e k)) (w (e j))) =
    2*timeFactor d t*(h/(10000*L))*(σ*u.dot (w (e k)) (w (e j))) by ring]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h₀ hx')
    unfold pairSpeed16
    field_simp
    linarith
  · refine (mul_le_mul_of_nonneg_left h₁ hx').trans ?_
    field_simp
    linarith [mul_le_mul hd' P.hmem.2 hh.le (by norm_num)]

lemma C_bounds (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    (P : PairLine16 e k j h u l r) (ξ : Ambient d) : 0 ≤ P.C t ξ ∧ P.C t ξ ≤ 1/100 := by
  obtain ⟨hc,hc'⟩ := (trialLarge hd).2.2.2 t ht
  unfold C
  exact ⟨mul_nonneg (by linarith) (sq_nonneg _),by linarith [mul_le_mul hc' (pow_le_pow_left₀ (norm_nonneg _) P.speed_norm 2) (sq_nonneg _) (by norm_num)]⟩

lemma Directed.B_C (hs : P.Directed σ S) (hσ : |σ| = 1) (hd : trialStart ≤ d)
    (ht : |t| ≤ 8 * Real.log (scale d)) (hξ : ξ ∈ S i) :
    |P.B t ξ| + 4 * |P.C t ξ| ≤ 1/2 := by
  have hx : l ∈ Icc l r := ⟨le_rfl,P.nonempty⟩
  obtain ⟨h₀,h₁⟩ := hs.slope hd ht hξ hx
  have hu : 0 ≤ σ*(P.B t ξ + 2*P.C t ξ*l) :=
    (mul_nonneg (by norm_num) (pairSpeed16_pos (Fin.pos k) P.hmem.1).le).trans h₀
  rw [← abs_of_nonneg hu,abs_mul,hσ,one_mul] at h₁
  obtain ⟨hl,hl'⟩ := P.subunit hx
  obtain ⟨hc,hc'⟩ := P.C_bounds hd ht ξ
  have hm : |P.B t ξ| ≤ |P.B t ξ + 2*P.C t ξ*l| + |2*P.C t ξ*l| := by
    simpa using abs_sub (P.B t ξ + 2*P.C t ξ*l) (2*P.C t ξ*l)
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*P.C t ξ*l)] at hm
  rw [abs_of_nonneg hc]
  linarith [mul_le_of_le_one_right hc hl']

end PairLine16

end HighDimPolya.Quantitative
