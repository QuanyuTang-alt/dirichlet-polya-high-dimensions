/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.ColumnGram
public import HighDimPolya.Quantitative.FourAverage
import Mathlib.Tactic

/-! # Holomorphic control of the product of two continued operators -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false


open ContinuousLinearMap Module
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H} {a δ : ℝ}

variable {κ : Type*} (b : HilbertBasis κ ℂ H) {R : H →L[ℂ] H}
  (hR : hilbertSchmidtEnergy R b < ⊤)
local notation "E" => H →L[ℂ] H

/-- A continuation on a vertical rectangle above one chord of the square. -/
def OperatorLine16 (X : ℝ × ℝ → H →L[ℂ] H) (u : PlaneVelocity)
    (a b l r D : ℝ) : Prop :=
  ∃ G : ℂ → H →L[ℂ] H,
    (∀ x ∈ Icc l r, G x = X (u.a*x+a,u.b*x+b)) ∧
    ContinuousOn G (Icc l r ×ℂ Icc 0 1) ∧
    (∀ z ∈ Ioo l r ×ℂ Ioo 0 1, DifferentiableAt ℂ G z) ∧
    ∀ z ∈ Icc l r ×ℂ Ioc 0 1, z.im * ‖G z‖ ≤ D

def TwoLines16 (X Y : ℝ × ℝ → H →L[ℂ] H) (u : PlaneVelocity) (D : ℝ) : Prop :=
  ∀ a b l r : ℝ, l ≤ r → Icc l r ⊆ lineSection16 u a b →
    OperatorLine16 X u a b l r D ∧ OperatorLine16 Y u a b l r D

theorem pairTrace16_line {X Y : ℝ × ℝ → H →L[ℂ] H} {u : PlaneVelocity} {D : ℝ}
    (h : TwoLines16 X Y u D) :
    LineBound16 (fun w => pairTrace16 b hR (X w) (Y w)) u
      ((hilbertSchmidtEnergy R b).toReal * D^2) := by
  intro a c l r hlr hs
  obtain ⟨⟨P,hp,hpc,hpd,hpb⟩,⟨Q,hq,hqc,hqd,hqb⟩⟩ := h a c l r hlr hs
  let F := pairTrace16 b hR
  refine ⟨1,zero_lt_one,le_rfl,fun z => F (P z) (Q z),?_,?_,?_,?_⟩
  · intro x hx
    simp only [F,hp x hx,hq x hx]
  · exact (F.continuous.comp_continuousOn hpc).clm_apply hqc
  · intro z hz
    exact (F.differentiableAt.comp z (hpd z hz)).clm_apply (hqd z hz)
  · intro z hz
    have hu := hz.2.1
    have hu' := hz.2.2
    rw [one_pow,one_mul]
    have h₁ := hpb z hz
    have h₂ := hqb z hz
    have hd := (mul_nonneg hu.le (norm_nonneg _)).trans h₁
    have hf : ‖F (P z) (Q z)‖ ≤ (hilbertSchmidtEnergy R b).toReal * ‖P z‖ * ‖Q z‖ :=
      pairComposition16_norm b hR _ _
    calc
      _ ≤ z.im^3 * ((hilbertSchmidtEnergy R b).toReal * ‖P z‖ * ‖Q z‖) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
      _ = (hilbertSchmidtEnergy R b).toReal * (z.im * (z.im*‖P z‖) * (z.im*‖Q z‖)) := by ring
      _ ≤ (hilbertSchmidtEnergy R b).toReal * (1*D*D) := by gcongr
      _ = _ := by ring


def fourTrace16 (X Y : ℝ → H →L[ℂ] H) :=
  fourValues16 (fun s r => pairTrace16 b hR (X s) (Y r))

theorem fourTrace16_continuous {Z : Type*} [TopologicalSpace Z]
    {X Y : Z → ℝ → H →L[ℂ] H}
    (hx : ∀ s : ℝ, |s| = 1 → Continuous fun z => X z s)
    (hy : ∀ s : ℝ, |s| = 1 → Continuous fun z => Y z s) :
    Continuous fun z => fourTrace16 b hR (X z) (Y z) := by
  have h (s r : ℝ) (hs : |s| = 1) (hr : |r| = 1) :
      Continuous fun z => pairTrace16 b hR (X z s) (Y z r) :=
    ((pairTrace16 b hR).continuous.comp (hx _ hs)).clm_apply (hy _ hr)
  have hn : |(-1:ℝ)| = 1 := by norm_num
  exact ((h _ _ hn hn).sub (h _ _ hn abs_one)).sub
    ((h _ _ abs_one hn).sub (h _ _ abs_one abs_one))

theorem fourTrace16_line {X Y : ℝ → ℝ × ℝ → H →L[ℂ] H}
    {D : ℝ} (hx : ∀ s : ℝ, |s| = 1 → Continuous (X s))
    (hy : ∀ s : ℝ, |s| = 1 → Continuous (Y s))
    (h : ∀ s r : ℝ, |s| = 1 → |r| = 1 → ∃ u, TwoLines16 (X s) (Y r) u D)
    (s r : ℝ) (hs : |s| = 1) (hr : |r| = 1) :
    Continuous (fun w => pairTrace16 b hR (X s w) (Y r w)) ∧
      ∃ u, LineBound16 (fun w => pairTrace16 b hR (X s w) (Y r w)) u
        ((hilbertSchmidtEnergy R b).toReal * D^2) := by
  obtain ⟨u,hu⟩ := h s r hs hr
  exact ⟨((pairTrace16 b hR).continuous.comp (hx _ hs)).clm_apply (hy _ hr),
    u,pairTrace16_line b hR hu⟩

end HighDimPolya.Quantitative
end
end
