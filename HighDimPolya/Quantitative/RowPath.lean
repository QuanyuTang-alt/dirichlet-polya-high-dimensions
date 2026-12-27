/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.RotationVariation
public import HighDimPolya.Quantitative.ConditionalDraw
import Mathlib.Tactic

/-! # Directed conditioning lines for the rotation rows -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Set Filter MeasureTheory
open scoped Topology Real ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {d L : ℕ} {e : Fin L → Fin d} {s : Bool} {i : AllRows16 d L} {t : ℝ}

/-- Only exceptional rows require subdivision of the conditioning coordinate. -/
def rowParts16 (d L : ℕ) : AllRows16 d L → ℕ
  | none => 4
  | some i => if i.val < L then 1 else d

lemma rowParts16_pos (hd : 0 < d) (i : AllRows16 d L) : 0 < rowParts16 d L i := by
  cases i <;> simp [rowParts16]; split <;> omega

lemma rowParts16_weight (i : AllRows16 d L) :
    (rowParts16 d L i : ℝ)⁻¹ ≤ rowWeight16 d L i := by
  cases i <;> norm_num [rowParts16,rowWeight16]; split <;> simp

def rowSpeed16 (L m : ℕ) := (10000000 * (L:ℝ) * (m:ℝ)^2)⁻¹

lemma rowSpeed16_range {m : ℕ} (hL : 0 < L) (hm : 0 < m) :
    0 < rowSpeed16 L m ∧ rowSpeed16 L m ≤ 1/10000000 := by
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold rowSpeed16
  rw [← one_div]
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num)
    (by nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hm' (n := 2)) (Nat.cast_nonneg L : (0:ℝ) ≤ L)])⟩

def rowCut16 (e : Fin L → Fin d) (s : Bool) (i : AllRows16 d L) (ξ : Ambient d) :=
  rotationRow16 e s i ξ * trialZeta (‖ξ‖^2/d)

lemma rowCut16_norm (hd : 0 < d) {ξ : Ambient d} (h : rowCut16 e s i ξ ≠ 0) :
    ‖ξ‖ ≤ 2*(d:ℝ) := by
  have h' : ‖ξ‖^2/d < 2 := lt_of_not_ge fun hh => h (by simp [rowCut16,trialZeta_zero hh])
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < d)] at h'
  nlinarith [sq_nonneg (‖ξ‖-1)]

lemma rowCut16_support {ξ : Ambient d} {k : RotationIndex16 d L}
    (h : rowCut16 e s (some k) ξ ≠ 0) :
    1/32 < rotationForm16 e k ξ ∧ (k.val < L → rotationForm16 e k ξ < 3) := by
  have hh := left_ne_zero_of_mul h
  apply rotationPlan16_row_support
  cases s
  · right
    exact (rotationRow16_b e k ξ) ▸ hh
  · left
    exact (rotationRow16_a e k ξ) ▸ hh

structure RowLine16 (e : Fin L → Fin d) (s : Bool) (i : AllRows16 d L) where
  u : ℝ → Fin d → ℝ
  x₀ : ℝ
  a : ℝ
  v : Ambient d
  mem : ∀ x ∈ Icc (0:ℝ) 1, ∀ j, u x j ∈ Icc 0 1
  xmem : ∀ x ∈ Icc (0:ℝ) 1, x₀ + a*x ∈ Icc 0 1
  affine : ∀ x : ℝ, frameShift16 e (u x) = frameShift16 e (u 0) + x • v
  small : ‖v‖ ≤ 1/10000
  slope : ∀ ξ, rowCut16 e s i ξ ≠ 0 →
    10 * rowSpeed16 L (rowParts16 d L i) ≤
      2*⟪ξ + frameShift16 e (u 0),v⟫_ℝ + a*trialTheta (‖ξ‖^2/d) ∧
    2*⟪ξ + frameShift16 e (u 0),v⟫_ℝ + a*trialTheta (‖ξ‖^2/d) ≤ 1/4

def RowLine16.Matches (P : RowLine16 e s i) (j : Option (Fin d)) (neg : Bool)
    (z : Draw d) (b : GridBlock (rowParts16 d L i)) :=
  ∀ v : UniformBlock,
    let w := Function.update z j (sampleBlock (b,orientedBlock neg v))
    randomShift e w = frameShift16 e (P.u (meanSix v)) ∧
    innerParameter w = P.x₀ + P.a * meanSix v

lemma rowLine16_center (e : Fin L → Fin d) (hd : 0 < d) (hL : 0 < L)
    (z : Draw d) (hz : ∀ j, ∀ k, z j k ∈ Icc 0 1) (b : GridBlock (rowParts16 d L none)) :
    ∃ P : RowLine16 e false none, P.Matches none false z b := by
  let u : ℝ → Fin d → ℝ := fun _ j => meanSix (z (some j))
  refine ⟨⟨u,gridMean b,((rowParts16 d L none):ℝ)⁻¹,0,fun _ _ j => meanSix_mem (hz (some j)),fun x hx => directedCell_mem (m := 4) b false hx,
    fun x => by simp [u],by norm_num,?_⟩,?_⟩
  · intro ξ h
    have h₀ : (rotationPlan16 e ξ).b₀ ≠ 0 := left_ne_zero_of_mul h
    have h' : ‖ξ‖^2 ≤ (d:ℝ)/64 := rotationPlan16_central_support e
      (subset_closure (show ξ ∈ Function.support (fun ξ => (rotationPlan16 e ξ).b₀) from h₀))
    have hθ : ‖ξ‖^2/d ≤ 1/32 := (div_le_iff₀ (by positivity : (0:ℝ) < d)).mpr (by linarith)
    simp only [inner_zero_right,mul_zero,zero_add,trialTheta_one hθ,rowParts16]
    have hb := (rowSpeed16_range hL (by decide : 0 < 4)).2
    norm_num
    linarith
  · intro v
    simp [randomShift,u,innerParameter,meanSix_directedCell,directedCell,orientedUnit]


def axisStep16 (e : Fin L → Fin d) (j : Fin d) (m : ℕ) :=
  (10000 * ((if j ∈ Finset.univ.image e then L else d : ℕ) : ℝ) * m)⁻¹

private lemma axisStep16_bounds (hL : 0 < L) (hLd : L ≤ d)
    (e : Fin L → Fin d) (k : RotationIndex16 d L) (j : Fin d)
    (hj : k.val < L → j ∈ Finset.univ.image e) :
    let m := rowParts16 d L (some k)
    1000*rowSpeed16 L m ≤ axisStep16 e j m ∧
    axisStep16 e j m * (m:ℝ) ≤ 1/10000 := by
  let m := rowParts16 d L (some k)
  let n := if j ∈ Finset.univ.image e then L else d
  have hmn : n ≤ L*m := by
    dsimp [m,n,rowParts16]
    by_cases hk : k.val < L
    · simp [hk,hj hk]
    · have hd : d ≤ L*d := by simpa using Nat.mul_le_mul_right d hL
      split_ifs <;> omega
  have hn : (1:ℝ) ≤ n := by
    have hh : 1 ≤ n := by unfold n; split <;> omega
    exact_mod_cast hh
  have hmn' : (n:ℝ) ≤ (L:ℝ) * m := by exact_mod_cast hmn
  have hm := rowParts16_pos (hL.trans_le hLd) (some k)
  change 0 < m at hm
  change 1000 * (10000000 * (L:ℝ) * (m:ℝ)^2)⁻¹ ≤ (10000 * (n:ℝ) * m)⁻¹ ∧
    (10000 * (n:ℝ) * m)⁻¹ * (m:ℝ) ≤ 1/10000
  constructor
  · field_simp
    linarith
  · field_simp
    linarith

private lemma axisStep16_affine {m : ℕ} (e : Fin L → Fin d) (j : Fin d)
    (u : Fin d → ℝ) (b : GridBlock m) (neg : Bool) (x : ℝ) :
    let w := fun a => Function.update u j (directedCell b neg a)
    frameShift16 e (w x) =
      frameShift16 e (w 0) + x • EuclideanSpace.single j
        ((if neg then -1 else 1) * axisStep16 e j m) := by
  intro w
  ext l
  by_cases hl : l = j
  · subst l
    simp [frameShift16,w,EuclideanSpace.single,axisStep16,directedCell,orientedUnit]
    split_ifs <;> ring
  · simp [frameShift16,w,EuclideanSpace.single,hl]

private lemma rowLine16_axis (hL : 0 < L) (hLd : L ≤ d) (he : Function.Injective e)
    (s : Bool) (k : RotationIndex16 d L) (j : Fin d) (neg : Bool)
    (hj : k.val < L → j ∈ Finset.univ.image e)
    (hk : ∀ ξ, rotationForm16 e k ξ = (if neg then -1 else 1)*ξ j)
    (z : Draw d) (hz : ∀ a, ∀ l, z a l ∈ Icc 0 1)
    (b : GridBlock (rowParts16 d L (some k))) :
    ∃ P : RowLine16 e s (some k), P.Matches (some j) neg z b := by
  let m := rowParts16 d L (some k)
  have hm : 0 < m := rowParts16_pos (hL.trans_le hLd) (some k)
  let _ : NeZero m := ⟨hm.ne'⟩
  let u := fun x => Function.update (fun l => meanSix (z (some l))) j (directedCell b neg x)
  have hu (x) (hx : x ∈ Icc (0:ℝ) 1) (l) : u x l ∈ Icc 0 1 := by
    by_cases hl : l = j
    · subst l
      rw [show u x j = directedCell b neg x by simp [u]]
      exact directedCell_mem (m := m) b neg hx
    · simp [u,hl,meanSix_mem (hz (some l))]
  let σ : ℝ := if neg then -1 else 1
  let h := axisStep16 e j m
  let v : Ambient d := EuclideanSpace.single j (σ*h)
  obtain ⟨h₁,h₂⟩ := axisStep16_bounds hL hLd e k j hj
  change 1000 * rowSpeed16 L m ≤ h at h₁
  change h * (m:ℝ) ≤ 1/10000 at h₂
  have h₀ : 0 < h := lt_of_lt_of_le (by have := (rowSpeed16_range hL hm).1; positivity) h₁
  have h₃ : h ≤ 1/10000 := (le_mul_of_one_le_right h₀.le
    (by exact_mod_cast hm : (1:ℝ) ≤ m)).trans h₂
  have hσ : |σ| = 1 := by unfold σ; split <;> norm_num
  have hv : ‖v‖ ≤ 1/10000 := by
    simpa [v,EuclideanSpace.single,abs_mul,hσ,abs_of_pos h₀] using h₃
  refine ⟨⟨u,innerParameter z,0,v,hu,fun x _ => by simpa [innerParameter] using meanSix_mem (hz none),
    fun x => axisStep16_affine e j _ b neg x,hv,?_⟩,?_⟩
  · intro ξ hξ
    let r := frameShift16 e (u 0)
    have hr : ‖r‖ < 1/100 := frameShift16_norm he (hu 0 (by simp))
    have hrj : |σ*r j| < 1/100 := by
      rw [abs_mul,hσ,one_mul]
      exact lt_of_le_of_lt (by simpa using PiLp.norm_apply_le r j) hr
    have hη : ⟪ξ+r,v⟫_ℝ = h * (rotationForm16 e k ξ + σ*r j) := by
      rw [hk]
      simp only [v,EuclideanSpace.inner_single_right,PiLp.add_apply,RCLike.conj_to_real]
      change σ*h * (ξ j + r j) = h * (σ*ξ j + σ*r j)
      ring
    obtain ⟨hlo,hhi⟩ := rowCut16_support hξ
    have hup : rotationForm16 e k ξ ≤ 3*(m:ℝ) := by
      by_cases hki : k.val < L
      · simpa [m,rowParts16,hki] using (hhi hki).le
      have hξ' := rowCut16_norm (hL.trans_le hLd) hξ
      rw [hk]
      refine (le_abs_self _).trans ?_
      rw [abs_mul,hσ,one_mul]
      have hξj : |ξ j| ≤ ‖ξ‖ := by simpa using PiLp.norm_apply_le ξ j
      simp only [m,rowParts16,hki,ite_false]
      linarith
    rw [hη,zero_mul,add_zero]
    change 10 * rowSpeed16 L m ≤ _ ∧ _
    constructor
    · linarith [mul_le_mul_of_nonneg_left (show 1/50 ≤ rotationForm16 e k ξ + σ*r j by
        linarith [(abs_lt.mp hrj).1]) h₀.le]
    · linarith [mul_le_mul_of_nonneg_left (show rotationForm16 e k ξ + σ*r j ≤ 3*(m:ℝ)+1/100 by
        linarith [(abs_lt.mp hrj).2]) h₀.le]
  · intro v'
    refine ⟨congrArg (frameShift16 e) ?_,by simp [innerParameter]⟩
    funext l
    by_cases hl : l = j
    · subst l
      simp [u,meanSix_directedCell]
    · simp [u,hl]


theorem rowLine16_exists (hL : 0 < L) (hLd : L ≤ d) (he : Function.Injective e)
    (hi : s = false ∨ i ≠ none) :
    ∃ (j : Option (Fin d)) (neg : Bool),
      ∀ z : Draw d, (∀ a, ∀ l, z a l ∈ Icc 0 1) →
      ∀ b : GridBlock (rowParts16 d L i), ∃ P : RowLine16 e s i, P.Matches j neg z b := by
  cases i with
  | none =>
    obtain rfl := hi.resolve_right (by simp)
    exact ⟨none,false,rowLine16_center e (hL.trans_le hLd) hL⟩
  | some k =>
    by_cases hk : k.val < L
    · let j := e ⟨k.val,hk⟩
      exact ⟨some j,false,rowLine16_axis hL hLd he s k j false
        (fun _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))
        (fun ξ => by simp [rotationForm16,hk,j])⟩
    by_cases hk' : k.val < L+d
    · let j : Fin d := ⟨k.val-L,by omega⟩
      exact ⟨some j,false,rowLine16_axis hL hLd he s k j false
        (by intro; contradiction) (fun ξ => by simp [rotationForm16,hk,hk',j])⟩
    · let j : Fin d := ⟨k.val-L-d,by omega⟩
      exact ⟨some j,true,rowLine16_axis hL hLd he s k j true
        (by intro; contradiction) (fun ξ => by simp [rotationForm16,hk,hk',j])⟩

end HighDimPolya.Quantitative
