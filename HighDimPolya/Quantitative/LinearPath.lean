/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.GridTrace
public import HighDimPolya.Quantitative.RowContinuation
import Mathlib.Tactic

/-! # Directions for the single resolvent average -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate Topology NNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false


variable {d L : ℕ} {e : Fin L → Fin d} {s : Bool} {i : AllRows16 d L}

def singleSpeed16 (L m : ℕ) := (10000000 * (L:ℝ) * m)⁻¹

lemma singleSpeed16_pos {m : ℕ} (hL : 0 < L) (hm : 0 < m) : 0 < singleSpeed16 L m := by
  unfold singleSpeed16
  positivity

lemma singleSpeed16_step {m : ℕ} (hm : 0 < m) : rowSpeed16 L m ≤ singleSpeed16 L m := by
  by_cases hL : L = 0
  · simp [rowSpeed16,singleSpeed16,hL]
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold rowSpeed16 singleSpeed16
  simp only [← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hm' (by decide)) (by positivity))

def RowLine16.Strong (P : RowLine16 e s i) :=
  ∀ ξ, rowCut16 e s i ξ ≠ 0 →
    10 * singleSpeed16 L (rowParts16 d L i) ≤
      2*⟪ξ + frameShift16 e (P.u 0),P.v⟫_ℝ + P.a*trialTheta (‖ξ‖^2/d)

def RowLine16.Fits (P : RowLine16 e s i) (j : Option (Fin d)) (neg : Bool)
    (z : Draw d) {m : ℕ} (b : GridBlock m) :=
  ∀ v : UniformBlock,
    let w := Function.update z j (sampleBlock (b,orientedBlock neg v))
    randomShift e w = frameShift16 e (P.u (meanSix v)) ∧
    innerParameter w = P.x₀ + P.a * meanSix v

private lemma singleStep16 (hL : 0 < L) (hLd : L ≤ d)
    (e : Fin L → Fin d) (k : RotationIndex16 d L) (j : Fin d)
    (hj : k.val < L → j ∈ Finset.univ.image e) :
    let r := rowParts16 d L (some k)
    ∃ m : ℕ, 0 < m ∧ 1000*singleSpeed16 L r ≤ axisStep16 e j m ∧
      axisStep16 e j m * (r:ℝ) ≤ 1/10000 := by
  intro r
  have hr : 0 < r := rowParts16_pos (hL.trans_le hLd) (some k)
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  by_cases h : j ∈ Finset.univ.image e
  · refine ⟨r,hr,?_⟩
    simp only [axisStep16,singleSpeed16,h,ite_true]
    constructor <;> field_simp <;> linarith
  have he : r = d := ite_eq_right (mt hj h)
  rw [he]
  have hd := hL.trans_le hLd
  refine ⟨1,by decide,?_⟩
  simp only [axisStep16,singleSpeed16,h,ite_false,Nat.cast_one,mul_one]
  constructor <;> field_simp <;> linarith

private lemma singleLine16_center (e : Fin L → Fin d) (hd : 0 < d) (hL : 0 < L)
    (z : Draw d) (hz : ∀ j, ∀ k, z j k ∈ Icc 0 1) (b : GridBlock (rowParts16 d L none)) :
    ∃ P : RowLine16 e false none, P.Strong ∧ P.Fits none false z b := by
  let u : ℝ → Fin d → ℝ := fun _ j => meanSix (z (some j))
  have hspeed (ξ : Ambient d) (h : rowCut16 e false none ξ ≠ 0) :
      10 * singleSpeed16 L 4 ≤ 2*⟪ξ + frameShift16 e (u 0),0⟫_ℝ + (4:ℝ)⁻¹ * trialTheta (‖ξ‖^2/d) ∧
      2*⟪ξ + frameShift16 e (u 0),0⟫_ℝ + (4:ℝ)⁻¹ * trialTheta (‖ξ‖^2/d) ≤ 1/4 := by
    have h₀ : (rotationPlan16 e ξ).b₀ ≠ 0 := left_ne_zero_of_mul h
    have h' : ‖ξ‖^2 ≤ (d:ℝ)/64 := rotationPlan16_central_support e
      (subset_closure (show ξ ∈ Function.support (fun ξ => (rotationPlan16 e ξ).b₀) from h₀))
    have hθ : ‖ξ‖^2/d ≤ 1/32 := (div_le_iff₀ (by positivity : (0:ℝ) < d)).mpr (by linarith)
    simp only [inner_zero_right,mul_zero,zero_add,trialTheta_one hθ]
    have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
    unfold singleSpeed16
    norm_num
    field_simp
    linarith
  refine ⟨⟨u,gridMean b,((rowParts16 d L none):ℝ)⁻¹,0,fun _ _ j => meanSix_mem (hz (some j)),fun x hx => directedCell_mem (m := 4) b false hx,
    fun x => by simp [u],by norm_num,?_⟩,?_,?_⟩
  · intro ξ h
    exact ⟨le_trans (mul_le_mul_of_nonneg_left (singleSpeed16_step (by decide : 0 < 4)) (by norm_num)) (hspeed ξ h).1,(hspeed ξ h).2⟩
  · exact fun ξ h => (hspeed ξ h).1
  · intro v
    simp [randomShift,u,innerParameter,meanSix_directedCell,directedCell,orientedUnit]


private lemma singleStep16_affine {m : ℕ} (e : Fin L → Fin d) (j : Fin d)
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

private lemma singleLine16_axis (hL : 0 < L) (hLd : L ≤ d) (he : Function.Injective e)
    (s : Bool) (k : RotationIndex16 d L) (j : Fin d) (neg : Bool)
    (hk : ∀ ξ, rotationForm16 e k ξ = (if neg then -1 else 1)*ξ j)
    (m : ℕ) (hm : 0 < m)
    (h₁ : 1000 * singleSpeed16 L (rowParts16 d L (some k)) ≤ axisStep16 e j m)
    (h₂ : axisStep16 e j m * (rowParts16 d L (some k) : ℝ) ≤ 1/10000)
    (z : Draw d) (hz : ∀ a, ∀ l, z a l ∈ Icc 0 1)
    (b : GridBlock m) :
    ∃ P : RowLine16 e s (some k), P.Strong ∧ P.Fits (some j) neg z b := by
  let n := rowParts16 d L (some k)
  have hn : 0 < n := rowParts16_pos (hL.trans_le hLd) (some k)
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
  change 1000 * singleSpeed16 L n ≤ h at h₁
  change h * (n:ℝ) ≤ 1/10000 at h₂
  have h₀ : 0 < h := lt_of_lt_of_le (by have := singleSpeed16_pos hL hn; positivity) h₁
  have h₃ : h ≤ 1/10000 := (le_mul_of_one_le_right h₀.le
    (by exact_mod_cast hn : (1:ℝ) ≤ n)).trans h₂
  have hσ : |σ| = 1 := by unfold σ; split <;> norm_num
  have hv : ‖v‖ ≤ 1/10000 := by
    simpa [v,EuclideanSpace.single,abs_mul,hσ,abs_of_pos h₀] using h₃
  have hspeed (ξ : Ambient d) (hξ : rowCut16 e s (some k) ξ ≠ 0) :
      10 * singleSpeed16 L n ≤ 2*⟪ξ + frameShift16 e (u 0),v⟫_ℝ + 0 * trialTheta (‖ξ‖^2/d) ∧
      2*⟪ξ + frameShift16 e (u 0),v⟫_ℝ + 0 * trialTheta (‖ξ‖^2/d) ≤ 1/4 := by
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
    have hup : rotationForm16 e k ξ ≤ 3*(n:ℝ) := by
      by_cases hki : k.val < L
      · simpa [n,rowParts16,hki] using (hhi hki).le
      have hξ' := rowCut16_norm (hL.trans_le hLd) hξ
      rw [hk]
      refine (le_abs_self _).trans ?_
      rw [abs_mul,hσ,one_mul]
      have hξj : |ξ j| ≤ ‖ξ‖ := by simpa using PiLp.norm_apply_le ξ j
      simp only [n,rowParts16,hki,ite_false]
      linarith
    rw [hη,zero_mul,add_zero]
    change 10 * singleSpeed16 L n ≤ _ ∧ _
    constructor
    · linarith [mul_le_mul_of_nonneg_left (show 1/50 ≤ rotationForm16 e k ξ + σ*r j by
        linarith [(abs_lt.mp hrj).1]) h₀.le]
    · linarith [mul_le_mul_of_nonneg_left (show rotationForm16 e k ξ + σ*r j ≤ 3*(n:ℝ)+1/100 by
        linarith [(abs_lt.mp hrj).2]) h₀.le]
  refine ⟨⟨u,innerParameter z,0,v,hu,fun x _ => by simpa [innerParameter] using meanSix_mem (hz none),
    fun x => singleStep16_affine e j _ b neg x,hv,?_⟩,?_,?_⟩
  · intro ξ hξ
    exact ⟨le_trans (mul_le_mul_of_nonneg_left (singleSpeed16_step hn) (by norm_num))
      (hspeed ξ hξ).1,(hspeed ξ hξ).2⟩
  · exact fun ξ hξ => (hspeed ξ hξ).1
  · intro v'
    refine ⟨congrArg (frameShift16 e) ?_,by simp [innerParameter]⟩
    funext l
    by_cases hl : l = j
    · subst l
      simp [u,meanSix_directedCell]
    · simp [u,hl]



theorem singleLine16_exists (hL : 0 < L) (hLd : L ≤ d) (he : Function.Injective e)
    (i : AllRows16 d L) :
    ∃ (j : Option (Fin d)) (neg : Bool) (m : ℕ), 0 < m ∧
      ∀ z : Draw d, (∀ a, ∀ l, z a l ∈ Icc 0 1) →
      ∀ b : GridBlock m, ∃ P : RowLine16 e false i, P.Strong ∧ P.Fits j neg z b := by
  cases i with
  | none =>
    exact ⟨none,false,4,by decide,singleLine16_center e (hL.trans_le hLd) hL⟩
  | some k =>
    obtain ⟨j,neg,hj,hk⟩ : ∃ (j : Fin d) (neg : Bool),
        (k.val < L → j ∈ Finset.univ.image e) ∧
        ∀ ξ, rotationForm16 e k ξ = (if neg then -1 else 1)*ξ j := by
      by_cases h : k.val < L
      · exact ⟨e ⟨k.val,h⟩,false,fun _ => Finset.mem_image_of_mem _ (Finset.mem_univ _),
          fun ξ => by simp [rotationForm16,h]⟩
      by_cases h' : k.val < L+d
      · exact ⟨⟨k.val-L,by omega⟩,false,by intro;contradiction,
          fun ξ => by simp [rotationForm16,h,h']⟩
      exact ⟨⟨k.val-L-d,by omega⟩,true,by intro;contradiction,
        fun ξ => by simp [rotationForm16,h,h']⟩
    obtain ⟨m,hm,h₁,h₂⟩ := singleStep16 hL hLd e k j hj
    exact ⟨some j,neg,m,hm,singleLine16_axis hL hLd he false k j neg hk m hm h₁ h₂⟩

lemma rowParts16_cost (i : AllRows16 d L) : (rowParts16 d L i:ℝ) ≤ 4 * rowCost16 i := by
  cases i with
  | none => simp [rowParts16,rowCost16]
  | some k =>
    rw [rowCost16,rowParts16]
    simp only [Option.some_ne_none,false_or,headRows16_iff,Option.some.injEq,exists_eq_left']
    split <;> norm_num
    linarith


namespace RowLine16

variable (P : RowLine16 e false i) {t y : ℝ}

theorem strong_phase (h : P.Strong) (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    {z : ℂ} (hz : z ∈ parameterBox) {ξ : Ambient d} (hξ : rowCut16 e false i ξ ≠ 0) :
    8 * (singleSpeed16 L (rowParts16 d L i) * z.im) ≤ -(P.Z t z ξ).im := by
  let β := singleSpeed16 L (rowParts16 d L i)
  have hβ : 0 ≤ β := by unfold β singleSpeed16;positivity
  obtain ⟨hc₀,hc₁⟩ := (trialLarge hd).2.2.2 t ht
  have h₀ := h ξ hξ
  have hb : 9*β ≤ P.B t ξ := by
    unfold B base
    change 10*β ≤ _ at h₀
    linarith [mul_le_mul h₀ hc₀ (by norm_num)
      (show 0 ≤ 2*⟪ξ + frameShift16 e (P.u 0),P.v⟫_ℝ + P.a*trialTheta (‖ξ‖^2/d) by linarith)]
  have hc : 0 ≤ P.C t ξ := by unfold C; exact mul_nonneg (by linarith) (sq_nonneg _)
  change 8*(β*z.im) ≤ _
  rw [Z,phase16_im]
  nlinarith only [mul_le_mul_of_nonneg_right hb hz.2.1,mul_nonneg hβ hz.2.1,
    mul_nonneg (mul_nonneg hc hz.1.1) hz.2.1]

end RowLine16

end HighDimPolya.Quantitative
end
end
