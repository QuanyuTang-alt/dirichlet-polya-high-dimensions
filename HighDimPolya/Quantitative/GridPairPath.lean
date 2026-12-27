/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.GridPlane
import Mathlib.Tactic

/-! # Pair directions for the selected residual coordinates -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Set Filter MeasureTheory
open scoped Topology Real ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {d L : ℕ} {e : Fin L → Fin d} {k j : Fin L} {t h y l r σ : ℝ} {u : PlaneVelocity}
  {i : AllRows16 d L}

variable (e : Fin L → Fin d) (J : PlaneList L) (p : Slice16 d L)
  (i : GridDraw d (gridSize d p.1)) (z : Draw d) (u : PlaneVelocity)

def planeSpeed16 :=
  (dyadicStep (width d) p.1 / (10000*L)) •
    (EuclideanSpace.single (e p.2.1) u.a +
      EuclideanSpace.single (e (J.axis p.2.1 p.2.2.1)) u.b : Ambient d)

lemma planeSpeed16_inner (ξ : Ambient d) :
    ⟪ξ,planeSpeed16 e J p u⟫_ℝ = dyadicStep (width d) p.1 / (10000 * L) *
      u.dot (ξ (e p.2.1)) (ξ (e (J.axis p.2.1 p.2.2.1))) := by
  rw [planeSpeed16,real_inner_smul_right,inner_add_right,EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_right]
  rfl

lemma planeSpeed16_norm (hh : dyadicStep (width d) p.1 ∈ Ioc (0:ℝ) 1) :
    ‖planeSpeed16 e J p u‖ ≤ 1/10000 := by
  have hL : (1:ℝ) ≤ L := by exact_mod_cast Fin.pos p.2.1
  rw [planeSpeed16,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hh.1.le (by positivity))]
  refine (mul_le_of_le_one_right (by have := hh.1; positivity) ((norm_add_le _ _).trans ?_)).trans ?_
  · simpa [EuclideanSpace.single] using u.unit
  · rw [div_le_iff₀ (by positivity)]
    linarith [hh.2]

def planePoint16 (a b x : ℝ) := (u.a*x+a,u.b*x+b)

lemma planePoint16_mem {a b x : ℝ} (hx : x ∈ lineSection16 u a b) :
    planePoint16 u a b x ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 := hx.2

lemma planeSample16_inner (w : ℝ × ℝ) :
    innerParameter (planeSample16 e J p i z w) = innerParameter z := by
  simp [innerParameter,planeSample16,planeBlocks16,resample,frameCoordinates,planeUpdate16]

lemma planeSample16_affine (he : Function.Injective e) (a b x : ℝ) :
    randomShift e (planeSample16 e J p i z (planePoint16 u a b x)) =
      randomShift e (planeSample16 e J p i z (planePoint16 u a b 0)) +
        x • planeSpeed16 e J p u := by
  let k := p.2.1
  let j := J.axis k p.2.2.1
  let Z := fun r => planeSample16 e J p i z (planePoint16 u a b r)
  have hn : e j ≠ e k := fun h => J.ne _ _ (he h)
  have heq (r : ℝ) (f : Fin L) :
      randomShift e (Z r) (e f) - planeShift L (dyadicStep (width d) p.1)
        (coarseDraw i) (e f) = dyadicStep (width d) p.1 *
          meanSix (planeUpdate16 e J p z (fun _ => u.a*r+a) (fun _ => u.b*r+b) (some (e f)))
          / L / 10000 := residual_shift e f i _
  have hh (r) (f : Fin L) (hf : f = j ∨ f = k) :
      randomShift e (Z r) (e f) - planeShift L (dyadicStep (width d) p.1) (coarseDraw i) (e f) =
      dyadicStep (width d) p.1 * (if f = j then u.b*r+b else u.a*r+a) / L / 10000 := by
    rw [heq]
    rcases hf with h | h <;> subst f
    · simp [planeUpdate16,j,meanSix,k]
      ring
    · have hk : k ≠ j := fun h => hn (congrArg e h.symm)
      simp [planeUpdate16,show p.2.1 = k from rfl,show J.axis k p.2.2.1 = j from rfl,
        hn.symm,hk,meanSix]
      ring
  change randomShift e (Z x) = randomShift e (Z 0) + x • _
  ext f
  rw [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  by_cases hf : f = e j
  · subst f
    have h₀ := hh x j (Or.inl rfl)
    have h₁ := hh 0 j (Or.inl rfl)
    simp only [ite_true] at h₀ h₁
    have h₂ : planeSpeed16 e J p u (e j) = dyadicStep (width d) p.1 / (10000*L) * u.b := by
      simp [planeSpeed16,EuclideanSpace.single,show p.2.1 = k from rfl,
        show J.axis k p.2.2.1 = j from rfl,hn]
    rw [h₂]
    linear_combination h₀-h₁
  by_cases hg : f = e k
  · subst f
    have h₀ := hh x k (Or.inr rfl)
    have h₁ := hh 0 k (Or.inr rfl)
    have hk : k ≠ j := fun h => hn (congrArg e h.symm)
    simp only [hk,ite_false] at h₀ h₁
    have h₂ : planeSpeed16 e J p u (e k) = dyadicStep (width d) p.1 / (10000*L) * u.a := by
      simp [planeSpeed16,EuclideanSpace.single,show p.2.1 = k from rfl,
        show J.axis k p.2.2.1 = j from rfl,hn.symm]
    rw [h₂]
    linear_combination h₀-h₁
  · simp [Z,planeSpeed16,EuclideanSpace.single,randomShift,frameShift16,planeSample16,
      planeBlocks16,resample,planeUpdate16,show p.2.1 = k from rfl,
      show J.axis k p.2.2.1 = j from rfl,hf,hg]


variable {e J p i z u} {a b : ℝ}

def gridPairPath16 (he : Function.Injective e) (J : PlaneList L) (p : Slice16 d L)
    (i : GridDraw d (gridSize d p.1)) (hz : ∀ j k, z j k ∈ Icc (0:ℝ) 1)
    (hh : dyadicStep (width d) p.1 ∈ Ioc (0:ℝ) 1) (hlr : l ≤ r)
    (hs : Icc l r ⊆ lineSection16 u a b) :
    PairLine16 e p.2.1 (J.axis p.2.1 p.2.2.1) (dyadicStep (width d) p.1) u l r where
  inner := innerParameter z
  inner_nonneg := (meanSix_mem (hz none)).1
  param x j := meanSix (planeSample16 e J p i z (planePoint16 u a b x) (some j))
  param_mem _x hx j := meanSix_mem
    (planeSample16_mem e J p i hz (planePoint16_mem u (hs hx)) (some j))
  speed := planeSpeed16 e J p u
  speed_norm := planeSpeed16_norm e J p u hh
  affine x := planeSample16_affine e J p i z u he a b x
  velocity := planeSpeed16_inner e J p u
  hmem := hh
  nonempty := hlr
  subunit := fun _ hx => (hs hx).1

lemma gridPairPath16_near (he : Function.Injective e) (J : PlaneList L) (p : Slice16 d L)
    (i : GridDraw d (gridSize d p.1)) (hz : ∀ j k, z j k ∈ Icc (0:ℝ) 1)
    (hh : dyadicStep (width d) p.1 ∈ Ioc (0:ℝ) 1) (hlr : l ≤ r)
    (hs : Icc l r ⊆ lineSection16 u a b) {x : ℝ} (hx : x ∈ Icc l r) (k : Fin L) :
    |frameShift16 e ((gridPairPath16 he J p i hz hh hlr hs).param x) (e k) -
      planeShift L (dyadicStep (width d) p.1) (coarseDraw i) (e k)| ≤
      dyadicStep (width d) p.1 / 4 := by
  let w := planePoint16 u a b x
  let z' := planeUpdate16 e J p z (fun _ => w.1) (fun _ => w.2)
  have hw := planePoint16_mem u (hs hx)
  have h₀ : ∀ j k, z' j k ∈ Icc (0:ℝ) 1 :=
    planeUpdate16_mem e J p hz (fun _ => hw.1) (fun _ => hw.2)
  have hm := meanSix_mem (h₀ (some (e k)))
  have hL : (1:ℝ) ≤ L := by exact_mod_cast Fin.pos k
  change |randomShift e (resample (frameCoordinates e) (i,z')) (e k) - _| ≤ _
  rw [residual_shift,abs_of_nonneg (div_nonneg
    (div_nonneg (mul_nonneg hh.1.le hm.1) (by positivity)) (by norm_num))]
  linarith [div_le_self (mul_nonneg hh.1.le hm.1) hL,
    mul_le_of_le_one_right hh.1.le hm.2,hh.1]

lemma gridPairPath16_real (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
    (hy : y ∈ levelRange d) (he : Function.Injective e)
    (J : PlaneList L) (p : Slice16 d L) (i : GridDraw d (gridSize d p.1))
    (hz : ∀ j k, z j k ∈ Icc (0:ℝ) 1)
    (hh : dyadicStep (width d) p.1 ∈ Ioc (0:ℝ) 1) (hlr : l ≤ r)
    (hs : Icc l r ⊆ lineSection16 u a b) (q : GridIndex16 d L)
    {x : ℝ} (hx : x ∈ Icc l r) :
    let P := gridPairPath16 he J p i hz hh hlr hs
    let T := rotationData16 hd ht P.inner_nonneg he (P.param_mem x hx) hy
    gridLocal16 e J T q * gridLocal16 e J T q =
      gridLocalSquare16 hd ht hy he J q (planeSample16 e J p i z (planePoint16 u a b x)) := by
  intro P T
  have hw := planeSample16_mem e J p i hz (planePoint16_mem u (hs hx))
  rw [gridLocalSquare16_eq hd ht hy he J q hw]
  have h {v : ℝ} (hv : 0 ≤ v) (h' : v = P.inner) :
      rotationData16 hd ht hv he (P.param_mem x hx) hy = T := by
    subst v
    rfl
  have hT : gridDraw16 hd ht hy he hw = T :=
    h (meanSix_mem (hw none)).1 (planeSample16_inner _ _ _ _ _ _)
  rw [hT]

end HighDimPolya.Quantitative
