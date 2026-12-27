/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.Conditioning
import Mathlib.Tactic

/-! # Simultaneous directions for every pair of signs -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {e : Fin L → Fin d}

/-- The conditional velocity is measured in the two residual variables. -/
structure PlaneVelocity where
  a : ℝ
  b : ℝ
  unit : |a| + |b| ≤ 1

def PlaneVelocity.dot (u : PlaneVelocity) (x y : ℝ) := u.a*x + u.b*y

lemma PlaneVelocity.norm_sq (u : PlaneVelocity) : u.a^2 + u.b^2 ≤ 1 := by
  have h := pow_le_pow_left₀ (by positivity) u.unit 2
  rw [add_sq,sq_abs,sq_abs,one_pow] at h
  linarith [show 0 ≤ 2 * |u.a| * |u.b| by positivity]

lemma PlaneVelocity.bound (u : PlaneVelocity) {x y C : ℝ} (hx : |x| ≤ C) (hy : |y| ≤ C) :
    |u.dot x y| ≤ C := by
  unfold dot
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  calc
    _ ≤ |u.a| * C + |u.b| * C := by gcongr
    _ ≤ C := by
      rw [← add_mul]
      exact mul_le_of_le_one_left ((abs_nonneg _).trans hx) u.unit

lemma PlaneVelocity.robust (u : PlaneVelocity) {x y X Y h M s : ℝ} (hs : |s| = 1)
    (hl : h ≤ s * u.dot x y) (hu : s * u.dot x y ≤ M)
    (hx : |X-x| ≤ h/2) (hy : |Y-y| ≤ h/2) :
    h/2 ≤ s * u.dot X Y ∧ s * u.dot X Y ≤ M + h/2 := by
  have he : |s*u.dot X Y - s*u.dot x y| ≤ h/2 := by
    rw [← mul_sub,abs_mul,hs,one_mul,
      show u.dot X Y - u.dot x y = u.dot (X-x) (Y-y) by unfold dot; ring]
    exact u.bound hx hy
  rw [abs_le] at he
  constructor <;> linarith

/-- Cramer's rule with the sum of ℓ¹ norms as denominator. -/
theorem signed_velocity {x y X Y h s t : ℝ} (hs : |s| = 1) (ht : |t| = 1)
    (hd : 0 < |x|+|y|+|X|+|Y|) (ha : h*(|x|+|y|+|X|+|Y|) ≤ |x*Y-y*X|) :
    ∃ u : PlaneVelocity, h ≤ s * u.dot x y ∧ h ≤ t * u.dot X Y := by
  let D := |x|+|y|+|X|+|Y|
  let ε : ℝ := if 0 ≤ x*Y-y*X then 1 else -1
  have he : ε * (x*Y-y*X) = |x*Y-y*X| := by
    unfold ε
    split
    · rw [one_mul,abs_of_nonneg (by assumption)]
    · rw [neg_one_mul,abs_of_neg (by linarith)]
  have he' : |ε| = 1 := by unfold ε; split <;> norm_num
  have hs' : s^2 = 1 := by rw [← sq_abs,hs,one_pow]
  have ht' : t^2 = 1 := by rw [← sq_abs,ht,one_pow]
  let a := ε * (s*Y-t*y) / D
  let b := ε * (t*x-s*X) / D
  have hu : |a| + |b| ≤ 1 := by
    unfold a b
    rw [abs_div,abs_div,abs_of_pos hd,abs_mul,abs_mul ε,he',one_mul,one_mul,← add_div,
      div_le_one hd]
    apply le_trans (add_le_add (abs_sub _ _) (abs_sub _ _))
    simp only [abs_mul,hs,ht,one_mul]
    linarith
  refine ⟨⟨a,b,hu⟩,?_,?_⟩
  · change h ≤ s * (a*x+b*y)
    rw [show s * (a*x+b*y) = s^2*(ε*(x*Y-y*X)) / D by unfold a b;ring,
      hs',one_mul,he]
    exact (le_div_iff₀ hd).mpr ha
  · change h ≤ t * (a*X+b*Y)
    rw [show t * (a*X+b*Y) = t^2*(ε*(x*Y-y*X)) / D by unfold a b;ring,
      ht',one_mul,he]
    exact (le_div_iff₀ hd).mpr ha

theorem planeSize_pos {v w : Ambient d} {k : Fin L} (j : Fin d)
    (hp : 0 < projMass e (v-w)) (hk : distinguished e (v-w) k) (r : Ambient d) :
    0 < planeSize (e k) j v w r := by
  have hne : v (e k) + r (e k) ≠ w (e k) + r (e k) := by
    intro he
    have h₁ := hk.1
    rw [PiLp.sub_apply,add_right_cancel he,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero] at h₁
    exact hp.not_ge h₁
  have h := (abs_pos.mpr (sub_ne_zero.mpr hne)).trans_le (abs_sub _ _)
  unfold planeSize
  linarith [abs_nonneg (v j + r j),abs_nonneg (w j + r j)]

def localDirection (e : Fin L → Fin d) (k j : Fin L) (h s : ℝ)
    (u : PlaneVelocity) (r v : Ambient d) : Prop :=
  ∀ w r' : Ambient d, |w (e k) - v (e k)| ≤ h/4 → |w (e j) - v (e j)| ≤ h/4 →
    |r' (e k) - r (e k)| ≤ h/4 → |r' (e j) - r (e j)| ≤ h/4 →
    h/2 ≤ s * u.dot (w (e k)+r' (e k)) (w (e j)+r' (e j)) ∧
    s * u.dot (w (e k)+r' (e k)) (w (e j)+r' (e j)) ≤ 4 * L

theorem localDirection_of_center {h s : ℝ} {u : PlaneVelocity} {v r : Ambient d}
    {k j : Fin L} (hh : h ≤ 1) (hs : |s| = 1) (hv : inFrameBox e v)
    (hr : ∀ i, |r (e i)| ≤ 1)
    (hl : h ≤ s * u.dot (v (e k)+r (e k)) (v (e j)+r (e j))) :
    localDirection e k j h s u r v := by
  have hL : (1:ℝ) ≤ L := by exact_mod_cast Fin.pos k
  have hu (i) : |v (e i) + r (e i)| ≤ (L:ℝ) + 1 :=
    (abs_add_le _ _).trans (add_le_add (hv i) (hr i))
  have hd : s * u.dot (v (e k)+r (e k)) (v (e j)+r (e j)) ≤ (L:ℝ) + 1 := by
    apply le_trans (le_abs_self _)
    rw [abs_mul,hs,one_mul]
    exact u.bound (hu k) (hu j)
  intro w r' hw hw' hr₁ hr₂
  have ha (i) (h₁ : |w i - v i| ≤ h/4) (h₂ : |r' i - r i| ≤ h/4) :
      |w i + r' i - (v i + r i)| ≤ h/2 := by
    rw [add_sub_add_comm]
    linarith [abs_add_le (w i-v i) (r' i-r i)]
  obtain ⟨ha,hb⟩ := u.robust hs hl hd (ha _ hw hr₁) (ha _ hw' hr₂)
  exact ⟨ha,hb.trans (by linarith)⟩

/-- All four sign choices hold on full neighborhoods of the chosen endpoints. -/
theorem selected_directions {J : PlaneList L} {ρ s t : ℝ} {k : Fin L} {i : Fin 16}
    {ξ η : Ambient d} {z : Draw d} {n : ℕ}
    (h : selected e J ρ n k i ξ η z) (hh : dyadicStep ρ n ∈ Ioc (0:ℝ) 1)
    (hz : ∀ j, ∀ l, z j l ∈ Icc 0 1) (hs : |s| = 1) (ht : |t| = 1) :
    ∃ u : PlaneVelocity,
      localDirection e k (J.axis k i) (dyadicStep ρ n) s u (planeShift L (dyadicStep ρ n) z) ξ ∧
      localDirection e k (J.axis k i) (dyadicStep ρ n) t u (planeShift L (dyadicStep ρ n) z) η := by
  let r := planeShift L (dyadicStep ρ n) z
  have hd := planeSize_pos (e (J.axis k i)) h.2.2.1 h.2.2.2.1 r
  unfold planeSize at hd
  obtain ⟨u,hu,hv⟩ := signed_velocity hs ht hd (h := dyadicStep ρ n) h.2.2.2.2.2.1
  have hr (l) := (planeShift_bounds hz e l hh.1).1
  exact ⟨u,localDirection_of_center hh.2 hs h.1 hr hu,localDirection_of_center hh.2 ht h.2.1 hr hv⟩

theorem coarseDraw_mem {m : ℕ} (i : GridDraw d m) (j) (l) :
    coarseDraw i j l ∈ Icc (0:ℝ) 1 := by
  have hi := (i j l).isLt
  have hm : 0 < m := (i j l).pos
  simp only [coarseDraw,inCell,add_zero]
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hi.le)⟩

theorem coarseDraw_value {n : ℕ} (i : GridDraw d (gridSize d n)) (j) :
    roundedMean (dyadicStep (width d) n) (coarseDraw i j) = gridMean (i j) := by
  unfold roundedMean gridMean meanSix
  have h : (dyadicStep (width d) n)⁻¹ = (gridSize d n:ℝ) := dyadicStep_inv_nat _ _
  rw [h]
  have ha (l : Fin 6) :
      (⌊(gridSize d n:ℝ) * coarseDraw i j l⌋₊ : ℝ) * dyadicStep (width d) n =
        ((i j l).val:ℝ) / gridSize d n := by
    rw [coarseDraw,inCell_floor _ (show (0:ℝ) ∈ Ico 0 1 by constructor <;> norm_num),
      div_eq_mul_inv,← h,inv_inv]
  simp_rw [ha]
  rw [← Finset.sum_div]

theorem residual_shift {n : ℕ} (e : Fin L → Fin d) (k : Fin L)
    (i : GridDraw d (gridSize d n)) (z : Draw d) :
    randomShift e (resample (frameCoordinates e) (i,z)) (e k) -
      planeShift L (dyadicStep (width d) n) (coarseDraw i) (e k) =
    dyadicStep (width d) n * meanSix (z (some (e k))) / L / 10000 := by
  rw [randomShift_frame,residual_identity _ (show some (e k) ∈ frameCoordinates e from
    Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)]
  unfold planeShift
  simp only [coarseDraw_value]
  have h : (dyadicStep (width d) n)⁻¹ = (gridSize d n:ℝ) := dyadicStep_inv_nat _ _
  rw [← h,inv_inv]
  ring

end HighDimPolya.Quantitative
end
end
