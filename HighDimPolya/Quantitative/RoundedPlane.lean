/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.PlaneProbability
import Mathlib.Tactic

/-! # Scale selection from rounded data -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {e : Fin L → Fin d}

def roundedMean (h : ℝ) (u : UniformBlock) : ℝ :=
  meanSix (fun i => (⌊h⁻¹ * u i⌋₊ : ℝ) * h)

lemma roundedMean_mem {h : ℝ} (hh : 0 < h) {u : UniformBlock} (hu : ∀ i, u i ∈ Icc 0 1) :
    roundedMean h u ∈ Icc 0 1 ∧ meanSix u - roundedMean h u ∈ Icc 0 h := by
  have hi (i) : (⌊h⁻¹ * u i⌋₊ : ℝ) * h ≤ u i := by
    rw [← le_div_iff₀ hh,div_eq_inv_mul]
    exact Nat.floor_le (mul_nonneg (by positivity) (hu i).1)
  have hj (i) : u i ≤ (⌊h⁻¹ * u i⌋₊ : ℝ) * h + h := by
    have hh' := Nat.lt_floor_add_one (h⁻¹ * u i)
    rw [← div_eq_inv_mul,div_lt_iff₀ hh,add_mul,one_mul] at hh'
    simpa only [div_eq_inv_mul] using hh'.le
  refine ⟨meanSix_mem (fun i => ⟨by positivity,(hi i).trans (hu i).2⟩),?_⟩
  unfold roundedMean meanSix
  constructor
  · exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hi i) (by norm_num))
  · have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hj i)
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    push_cast at hs
    linarith

def planeShift (L : ℕ) (h : ℝ) (z : Draw d) : Ambient d :=
  WithLp.toLp 2 (fun j => roundedMean h (z (some j)) / L / 10000)

theorem planeShift_bounds {z : Draw d} (hz : ∀ j, ∀ i, z j i ∈ Icc 0 1)
    (e : Fin L → Fin d) (k : Fin L) {h : ℝ} (hh : 0 < h) :
    |planeShift L h z (e k)| ≤ 1 ∧
      |randomShift e z (e k) - planeShift L h z (e k)| ≤ h / 10000 := by
  obtain ⟨⟨hu,hv⟩,⟨hx,hy⟩⟩ := roundedMean_mem hh (hz (some (e k)))
  have hL : (1:ℝ) ≤ L := by exact_mod_cast Fin.pos k
  have hL' := Fin.pos k
  rw [randomShift_frame]
  unfold planeShift
  simp only
  rw [← sub_div,← sub_div, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  exact ⟨le_trans (div_le_self (div_nonneg hu (by positivity)) (by norm_num))
    ((div_le_self hu hL).trans hv),
    div_le_div_of_nonneg_right ((div_le_self hx hL).trans hy) (by norm_num)⟩

def planeSize (k j : Fin d) (ξ η r : Ambient d) : ℝ :=
  |ξ k + r k| + |ξ j + r j| + |η k + r k| + |η j + r j|

/-- Use the sum of the two ℓ¹ norms as a slightly stronger success criterion. -/
def planeSuccess (L : ℕ) (h : ℝ) (z : Draw d) (k j : Fin d) (ξ η : Ambient d) : Prop :=
  h * planeSize k j ξ η (planeShift L h z) ≤ |planeDet k j ξ η (planeShift L h z)|

/-- A failed test forces the actual determinant into a strip. -/
theorem fail_small_det {h : ℝ} (hh : 0 < h) (e : Fin L → Fin d)
    (k j : Fin L) (ξ η : Ambient d)
    (hx : ∀ i, |ξ (e i)| ≤ L) (hy : ∀ i, |η (e i)| ≤ L)
    {z : Draw d} (hz : ∀ j, ∀ i, z j i ∈ Icc 0 1)
    (hf : ¬planeSuccess L h z (e k) (e j) ξ η) :
    |planeDet (e k) (e j) ξ η (randomShift e z)| ≤ 16 * L * h := by
  let r := planeShift L h z
  let t := randomShift e z
  have hL : (1:ℝ) ≤ L := by exact_mod_cast Fin.pos k
  have hi (i) := planeShift_bounds hz e i hh
  have hsize : planeSize (e k) (e j) ξ η r ≤ 8 * L := by
    unfold planeSize r
    linarith [(hi k).1,(hi j).1, hx k,hx j,hy k,hy j,
      abs_add_le (ξ (e k)) (planeShift L h z (e k)),
      abs_add_le (ξ (e j)) (planeShift L h z (e j)),
      abs_add_le (η (e k)) (planeShift L h z (e k)),
      abs_add_le (η (e j)) (planeShift L h z (e j))]
  have hd (i l) : |(ξ (e i)-η (e i)) * (t (e l)-r (e l))| ≤ 2 * L * h := by
    rw [abs_mul]
    exact mul_le_mul ((abs_sub _ _).trans (by linarith [hx i,hy i]))
      ((hi l).2.trans (by linarith)) (abs_nonneg _) (by positivity)
  have hr : |planeDet (e k) (e j) ξ η r| ≤ h * (8 * L) :=
    (lt_of_not_ge hf).le.trans (mul_le_mul_of_nonneg_left hsize hh.le)
  have he : planeDet (e k) (e j) ξ η t = planeDet (e k) (e j) ξ η r +
      ((ξ (e k)-η (e k))*(t (e j)-r (e j)) -
       (ξ (e j)-η (e j))*(t (e k)-r (e k))) := by
    rw [planeDet_eq,planeDet_eq]
    ring
  change |planeDet (e k) (e j) ξ η t| ≤ _
  rw [he]
  refine (abs_add_le _ _).trans (le_trans (add_le_add hr (abs_sub _ _)) ?_)
  nlinarith [hd k j,hd j k]

/-- A scale is reached precisely when every earlier test failed. -/
def reachScale (e : Fin L → Fin d) (k : Fin L) (j : Fin 16 → Fin L)
    (ξ η : Ambient d) (ρ : ℝ) (n : ℕ) : Set (Draw d) :=
  {z | ∀ m < n, ∀ i, ¬ planeSuccess L (dyadicStep ρ m) z (e k) (e (j i)) ξ η}

theorem reach_probability (he : Function.Injective e) (k : Fin L) (j : Fin 16 → Fin L)
    (hj : Function.Injective j) (hne : ∀ i, j i ≠ k) (ξ η : Ambient d)
    (hx : ∀ i, |ξ (e i)| ≤ L) (hy : ∀ i, |η (e i)| ≤ L)
    (hm : projMass e (ξ-η) ≤ (L:ℝ) * (ξ (e k)-η (e k))^2)
    {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    (drawLaw d).real (reachScale e k j ξ η ρ n) * filterSquare ρ (projMass e (ξ-η)) ≤
      planeLoss L * ((1:ℝ)/2)^(16*n) := by
  cases n with
  | zero =>
    have hL : (1:ℝ) ≤ L := by exact_mod_cast Fin.pos k
    have hf := filterSquare_bounds (ρ := ρ) (projMass_nonneg e (ξ-η))
    rw [Nat.mul_zero,pow_zero,mul_one]
    refine le_trans ((mul_le_of_le_one_left hf.1 measureReal_le_one).trans hf.2.1) ?_
    unfold planeLoss
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hL))
  | succ n =>
    apply plane_probability he k j hj hne ξ η hm hρ
    filter_upwards [ae_draw_mem d] with z hz
    intro hi i
    have h := fail_small_det (h := dyadicStep ρ n) (by unfold dyadicStep; positivity)
      e k (j i) ξ η hx hy hz (hi n (Nat.lt_succ_self n) i)
    convert h using 1
    rw [dyadicStep,dyadicStep,pow_succ]
    ring

theorem success_ae (he : Function.Injective e) (k : Fin L) (j : Fin 16 → Fin L)
    (hj : Function.Injective j) (hne : ∀ i, j i ≠ k) (ξ η : Ambient d)
    (hx : ∀ i, |ξ (e i)| ≤ L) (hy : ∀ i, |η (e i)| ≤ L)
    (hm : projMass e (ξ-η) ≤ (L:ℝ) * (ξ (e k)-η (e k))^2)
    (hp : 0 < projMass e (ξ-η)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᵐ z ∂drawLaw d, ∃ n : ℕ, ∃ i, planeSuccess L (dyadicStep ρ n) z (e k) (e (j i)) ξ η := by
  let E : Set (Draw d) := {z | ¬ ∃ n : ℕ, ∃ i,
    planeSuccess L (dyadicStep ρ n) z (e k) (e (j i)) ξ η}
  have hpos : 0 < filterSquare ρ (projMass e (ξ-η)) :=
    pow_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (by linarith) (by positivity)))) _
  have h (n : ℕ) : (drawLaw d).real E * filterSquare ρ (projMass e (ξ-η)) ≤
      planeLoss L * (((1:ℝ)/2)^16)^n := by
    rw [← pow_mul]
    exact le_trans (mul_le_mul_of_nonneg_right
      (measureReal_mono (μ := drawLaw d) (s₁ := E) (s₂ := reachScale e k j ξ η ρ n) (fun _ hz m _ i hi => hz ⟨m,i,hi⟩)) hpos.le)
      (reach_probability he k j hj hne ξ η hx hy hm hρ n)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ ((1:ℝ)/2)^16) (by norm_num)).const_mul (planeLoss L)
  have hu := ge_of_tendsto ht (Eventually.of_forall h)
  rw [mul_zero] at hu
  apply (measureReal_eq_zero_iff (μ := drawLaw d) (s := E)).mp
  exact le_antisymm (nonpos_of_mul_nonpos_left hu hpos) measureReal_nonneg

/-- Exactly one test succeeds first, with coordinates tested in their given order. -/
def chosenPlane (e : Fin L → Fin d) (k : Fin L) (j : Fin 16 → Fin L)
    (ξ η : Ambient d) (ρ : ℝ) (n : ℕ) (i : Fin 16) (z : Draw d) : Prop :=
  z ∈ reachScale e k j ξ η ρ n ∧
  planeSuccess L (dyadicStep ρ n) z (e k) (e (j i)) ξ η ∧
  ∀ b < i, ¬planeSuccess L (dyadicStep ρ n) z (e k) (e (j b)) ξ η

lemma chosenPlane_unique {k : Fin L} {j : Fin 16 → Fin L}
    {ξ η : Ambient d} {ρ : ℝ} {n m : ℕ} {i l : Fin 16} {z : Draw d}
    (ha : chosenPlane e k j ξ η ρ n i z) (hb : chosenPlane e k j ξ η ρ m l z) :
    n = m ∧ i = l := by
  have he := le_antisymm (le_of_not_gt fun h => ha.1 _ h l hb.2.1)
    (le_of_not_gt fun h => hb.1 _ h i ha.2.1)
  subst m
  exact ⟨rfl,le_antisymm (le_of_not_gt fun h => ha.2.2 _ h hb.2.1)
    (le_of_not_gt fun h => hb.2.2 _ h ha.2.1)⟩

lemma chosenPlane_exists {k : Fin L} {j : Fin 16 → Fin L}
    {ξ η : Ambient d} {ρ : ℝ} {z : Draw d}
    (hs : ∃ n, ∃ i, planeSuccess L (dyadicStep ρ n) z (e k) (e (j i)) ξ η) :
    ∃ n i, chosenPlane e k j ξ η ρ n i z := by
  let n := Nat.find hs
  let T := Finset.univ.filter fun i => planeSuccess L (dyadicStep ρ n) z (e k) (e (j i)) ξ η
  obtain ⟨i,hi⟩ := Nat.find_spec hs
  have hT : T.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  refine ⟨n,T.min' hT,fun m hm i hi => Nat.find_min hs hm ⟨i,hi⟩,
    (Finset.mem_filter.mp (Finset.min'_mem _ hT)).2,?_⟩
  intro b hb h
  exact (not_lt.mpr (Finset.min'_le T b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))) hb

end HighDimPolya.Quantitative
end
end
