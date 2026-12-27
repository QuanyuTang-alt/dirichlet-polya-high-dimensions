/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.RoundedPlane
import Mathlib.Tactic

/-! # Measurable selection of the plane and scale -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {e : Fin L → Fin d}

/-- The first axis large enough to control the average square. -/
def distinguished (e : Fin L → Fin d) (v : Ambient d) (k : Fin L) : Prop :=
  projMass e v ≤ (L:ℝ) * v (e k)^2 ∧ ∀ i < k, (L:ℝ) * v (e i)^2 < projMass e v

lemma distinguished_unique {k l : Fin L} {v : Ambient d}
    (hk : distinguished e v k) (hl : distinguished e v l) : k = l :=
  le_antisymm (le_of_not_gt fun h => (hk.2 _ h).not_ge hl.1)
    (le_of_not_gt fun h => (hl.2 _ h).not_ge hk.1)

lemma distinguished_exists (hp : 0 < L) (e : Fin L → Fin d) (v : Ambient d) :
    ∃ k, distinguished e v k := by
  let T := Finset.univ.filter fun k => projMass e v ≤ (L:ℝ) * v (e k)^2
  obtain ⟨i,hi⟩ := projMass_axis hp e v
  have hT : T.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  refine ⟨_,(Finset.mem_filter.mp (Finset.min'_mem _ hT)).2,?_⟩
  intro b hb
  exact lt_of_not_ge fun h =>
    (not_lt.mpr (Finset.min'_le T b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))) hb

structure PlaneList (L : ℕ) where
  axis : Fin L → Fin 16 → Fin L
  inj : ∀ k, Function.Injective (axis k)
  ne : ∀ k i, axis k i ≠ k

theorem planeList_exists (h : 17 ≤ L) : Nonempty (PlaneList L) := by
  cases L with
  | zero => omega
  | succ L =>
    let j := Fin.castLEEmb (show 16 ≤ L by omega)
    exact ⟨⟨fun k => k.succAbove ∘ j,fun _ => Fin.succAbove_right_injective.comp j.injective,
      fun k i => k.succAbove_ne (j i)⟩⟩

variable {X : Type} [MeasurableSpace X]

lemma coordinate_measurable {ξ : X → Ambient d} (hx : Measurable ξ) (k : Fin d) :
    Measurable fun t => ξ t k := (PiLp.continuous_apply 2 (fun _ => ℝ) k).measurable.comp hx

lemma distinguished_measurable (e : Fin L → Fin d) {v : X → Ambient d} (hv : Measurable v)
    (k : Fin L) : MeasurableSet {t | distinguished e (v t) k} := by
  have h (i) := coordinate_measurable hv (e i)
  have hm : Measurable (fun t => projMass e (v t)) :=
    Finset.measurable_fun_sum _ (fun i _ => (h i).pow_const _)
  unfold distinguished
  rw [ofPred_and]
  refine MeasurableSet.inter (measurableSet_le hm (((h k).pow_const 2).const_mul (L:ℝ))) ?_
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  exact (measurableSet_setOfPred.mpr (measurable_const (a := i < k))).imp (measurableSet_lt (((h i).pow_const 2).const_mul _) hm)

lemma planeShift_measurable (L : ℕ) (h : ℝ) {z : X → Draw d} (hz : Measurable z)
    (k : Fin d) : Measurable fun t => planeShift L h (z t) k := by
  have hi (i : Fin 6) : Measurable fun t => z t (some k) i := hz.eval.eval
  unfold planeShift roundedMean meanSix
  simp only
  fun_prop

lemma planeSuccess_measurable (L : ℕ) (h : ℝ) {z : X → Draw d}
    {ξ η : X → Ambient d} (hz : Measurable z) (hx : Measurable ξ) (hy : Measurable η)
    (k j : Fin d) : MeasurableSet {t | planeSuccess L h (z t) k j (ξ t) (η t)} := by
  have h₁ i := coordinate_measurable hx i
  have h₂ i := coordinate_measurable hy i
  have h₃ i := planeShift_measurable L h hz i
  unfold planeSuccess planeDet planeSize
  have a := (h₁ k).add (h₃ k)
  have b := (h₁ j).add (h₃ j)
  have c := (h₂ k).add (h₃ k)
  have g := (h₂ j).add (h₃ j)
  exact measurableSet_le ((((a.abs.add b.abs).add c.abs).add g.abs).const_mul h)
    ((a.mul g).sub (b.mul c)).abs

lemma chosenPlane_measurable (e : Fin L → Fin d) (k : Fin L) (j : Fin 16 → Fin L)
    {z : X → Draw d} {ξ η : X → Ambient d} (hz : Measurable z) (hx : Measurable ξ)
    (hy : Measurable η) (ρ : ℝ) (n : ℕ) (i : Fin 16) :
    MeasurableSet {t | chosenPlane e k j (ξ t) (η t) ρ n i (z t)} := by
  have h m b := planeSuccess_measurable L (dyadicStep ρ m) hz hx hy (e k) (e (j b))
  unfold chosenPlane
  rw [ofPred_and,ofPred_and]
  refine MeasurableSet.inter ?_ ((h n i).inter ?_)
  · change MeasurableSet {t | ∀ m < n, ∀ b, ¬planeSuccess L (dyadicStep ρ m)
      (z t) (e k) (e (j b)) (ξ t) (η t)}
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun b => (h m b).compl
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ => (h n b).compl

def inFrameBox (e : Fin L → Fin d) (ξ : Ambient d) : Prop :=
  ∀ i, |ξ (e i)| ≤ L

def selected (e : Fin L → Fin d) (J : PlaneList L) (ρ : ℝ)
    (n : ℕ) (k : Fin L) (i : Fin 16) (ξ η : Ambient d) (z : Draw d) : Prop :=
  inFrameBox e ξ ∧ inFrameBox e η ∧ 0 < projMass e (ξ-η) ∧ distinguished e (ξ-η) k ∧
    chosenPlane e k (J.axis k) ξ η ρ n i z

lemma selected_measurable (e : Fin L → Fin d) (J : PlaneList L) (ρ : ℝ)
    (n : ℕ) (k : Fin L) (i : Fin 16) {z : X → Draw d} {ξ η : X → Ambient d}
    (hz : Measurable z) (hx : Measurable ξ) (hy : Measurable η) :
    MeasurableSet {t | selected e J ρ n k i (ξ t) (η t) (z t)} := by
  have hv := hx.sub hy
  have hm : Measurable (fun t => projMass e (ξ t - η t)) :=
    Finset.measurable_fun_sum _ (fun j _ => (coordinate_measurable hv (e j)).pow_const _)
  have hp {f : X → Ambient d} (hf : Measurable f) : MeasurableSet {t | inFrameBox e (f t)} := by
    unfold inFrameBox
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun l => measurableSet_le
      (coordinate_measurable hf (e l)).abs measurable_const
  unfold selected
  simp only [ofPred_and]
  exact (hp hx).inter ((hp hy).inter ((measurableSet_lt measurable_const hm).inter
    ((distinguished_measurable e hv k).inter (chosenPlane_measurable e k (J.axis k) hz hx hy ρ n i))))

variable {ρ : ℝ} {ξ η : Ambient d} {J : PlaneList L} {z : Draw d}

theorem selected_unique {n m : ℕ} {k l : Fin L} {i b : Fin 16}
    (ha : selected e J ρ n k i ξ η z) (hb : selected e J ρ m l b ξ η z) :
    n = m ∧ k = l ∧ i = b := by
  have he := distinguished_unique ha.2.2.2.1 hb.2.2.2.1
  subst l
  obtain ⟨rfl,rfl⟩ := chosenPlane_unique ha.2.2.2.2 hb.2.2.2.2
  exact ⟨rfl,rfl,rfl⟩

theorem selected_ae (hL : 0 < L) (he : Function.Injective e) (J : PlaneList L)
    (hρ : 0 < ρ) (hx : inFrameBox e ξ) (hy : inFrameBox e η) (hp : 0 < projMass e (ξ-η)) :
    ∀ᵐ z ∂drawLaw d, ∃ n k i, selected e J ρ n k i ξ η z := by
  obtain ⟨k,hk⟩ := distinguished_exists hL e (ξ-η)
  filter_upwards [success_ae he k (J.axis k) (J.inj k) (J.ne k) ξ η hx hy hk.1 hp hρ]
    with z hz
  obtain ⟨n,i,hi⟩ := chosenPlane_exists hz
  exact ⟨n,k,i,hx,hy,hp,hk,hi⟩

theorem selected_probability (hL : 0 < L) (he : Function.Injective e) (J : PlaneList L)
    (hρ : 0 < ρ) (ξ η : Ambient d) (n : ℕ) :
    (drawLaw d).real {z | ∃ k i, selected e J ρ n k i ξ η z} * filterSquare ρ (projMass e (ξ-η))
      ≤ planeLoss L * ((1:ℝ)/2)^(16*n) := by
  obtain ⟨k,hk⟩ := distinguished_exists hL e (ξ-η)
  by_cases hu : inFrameBox e ξ ∧ inFrameBox e η
  · refine le_trans ?_ (reach_probability he k (J.axis k) (J.inj k) (J.ne k)
      ξ η hu.1 hu.2 hk.1 hρ n)
    apply mul_le_mul_of_nonneg_right _ (filterSquare_bounds (projMass_nonneg e _)).1
    refine measureReal_mono ?_
    rintro z ⟨l,i,hl⟩
    obtain rfl := distinguished_unique hk hl.2.2.2.1
    exact hl.2.2.2.2.1
  · have hn : {z | ∃ k i, selected e J ρ n k i ξ η z} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z ⟨_,_,hz⟩ => hu ⟨hz.1,hz.2.1⟩
    rw [hn,measureReal_empty,zero_mul]
    unfold planeLoss
    positivity

end HighDimPolya.Quantitative
end
end
