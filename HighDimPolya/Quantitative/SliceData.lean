/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.SliceGram
import Mathlib.Tactic

/-! # The localized operators are fixed by countably many rounding data -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {e : Fin L → Fin d}


open scoped InnerProductSpace ComplexConjugate Topology
open ContinuousLinearMap
variable {Ω : Set (Ambient d)}
variable (T : KernelFamily16 e Ω) (J : PlaneList L)
  (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
local notation "H" => RestrictedRows16 (retainedRow16 e)

abbrev RoundedData16 (d n : ℕ) := Fin (n+1) → Option (Fin d) → Fin 6 → ℕ

def roundedData16 (n : ℕ) (z : Draw d) : RoundedData16 d n :=
  fun k j l => ⌊(dyadicStep (width d) k.val)⁻¹ * z j l⌋₊

lemma roundedData16_measurable (d n : ℕ) : Measurable (roundedData16 (d := d) n) := by
  unfold roundedData16
  fun_prop

theorem roundedData16_slice {n : ℕ} (e : Fin L → Fin d) (J : PlaneList L)
    {z w : Draw d} (h : roundedData16 n z = roundedData16 n w)
    (p : Piece16 L (gridSize d n)) (ξ η : Ambient d) :
    slice16 e J (width d) n p ξ η z ↔ slice16 e J (width d) n p ξ η w := by
  have hr (m) (hm : m ≤ n) (j) :
      roundedMean (dyadicStep (width d) m) (z j) = roundedMean (dyadicStep (width d) m) (w j) := by
    apply congrArg meanSix
    funext l
    have h' := congrFun (congrFun (congrFun h ⟨m,by omega⟩) j) l
    change ⌊(dyadicStep (width d) m)⁻¹ * z j l⌋₊ =
      ⌊(dyadicStep (width d) m)⁻¹ * w j l⌋₊ at h'
    rw [h']
  have ht (m : ℕ) (hm : m ≤ n) (b : Fin 16) :
      planeSuccess L (dyadicStep (width d) m) z (e p.1) (e (J.axis p.1 b)) ξ η ↔
      planeSuccess L (dyadicStep (width d) m) w (e p.1) (e (J.axis p.1 b)) ξ η := by
    unfold planeSuccess planeSize planeDet planeShift
    simp only [hr m hm]
  refine and_congr ?_ Iff.rfl
  unfold selected chosenPlane
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr ?_ (and_congr (ht _ le_rfl _)
      (forall_congr' fun b => forall_congr' fun _ => not_congr (ht _ le_rfl b)))
  exact forall_congr' fun m => forall_congr' fun hm =>
    forall_congr' fun b => not_congr (ht m (Nat.le_of_lt hm) b)


lemma sliceBlock16_congr {z w : Draw d} (p : Slice16 d L)
    (h : ∀ ξ η, fullSlice16 e J p ξ η z ↔ fullSlice16 e J p ξ η w) :
    sliceBlock16 T J hs hf z p = sliceBlock16 T J hs hf w p := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [sliceBlock16_inner,sliceBlock16_inner]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hm (y) : Measurable (Function.uncurry
      (fun ξ η => sliceEntry16 e J (width d) p.1 p.2 Ω ξ η y i j)) :=
    sliceEntry16_measurable e J _ _ _ hs hf _ _ measurable_const measurable_fst measurable_snd
  rw [IntegralKernel16.form _ (hm z),IntegralKernel16.form _ (hm w)]
  have heq : (fun ξ η => sliceEntry16 e J (width d) p.1 p.2 Ω ξ η z i j) =
      (fun ξ η => sliceEntry16 e J (width d) p.1 p.2 Ω ξ η w i j) := by
    funext ξ η
    simp only [fullSlice_entry,h]
  rw [heq]

theorem sliceBlock16_resample (p : Slice16 d L) (i : GridDraw d (gridSize d p.1)) :
    ∀ᵐ z ∂drawLaw d,
      sliceBlock16 T J hs hf (resample (frameCoordinates e) (i,z)) p =
        sliceBlock16 T J hs hf (coarseDraw i) p := by
  filter_upwards [slice16_conditioning e J i] with z hz
  exact sliceBlock16_congr T J hs hf p (hz p.2)


theorem roundedData16_transfer {Y : Type*} [MeasurableSpace Y] {X : Type*} {n : ℕ}
    (q : Draw d → RoundedData16 d n) (hq : Measurable q)
    (r : Draw d → X) (hr : ∀ z w, q z = q w → r z = r w)
    (f : X → Draw d → Y) (h : ∀ z, Measurable (f (r z))) :
    Measurable fun z => f (r z) z := by
  let g (v : Draw d × RoundedData16 d n) := f (r (Function.invFun q v.2)) v.1
  have hg : Measurable g :=
    measurable_from_prod_countable_left (f := g) fun y => h (Function.invFun q y)
  have heq : (fun z => f (r z) z) = g ∘ (fun z => (z,q z)) := by
    funext z
    exact congrArg (fun y => f y z) (hr _ _ (Function.invFun_eq ⟨z,rfl⟩).symm)
  rw [heq]
  exact hg.comp (measurable_id.prodMk hq)

theorem sliceBlock16_measurable {Y : Type*} [MeasurableSpace Y]
    (p : Slice16 d L) (f : (H →L[ℂ] H) → Draw d → Y)
    (h : ∀ z, Measurable (f (sliceBlock16 T J hs hf z p))) :
    Measurable fun z => f (sliceBlock16 T J hs hf z p) z := by
  refine roundedData16_transfer _ (roundedData16_measurable d p.1)
    (fun z => sliceBlock16 T J hs hf z p) ?_ f h
  exact fun _ _ hq => sliceBlock16_congr T J hs hf p (roundedData16_slice e J hq p.2)

end HighDimPolya.Quantitative
end
end
