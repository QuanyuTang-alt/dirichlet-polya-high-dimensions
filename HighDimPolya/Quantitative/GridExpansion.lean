/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.SliceBlock
public import HighDimPolya.Quantitative.GridMajorant
import Mathlib.Tactic

/-! # Weak expansion over pairs of cutoff labels -/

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

def gridPair16 (p : Slice16 d L) : GridIndex16 d L × GridIndex16 d L :=
  (⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1⟩,⟨p.1,p.2.1,p.2.2.1,p.2.2.2.2⟩)

theorem gridPair16_injective : Function.Injective (gridPair16 (d := d) (L := L)) := by
  rintro ⟨n,k,a,s,t⟩ ⟨m,l,b,u,v⟩ h
  obtain rfl : n = m := congrArg (fun x => x.1.1) h
  simp [gridPair16] at h
  obtain ⟨⟨rfl,rfl,rfl⟩,_,_,rfl⟩ := h
  rfl

def gridR16 (z : Draw d) (i j : GridIndex16 d L) : H →L[ℂ] H :=
  Function.extend gridPair16 (sliceBlock16 T J hs hf z) (fun _ => 0) (i,j)

theorem gridR16_pair (z : Draw d) (p : Slice16 d L) :
    gridR16 T J hs hf z (gridPair16 p).1 (gridPair16 p).2 = sliceBlock16 T J hs hf z p :=
  gridPair16_injective.extend_apply _ _ p

theorem gridR16_zero (z : Draw d) {i j : GridIndex16 d L} (h : (i,j) ∉ range gridPair16) :
    gridR16 T J hs hf z i j = 0 :=
  Function.extend_apply' _ _ (i,j) h

theorem gridR16_cut (hw : 0 < width d) (z : Draw d) (i j : GridIndex16 d L) (u v : H) :
    ⟪gridCutoff16 e J i u,gridR16 T J hs hf z i j (gridCutoff16 e J j v)⟫_ℂ =
    ⟪u,gridR16 T J hs hf z i j v⟫_ℂ := by
  by_cases h : (i,j) ∈ range gridPair16
  · obtain ⟨p,hp⟩ := h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
    have he := gridR16_pair T J hs hf z p
    simp only [gridPair16] at he
    rw [he,sliceBlock16_inner,sliceBlock16_inner]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    exact sliceKernel16_cut T J hs hf z hw p.1 p.2 k l _ _
  simp [gridR16_zero T J hs hf z h]

theorem gridR16_hasSum (hL : 0 < L) (he : Function.Injective e) (hw : 0 < width d) :
    ∀ᵐ z ∂drawLaw d, ∀ (u v : H),
      HasSum (fun p : GridIndex16 d L × GridIndex16 d L =>
        ⟪gridR16 T J hs hf z p.1 p.2 (gridCutoff16 e J p.2 v),gridCutoff16 e J p.1 u⟫_ℂ)
        ⟪remainder16 e (width d) hs hf v,u⟫_ℂ := by
  filter_upwards [sliceBlock16_hasSum_left T J hs hf hL he hw] with z hz
  intro u v
  refine (gridPair16_injective.hasSum_iff (by
    rintro ⟨i,j⟩ h
    simp [gridR16_zero T J hs hf z h])).mp ?_
  refine (hz u v).congr_fun fun p => ?_
  simp only [Function.comp_apply]
  rw [← inner_conj_symm,gridR16_cut T J hs hf hw,inner_conj_symm,gridR16_pair]


lemma tendsto_product_self16 {ι : Type*} :
    Tendsto (fun s : Finset ι => s ×ˢ s) atTop atTop := by
  refine tendsto_atTop.mpr fun t => ?_
  filter_upwards [eventually_ge_atTop (t.image Prod.fst ∪ t.image Prod.snd)] with s hs'
  intro p hp
  exact Finset.mem_product.mpr ⟨hs' (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)),
    hs' (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))⟩

theorem gridR16_tendsto (hL : 0 < L) (he : Function.Injective e) (hw : 0 < width d) :
    ∀ᵐ z ∂drawLaw d, ∀ u v : H,
      Tendsto (fun s : Finset (GridIndex16 d L) =>
        ∑ i ∈ s, ∑ j ∈ s,
          ⟪gridR16 T J hs hf z i j (gridCutoff16 e J j v),gridCutoff16 e J i u⟫_ℂ)
        atTop (𝓝 ⟪remainder16 e (width d) hs hf v,u⟫_ℂ) := by
  filter_upwards [gridR16_hasSum T J hs hf hL he hw] with z hz
  intro u v
  have h := hz u v
  let f (p : GridIndex16 d L × GridIndex16 d L) :=
    ⟪gridR16 T J hs hf z p.1 p.2 (gridCutoff16 e J p.2 v),gridCutoff16 e J p.1 u⟫_ℂ
  have hh : Tendsto (fun s : Finset _ => ∑ p ∈ s, f p) atTop
      (𝓝 ⟪remainder16 e (width d) hs hf v,u⟫_ℂ) := h
  exact (hh.comp tendsto_product_self16).congr fun s => Finset.sum_product s s f

end HighDimPolya.Quantitative
end
end
