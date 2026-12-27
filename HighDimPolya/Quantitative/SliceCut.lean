/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.RemainderForm
public import HighDimPolya.Quantitative.SquareCommutator
import Mathlib.Tactic

/-! # Exact localization by the selected pair of smooth cutoffs -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {e : Fin L → Fin d}


open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

variable {Ω : Set (Ambient d)}
variable (T : KernelFamily16 e Ω) (J : PlaneList L)
  (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (z : Draw d)

lemma firstRow16_mem (d : ℕ) (i : Fin L) : firstRow16 d i ∈ headRows16 d L :=
  Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

lemma firstRow16_inj (d L : ℕ) : Function.Injective (firstRow16 d (L := L)) := by
  intro i j h
  exact Fin.ext (congrArg (@Fin.val (L+2*d)) (Option.some.inj h))

theorem sliceKernel16_cut (hw : 0 < width d) (n : ℕ) {m : ℕ} (p : Piece16 L m) (i j : Fin L)
    (u : Lp ℂ 2 (rowMeasure16 e i)) (v : Lp ℂ 2 (rowMeasure16 e j)) :
    let h := dyadicStep (width d) n
    let a := J.axis p.1 p.2.1
    let U := squareRow16 e p.1 a h p.2.2.1 (firstRow16 d i)
    let V := squareRow16 e p.1 a h p.2.2.2 (firstRow16 d j)
    let M := (sliceKernel16 T J (width d) n p hs hf z i j).op
    ⟪U u,M (V v)⟫_ℂ = ⟪u,M v⟫_ℂ := by
  intro h a U V M
  let K := sliceKernel16 T J (width d) n p hs hf z i j
  have hm : Measurable (Function.uncurry
      (fun ξ η => sliceEntry16 e J (width d) n p Ω ξ η z i j)) :=
    sliceEntry16_measurable e J _ _ _ hs hf _ _ measurable_const measurable_fst measurable_snd
  unfold M
  rw [K.form hm,K.form hm]
  have hu := restrictMask16_coe (retainedRow16_open e (firstRow16 d i)).measurableSet
    (squareMask16 e p.1 a h p.2.2.1) u
  have hv := restrictMask16_coe (retainedRow16_open e (firstRow16 d j)).measurableSet
    (squareMask16 e p.1 a h p.2.2.2) v
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu,
    Measure.quasiMeasurePreserving_snd.ae hv] with r h₁ h₂
  simp only [U,V,squareRow16,ite_eq_left (firstRow16_mem _ _),kernelForm16,h₁,h₂,
    squareMask16_weight,map_mul,Complex.conj_ofReal]
  have hh : 0 < dyadicStep (width d) n := by unfold dyadicStep; positivity
  have hk := sliceEntry16_cut e J hh p Ω r.1 r.2 z i j
  unfold a h
  convert congrArg (fun w => conj (u r.1) * (w * v r.2)) hk using 1
  ring

end HighDimPolya.Quantitative
end
end
