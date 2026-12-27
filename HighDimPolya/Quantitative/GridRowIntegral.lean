/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.GridBound
public import HighDimPolya.Quantitative.SectorResolvent

/-! # Integrability of the real-parameter row resolvents -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set ContinuousLinearMap Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

variable {d L : ℕ} {e : Fin L → Fin d} {Ω : Set (Ambient d)} {δ t y : ℝ}

def drawBox16 (d : ℕ) : Set (Draw d) := {z | ∀ j k, z j k ∈ Icc 0 1}

lemma drawBox16_compact (d : ℕ) : IsCompact (drawBox16 d) := by
  have he : drawBox16 d = Icc (0:Draw d) 1 := by
    ext z
    exact ⟨fun h => ⟨fun j k => (h j k).1,fun j k => (h j k).2⟩,
      fun h j k => ⟨h.1 j k,h.2 j k⟩⟩
  rw [he]
  exact isCompact_Icc

theorem draw_multiplier16_continuous (μ : Measure (Ambient d))
    (A : Draw d → Lp ℂ ⊤ μ) (f : Draw d → Ambient d → ℂ)
    (hf : Continuous (Function.uncurry f))
    (he : ∀ z ∈ drawBox16 d, (A z : Ambient d → ℂ) =ᵐ[μ] f z)
    {s : Set (Ambient d)} (hs : IsCompact s) (hz : ∀ z, ∀ ξ ∉ s, f z ξ = 0) :
    ContinuousOn (fun z => boundedMultiplier μ (A z)) (drawBox16 d) := by
  have hu := ((drawBox16_compact d).prod hs).uniformContinuousOn_of_continuous hf.continuousOn
  intro z hzbox
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨r,hr,hr'⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/2) (half_pos hε)
  refine ⟨r,hr,?_⟩
  intro w hw hwz
  rw [dist_eq_norm,← boundedMultiplierComplexMap_apply,← boundedMultiplierComplexMap_apply,
    ← map_sub,boundedMultiplierComplexMap_apply]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply boundedMultiplier_norm_le _ _ (half_pos hε).le
  filter_upwards [Lp.coeFn_sub (A w) (A z),he z hzbox,he w hw] with ξ h₁ h₂ h₃
  rw [h₁,Pi.sub_apply,h₂,h₃,← dist_eq_norm]
  by_cases hξ : ξ ∈ s
  · exact (hr' (w,ξ) ⟨hw,hξ⟩ (z,ξ) ⟨hzbox,hξ⟩
      (by simpa [Prod.dist_eq] using hwz)).le
  · rw [hz w ξ hξ,hz z ξ hξ,dist_self]
    exact (half_pos hε).le

def gridRowValue16 (e : Fin L → Fin d) (i : AllRows16 d L) (t y : ℝ)
    (z : Draw d) (ξ : Ambient d) : ℂ :=
  Complex.ofReal (rowSymbol16 e false i t (randomShift e z) (innerParameter z) ξ /
    (y * envelope16 (coordinateAverage16 e) ξ))

lemma gridRowValue16_continuous (hd : trialStart ≤ d) (hy : y ∈ levelRange d)
    (e : Fin L → Fin d) (i : AllRows16 d L) (t : ℝ) :
    Continuous (Function.uncurry (gridRowValue16 e i t y)) := by
  have he : Continuous fun z : Draw d × Ambient d =>
      (innerParameter z.1, randomShift e z.1,z.2) :=
    ((innerParameter_continuous d).comp continuous_fst).prodMk
      (((randomShift_continuous e).comp continuous_fst).prodMk continuous_snd)
  have hp : Continuous fun z : Draw d × Ambient d => rotationRow16 e false i z.2 :=
    (rotationRow16_continuous e false i).comp continuous_snd
  have hq := (trialSymbol_joint_smooth d t).continuous.comp he
  have hE := continuous_envelope16 (continuous_coordinateAverage16 e)
  have hy' : 0 < y := lt_of_lt_of_le (one_div_pos.mpr (by linarith [(trialLarge hd).2.1])) hy.1
  exact Complex.continuous_ofReal.comp ((hp.mul hq).div
    (continuous_const.mul (hE.comp continuous_snd))
      (fun z => (mul_pos hy' (envelope16_pos (trialLarge_pos hd) _ z.2)).ne'))

lemma gridRowValue16_outside (hd : 0 < d) (e : Fin L → Fin d)
    (i : AllRows16 d L) (t y : ℝ) (z : Draw d) (ξ : Ambient d)
    (hξ : ξ ∉ Metric.closedBall (0 : Ambient d) (Real.sqrt (2*d))) :
    gridRowValue16 e i t y z ξ = 0 := by
  have h : Real.sqrt (2*d) < ‖ξ‖ := by
    simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hξ
  have ht := (Real.sqrt_lt (by positivity : (0:ℝ) ≤ 2*d) (norm_nonneg ξ)).mp h
  rw [gridRowValue16,rowSymbol16,trialSymbol,
    trialZeta_zero ((le_div_iff₀ (by positivity : (0:ℝ) < d)).mpr ht.le)]
  simp

variable (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d)) (hy : y ∈ levelRange d)
    (he : Function.Injective e)

def gridRowSymbol16 (i : AllRows16 d L) (z : Draw d) :
    Lp ℂ ⊤ ((angularFrequencyMeasure d).restrict (retainedRow16 e i)) := by
  classical
  exact if hz : ∀ j k, z j k ∈ Icc 0 1 then
    (gridDraw16 hd ht hy he hz).restrictedSymbol (retainedRow16 e) i else 0

lemma gridRowSymbol16_coe (i : AllRows16 d L) {z : Draw d} (hz : z ∈ drawBox16 d) :
    (gridRowSymbol16 hd ht hy he i z : Ambient d → ℂ)
      =ᵐ[(angularFrequencyMeasure d).restrict (retainedRow16 e i)] gridRowValue16 e i t y z := by
  rw [gridRowSymbol16,dite_eq_left (show ∀ j k, z j k ∈ Icc 0 1 from hz)]
  filter_upwards [(gridDraw16 hd ht hy he hz).restrictedSymbol_coe (retainedRow16 e) i] with ξ h
  rw [h,gridDraw16,rotationData16_quotient]
  rfl

lemma gridRowMultiplier16_continuous (i : AllRows16 d L) :
    ContinuousOn (fun z => boundedMultiplier _ (gridRowSymbol16 hd ht hy he i z)) (drawBox16 d) :=
  draw_multiplier16_continuous _ _ _ (gridRowValue16_continuous hd hy e i t)
    (fun _ hz => gridRowSymbol16_coe hd ht hy he i hz) (isCompact_closedBall _ _)
    (gridRowValue16_outside (trialLarge_pos hd) e i t y)

namespace GridInstance16

variable [IsFiniteMeasure (volume.restrict Ω)] (G : GridInstance16 e Ω)
local notation "E" => PhysicalShiftBlockSpace (retainedRow16 e)

lemma gridRow_resolvent16_mem (T : RotationData16 d (AllRows16 d L)) (hδ : 0 < δ)
    (i : AllRows16 d L) :
    pencilPole16 (width d) δ ∈ resolventSet ℂ
      (rowPencil16 (boundedMultiplier _ (T.restrictedSymbol (retainedRow16 e) i))
        (restrictedSRow16 G.P.pos e Ω i) (G.B i) (width d)) := by
  have hs := restrictedSRow16_trace G.P.pos e G.P.hs G.P.hf i
  have hb := TraceBudget16.of_trace (G.hB.positive i) (G.hB.finite i)
  have hq : RowSector16 (boundedMultiplier _ (T.restrictedSymbol (retainedRow16 e) i)) 1 0 1 := by
    apply RowSector16.multiplier _ _ (by norm_num) le_rfl zero_lt_one
    filter_upwards [T.restrictedSymbol_coe (retainedRow16 e) i] with ξ hξ
    simp only [hξ,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.ofReal_re,Complex.ofReal_im,
      one_mul,zero_mul,mul_zero,le_refl,and_true]
    rw [sq]
    exact mul_le_of_le_one_right (T.quotient_nonneg i ξ) ((le_abs_self _).trans (T.quotient_bound i ξ))
  simpa only [one_mul] using
    hq.mem hs.pos.isSelfAdjoint hb.pos G.P.hρ hδ hs.compact hb.compact

theorem gridRow_integrable16 (G : GridInstance16 e Ω)
    (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d)) (hy : y ∈ levelRange d)
    (he : Function.Injective e) (hδ : 0 < δ) (i : AllRows16 d L)
    (Q : (E i →L[ℂ] E i) →L[ℂ] ℂ) :
    Integrable (fun z : Draw d => if hz : ∀ j k, z j k ∈ Icc 0 1 then
      -(Q (rowRes16 (boundedMultiplier _
        ((gridDraw16 hd ht hy he hz).restrictedSymbol (retainedRow16 e) i))
        (restrictedSRow16 G.P.pos e Ω i) (G.B i) (width d) δ)).im else 0) (drawLaw d) := by
  let F (z : Draw d) := boundedMultiplier _ (gridRowSymbol16 hd ht hy he i z)
  let R := fun U => rowRes16 U (restrictedSRow16 G.P.pos e Ω i) (G.B i) (width d) δ
  have hc : ContinuousOn (R ∘ F) (drawBox16 d) := by
    intro z hz
    have hm : pencilPole16 (width d) δ ∈ resolventSet ℂ
        (rowPencil16 (F z) (restrictedSRow16 G.P.pos e Ω i) (G.B i) (width d)) := by
      unfold F
      rw [gridRowSymbol16,dite_eq_left (show ∀ j k, z j k ∈ Icc 0 1 from hz)]
      exact G.gridRow_resolvent16_mem _ hδ i
    exact (rowRes16_differentiableAt hm).continuousAt.comp_continuousWithinAt
      (gridRowMultiplier16_continuous hd ht hy he i z hz)
  have hi : IntegrableOn (fun z => -(Q ((R ∘ F) z)).im) (drawBox16 d) (drawLaw d) :=
    (Complex.continuous_im.comp_continuousOn
      (Q.continuous.comp_continuousOn hc)).neg.integrableOn_compact (drawBox16_compact d)
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ z ∂drawLaw d, z ∈ drawBox16 d
    from ae_draw_mem d)] at hi
  apply hi.congr
  filter_upwards [ae_draw_mem d] with z hz
  simp only [Function.comp_apply,F,gridRowSymbol16,dite_eq_left hz,R]

end GridInstance16
end HighDimPolya.Quantitative
end
end
