/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.LinearContinuation
public import HighDimPolya.Quantitative.RestrictedTrace
public import HighDimPolya.Quantitative.GridCosts
import Mathlib.Tactic

/-! # Identification and continuation of the diagonal window terms -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate Topology NNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false



section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S B : H →L[ℂ] H} {r s a δ γ κ : ℝ}

theorem TraceProbe16.vertical (hs : TraceBudget16 S s) (hb : TraceBudget16 B r)
    (ha : 0 < a) (hδ : 0 < δ) (hγ : 0 < γ)
    (P : TraceProbe16 (B + δ • S) (r + δ*s))
    (F : ℂ → H →L[ℂ] H) (hc : ContinuousOn F parameterBox)
    (hd : ∀ z ∈ parameterInterior, DifferentiableAt ℂ F z)
    (he : ∀ z ∈ parameterBox, RowSector16 (F z) 1 (γ*z.im) κ) :
    VerticalTraceBound (fun x : ℝ => P.L (rowRes16 (F x) S B a δ)) ((r + δ*s)*γ⁻¹) := by
  let f := fun V => P.L (rowRes16 V S B a δ)
  have h (z : ℂ) (hz : z ∈ parameterBox) : DifferentiableAt ℂ f (F z) := by
    have hm := (he z hz).mem hs.pos.isSelfAdjoint hb.pos ha hδ hs.compact hb.compact
    rw [one_mul] at hm
    exact P.L.differentiableAt.comp _ (rowRes16_differentiableAt hm)
  refine ⟨1,zero_lt_one,le_rfl,fun z => f (F z),fun _ _ => rfl,?_,?_,?_⟩
  · exact fun z hz => (h z hz).continuousAt.comp_continuousWithinAt (hc z hz)
  · intro z hz
    exact (h z ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩).comp _ (hd z hz)
  intro z hz
  have hp : 0 < z.im := hz.2.1
  have hm := (he z ⟨hz.1,Ioc_subset_Icc_self hz.2⟩).norm hs.pos.isSelfAdjoint hb.pos
    ha hδ hs.compact hb.compact (mul_pos hγ hp)
  rw [one_mul] at hm
  have hn := add_nonneg hb.nonneg (mul_nonneg hδ.le hs.nonneg)
  refine (mul_le_mul_of_nonneg_left ((P.bound _).trans
    (mul_le_mul_of_nonneg_left hm hn)) (pow_nonneg hp.le 3)).trans ?_
  rw [one_pow,one_mul]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right
    (pow_le_one₀ hp.le (show z.im ≤ 1 from hz.2.2) (n := 2)) hn]

end General

variable {d L : ℕ} {e : Fin L → Fin d} {Ω : Set (Ambient d)}
  [IsFiniteMeasure (volume.restrict Ω)] {δ t y : ℝ}

local notation "E" => PhysicalShiftBlockSpace (retainedRow16 e)

namespace GridInstance16
variable (G : GridInstance16 e Ω)

def rBudget (i : AllRows16 d L) := (extendedTraceNorm (G.B i)).toReal
def sBudget (i : AllRows16 d L) :=
  (extendedTraceNorm (restrictedSRow16 G.P.pos e Ω i)).toReal

abbrev GridProbes (δ : ℝ) := ∀ i : AllRows16 d L,
    TraceProbe16 (G.B i + δ • restrictedSRow16 G.P.pos e Ω i) (G.rBudget i + δ*G.sBudget i)

theorem budgetB (i : AllRows16 d L) : TraceBudget16 (G.B i) (G.rBudget i) :=
  TraceBudget16.of_trace (G.hB.positive i) (G.hB.finite i)

theorem budgetS (i : AllRows16 d L) :
    TraceBudget16 (restrictedSRow16 G.P.pos e Ω i) (G.sBudget i) :=
  restrictedSRow16_trace G.P.pos e G.P.hs G.P.hf i

theorem exists_gridProbes (hδ : 0 < δ) : Nonempty (G.GridProbes δ) :=
  ⟨fun i => Classical.choice (((G.budgetB i).add ((G.budgetS i).smul hδ.le)).exists_probe)⟩

end GridInstance16


lemma updatedBlock16_mem {j : Option (Fin d)} {m : ℕ} [NeZero m]
    (b : GridBlock m) (neg : Bool) {z : Draw d} (hz : ∀ a, ∀ l, z a l ∈ Icc 0 1)
    {v : UniformBlock} (hv : ∀ l, v l ∈ Icc 0 1) :
    ∀ a l, Function.update z j (sampleBlock (b,orientedBlock neg v)) a l ∈ Icc 0 1 := by
  intro a l
  by_cases h : a = j
  · subst a
    rw [Function.update_self]
    have ho : orientedUnit neg (v l) ∈ Icc 0 1 := by
      cases neg
      · exact hv l
      · exact ⟨sub_nonneg.mpr (hv l).2,sub_le_self _ (hv l).1⟩
    have h : ((b l).val:ℝ) + 1 ≤ m := by exact_mod_cast (b l).isLt
    change (((b l).val:ℝ)+orientedUnit neg (v l)) / m ∈ Icc 0 1
    exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) ho.1) (by positivity),
      (div_le_one (Nat.cast_pos.mpr (NeZero.pos m) : (0:ℝ) < m)).mpr (by linarith [ho.2])⟩
  rw [Function.update_of_ne h]
  exact hz a l

namespace GridInstance16

variable (G : GridInstance16 e Ω)
  (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
  (hy : y ∈ levelRange d) (he : Function.Injective e)
  (Q : G.GridProbes δ)

def rowWindow16 (i : AllRows16 d L) (z : Draw d) : ℝ := by
  classical
  exact if hz : ∀ j k, z j k ∈ Icc 0 1 then
    -((Q i).L (rowRes16 (boundedMultiplier _
      ((gridDraw16 hd ht hy he hz).restrictedSymbol (retainedRow16 e) i))
      (restrictedSRow16 G.P.pos e Ω i) (G.B i) (width d) δ)).im else 0

theorem rowWindow16_cell (hδ : 0 < δ) (hL : 0 < L) {i : AllRows16 d L}
    {z : Draw d} (hz : ∀ j k, z j k ∈ Icc 0 1)
    {j : Option (Fin d)} {neg : Bool} {m : ℕ} [NeZero m] {b : GridBlock m}
    {P : RowLine16 e false i} (hs : P.Strong) (hf : P.Fits j neg z b) :
    ∃ F : ℝ → ℂ,
      VerticalTraceBound F ((G.rBudget i + δ*G.sBudget i)*(singleRate16 d L i)⁻¹) ∧
      ∀ᵐ v ∂blockLaw, G.rowWindow16 hd ht hy he Q i
        (Function.update z j (sampleBlock (b,orientedBlock neg v))) = -(F (meanSix v)).im := by
  let μ := (angularFrequencyMeasure d).restrict (retainedRow16 e i)
  obtain ⟨V,hV,hq⟩ := P.continued16_path hd ht hy he
  let U := fun x => boundedMultiplier μ (V x)
  have ho : IsOpen directionBox16 := isOpen_Ioo.reProdIm isOpen_Ioo
  have hc : ContinuousOn U parameterBox :=
    (boundedMultiplierComplexMap μ).continuous.comp_continuousOn
      (hV.continuousOn.mono parameterBox_subset)
  have hdif (x : ℂ) (hx : x ∈ parameterInterior) : DifferentiableAt ℂ U x :=
    (boundedMultiplierComplexMap μ).differentiableAt.comp x
      (hV.differentiableAt (ho.mem_nhds (parameterBox_subset
        (show x ∈ parameterBox from ⟨Ioo_subset_Icc_self hx.1,Ioo_subset_Icc_self hx.2⟩))))
  have hγ := singleRate16_pos G.P.pos hL i
  have hsec (x : ℂ) (hx : x ∈ parameterBox) :
      RowSector16 (U x) 1 (singleRate16 d L i*x.im) pairKappa16 := by
    apply RowSector16.multiplier _ _ (by norm_num) (mul_nonneg hγ.le hx.2.1) pairKappa16_pos
    filter_upwards [hq x hx,ae_restrict_mem (retainedRow16_open e i).measurableSet] with ξ hv hξ
    rw [hv]
    exact P.continued16_sector hs hd ht hy he hx hξ
  refine ⟨_,TraceProbe16.vertical (G.budgetS i) (G.budgetB i) G.P.hρ hδ hγ (Q i)
    U hc hdif hsec,?_⟩
  filter_upwards [ae_block_mem] with v hv
  have hw := updatedBlock16_mem (j := j) b neg hz hv
  have hv' : (meanSix v:ℂ) ∈ parameterBox := parameterBox_real (meanSix_mem hv)
  have heq : (gridDraw16 hd ht hy he hw).restrictedSymbol (retainedRow16 e) i = V (meanSix v) := by
    apply Lp.ext
    filter_upwards [(gridDraw16 hd ht hy he hw).restrictedSymbol_coe (retainedRow16 e) i,
      hq _ hv'] with ξ hs' hq'
    rw [hs',hq',P.continued16_real,gridDraw16,rotationData16_quotient]
    let w := Function.update z j (sampleBlock (b,orientedBlock neg v))
    change ((rowSymbol16 e false i t (randomShift e w) (innerParameter w) ξ / _ : ℝ):ℂ) = _
    rw [show randomShift e w = _ from (hf v).1,show innerParameter w = _ from (hf v).2]
    rfl
  rw [rowWindow16,dite_eq_left hw,heq]

end GridInstance16

end HighDimPolya.Quantitative
end
end
