/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Frame.Mask
import Mathlib.Tactic

/-! # Regular windows and cut derivatives -/

/-! ## Tree Window -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {d K : ℕ}

namespace FlatCutTree
variable (T : FlatCutTree d)
def outputWindow (i : T.Leaf) : QuantumWindow d where
  val := SourceCellMask.outputWeight T i
  meas := T.fromOne.program.evaluate.sideWeight_measurable false (T.fromOne.leaves i)
  bound := T.fromOne.program.evaluate.sideWeight_bound false (T.fromOne.leaves i)
def overlapWindow (i : T.Node) : QuantumWindow d where
  val := SourceCellMask.overlapWeight T i
  meas := T.fromOne.program.evaluate.sideWeight_measurable true (T.runInput .initial () i)
  bound := T.fromOne.program.evaluate.sideWeight_bound true (T.runInput .initial () i)
end FlatCutTree

namespace QuantumFrame
variable (F : QuantumFrame d K) (Ω : Set (Ambient d)) [IsFiniteMeasure (volume.restrict Ω)]
  (T : FlatCutTree d) (G : QuantumParameterFamily d (Ambient d × ℝ))

theorem signed_eq {a : ℝ} (ha : 0<a) :
    F.signed Ω T G a =
      (∑ i : T.Leaf,F.average Ω G (T.outputWindow i) a) -
        ∑ j : T.Node,F.average Ω G (T.overlapWindow j) a := by
  have he (p : Ambient d × ℝ) :
      T.signedRelative Ω F.R F.radius_ne F.e (G.sym p) a =
        (∑ i : T.Leaf,F.relative Ω G (T.outputWindow i) a p) -
          ∑ j : T.Node,F.relative Ω G (T.overlapWindow j) a p := by
    simp only [FlatCutTree.signedRelative]
    rw [← T.fromOne_output_sum]
    simp_rw [FlatPartitionSystem.sideRelative_mask]
    rfl
  have h1 := fun (i : T.Leaf) (_ : i∈Finset.univ) => F.relative_integrable Ω G (T.outputWindow i) ha
  have h2 := fun (i : T.Node) (_ : i∈Finset.univ) => F.relative_integrable Ω G (T.overlapWindow i) ha
  unfold signed
  simp_rw [he]
  rw [integral_sub (integrable_finsetSum _ h1) (integrable_finsetSum _ h2),
    integral_finsetSum _ h1,integral_finsetSum _ h2]
  rfl

end QuantumFrame
end HighDimPolya

end
end

/-! ## Primary Cut Regularity -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {d : ℕ} {ρ : ℝ} {hρ : 0<ρ}

def coordinateCut (hρ : 0<ρ) (a : FlatPathCut d) := ∃ i,primaryCutOn ρ hρ i a

lemma coordinateCut.changeHigh {a : FlatPathCut d} (ha : coordinateCut hρ a) (side : Bool) :
    coordinateCut hρ {a with high := side} := by
  obtain ⟨i,σ,k,u,b,hσ,rfl⟩ := ha
  exact ⟨i,σ,k,u,side,hσ,rfl⟩

def FlatCutTree.coordinateCuts (hρ : 0<ρ) : FlatCutTree d → Prop
  | .leaf => True
  | .branch a T U => coordinateCut hρ a ∧ T.coordinateCuts hρ ∧ U.coordinateCuts hρ

theorem primaryRayBandsTree_coordinateCuts (i : Fin d) {σ : ℝ} (hσ : σ=1 ∨ σ=-1)
    (hρ : 0<ρ) (start count : ℕ) :
    (primaryRayBandsTree i σ ρ hρ start count).coordinateCuts hρ := by
  induction count generalizing start with
  | zero => trivial
  | succ n ih =>
    exact ⟨⟨i,primaryCutOn_treeCut i σ ρ hρ hσ _ _ _⟩,
      ⟨⟨i,primaryCutOn_treeCut i σ ρ hρ hσ _ _ _⟩,ih (start+1),trivial⟩,trivial⟩

theorem primaryRayEntryTree_coordinateCuts (i : Fin d) {σ : ℝ} (hσ : σ=1 ∨ σ=-1)
    (hρ : 0<ρ) (count : ℕ) {T : FlatCutTree d} (ht : T.coordinateCuts hρ) :
    (primaryRayEntryTree i σ ρ hρ count T).coordinateCuts hρ :=
  ⟨⟨i,primaryCutOn_treeCut i σ ρ hρ hσ _ _ _⟩,⟨⟨i,primaryCutOn_treeCut i σ ρ hρ hσ _ _ _⟩,
    primaryRayBandsTree_coordinateCuts i hσ hρ _ _,trivial⟩,ht⟩

theorem primaryGlobalFlatTree_coordinateCuts (coords : List (Fin d)) (count : ℕ) (hρ : 0<ρ) :
    (primaryGlobalFlatTree coords count ρ hρ).coordinateCuts hρ := by
  induction coords with
  | nil => trivial
  | cons i coords ih =>
    exact primaryRayEntryTree_coordinateCuts i (Or.inl rfl) hρ count
      (primaryRayEntryTree_coordinateCuts i (Or.inr rfl) hρ count ih)

namespace FlatCutTree

def inputCuts (T : FlatCutTree d) (i : T.Node) :=
  T.nodeCuts i ++ [{T.nodeCut i with high := true},{T.nodeCut i with high := false}]

theorem inputCuts_value (T : FlatCutTree d) (i : T.Node) (ξ : Ambient d) :
    T.fromOne.program.evaluate.input ξ (T.runInput .initial () i)=
      ((T.inputCuts i).map (fun a => a.factor ξ)).prod := by
  simpa only [fromOne,FlatSplitProgram.evaluate,FlatPartitionSystem.initial,inputCuts,List.map_append,
    List.prod_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,FlatPathCut.factor,
    Bool.false_eq_true,ite_true,ite_false,one_mul,mul_one,mul_assoc] using T.runInput_weight .initial () i ξ

variable {T : FlatCutTree d} (hT : T.coordinateCuts hρ)
include hT

theorem coordinateCuts_output (j : T.Leaf) (a : FlatPathCut d) (ha : a∈T.leafCuts j) :
    coordinateCut hρ a := by
  induction T with
  | leaf => simp [leafCuts] at ha
  | branch b T U ihT ihU =>
    rw [coordinateCuts] at hT
    rcases j with j|j
    · rcases List.mem_cons.mp ha with rfl|h
      · exact hT.1.changeHigh _
      · exact ihT hT.2.1 j h
    · rcases List.mem_cons.mp ha with rfl|h
      · exact hT.1.changeHigh _
      · exact ihU hT.2.2 j h

theorem coordinateCuts_input (j : T.Node) (a : FlatPathCut d) (ha : a∈T.inputCuts j) :
    coordinateCut hρ a := by
  induction T with
  | leaf => exact j.elim
  | branch b T U ihT ihU =>
    rw [coordinateCuts] at hT
    rcases j with j|(j|j)
    · simp only [inputCuts,nodeCuts,nodeCut,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl <;> exact hT.1.changeHigh _
    · rcases List.mem_cons.mp ha with rfl|h
      · exact hT.1.changeHigh _
      · exact ihT hT.2.1 j h
    · rcases List.mem_cons.mp ha with rfl|h
      · exact hT.1.changeHigh _
      · exact ihU hT.2.2 j h
end FlatCutTree
end HighDimPolya

end
end

/-! ## Primary Cut Curve -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {d : ℕ} {ρ : ℝ} {hρ : 0<ρ}

theorem coordinateCut.regular {a : FlatPathCut d} (ha : coordinateCut hρ a) :
    Continuous a.factor ∧ ∀ ξ v : Ambient d,
      UnitCurveBound (fun τ => a.factor (ξ+τ • v)) (flatCutDerivativeBound ρ*‖v‖) := by
  obtain ⟨i,σ,k,u,b,hσ,rfl⟩ := ha
  let c := (3/40+(k:ℝ)+(if u then ρ else -ρ))
  have hc : Continuous (fun ξ : Ambient d => σ*ξ i) :=
    continuous_const.mul (PiLp.continuous_apply 2 _ _)
  constructor
  · cases b
    · exact (contDiff_flatSplitLow c (ρ/8) (n := 1)).continuous.comp hc
    · exact (contDiff_flatSplitHigh c (ρ/8) (n := 1)).continuous.comp hc
  intro ξ v
  have hd : flatCutDerivativeBound ρ*‖σ*v i‖≤flatCutDerivativeBound ρ*‖v‖ := by
    apply mul_le_mul_of_nonneg_left _ (flatCutDerivativeBound_nonneg hρ)
    rcases hσ with rfl|rfl <;> simpa using PiLp.norm_apply_le v i
  have he (τ : ℝ) : σ*(ξ+τ • v) i=σ*ξ i+τ*(σ*v i) := by
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  cases b
  · change UnitCurveBound (fun τ : ℝ => flatSplitLow c (ρ/8) (σ*(ξ+τ • v) i)) _
    simp_rw [he]
    exact (unitCurve_flatSplitLow hρ c _ _).mono hd
  · change UnitCurveBound (fun τ : ℝ => flatSplitHigh c (ρ/8) (σ*(ξ+τ • v) i)) _
    simp_rw [he]
    exact (unitCurve_flatSplitHigh hρ c _ _).mono hd

def coordinateProduct (s : List (FlatPathCut d)) (ξ : Ambient d) :=
  (s.map fun a => a.factor ξ).prod

theorem coordinateProduct_regular (s : List (FlatPathCut d))
    (hs : ∀ a∈s,coordinateCut hρ a) :
    Continuous (coordinateProduct s) ∧ ∀ ξ v : Ambient d,
      UnitCurveBound (fun τ => coordinateProduct s (ξ+τ • v))
        ((s.length:ℝ)*flatCutDerivativeBound ρ*‖v‖) := by
  induction s with
  | nil =>
    simp only [coordinateProduct,List.map_nil,List.prod_nil,List.length_nil,Nat.cast_zero,zero_mul]
    exact ⟨continuous_const,fun _ _ => UnitCurveBound.const 1 (by norm_num)⟩
  | cons a s ih =>
    have ha := (hs a List.mem_cons_self).regular
    have hh := ih (fun b h => hs b (List.mem_cons_of_mem _ h))
    constructor
    · exact ha.1.mul hh.1
    intro ξ v
    apply ((ha.2 ξ v).mul (hh.2 ξ v)).mono
    rw [List.length_cons,Nat.cast_succ]
    exact le_of_eq (by ring)

theorem regular_of_coordinateProduct {b : Ambient d → ℝ} (s : List (FlatPathCut d))
    (hs : ∀ a∈s,coordinateCut hρ a) (hb : ∀ ξ,b ξ=coordinateProduct s ξ)
    {J m : ℕ} (hl : s.length≤2*J+2*m+4) :
    Continuous b ∧ ∀ ξ v : Ambient d,
      UnitCurveBound (fun τ => b (ξ+τ • v)) (primaryPathDerivativeBound J m ρ*‖v‖) := by
  rw [funext hb]
  have hh := coordinateProduct_regular s hs
  refine ⟨hh.1,fun ξ v => (hh.2 ξ v).mono ?_⟩
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (flatCutDerivativeBound_nonneg hρ)
  exact_mod_cast hl

end HighDimPolya

end
end

/-! ## Primary Node Depth -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem primaryRayBandsNodeCode_depth {d : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ)
    (start count : ℕ) (j : (primaryRayBandsTree i σ ρ hρ start count).Node) :
    ((primaryRayBandsTree i σ ρ hρ start count).nodeCuts j).length+2*start+1≤
      2*(primaryRayBandsNodeCode i σ ρ hρ start count j).1 := by
  induction count generalizing start with
  | zero => exact j.elim
  | succ count ih =>
    rcases j with u | ((u | (j | j)) | j)
    · simp [primaryRayBandsTree,FlatCutTree.nodeCuts,primaryRayBandsNodeCode]

    · simp [primaryRayBandsTree,FlatCutTree.nodeCuts,primaryRayBandsNodeCode];
       omega
    · have h := ih (start+1) j
      simp only [primaryRayBandsTree,FlatCutTree.nodeCuts,List.length_cons,primaryRayBandsNodeCode] at h ⊢
      omega
    · exact j.elim
    · exact j.elim

theorem primaryGlobalNodeCode_depth {d : ℕ} (coords : List (Fin d)) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (offset : ℕ)
    (j : (primaryGlobalFlatTree coords count ρ hρ).Node) :
    let p := primaryGlobalNodeCode coords count ρ hρ offset j
    ((primaryGlobalFlatTree coords count ρ hρ).nodeCuts j).length+2*offset≤
      2*p.1.1+2*p.2.1+2 := by
  induction coords generalizing offset with
  | nil => exact j.elim
  | cons i coords ih =>
    rcases j with u | ((u | (j | j)) | (u | ((u | (j | j)) | j)))
    · change 0+2*offset≤2*offset+2*0+2
      omega
    · change 1+2*offset≤2*offset+2*0+2
      omega
    · have h := primaryRayBandsNodeCode_depth i 1 ρ hρ 0 count j
      change ((primaryRayBandsTree i 1 ρ hρ 0 count).nodeCuts j).length+1+1+2*offset≤
        2*offset+2*(primaryRayBandsNodeCode i 1 ρ hρ 0 count j).1+2
      omega
    · exact j.elim
    · change 1+2*offset≤2*offset+2*0+2
      omega
    · change 2+2*offset≤2*offset+2*0+2
      omega
    · have h := primaryRayBandsNodeCode_depth i (-1) ρ hρ 0 count j
      change ((primaryRayBandsTree i (-1) ρ hρ 0 count).nodeCuts j).length+1+1+1+2*offset≤
        2*offset+2*(primaryRayBandsNodeCode i (-1) ρ hρ 0 count j).1+2
      omega
    · exact j.elim
    · have h := ih (offset+1) j
      change ((primaryGlobalFlatTree coords count ρ hρ).nodeCuts j).length+1+1+2*offset≤
        2*(primaryGlobalNodeCode coords count ρ hρ (offset+1) j).1.1+
        2*(primaryGlobalNodeCode coords count ρ hρ (offset+1) j).2.1+2
      dsimp only at h
      omega

theorem primaryGlobalInputCuts_depth {d : ℕ} (coords : List (Fin d)) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (j : (primaryGlobalFlatTree coords count ρ hρ).Node) :
    let p := primaryGlobalNodeCode coords count ρ hρ 0 j
    ((primaryGlobalFlatTree coords count ρ hρ).inputCuts j).length≤2*p.1.1+2*p.2.1+4 := by
  have h := primaryGlobalNodeCode_depth coords count ρ hρ 0 j
  simp only [FlatCutTree.inputCuts,List.length_append,List.length_cons,List.length_nil] at h ⊢
  omega

end HighDimPolya

end
end

/-! ## Primary Regular Window -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {d : ℕ}
structure RegularPrimaryWindow (coords : List (Fin d)) (j m : ℕ) (ρ σ : ℝ) (b : QuantumWindow d) : Prop where
  continuous : Continuous b.val
  curve : ∀ ξ v,UnitCurveBound (fun τ : ℝ => b.val (ξ+τ • v)) (primaryPathDerivativeBound j m ρ*‖v‖)
  shape : ∃ (pre : List (Fin d)) (i : Fin d) (suffix : List (Fin d)),
    coords=pre++i::suffix ∧ j=pre.length ∧
    ∀ ξ,b.val ξ≠0 → (∀ k∈pre,|ξ k|≤1/10) ∧
      (m:ℝ)+1/40≤σ*ξ i ∧ σ*ξ i≤(m:ℝ)+11/10

theorem RegularPrimaryWindow.length {coords : List (Fin d)} {j m : ℕ} {ρ σ : ℝ} {b : QuantumWindow d}
    (h : RegularPrimaryWindow coords j m ρ σ b) : j+1≤coords.length := by
  obtain ⟨pre,i,suffix,rfl,rfl,_⟩ := h.shape
  simp only [List.length_append,List.length_cons]
  omega

variable (coords : List (Fin d)) (count : ℕ) {ρ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200)
local notation "T" => primaryGlobalFlatTree coords count ρ hρ

def PrimaryGlobalLabel.isTail (p : PrimaryGlobalLabel) (count : ℕ) : Prop := p.2.2=true ∧ p.2.1=count

include hρ' in
theorem primaryOutput_regular (i : (T).Leaf) (p : PrimaryGlobalLabel)
    (hi : primaryGlobalLeafCode coords count ρ hρ 0 i=some p) (hnt : ¬p.isTail count) :
    RegularPrimaryWindow coords p.1.1 p.2.1 ρ (primaryLabelSign p.1.2) ((T).outputWindow i) := by
  have hd := primaryGlobalLeafCode_depth coords count ρ hρ 0 i
  rw [hi] at hd
  have hr := regular_of_coordinateProduct (b := ((T).outputWindow i).val)
    ((T).leafCuts i) (FlatCutTree.coordinateCuts_output (primaryGlobalFlatTree_coordinateCuts coords count hρ) i)
    ((T).fromOne_leaf_weight i) (J := p.1.1) (m := p.2.1) (by simpa using hd)
  refine ⟨hr.1,hr.2,?_⟩
  cases hp : p.2.2 with
  | false =>
    obtain ⟨pre,k,suffix,hc,hj,hs⟩ := primaryGlobalBuffer_support coords count ρ hρ i p hi hp
    refine ⟨pre,k,suffix,hc,hj,fun ξ hb => ?_⟩
    obtain ⟨hh,hl,hu⟩ := hs ξ hb
    exact ⟨fun k hk => by linarith only [hh k hk,hρ],by linarith only [hl,hρ'],
      by linarith only [hu,hρ']⟩
  | true =>
    obtain ⟨pre,k,suffix,hc,hj,hm,hs⟩ := primaryGlobalMain_support coords count ρ hρ i p hi hp
    have hlt := lt_of_le_of_ne hm (fun he => hnt ⟨hp,he⟩)
    refine ⟨pre,k,suffix,hc,hj,fun ξ hb => ?_⟩
    obtain ⟨hh,hl,hu⟩ := hs ξ hb
    exact ⟨fun k hk => by linarith only [hh k hk,hρ],by linarith only [hl,hρ],
      by linarith only [hu hlt,hρ]⟩

include hρ' in
theorem primaryOverlap_regular (i : (T).Node) :
    let p := primaryGlobalNodeCode coords count ρ hρ 0 i
    RegularPrimaryWindow coords p.1.1 p.2.1 ρ (primaryLabelSign p.1.2) ((T).overlapWindow i) := by
  intro p
  have hr := regular_of_coordinateProduct (b := ((T).overlapWindow i).val)
    ((T).inputCuts i) (FlatCutTree.coordinateCuts_input (primaryGlobalFlatTree_coordinateCuts coords count hρ) i)
    ((T).inputCuts_value i) (J := p.1.1) (m := p.2.1) (primaryGlobalInputCuts_depth coords count ρ hρ i)
  obtain ⟨pre,k,suffix,hc,hj,hs⟩ := primaryGlobalOverlap_support coords count ρ hρ i
  refine ⟨hr.1,hr.2,pre,k,suffix,hc,hj,fun ξ hb => ?_⟩
  obtain ⟨hh,hl,hu⟩ := hs ξ hb
  exact ⟨fun k hk => by linarith only [hh k hk,hρ],by linarith only [hl,hρ'],
    by linarith only [hu,hρ']⟩
end HighDimPolya

end
end

/-! ## Quantum Count Gap -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped Classical ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 250000

theorem gram_count_zero {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (A : H →L[ℂ] G) (hA : IsCompactOperator A) {cap a : ℝ}
    (h : ∀ v,‖A v‖^2≤cap*‖v‖^2) (ha : cap<a) :
    compactInclusiveCount ((adjoint A).comp A) a=0 := by
  let T := (adjoint A).comp A
  have hc : IsCompactOperator T := hA.clm_comp (adjoint A)
  have ht : IsSelfAdjoint T := (isPositive_adjoint_comp_self A).isSelfAdjoint
  let B := compactEigenbasis T hc ht
  have : IsEmpty {i : CompactEigenIndex T | a≤ i.1.re} := by
    constructor
    rintro ⟨i,hi⟩
    have hn := B.orthonormal.norm_eq_one i
    have he : ‖A (B i)‖^2=i.1.re := by
      calc
        _ = (⟪B i,T (B i)⟫_ℂ).re := by
          rw [show T (B i)=adjoint A (A (B i)) from rfl,adjoint_inner_right,
            ← RCLike.re_eq_complex_re,inner_self_eq_norm_sq]
        _ = _ := by
          rw [show T (B i)=i.1 • B i from compactEigenbasis_eigen T hc ht i,inner_smul_right,
            inner_self_eq_norm_sq_to_K,hn]
          simp
    have hh := h (B i)
    rw [he,hn,one_pow,mul_one] at hh
    exact ha.not_ge (hi.trans hh)
  change Nat.card {i : CompactEigenIndex T | a≤ i.1.re}=0
  simp

namespace IntegrableQuantumSymbol
variable {d K : ℕ} (q : IntegrableQuantumSymbol d) {Ω : Set (Ambient d)}
  [IsFiniteMeasure (volume.restrict Ω)] (hs : MeasurableSet Ω) (R : ℝ) (hR : R≠0) (e : Fin K → Fin d)

include hs
theorem unitFactor_bound {cap : ℝ} (h : ∀ ξ,q.val ξ≤cap) (v : VectorDomainL2 Ω (K+1)) :
    ‖q.unitFactor Ω R hR e v‖^2≤cap*‖v‖^2 := by
  let μ := angularFrequencyMeasure d
  let f := fun k => domainFourierIsometry hs (v k)
  have hf (k) : ∀ᵐ ξ ∂μ,f k ξ=⟪planeWaveVector Ω ξ,v k⟫_ℂ :=
    angularFourierL2_zeroExtend_coeFn hs (v k)
  have hv : ‖v‖^2=∫ ξ,∑ k,‖f k ξ‖^2 ∂μ := by
    rw [PiLp.norm_sq_eq_of_L2,integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro k _
      rw [← sq_norm_L2_eq_integral μ (f k)]
      exact (congrArg (fun r : ℝ => r^2) ((domainFourierIsometry hs).norm_map (v k))).symm
    exact fun k _ => (Lp.memLp (f k)).integrable_norm_pow (by decide : (2:ℕ)≠0)
  rw [sq_norm_L2_eq_integral,hv,← integral_const_mul]
  apply integral_mono_ae ((Lp.memLp _).integrable_norm_pow (by decide : (2:ℕ)≠0))
    ((integrable_finsetSum _ (fun k _ => (Lp.memLp (f k)).integrable_norm_pow
      (by decide : (2:ℕ)≠0))).const_mul cap)
  filter_upwards [q.unitFactor_coeFn Ω R hR e v,ae_all_iff.mpr hf] with ξ h₁ h₂
  let u : EuclideanSpace ℂ (Fin (K+1)) := WithLp.toLp 2 (fun k => f k ξ)
  have hh : partitionAmplitude Ω R e v ξ=⟪gradientLiftDirection R e ξ,u⟫_ℂ := by
    simp only [partitionAmplitude,PiLp.inner_apply,RCLike.inner_apply',u,h₂]
  rw [h₁,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (q.nonneg ξ),hh]
  apply mul_le_mul (h ξ) _ (sq_nonneg _) ((q.nonneg ξ).trans (h ξ))
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans_eq
  rw [mul_pow,gradientLiftDirection_norm_sq R hR,one_mul,PiLp.norm_sq_eq_of_L2]

theorem unitRelative_gap {cap a : ℝ} (h : ∀ ξ,q.val ξ≤cap) (ha : cap<a) :
    q.unitRelative Ω R hR e a=0 := by
  have hn := gram_count_zero _ (q.unitFactor_compact Ω R hR e) (q.unitFactor_bound hs R hR e h) ha
  have hf : q.freeIndicator (fun _ => 1) a = fun _ => 0 := by
    funext ξ
    simp only [freeIndicator,one_pow,mul_one,ite_eq_right ((h ξ).trans_lt ha).not_ge]
  simp only [unitRelative,unitCount,hn,freeCount,hf,integral_zero,mul_zero,Nat.cast_zero,sub_zero]

end IntegrableQuantumSymbol
end HighDimPolya

end
end

/-! ## Regular Window Band -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

theorem primaryEarlyAxis_disjoint {d K : ℕ} {coords : List (Fin d)} {e : Fin K → Fin d}
    (ho : ∀ (pre suffix : List (Fin d)) (axis : Fin d), coords=pre++axis::suffix →
      (axis∈range e ↔ d-K≤pre.length))
    {J : ℕ} (hJ : J+1≤d-K) : ∀ i∈coords.take (J+1),∀ k,e k ≠ i := by
  intro i hi k he
  obtain ⟨j,hj,rfl⟩ := List.mem_take_iff_getElem.mp hi
  have hf := (lt_min_iff.mp hj).2
  have hh := (List.take_append_drop j coords).symm
  rw [List.drop_eq_getElem_cons hf] at hh
  have h := (ho _ _ _ hh).mp ⟨k,he⟩
  rw [List.length_take] at h
  omega

namespace RegularPrimaryWindow
variable {d K J m : ℕ} {coords : List (Fin d)} {ρ σ : ℝ} {b : QuantumWindow d}
  (h : RegularPrimaryWindow coords J m ρ σ b)

include h in
theorem coords_support {ξ : Ambient d} (hb : b.val ξ≠0)
    (hJ : J+1≤coords.length) (e : Fin K → Fin d) :
    let g := primaryPrefixProjection coords hJ e
    (∀ i : Fin J,|ξ (g (Fin.castAdd K i.castSucc))|≤1/10) ∧
    (m:ℝ)+1/40≤σ*ξ (g (Fin.castAdd K (Fin.last J))) ∧
    σ*ξ (g (Fin.castAdd K (Fin.last J)))≤(m:ℝ)+11/10 := by
  obtain ⟨pre,i,suffix,rfl,rfl,hs⟩ := h.shape
  obtain ⟨hpre,ha⟩ := hs ξ hb
  simp only [primaryPrefixProjection,Fin.addCases_left,List.get_eq_getElem,Fin.val_castLE,
    Fin.val_castSucc,Fin.val_last]
  constructor
  · intro j
    rw [List.getElem_append_left j.isLt]
    exact hpre _ (List.getElem_mem _)
  rw [List.getElem_append_right (le_refl _)]
  simpa using ha

def band {n J K m : ℕ} {ρ σ : ℝ}
    {order : List (Fin (n+(J+1+K)))} {a : QuantumWindow (n+(J+1+K))}
    (ha : RegularPrimaryWindow order J m ρ σ a)
    (hσ : σ=1 ∨ σ=-1) (e : Fin K → Fin (n+(J+1+K)))
    (hg : Function.Injective (primaryPrefixProjection order ha.length e)) :
    PrimaryBandWindow (n := n) (J := J) (K := K) m (primaryPrefixProjection order ha.length e) hg ρ σ := by
    refine ⟨a.val,ha.continuous,a.bound,fun _ hb => (ha.coords_support hb ha.length e).2,?_,ha.curve⟩
    intro ξ hb
    let g := primaryPrefixProjection order ha.length e
    let u := (primarySupportFrame g hg ξ).1.2
    have hactive : (m:ℝ)+1/40≤σ*u (Fin.last J) ∧ σ*u (Fin.last J)≤(m:ℝ)+11/10 := by
      dsimp only [u]
      rw [primarySupportFrame_band_coordinate g hg]
      exact (ha.coords_support hb ha.length e).2
    have hpre (i : Fin J) : -(1/10:ℝ)≤u i.castSucc ∧ u i.castSucc≤1/10 := by
      dsimp only [u]
      rw [primarySupportFrame_band_coordinate g hg]
      exact abs_le.mp ((ha.coords_support hb ha.length e).1 i)
    change u∈primaryBandBox J m σ 0
    constructor <;> intro i
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · rcases hσ with rfl | rfl <;>
          norm_num [primaryBandLower] <;> linarith [hactive.1,hactive.2]
      · have hj : j.val≠J := by omega
        simpa [primaryBandLower,hj] using (hpre j).1
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · rcases hσ with rfl | rfl <;>
          norm_num [primaryBandUpper] <;> linarith [hactive.1,hactive.2]
      · have hj : j.val≠J := by omega
        simpa [primaryBandUpper,hj] using (hpre j).2

end RegularPrimaryWindow
end HighDimPolya

end
end

/-! ## Quantum Frame Axis -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace QuantumFrame
variable {d K m : ℕ} (F : QuantumFrame d K)
  {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)] (hs : MeasurableSet Ω)
  (D : PrimaryProfileData d K m) {b : QuantumWindow d}
  (hD : D.E=(d:ℝ)/2) (hT : D.t=F.t) (hR : D.R=F.R) (he : D.e=F.e) (hb : D.b=b.val)
  {l : ℝ} (hl : 0<l) (hdim : 4*(1+4/l)≤(d:ℝ)) (sign : Bool)
  (hr : AdmissibleFrozenShift {D.j} F.width D.r) (J : ℕ) (hJ : F.width D.j=sourceYShiftWidth J)

include hD hT hR he hb hr hJ in
theorem axis_relative (a a' y : ℝ) :
    let γ := physicalCenterRealGamma d sign (boundedCenter y)
    let A := fun level g => D.matrixRelativeCountAverage hs hl
      (pairedCoordinateDensity (sourceYShiftWidth J)) level g (-(1/2000)) (1/2000)
    axisAverage D.j D.σ (F.width D.j) (fun p => F.relative Ω (F.corrected hl hdim sign) b a (p,y)) D.r-
      axisAverage D.j D.σ (F.width D.j) (fun p => F.relative Ω F.trial b a' (p,y)) D.r =
      A a γ-A a' 0 := by
  intro γ A
  exact congrArg₂ (·-·)
    (D.matrixRelativeCountAverage_axis hs hl γ (boundedCenter_small F.hd hl hdim sign y)
      F.width F.hw hr J hJ a _ (fun _ hx => F.relative_corrected Ω D hD hT hR he hb hl hdim sign hx a y))
    (D.matrixRelativeCountAverage_axis hs hl 0 (by norm_num)
      F.width F.hw hr J hJ a' _ (fun _ hx => F.relative_trial Ω D hD hT hR he hb hl hx a' y))
end QuantumFrame

theorem bandFrame_frozen_norm {n J K : ℕ}
    (g : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (hg : Function.Injective g)
    (F : QuantumFrame (n+((J+1)+K)) K)
    (hw : ∀ i : Fin (J+1),F.width (g (Fin.castAdd K i))=sourceYShiftWidth i.val)
    {r : Ambient (n+((J+1)+K))} (hr : r∈allowedFrequencyShifts F.width) :
    ‖(primarySupportFrame g hg r).1.2‖≤1 := by
  refine (primary_frozenY_band_norm_of_widths g hg r ?_).trans (by norm_num)
  intro i
  apply le_trans (hr _)
  rw [hw,sourceYShiftWidth,primaryFrozenYWidth]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  linarith

end HighDimPolya

end
end
