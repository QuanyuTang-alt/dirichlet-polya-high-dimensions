/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Windows.Center
import Mathlib.Tactic

/-! # Uniform sharp-count oscillation -/

/-! ## Window Budget -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set SourceCellMask
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def windowTotalMass := primaryPolynomialTotalMass (1/32) 20

theorem windowTotalMass_nonneg : 0≤windowTotalMass :=
  tsum_nonneg fun _ => (windowMass_pos _ _).le

def windowBudget (A B : ℝ) (p : PrimaryGlobalLabel) :=
  2*A*windowMass p.1.1 p.2.1+B

theorem windowBudget_sum (A B : ℝ) (ha : 0≤A) (d : ℕ) :
    (∑ j ∈ Finset.range d,primaryGlobalLabelSum (windowBudget A B) j d)≤
      8*A*windowTotalMass+4*d*((d:ℝ)+1)*B := by
  have hm : (∑ j ∈ Finset.range d,∑ n ∈ Finset.range (d+1),windowMass j n)≤windowTotalMass :=
    primaryPolynomialLabelMass_rectangle_le (by norm_num : (0:ℝ)<1/32) 20 d d
  refine le_trans (b:=8*A*(∑ j ∈ Finset.range d,∑ n ∈ Finset.range (d+1),windowMass j n)+
      4*d*((d:ℝ)+1)*B) ?_ (by gcongr)
  simp only [primaryGlobalLabelSum,windowBudget,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact le_of_eq (by ring)

namespace WindowComparison
variable {d K : ℕ} {F : QuantumFrame d K} {Ω : Set (Ambient d)}
  [IsFiniteMeasure (volume.restrict Ω)] {coords : List (Fin d)} {ρ δ P R : ℝ}
  (D : WindowComparison F Ω coords ρ δ P R)

def budget := windowBudget D.lead (coarseError F.t ρ δ F.M d*quantumHeatScale Ω)

def budgetOut (D : WindowComparison F Ω coords ρ δ P R) : Option PrimaryGlobalLabel → ℝ
  | none => centerError F.t ρ δ F.M d*quantumHeatScale Ω
  | some p => D.budget p

omit [IsFiniteMeasure (volume.restrict Ω)] in
theorem budget_nn (p : PrimaryGlobalLabel) : 0≤D.budget p :=
  add_nonneg (mul_nonneg (mul_nonneg (by norm_num) D.lead_nonneg) (windowMass_pos _ _).le)
    (mul_nonneg (coarseError_nonneg F.t ρ D.hδ F.M _) D.positive_heat.le)

local notation "T" => primaryGlobalFlatTree coords d ρ D.hρ
local notation "code" => primaryGlobalLeafCode coords d ρ D.hρ 0
local notation "labelOf" => primaryGlobalNodeCode coords d ρ D.hρ 0

omit [IsFiniteMeasure (volume.restrict Ω)] in
theorem budget_sum :
    (∑ i : (T).Leaf,D.budgetOut (code i))+(∑ j : (T).Node,D.budget (labelOf j))≤
      16*D.lead*windowTotalMass + (centerError F.t ρ δ F.M d+
        8*d*((d:ℝ)+1)*coarseError F.t ρ δ F.M d)*quantumHeatScale Ω := by
  rw [primaryGlobalLeafCode_sum,primaryGlobalNodeCode_sum,D.len]
  simp only [budgetOut,zero_add]
  have hh := windowBudget_sum D.lead (coarseError F.t ρ δ F.M d*quantumHeatScale Ω)
    D.lead_nonneg d
  unfold budget
  linarith only [hh]

variable (hscale : 16*shiftMajorantLiftExponent F.t F.M≤(K:ℝ))
  (hK : 4000≤K) (haz : sourceYShiftWidth d≤D.az) (htail : WindowTailSmall F.t F.M δ d)

include hscale hK haz htail in
theorem regular_budget (p : PrimaryGlobalLabel) {b : QuantumWindow d}
    (h : RegularPrimaryWindow coords p.1.1 p.2.1 ρ (primaryLabelSign p.1.2) b) :
    |D.gap b|≤D.budget p := by
  by_cases hj : 4*(p.1.1+K+3)≤d
  · refine (D.early (primaryLabelSign_cases _) h hj).trans ?_
    apply le_add_of_le_of_nonneg _
      (mul_nonneg (coarseError_nonneg _ _ D.hδ _ _) D.positive_heat.le)
    exact mul_le_mul_of_nonneg_right (by linarith only [D.lead_nonneg]) (windowMass_pos _ _).le
  exact (D.late hscale hK haz (primaryLabelSign_cases _) h htail hj).trans
    (le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) D.lead_nonneg)
      (windowMass_pos _ _).le))

include hscale hK haz htail in
theorem overlap_budget (j : (T).Node) :
    |D.gap ((T).overlapWindow j)| ≤ D.budget (labelOf j) :=
  D.regular_budget hscale hK haz htail _ (primaryOverlap_regular coords d D.hρ D.hρ' j)

end WindowComparison
end HighDimPolya

end
end

/-! ## Window Signed -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set SourceCellMask
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000

def windowSecondaryCost (t ρ δ : ℝ) (M d : ℕ) :=
  centerError t ρ δ M d+8*d*((d:ℝ)+1)*coarseError t ρ δ M d

namespace WindowComparison
variable {d K : ℕ} {F : QuantumFrame d K} {Ω : Set (Ambient d)}
  [IsFiniteMeasure (volume.restrict Ω)] {coords : List (Fin d)} {ρ δ P R : ℝ}
  (D : WindowComparison F Ω coords ρ δ P R) (J : ℕ) (ss : List (SourceCellMask K))

local notation "T" => primaryGlobalFlatTree coords d ρ D.hρ
local notation "code" => primaryGlobalLeafCode coords d ρ D.hρ 0
local notation "labelOf" => primaryGlobalNodeCode coords d ρ D.hρ 0
local notation "G" => primaryCellGraft coords d J ρ D.hρ F.e ss
local notation "S" => primaryCellRefinedTree coords d J ρ D.hρ F.e ss

/-- A common reference independent of the correction sign and the correction
level. The unaveraged central trial count does not enter its error estimate. -/
def baseline (a : ℝ) :=
  F.signed Ω S F.trial a -
    ∑ i : (T).Leaf, if code i=none then F.average Ω F.trial ((T).outputWindow i) a else 0

def rowDiff (i : (T).Leaf) :=
  (G i).childBalance D.gap ((T).outputWindow i) +
    if code i=none then F.average Ω F.trial ((T).outputWindow i) D.a' else 0

theorem baseline_sub :
    F.signed Ω S (F.corrected D.hl D.hlarge D.sign) D.a-D.baseline J ss D.a' =
      (∑ i : (T).Leaf,D.rowDiff J ss i) - ∑ j : (T).Node,D.gap ((T).overlapWindow j) := by
  rw [baseline,show ∀ x y z : ℝ,x-(y-z)=x-y+z from fun _ _ _ => by ring,D.signed_diff,primaryCellRefinedTree,FlatCutTree.balance_bind]
  simp only [rowDiff,Finset.sum_add_distrib]
  ring

variable (hscale : 16*shiftMajorantLiftExponent F.t F.M≤(K:ℝ))
  (hK : 4000≤K) (haz : sourceYShiftWidth d≤D.az)
  (hbig : max 1 (2*D.l)≤profileSlope F.t*(d:ℝ)/4)
  (htail : WindowTailSmall F.t F.M δ d)
  (hs : DisjointFamily ss) (hsmall : WindowRefinementSmall F.t R ss J d) (hj : 4*(J+K+3)≤d)

include hscale hK haz hbig htail hs hsmall hj
theorem output_budget (i : (T).Leaf) : |D.rowDiff J ss i|≤D.budgetOut (code i) := by
  unfold rowDiff primaryCellGraft
  cases hi : code i with
  | none =>
    have hc := primaryOutput_center coords d D.hρ D.nodup D.len i hi
    simp only [primaryCellRefinementSelected,ite_false,ite_true,FlatCutTree.leaf_childBalance,
      gap,sub_add_cancel,budgetOut]
    exact D.center hscale hK haz hbig hc
  | some p =>
    simp only [Option.some_ne_none,ite_false,add_zero,budgetOut]
    by_cases ht : p.isTail d
    · have hn : ¬primaryCellRefinementSelected J (some p) := by
        intro h
        have h' : p.2.1≤J := h.2
        have := ht.2
        omega
      rw [ite_eq_right hn,FlatCutTree.leaf_childBalance,D.tail_output hscale htail d
        (by nlinarith) i p hi ht,abs_zero]
      exact D.budget_nn p
    have hb := primaryOutput_regular coords d D.hρ D.hρ' i p hi ht
    split
    · rename_i h
      obtain ⟨hj',hm⟩ : p.1.1≤J ∧ p.2.1≤J := h
      exact (D.earlyRefined (primaryLabelSign_cases _) hb (by omega) ss hs hsmall hj' hm).trans
        (le_add_of_nonneg_right (mul_nonneg (coarseError_nonneg _ _ D.hδ _ _) D.positive_heat.le))
    rw [FlatCutTree.leaf_childBalance]
    exact D.regular_budget hscale hK haz htail p hb

theorem signed_baseline :
    |F.signed Ω S (F.corrected D.hl D.hlarge D.sign) D.a-D.baseline J ss D.a'| ≤
      16*D.lead*windowTotalMass+windowSecondaryCost F.t ρ δ F.M d*quantumHeatScale Ω := by
  rw [D.baseline_sub]
  apply (abs_sub _ _).trans
  refine (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)).trans ?_
  refine le_trans ?_ D.budget_sum
  exact add_le_add (Finset.sum_le_sum (fun i _ => D.output_budget J ss
    hscale hK haz hbig htail hs hsmall hj i))
    (Finset.sum_le_sum (fun j _ => D.overlap_budget hscale hK haz htail j))

end WindowComparison
end HighDimPolya

end
end

/-! ## Window Decay -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Filter Topology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- Growth slower than every positive exponential on the dimension axis. -/
def DimensionSubexponential (f : ℕ → ℝ) : Prop :=
  ∀ b : ℝ,0<b → Tendsto (fun n => f n*Real.exp (-b*n)) atTop (𝓝 0)

namespace DimensionSubexponential
variable {f g : ℕ → ℝ}

theorem const (C : ℝ) : DimensionSubexponential (fun _ => C) := by
  intro b hb
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 b hb).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa only [Function.comp_def,Real.rpow_zero,one_mul,mul_zero] using h.const_mul C

theorem natCast : DimensionSubexponential (fun n => (n:ℝ)) := by
  intro b hb
  simpa only [Function.comp_def,Real.rpow_one] using
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 b hb).comp (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem add (hf : DimensionSubexponential f) (hg : DimensionSubexponential g) :
    DimensionSubexponential (fun n => f n+g n) := by
  intro b hb
  simpa only [add_zero,add_mul] using (hf b hb).add (hg b hb)

theorem mul (hf : DimensionSubexponential f) (hg : DimensionSubexponential g) :
    DimensionSubexponential (fun n => f n*g n) := by
  intro b hb
  have h := (hf _ (half_pos hb)).mul (hg _ (half_pos hb))
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards with n
  rw [mul_mul_mul_comm,← Real.exp_add,show -(b/2)*(n:ℝ)+-(b/2)*n= -b*n by ring]

theorem pow (k : ℕ) (hf : DimensionSubexponential f) :
    DimensionSubexponential (fun n => f n^k) := by
  induction k with
  | zero => simpa only [pow_zero] using const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem decay (hf : DimensionSubexponential f) :
    Tendsto (fun n => f n*coarseDecay n) atTop (𝓝 0) := by
  have h := (hf (1/64) (by norm_num)).norm
  rw [norm_zero] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [eventually_ge_atTop 16] with n hn
  have hcut : (n:ℝ)≤16*((n/8:ℕ):ℝ) := by exact_mod_cast (show n≤16*(n/8) by omega)
  rw [norm_mul,norm_mul,coarseDecay,Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hcut])) (norm_nonneg _)

end DimensionSubexponential

open DimensionSubexponential

theorem coarseFactor_growth (t ρ δ : ℝ) (M : ℕ) :
    DimensionSubexponential (fun d => 8*d*((d:ℝ)+1)*
      (2*coarseAverageFactor t δ d*coarseKernelFactor t ρ δ M d)) := by
  unfold coarseAverageFactor coarseKernelFactor coarseEnergyFactor coarseProfileCap
    coarseRadius coarseSlopeCoefficient primaryMomentumMatrixCoefficient
    primaryMomentumProfileCoefficient primaryPathDerivativeBound primaryLabelGrowth
  repeat' first
    | exact DimensionSubexponential.const _
    | exact natCast
    | apply DimensionSubexponential.add | apply DimensionSubexponential.mul

theorem centerFactor_growth (t ρ δ : ℝ) (M : ℕ) :
    DimensionSubexponential (fun d =>
      pencilColumnBound δ (centerRuleCost d (centerPencilScale t d) δ) *
        (2*(40*(32*centerControlCost t ρ δ d^2*coarsePrefixConstant t M)*δ⁻¹))) := by
  unfold pencilColumnBound centerRuleCost centerSecond centerLip centerControlCost
    centerChord centerPChord centerQChord centerPencilScale coarseRadius primaryPathDerivativeBound
  repeat' first
    | exact DimensionSubexponential.const _
    | exact natCast
    | apply DimensionSubexponential.add | apply DimensionSubexponential.mul

theorem windowSecondaryCost_tendsto (t ρ δ : ℝ) (M : ℕ) :
    Tendsto (windowSecondaryCost t ρ δ M) atTop (𝓝 0) := by
  apply ((centerFactor_growth t ρ δ M).add (coarseFactor_growth t ρ δ M)).decay.congr'
  filter_upwards with n
  unfold windowSecondaryCost centerError coarseError
  ring

end HighDimPolya

end
end

/-! ## Oscillation Dimension -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Filter Topology SourceCellMask
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

def oscillationConstant (t δ P : ℝ) := 16*(primaryAverageConstant t δ*(P+1))*windowTotalMass

theorem oscillationConstant_nn (t : ℝ) {δ P : ℝ} (hδ : 0<δ) (hP : 0≤P) :
    0≤oscillationConstant t δ P := by
  unfold oscillationConstant
  positivity [primaryAverageConstant_nonneg hδ t,windowTotalMass_nonneg]

/-- All requirements deferred until the last dimension limit. -/
structure OscillationDimension (t ρ δ L P R az η : ℝ) (M J d : ℕ) {K : ℕ}
    (ss : List (SourceCellMask K)) : Prop where
  dim : 4*K*(K+3)≤d
  early : 4*(J+K+3)≤d
  large : 4*(1+4/δ)≤(d:ℝ)
  center : max 1 (2*L)≤profileSlope t*d/4
  width : sourceYShiftWidth d≤az
  tail : WindowTailSmall t M δ d
  small : WindowRefinementSmall t R ss J d
  error : oscillationConstant t δ P*(2/(d:ℝ))+windowSecondaryCost t ρ δ M d≤η

theorem eventually_oscillationDimension (t ρ : ℝ) {δ : ℝ} (hδ : 0<δ) (L P R : ℝ) {az η : ℝ}
    (haz : 0<az) (hη : 0<η) (M J : ℕ) {K : ℕ} (ss : List (SourceCellMask K)) :
    ∀ᶠ d in atTop, OscillationDimension t ρ δ L P R az η M J d ss := by
  have hzero : Tendsto (fun d : ℕ => 2/(d:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he := (hzero.const_mul (oscillationConstant t δ P)).add
    (windowSecondaryCost_tendsto t ρ δ M)
  rw [mul_zero,add_zero] at he
  filter_upwards [eventually_ge_atTop (4*K*(K+3)),eventually_ge_atTop (4*(J+K+3)),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (4*(1+4/δ))),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (4*max 1 (2*L)/profileSlope t)),
    eventually_sourceYShiftWidth_le haz,eventually_windowTailSmall t M hδ,
    eventually_windowRefinementSmall t R ss J,he.eventually_lt_const hη] with
      d hd hj hl hb hw ht hs he'
  refine ⟨hd,hj,hl,?_,hw,ht,hs,he'.le⟩
  have h := (div_le_iff₀ (profileSlope_pos t)).mp hb
  linarith only [h]

namespace OscillationDimension
variable {t ρ δ L P R az η : ℝ} {M J d K : ℕ} {ss : List (SourceCellMask K)}
  (D : OscillationDimension t ρ δ L P R az η M J d ss)

include D
theorem at_level {l : ℝ} (hδ : 0<δ) (hl : δ≤l) :
    4*(1+4/l)≤(d:ℝ) :=
  le_trans (by gcongr) D.large

theorem big {l : ℝ} (hl : l≤L) :
    max 1 (2*l)≤profileSlope t*d/4 :=
  le_trans (by gcongr) D.center

end OscillationDimension
end HighDimPolya

end
end

/-! ## Oscillation Frame -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Filter Topology SourceCellMask Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 280000

variable {d K : ℕ}

/-- Fixed data shared by all thresholds in one compact interval. -/
structure OscillationFrame (F : QuantumFrame d K) (Ω : Set (Ambient d)) (coords : List (Fin d))
    (ρ δ L P R az η : ℝ) (J : ℕ) (ss : List (SourceCellMask K)) : Prop where
  nodup : coords.Nodup
  len : coords.length=d
  order : ∀ (pre suffix : List (Fin d)) (axis : Fin d), coords=pre++axis::suffix →
    (axis∈range F.e ↔ d-K≤pre.length)
  haz : az≤1/(K:ℝ)
  widths : F.width=primaryPairedManuscriptWidths coords F.e az
  hρ : 0<ρ
  hρ' : ρ<1/200
  hscale : 32*((24:ℝ)+96/profileRatio F.t+1)≤(K:ℝ)
  hs : MeasurableSet Ω
  hp : 0<volume Ω
  hf : volume Ω<⊤
  hR : 0≤R
  hproj : (∫ v,coordinateGaussianProjection (1/16) F.e v ∂fourierIntensityMeasure Ω)≤
    R*heatDeficit Ω ((d:ℝ)/2)/(d:ℝ)
  hδ : 0<δ
  hP : ∀ l,δ≤l → l≤L → maskLeadingCoefficient ρ F.t l≤P
  lift : 16*shiftMajorantLiftExponent F.t F.M≤(K:ℝ)
  large : 4000≤K
  disjoint : DisjointFamily ss
  limit : OscillationDimension F.t ρ δ L P R az η F.M J d ss
  loss : ∀ (l : ℝ) (hl : δ≤l),l≤L → ∀ sign : Bool,
    let f := primaryActualJointLoss coords d J ρ hρ F.e ss F.t F.R F.radius_ne F.M F.width
      F.hmem hs hf (fun i => (F.hw i).le) F.hM (hδ.trans_le hl) sign true l
    Integrable f F.law ∧ (∫ p,f p ∂F.law) ≤ η*quantumHeatScale Ω

namespace OscillationFrame
variable {F : QuantumFrame d K} {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)]
  {coords : List (Fin d)} {ρ δ L P R az η : ℝ} {J : ℕ} {ss : List (SourceCellMask K)}
  (D : OscillationFrame F Ω coords ρ δ L P R az η J ss)

def comparison {l a : ℝ} (hl : l∈Icc δ L) (ha : δ≤a) (sign : Bool) :
    WindowComparison F Ω coords ρ δ P R :=
  ⟨D.nodup,D.len,D.order,az,D.haz,D.widths,D.hρ,D.hρ',D.hscale,D.limit.dim,D.hs,D.hp,D.hf,
    D.hR,D.hproj,D.hδ,l,D.hδ.trans_le hl.1,hl.1,D.hP l hl.1 hl.2,
    D.limit.at_level D.hδ hl.1,sign,l,a,hl.1,ha⟩

theorem one_side {l a : ℝ} (hl : l∈Icc δ L) (ha : δ≤a) (sign : Bool) :
    let base := (D.comparison hl ha sign).baseline J ss a
    let err := (oscillationConstant F.t δ P * |l-a|+2*η)*quantumHeatScale Ω
    (sign=true → F.full Ω l≤base+err) ∧ (sign=false → base-err≤F.full Ω l) := by
  intro base err
  let A := D.comparison hl ha sign
  obtain ⟨hi,hb⟩ := D.loss l hl.1 hl.2 sign
  let S := primaryCellRefinedTree coords d J ρ D.hρ F.e ss
  let Z := F.signed Ω S (F.corrected A.hl A.hlarge sign) l
  have hq : (sign=true → F.full Ω l≤Z+η*quantumHeatScale Ω) ∧
      (sign=false → Z-η*quantumHeatScale Ω≤F.full Ω l) :=
    quantum_actual_bracket coords d J ρ D.hρ F.e ss F.t F.R F.radius_ne F.M F.width F.hmem
      D.hs D.hf F.hw F.hM A.hl F.hd A.hlarge sign F.hscale F.he hi hb
  have hh : |Z-base|≤err-η*quantumHeatScale Ω := by
    refine (A.signed_baseline J ss D.lift D.large D.limit.width (D.limit.big hl.2)
      D.limit.tail D.disjoint D.limit.small D.limit.early).trans ?_
    have he := mul_le_mul_of_nonneg_right D.limit.error A.positive_heat.le
    change 16*((2/(d:ℝ)+|l-a|)*(primaryAverageConstant F.t δ*(P+1))*quantumHeatScale Ω)*
      windowTotalMass+windowSecondaryCost F.t ρ δ F.M d*quantumHeatScale Ω ≤ _
    unfold err oscillationConstant
    unfold oscillationConstant at he
    linarith only [he]
  constructor
  · intro h
    linarith only [hq.1 h,(abs_le.mp hh).2]
  intro h
  linarith only [hq.2 h,(abs_le.mp hh).1]

include D in
theorem difference {l a : ℝ} (hl : l∈Icc δ L) (ha : a∈Icc δ L) :
    F.full Ω l-F.full Ω a≤
      (oscillationConstant F.t δ P*|l-a|+4*η)*quantumHeatScale Ω := by
  let B := (D.comparison hl ha.1 true).baseline J ss a
  have h₁ : F.full Ω l≤B+
      (oscillationConstant F.t δ P*|l-a|+2*η)*quantumHeatScale Ω :=
    (D.one_side hl ha.1 true).1 rfl
  have h₂ : B-(oscillationConstant F.t δ P*|a-a|+2*η)*quantumHeatScale Ω≤F.full Ω a :=
    (D.one_side ha ha.1 false).2 rfl
  rw [sub_self,abs_zero,mul_zero] at h₂
  linarith only [h₁,h₂]

end OscillationFrame
end HighDimPolya

end
end

/-! ## Oscillation Coordinates -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter SourceCellMask
open scoped Classical InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

theorem oscillation_coordinates {d K J : ℕ} (hj : 4*(J+K+3)≤d) :
    ∃ e : Fin K → Fin d,Function.Injective e ∧
      (∀ k∈(List.finRange d).take (J+1),∀ l,e l≠k) ∧
      ∀ (pre suffix : List (Fin d)) (axis : Fin d), List.finRange d=pre++axis::suffix →
        (axis∈range e ↔ d-K≤pre.length) := by
  let e : Fin K → Fin d := fun i => ⟨d-K+i.val,by omega⟩
  have he (k : Fin d) : k∈range e ↔ d-K≤k.val := by
    constructor
    · rintro ⟨i,rfl⟩
      exact Nat.le_add_right _ _
    intro h
    refine ⟨⟨k.val-(d-K),by omega⟩,Fin.ext ?_⟩
    dsimp [e]
    omega
  refine ⟨e,?_,?_,?_⟩
  · intro i j h
    apply Fin.ext
    have hv := congrArg Fin.val h
    simpa [e] using hv
  · intro k hk l h
    have hh := (he k).mp ⟨l,h⟩
    obtain ⟨j,hj',rfl⟩ := List.mem_take_iff_getElem.mp hk
    rw [List.getElem_finRange] at hh
    change d-K≤j at hh
    omega
  intro pre suffix axis h
  have hi : pre.length<(List.finRange d).length := by rw [h,List.length_append,List.length_cons]; omega
  have hi' : (List.finRange d)[pre.length]=axis := by
    simp only [h,List.getElem_append_right (le_refl pre.length)]
    simp
  have hx := congrArg Fin.val hi'
  rw [List.getElem_finRange] at hx
  change pre.length=axis.val at hx
  rw [he,hx]

variable {d K : ℕ} {F : QuantumFrame d K} {Ω : Set (Ambient d)}
  {coords : List (Fin d)} {ρ δ L P R az η : ℝ} {J : ℕ} {ss : List (SourceCellMask K)}
  (D : OscillationFrame F Ω coords ρ δ L P R az η J ss)

include D in
theorem OscillationFrame.shift {r : Ambient d} (hr : r∈allowedFrequencyShifts F.width) :
    (∑ j : Fin K,⟪r,coordinate (F.e j)⟫_ℝ^2)≤1/(K:ℝ) := by
  have hk : 0<(K:ℝ) := by exact_mod_cast F.hK
  calc
    _ ≤ ∑ _ : Fin K,(1/(K:ℝ))^2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [inner_primary_axis,← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      apply (hr _).trans
      rw [D.widths,primaryPairedManuscriptWidths,ite_eq_left (mem_range_self j)]
      exact D.haz
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp

structure OscillationScale (t : ℝ) (K : ℕ) : Prop where
  large : 4000≤K
  main : 32*((24:ℝ)+96/profileRatio t+1)≤(K:ℝ)
  trace : 8*(16/profileRatio t+1)≤(K:ℝ)
  lift : 4/profileRatio t≤(K:ℝ)

theorem eventually_oscillationScale (t : ℝ) :
    ∀ᶠ K in atTop,OscillationScale t K := by
  have h := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventually_ge_atTop 4000,
    h.eventually (eventually_ge_atTop (32*((24:ℝ)+96/profileRatio t+1))),
    h.eventually (eventually_ge_atTop (8*(16/profileRatio t+1))),
    h.eventually (eventually_ge_atTop (4/profileRatio t))] with K h1 h2 h3 h4
  exact ⟨h1,h2,h3,h4⟩

theorem OscillationScale.scale {t : ℝ} (h : OscillationScale t K) {r : ℝ} (hr : r^2=(K:ℝ)/2) :
    2≤r^2*profileRatio t := by
  rw [hr]
  linarith only [(div_le_iff₀ (profileRatio_pos t)).mp h.lift]

end HighDimPolya

end
end

/-! ## Primary Joint Comparison -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 46000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000

/-- The two-sided exceptional comparison with the common partition and
domain. The exceptional tolerance is chosen before the refinement. The same
frame works for all levels, both gamma signs and either endpoint convention. -/
theorem exists_primaryActualJointComparison (t : ℝ) (M : ℕ) (hM : 2≤M)
    {lower upper η : ℝ} (hl : 0<lower) (hη : 0<η) :
    ∃ (J₀ : ℕ) (ρ τ : ℝ) (hρ : 0<ρ),
      ρ<1/200 ∧ 0<τ ∧ τ<1 ∧ ((J₀:ℝ)+2+1001/1000)*(2*τ)≤ρ/8 ∧
      ∃ K₀ : ℕ, ∀ K≥K₀, ∃ (J : ℕ) (R : ℝ) (hK : 1≤K) (hR : R^2=(K:ℝ)/2)
      (_hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
      (P : SourceAngularNet K (τ/2)) (m : ↥P.sites × SourceRadialBand → SourceCellMask K),
      J₀<J ∧ 0<R ∧
      (∀ q,tsupport (m q).mask⊆P.conical ((1-τ)*R) ((1+τ)*R) q) ∧
      SourceCellMask.DisjointFamily (SourceCellMask.familyList m) ∧
      ∃ (az : ℝ) (haz : 0<az), az≤1/(K:ℝ) ∧
      ∃ fixed ≥ 0, ∃ d₀ : ℕ, ∀ (n : ℕ) (_ : 0<n), let d := (n+K)+1
        ∀ (_ : d₀≤d) (e : Fin K → Fin d) (_ : Function.Injective e)
          (coords : List (Fin d)) (_ : coords.Nodup) (_ : coords.length=d)
          (_ : ∀ k∈coords.take (J+1),∀ l,e l≠k)
          (_ : ∀ (pre suffix : List (Fin d)) (axis : Fin d), coords=pre++axis::suffix →
            (axis∈range e ↔ d-K≤pre.length))
          (count : ℕ) (_ : J<count) (_ : d≤count^2)
          (Ω : Set (Ambient d)) (_ : MeasurableSet Ω) (_ : 0<volume Ω) (_ : volume Ω<⊤),
        let width := primaryPairedManuscriptWidths coords e az
        let ss := SourceCellMask.familyList m
        let deficit := heatDeficit Ω ((d:ℝ)/2)
        let scale := radialWeylDensity d*realVolume Ω*deficit
        let law := (pairedCoordinateIndependentLaw width).prod (pairedCoordinateLaw 1)
        ∃ hmem : MemLp (fun ξ => Real.sqrt (sourceShiftMajorant ((d:ℝ)/2) t R e M width ξ))
          2 (angularFrequencyMeasure d),
        ∃ shift : Fin d, ∃ hΩ' : MeasurableSet (cyclicAmbientEquiv shift ⁻¹' Ω),
          ∃ hf' : volume (cyclicAmbientEquiv shift ⁻¹' Ω)<⊤,
          let Ω' := cyclicAmbientEquiv shift ⁻¹' Ω
          volume Ω'=volume Ω ∧ heatDeficit Ω' ((d:ℝ)/2)=deficit ∧
          (∫ v,coordinateGaussianProjection (1/16) e v ∂fourierIntensityMeasure Ω')≤fixed*deficit/((d:ℕ):ℝ) ∧
          ∀ (threshold : ℝ) (hlt : lower≤threshold) (_ : threshold≤upper) (sign inclusive : Bool)
            (level : ℝ) (_ : lower≤level),
          let loss := primaryActualJointLoss coords count J ρ hρ e ss t R
            (primaryBlock_radius_ne_zero hK R hR) M width hmem hΩ' hf'
            (fun i => (primaryPairedManuscriptWidths_pos coords e haz i).le) hM
            (hl.trans_le hlt) sign inclusive level
          Integrable loss law ∧ (∫ p,loss p ∂law) ≤ η*scale := by
  let S : ℝ := 1001/1000
  have hS : 0<S := by norm_num [S]
  obtain ⟨D,hD,d₁,hd₁,hcomp⟩ := exists_primaryJointCompactAverage t upper
  obtain ⟨δ,hδ,hbad⟩ := exists_jointExceptionalAbsorption hD (half_pos hl) (half_pos hη)
  obtain ⟨J₀,ρ,τ,hρ,hρ',hτ,hτ',hangle,K₀,hchoose⟩ :=
    exists_primaryGrafted_uniformBlockCosts.{0} t M S hS 8 1 (1/8) (by norm_num) (by norm_num) hδ
  refine ⟨J₀,ρ,τ,hρ,hρ',hτ,hτ',hangle,max K₀ 1000,?_⟩
  intro K hK₀
  obtain ⟨J,R,hK,hR,hscale,P,m,hJ,hR₀,hm,hs,F,hF,d₂,hd₂,hcost⟩ :=
    hchoose K ((le_max_left _ _).trans hK₀)
  obtain ⟨az,haz,hazK,C,hC,hcompact⟩ := hcomp J₀ hK ((le_max_right _ _).trans hK₀) hR hρ'.le hρ
    hτ hτ' hR₀ (by norm_num [S]) hangle P m hm
  let N := 4*(J+1)^2 * Fintype.card (↥P.sites × SourceRadialBand)
  obtain ⟨ε,hε,cut,hcut,d₃,hgood⟩ := exists_jointGoodAbsorption N hC hF (half_pos hl) (half_pos hη)
  obtain ⟨d₄,htail⟩ := exists_primaryTail_reference_dimension t M S (half_pos hl)
  obtain ⟨d₅,h₅⟩ := exists_nat_gt (max az⁻¹ (4*(1+4/lower)))
  refine ⟨J,R,hK,hR,hscale,P,m,hJ,hR₀,hm,hs,az,haz,hazK,F,hF,d₁+d₂+d₃+d₄+d₅+J+1,?_⟩
  intro n hn d hd e he coords hnd hlen hY haxes count hcutoff hcount Ω hΩ hp hf width ss deficit scale law
  have hd' : 0<d := by omega
  have hd2 : d₂≤d := by omega
  have hd5 : max az⁻¹ (4*(1+4/lower)) ≤ (d:ℝ) :=
    h₅.le.trans (by exact_mod_cast (show d₅≤d by omega))
  have hwide : ∀ i,0≤width i := fun i => (primaryPairedManuscriptWidths_pos coords e haz i).le
  have hwidth (k : Fin K) : width (e k) ≤ 1/(K:ℝ) :=
    (primaryPairedManuscriptWidths_retained coords e az k).le.trans hazK
  have hsum : ∑ i,width i≤S := sum_primaryPairedManuscriptWidths_le coords hnd hlen e he hK hazK
  have hmem := sourceShiftMajorantSqrtReal_memLp hK t R M hR hscale (hd₂.trans hd2) e he width hwide S hS hsum
  obtain ⟨κ,b,_⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (angularFrequencyMeasure d))
  obtain ⟨shift,hΩ',hf',hv,hdef,hProj,hclass,hEx,hTrace,hEnergy⟩ :=
    hcost n hn hd2 e he width hwide hwidth hsum coords hnd hlen hY count hcutoff hcount Ω hΩ hp hf b
  refine ⟨hmem,shift,hΩ',hf',hv,hdef,hProj,?_⟩
  intro threshold hlt htu sign inclusive level hlevel loss
  have hl' := hl.trans_le hlevel
  have hscale₀ : 0 ≤ scale := mul_nonneg
    (mul_nonneg (radialWeylDensity_pos hd').le ENNReal.toReal_nonneg)
    (heatDeficit_bounds hd' hΩ hp hf (half_pos (Nat.cast_pos.mpr hd'))).1.le
  let I := PrimaryGraftedLeaf coords count J ρ hρ e ss
  let : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  let support := primaryGraftedOutputSupport coords count J ρ hρ e ss
  let code := fun i : I => primaryGlobalLeafCode coords count ρ hρ 0 i.1
  let first := fun p => primaryEarlyMain J₀ (primarySelectedLabel coords count J ρ hρ p)
  let good := primaryGraftedGoodPair coords count J ρ hρ e m P.opposite first
  let V := primarySupportInclusion coords count J ρ hρ e ss
  let hRnz := primaryBlock_radius_ne_zero hK R hR
  let B := primaryJointEntry coords count J ρ hρ e ss t R hRnz M width hmem hΩ' hf'
  let op := supportedPartitionBlock V B
  let ref := primarySupportedReference coords count J ρ hρ e ss t R hRnz M width hmem hΩ' hf'
  have href := primarySupportedReference_properties coords count J ρ hρ e ss t R hRnz M width hmem hΩ' hf'
  have hop : IsSelfAdjoint op := supportedPartitionBlock_selfAdjoint V B
    (primaryJointEntry_adjoint coords count J ρ hρ e ss t R hRnz M width hmem hΩ' hf')
  have htrace (i j : I) : extendedTraceNorm (pairedFiniteBlockEntry op i j)<⊤ :=
    (supportedPartitionBlock_trace_le V B i j).trans_lt (hclass i j)
  have hgap := (htail d (by omega)).trans
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hlevel (by norm_num)) (by norm_num))
  have htail' := primarySupportedReference_tail_gap coords count J ρ hρ e ss t R hRnz M width hmem hΩ' hf'
    hK hR he hscale hwide S hsum hcount hρ'.le hgap
  obtain ⟨indices,hindices,⟨basis⟩⟩ := exists_physicalBlockBasis support
  let : ∀ i,Countable (indices i) := hindices
  have hY' : ∀ k∈coords.take (J₀+1),∀ l,e l≠k := fun k hk =>
    hY k (List.mem_of_mem_take (i := J₀+1) (by
      rw [List.take_take,min_eq_left (by omega : J₀+1≤J+1)]
      exact hk))
  have h := hcompact (show d₁≤d by omega) (le_trans (le_max_left _ _) hd5)
    coords hnd hlen (by omega) count J (by omega) e he hY' haxes (id : I → I)
    hl hlt (le_trans (le_max_right _ _) hd5) htu sign hM basis ref (fun i => (href i).1)
    (fun i => (href i).2) op hop htrace inclusive hl' hε hcut htail'
  refine ⟨h.1,h.2.trans ?_⟩
  rw [show η*scale = η/2*scale + η/2*scale by ring]
  apply add_le_add
  · have hcard : Fintype.card (PairedActiveGraphLabel good) ≤ N :=
      primaryGraftedGoodActive_card_le coords count J ρ hρ e m P.opposite first (id : I → I) Function.injective_id
    apply hgood d (by omega) _ hcard hscale₀ (div_le_div_of_nonneg_right hlevel (by norm_num))
      (pairedCompactEdgeTraceBudget_nonneg op good) (pairedCompactEdgeSquareBudget_nonneg basis op good)
    · exact (supportedPartitionBlock_good_trace V B good hclass).trans hTrace
    · exact (supportedPartitionBlock_good_square V B basis b good hclass).trans
        (ENNReal.toReal_le_of_le_ofReal (by positivity) hEnergy)
  · have hex := supportedPartitionBlock_exceptional V B good hclass d K count code
      (div_nonneg hD (half_pos hl').le)
    refine (mul_le_mul_of_nonneg_left hex (by norm_num : (0:ℝ)≤2)).trans ?_
    apply hbad hscale₀ (div_le_div_of_nonneg_right hlevel (by norm_num)) _ hEx
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    split
    · exact mul_nonneg (mul_nonneg (by split <;> positivity) (by positivity)) ENNReal.toReal_nonneg
    · exact le_rfl

end HighDimPolya

end
end

/-! ## Uniform Oscillation -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter SourceCellMask
open scoped Classical InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 5000

variable {d K : ℕ}

structure UniformOscillation (F : QuantumFrame d K) (Ω : Set (Ambient d)) (t δ L C ε : ℝ) : Prop where
  time : F.t=t
  scale : OscillationScale t K
  dimension : 4*K*(K+3)≤d
  shift : ∀ r∈allowedFrequencyShifts F.width,
    (∑ j : Fin K,⟪r,coordinate (F.e j)⟫_ℝ^2)≤1/(K:ℝ)
  oscillation : ∀ [IsFiniteMeasure (volume.restrict Ω)],∀ l∈Icc δ L,∀ a∈Icc δ L,
    |F.full Ω l-F.full Ω a|≤(C*|l-a|+ε)*quantumHeatScale Ω

/-- Uniform sharp-count oscillation. The constant is fixed before the number
of retained axes. Only the inner dimension threshold may depend on that number. -/
theorem exists_uniform_oscillation (t : ℝ) {δ : ℝ} (hδ : 0<δ) (L : ℝ)
    {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ K : ℕ in atTop,∀ᶠ d : ℕ in atTop,
      ∀ (Ω : Set (Ambient d)),MeasurableSet Ω → 0<volume Ω → volume Ω<⊤ →
        ∃ (U : Ambient d ≃ₗᵢ[ℝ] Ambient d) (F : QuantumFrame d K),
          (∃ σ : Equiv.Perm (Fin d), ∀ i, U (coordinate i) = coordinate (σ i)) ∧
          UniformOscillation F (U ⁻¹' Ω) t δ L C ε := by
  let η := ε/4
  have hη : 0<η := by unfold η; positivity
  obtain ⟨_,ρ,τ,hρ,hρ',_,_,_,K₀,hK₀⟩ :=
    exists_primaryActualJointComparison t 2 (by decide) (upper:=L) hδ hη
  obtain ⟨P,hP,hbound⟩ := exists_maskLeadingCoefficient_bound ρ t hδ L
  refine ⟨oscillationConstant t δ P,oscillationConstant_nn t hδ hP,?_⟩
  filter_upwards [eventually_ge_atTop K₀,eventually_oscillationScale t] with K hk hscale
  obtain ⟨J,R,hK,hR,hlift,net,m,_,hr,_,hs,az,haz,haz',B,hB,d₀,hd₀⟩ := hK₀ K hk
  let ss := familyList m
  have hR' : R=Real.sqrt ((K:ℝ)/2) := by rw [← hR,Real.sqrt_sq hr.le]
  filter_upwards [eventually_ge_atTop d₀,
    eventually_oscillationDimension t ρ hδ L P B haz hη 2 J ss] with d hd hdim
  obtain ⟨n,hn,rfl⟩ : ∃ n : ℕ, 0<n ∧ d=n+K+1 :=
    ⟨d-(K+1),by have := hdim.early; omega,by have := hdim.early; omega⟩
  let d := n+K+1
  obtain ⟨e,he,hfirst,horder⟩ := oscillation_coordinates hdim.early
  let coords := List.finRange d
  let width := primaryPairedManuscriptWidths coords e az
  have hw : ∀ i,0<width i := primaryPairedManuscriptWidths_pos coords e haz
  intro Ω hΩ hp hf
  have hj : J<d := by have := hdim.early; dsimp [d]; omega
  obtain ⟨hm,shift,hΩ',hf',hv,hh,hproj,hloss⟩ :=
    hd₀ n hn hd e he coords (List.nodup_finRange _) List.length_finRange hfirst horder d hj
      (by change d≤d^2; nlinarith only [Nat.one_le_iff_ne_zero.mpr (show d≠0 by omega)]) Ω hΩ hp hf
  let U := cyclicAmbientEquiv shift
  let Ω' := U ⁻¹' Ω
  have hp' : 0<volume Ω' := hp.trans_eq hv.symm
  let F : QuantumFrame d K := ⟨by dsimp [d]; omega,hK,e,he,t,R,hR',hscale.scale hR,
    2,le_rfl,width,hw,hm⟩
  have heq : quantumHeatScale Ω'=quantumHeatScale Ω := by
    unfold quantumHeatScale realVolume domainVolume
    rw [hv,hh]
  have hh' : heatDeficit Ω' ((d:ℝ)/2)=heatDeficit Ω ((d:ℝ)/2) := hh
  have D : OscillationFrame F Ω' coords ρ δ L P B az η J ss := by
    refine ⟨List.nodup_finRange _,List.length_finRange,horder,haz',rfl,hρ,hρ',
      hscale.main,hΩ',hp',hf',hB,?_,hδ,hbound,hlift,hscale.large,hs,hdim,?_⟩
    · rw [hh']
      exact hproj
    intro l hl hu sign
    rw [heq]
    exact hloss l hl hu sign true l hl
  refine ⟨U,F,⟨cyclicIndexEquiv shift,cyclicAmbientEquiv_coordinate shift⟩,rfl,hscale,hdim.dim,fun _ hr => D.shift hr,?_⟩
  intro inst l hl a ha
  apply abs_sub_le_iff.mpr
  have heps : 4*η=ε := by unfold η; ring
  rw [← heps]
  exact ⟨D.difference hl ha,by rw [abs_sub_comm]; exact D.difference ha hl⟩

end HighDimPolya

end
end
