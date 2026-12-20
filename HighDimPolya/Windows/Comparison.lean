/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Windows.Regularity
public import HighDimPolya.Windows.Retained
import Mathlib.Tactic

/-! # Regular windows and tail comparison -/

/-! ## Regular Band Average -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 250000

section
variable {n J K m : ℕ}
local notation "dim" => (n+((J+1)+K))

theorem QuantumFrame.regularBandAverage (F : QuantumFrame dim K)
    (hn : 0<n) (g : Fin ((J+1)+K) → Fin dim) (hg : Function.Injective g)
    (he : (fun i : Fin K => g (Fin.natAdd (J+1) i))=F.e)
    (hw : ∀ i : Fin (J+1),F.width (g (Fin.castAdd K i))=sourceYShiftWidth i.val)
    (hz : ∀ i,F.width (F.e i)≤1/(K:ℝ))
    (hscale : 32*((24:ℝ)+96/profileRatio F.t+1)≤K)
    (hdim : 4*K*(K+3)≤dim) (hretain : 4*(J+K+3)≤dim)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (band : PrimaryBandWindow m g hg ρ σ)
    {l : ℝ} (hl : 0<l) (hlarge : 4*(1+4/l)≤((dim:ℕ):ℝ)) (sign : Bool)
    {Ω : Set (Ambient dim)} [IsFiniteMeasure (volume.restrict Ω)]
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    {R : ℝ} (hR : 0≤R)
    (hproj : (∫ v,coordinateGaussianProjection (1/16) F.e v ∂fourierIntensityMeasure Ω)≤
      R*heatDeficit Ω (((dim:ℕ):ℝ)/2)/((dim:ℕ):ℝ))
    {ι : Type} [Fintype ι] (b : ι → QuantumWindow dim) (u : ι → Ambient K → ℝ) (C : ι → ℝ≥0)
    (hdu : ∀ i,Differentiable ℝ (u i)) (hb : ∀ i ξ,|u i ξ|≤1)
    (hC : ∀ i ξ,‖fderiv ℝ (u i) ξ‖₊≤C i)
    (hsum : ∀ ξ,(∑ i,u i ξ^4)≤2)
    (hrep : ∀ i ξ,(b i).val ξ=band.val ξ*u i (selectedCoordinates F.e ξ))
    {δ P a a' : ℝ} (hδ : 0<δ) (hP : maskLeadingCoefficient ρ F.t l ≤ P)
    (ha : δ≤a) (ha' : δ≤a') :
    (∑ i,|F.average Ω (F.corrected hl hlarge sign) (b i) a-F.average Ω F.trial (b i) a'|)≤
      (2/((dim:ℕ):ℝ)+|a-a'|)*primaryOscillationCharge F.t δ P R
        (∑ i,(2*(C i:ℝ))^2) dim J m*quantumHeatScale Ω := by
  let k := g (Fin.castAdd K (Fin.last J))
  have hfirst : F.width k=sourceYShiftWidth J := hw (Fin.last J)
  let f := fun i => F.relative Ω (F.corrected hl hlarge sign) (b i) a
  let f' := fun i => F.relative Ω F.trial (b i) a'
  refine quantumCenter_axis_comparison k hσ F.width F.hw Finset.univ f f'
    (fun i => F.relative_integrable Ω _ _ (hδ.trans_le ha))
    (fun i => F.relative_integrable Ω _ _ (hδ.trans_le ha')) ?_
  intro r hr y
  have hr' := hr.single_bound k F.width F.hw
  have hj := hr.single_zero k F.width
  have hwidth (i : Fin K) : |r (g (Fin.natAdd (J+1) i))|≤1/(K:ℝ) := by
    rw [show g (Fin.natAdd (J+1) i)=F.e i from congrFun he i]
    exact (hr' _).trans (hz i)
  let γ := physicalCenterRealGamma dim sign (boundedCenter y)
  have hγ := boundedCenter_small F.hd hl hlarge sign y
  have proj := hproj
  rw [← he] at proj
  have hh := retained_mask_oscillation hn F.hK g hg F.t hscale hdim hretain hρ hρ' hσ band r hj
    hwidth (bandFrame_frozen_norm g hg F hw hr') hl hs hp hf hR proj Finset.univ u C hdu hb hC hsum
    hδ hP ha ha' hγ
  have hnonneg := primaryOscillationCharge_nonneg F.t hδ ((maskLeadingCoefficient_nonneg _ _ _).trans hP)
    hR (by positivity : 0≤∑ i,(2*(C i:ℝ))^2) dim J m
  refine le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add_left (physicalCenterGamma_bounds F.hd sign
      (boundedCenter_abs y)).1 _) hnonneg) (quantumHeatScale_pos F.hd hs hp hf).le))
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg abs
  let D := bandPrimaryProfileData (m := m) F.hK g hg F.t
    (primaryProfile_scale_of_power (k := 24) (M := 24) (by norm_num)
      (primary_frozenZ_scale_twentyFour hscale)) hρ hρ' hσ band
  let Q := primarySupportFrame g hg
  let T := (D.freezeY r hj).withMask (fun ξ => u i (Q ξ).1.1)
    ((hdu i).continuous.measurable.comp Q.continuous.measurable.fst.fst)
    (fun ξ => hb i (Q ξ).1.1)
  have hQr (ξ : Ambient dim) : (Q ξ).1.1=selectedCoordinates F.e ξ := by
    ext j
    exact (primarySupportFrame_lift_coordinate g hg ξ j).trans (congrArg ξ.ofLp (congrFun he j))
  have hbr : T.b=(b i).val := by
    funext ξ
    change band.val ξ*u i (Q ξ).1.1=_
    rw [hQr,hrep]
  have ht : T.r=r := zero_add r
  have htr : AdmissibleFrozenShift {T.j} F.width T.r := ht.symm ▸ hr
  have h := F.axis_relative hs T rfl rfl F.hR.symm he hbr hl hlarge sign htr J hfirst a a' y
  rw [ht] at h
  exact h

end
end HighDimPolya

end
end

/-! ## Window Balance -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {d K : ℕ}

def QuantumWindow.prod (b u : QuantumWindow d) : QuantumWindow d where
  val ξ := b.val ξ*u.val ξ
  meas := b.meas.mul u.meas
  bound ξ := by
    rw [abs_mul]
    exact (mul_le_mul (b.bound ξ) (u.bound ξ) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

namespace FlatCutTree
variable (T : FlatCutTree d) (f : QuantumWindow d → ℝ)
def balance := (∑ i : T.Leaf,f (T.outputWindow i)) - ∑ j : T.Node,f (T.overlapWindow j)
def childBalance (b : QuantumWindow d) := T.balance (fun u => f (b.prod u))

theorem leaf_childBalance (b : QuantumWindow d) : (leaf : FlatCutTree d).childBalance f b = f b := by
  let : IsEmpty ((leaf : FlatCutTree d).Node) := inferInstanceAs (IsEmpty Empty)
  let : Unique ((leaf : FlatCutTree d).Leaf) := inferInstanceAs (Unique Unit)
  unfold childBalance balance
  rw [Fintype.sum_unique,Fintype.sum_empty,sub_zero]
  apply congrArg f
  apply QuantumWindow.ext
  funext ξ
  change b.val ξ*SourceCellMask.outputWeight .leaf () ξ=b.val ξ
  simp [SourceCellMask.outputWeight,fromOne_leaf_weight,leafCuts]

theorem balance_bind (g : T.Leaf → FlatCutTree d) :
    (T.bind g).balance f =
      (∑ i : T.Leaf,(g i).childBalance f (T.outputWindow i)) -
        ∑ j : T.Node,f (T.overlapWindow j) := by
  have h1 (i : T.Leaf) (j : (g i).Leaf) :
      (T.bind g).outputWindow (T.bindLeafEquiv g ⟨i,j⟩) =
        (T.outputWindow i).prod ((g i).outputWindow j) :=
    QuantumWindow.ext (funext (T.bindLeaf_weight g i j))
  have h2 (j : T.Node) :
      (T.bind g).overlapWindow (T.bindNodeEquiv g (.inl j)) = T.overlapWindow j :=
    QuantumWindow.ext (funext (T.bindNode_old_weight g j))
  have h3 (i : T.Leaf) (j : (g i).Node) :
      (T.bind g).overlapWindow (T.bindNodeEquiv g (.inr ⟨i,j⟩)) =
        (T.outputWindow i).prod ((g i).overlapWindow j) :=
    QuantumWindow.ext (funext (T.bindNode_new_weight g i j))
  unfold childBalance balance
  rw [← (T.bindLeafEquiv g).sum_comp (fun i => f ((T.bind g).outputWindow i)),
    ← (T.bindNodeEquiv g).sum_comp (fun j => f ((T.bind g).overlapWindow j)),
    Fintype.sum_sum_type]
  simp only [Fintype.sum_sigma,h1,h2,h3,Finset.sum_sub_distrib]
  ring

theorem abs_balance_le :
    |T.balance f| ≤ (∑ i : T.Leaf,|f (T.outputWindow i)|) +
      ∑ j : T.Node,|f (T.overlapWindow j)| :=
  (abs_sub _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _))

end FlatCutTree

theorem QuantumFrame.balance_diff (F : QuantumFrame d K) (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] (T : FlatCutTree d)
    (G G' : QuantumParameterFamily d (Ambient d × ℝ))
    {a a' : ℝ} (ha : 0<a) (ha' : 0<a') :
    F.signed Ω T G a-F.signed Ω T G' a' =
      T.balance (fun b => F.average Ω G b a-F.average Ω G' b a') := by
  rw [F.signed_eq Ω T G ha,F.signed_eq Ω T G' ha']
  simp only [FlatCutTree.balance,Finset.sum_sub_distrib]
  ring
end HighDimPolya

end
end

/-! ## Cell Smooth -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical NNReal ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

structure RetainedCut (K : ℕ) where
  val : Ambient K → ℝ
  smooth : ContDiff ℝ 1 val
  bound : ∀ z,0≤val z ∧ val z≤1
  compact : HasCompactSupport (fderiv ℝ val)

namespace RetainedCut
variable {K : ℕ} (c : RetainedCut K)

theorem exists_derivative_bound : ∃ A : ℝ≥0,∀ z,‖fderiv ℝ c.val z‖₊≤A := by
  obtain ⟨B,hB⟩ := c.compact.exists_bound_of_continuous (c.smooth.continuous_fderiv (by norm_num))
  exact ⟨⟨max B 0,le_max_right _ _⟩,fun z => NNReal.coe_le_coe.mp ((hB z).trans (le_max_left _ _))⟩

def slope := Classical.choose c.exists_derivative_bound

theorem slope_bound : ∀ z,‖fderiv ℝ c.val z‖₊≤c.slope :=
  Classical.choose_spec c.exists_derivative_bound
end RetainedCut

namespace SourceCellMask
variable {K : ℕ} (s : SourceCellMask K) (ss : List (SourceCellMask K))

theorem high_smooth : ContDiff ℝ 1 s.high :=
  (contDiff_flatSplitHigh _ _ (n := 1)).comp (s.smooth.of_le (by simp))
theorem low_smooth : ContDiff ℝ 1 s.low :=
  (contDiff_flatSplitLow _ _ (n := 1)).comp (s.smooth.of_le (by simp))

theorem high_compact : HasCompactSupport s.high :=
  s.compact.comp_left (g := flatSplitHigh (1/2) (1/8))
    (flatSplitHigh_eq_zero (by norm_num) (by norm_num))

theorem low_compact : HasCompactSupport (fun z => s.low z-1) := by
  apply s.compact.comp_left (g := fun x => flatSplitLow (1/2) (1/8) x-1)
  exact sub_eq_zero.mpr (flatSplitLow_eq_one (by norm_num) (by norm_num))

theorem residual_smooth : ContDiff ℝ 1 (residual ss) := by
  induction ss with
  | nil => exact contDiff_const (c := 1)
  | cons s ss ih => exact s.low_smooth.mul ih

theorem residual_compact : HasCompactSupport (fun z => residual ss z-1) := by
  induction ss with
  | nil =>
    simp only [residual,List.map_nil,List.prod_nil,sub_self]
    exact HasCompactSupport.zero
  | cons s ss ih =>
    have he : (fun z => residual (s::ss) z-1)=
        (fun z => s.low z-1)*residual ss+(fun z => residual ss z-1) := by
      funext z
      change s.low z*residual ss z-1=(s.low z-1)*residual ss z+(residual ss z-1)
      ring
    rw [he]
    exact s.low_compact.mul_right.add ih

def retainedOut : Option (Fin ss.length) → RetainedCut K
  | some i => ⟨ss[i].high,ss[i].high_smooth,ss[i].high_bounds,ss[i].high_compact.fderiv ℝ⟩
  | none => ⟨residual ss,residual_smooth ss,residual_bounds ss,by
      have he : fderiv ℝ (fun z => residual ss z-1)=fderiv ℝ (residual ss) :=
        funext (fun _ => fderiv_sub_const (1:ℝ))
      rw [← he]
      exact (residual_compact ss).fderiv ℝ⟩

def retainedIn (i : Fin ss.length) : RetainedCut K :=
  ⟨ss[i].overlap,ss[i].high_smooth.mul ss[i].low_smooth,ss[i].overlap_bounds,
    (ss[i].high_compact.mul_right (f' := ss[i].low)).fderiv ℝ⟩

theorem retainedOut_fourth (hs : DisjointFamily ss) (z : Ambient K) :
    (∑ i,(retainedOut ss i).val z^4)≤2 := by
  rw [Fintype.sum_option]
  have h₁ := sum_fourth_le_one ss hs z (fun s => s.high z)
    (fun s => s.high_bounds _) (fun s => s.high_eq_zero)
  have h₂ := pow_le_pow_left₀ (residual_bounds ss z).1 (residual_bounds ss z).2 4
  simp only [retainedOut]
  norm_num at h₂
  linarith

theorem retainedIn_fourth (hs : DisjointFamily ss) (z : Ambient K) :
    (∑ i,(retainedIn ss i).val z^4)≤2 :=
  (sum_fourth_le_one ss hs z (fun s => s.overlap z) (fun s => s.overlap_bounds _)
    (fun s h => by simp [overlap,s.high_eq_zero h])).trans (by norm_num)
end SourceCellMask
end HighDimPolya

end
end

/-! ## Window Comparison -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000

variable {d K : ℕ}

structure WindowComparison (F : QuantumFrame d K) (Ω : Set (Ambient d)) (coords : List (Fin d))
    (ρ δ P R : ℝ) where
  nodup : coords.Nodup
  len : coords.length=d
  order : ∀ (pre suffix : List (Fin d)) (axis : Fin d), coords=pre++axis::suffix →
    (axis∈range F.e ↔ d-K≤pre.length)
  az : ℝ
  haz : az≤1/(K:ℝ)
  widths : F.width=primaryPairedManuscriptWidths coords F.e az
  hρ : 0<ρ
  hρ' : ρ<1/200
  hscale : 32*((24:ℝ)+96/profileRatio F.t+1)≤K
  hdim : 4*K*(K+3)≤d
  hs : MeasurableSet Ω
  hp : 0<volume Ω
  hf : volume Ω<⊤
  hR : 0≤R
  hproj : (∫ v,coordinateGaussianProjection (1/16) F.e v ∂fourierIntensityMeasure Ω)≤
    R*heatDeficit Ω ((d:ℝ)/2)/(d:ℝ)
  hδ : 0<δ
  l : ℝ
  hl : 0<l
  hδl : δ≤l
  hP : maskLeadingCoefficient ρ F.t l ≤ P
  hlarge : 4*(1+4/l)≤(d:ℝ)
  sign : Bool
  a : ℝ
  a' : ℝ
  ha : δ≤a
  ha' : δ≤a'

namespace WindowComparison
variable {F : QuantumFrame d K} {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)]
  {coords : List (Fin d)} {ρ δ P R : ℝ} (D : WindowComparison F Ω coords ρ δ P R)

def gap (b : QuantumWindow d) :=
  F.average Ω (F.corrected D.hl D.hlarge D.sign) b D.a-F.average Ω F.trial b D.a'

def charge (S : ℝ) (j m : ℕ) :=
  (2/(d:ℝ)+|D.a-D.a'|)*primaryOscillationCharge F.t δ P R S d j m*quantumHeatScale Ω

omit [IsFiniteMeasure (volume.restrict Ω)] in
theorem positive_heat (D : WindowComparison F Ω coords ρ δ P R) : 0<quantumHeatScale Ω :=
  quantumHeatScale_pos F.hd D.hs D.hp D.hf

omit [IsFiniteMeasure (volume.restrict Ω)] in
theorem charge_nonneg {S : ℝ} (hS : 0≤S) (j m : ℕ) : 0≤D.charge S j m :=
  mul_nonneg (mul_nonneg (by positivity) (primaryOscillationCharge_nonneg F.t D.hδ
    ((maskLeadingCoefficient_nonneg _ _ _).trans D.hP) D.hR hS d j m)) D.positive_heat.le

theorem signed_diff (T : FlatCutTree d) :
    F.signed Ω T (F.corrected D.hl D.hlarge D.sign) D.a -
      F.signed Ω T F.trial D.a' = T.balance D.gap :=
  F.balance_diff Ω T _ _ (D.hδ.trans_le D.ha) (D.hδ.trans_le D.ha')

variable {j m : ℕ} {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {b : QuantumWindow d}
    (h : RegularPrimaryWindow coords j m ρ σ b) (hj : 4*(j+K+3)≤d)

include hσ h hj in
theorem regular {ι : Type} [Fintype ι] (w : ι → QuantumWindow d) (u : ι → Ambient K → ℝ)
    (C : ι → ℝ≥0) (hdu : ∀ i,Differentiable ℝ (u i)) (hb : ∀ i ξ,|u i ξ|≤1)
    (hC : ∀ i ξ,‖fderiv ℝ (u i) ξ‖₊≤C i)
    (hsum : ∀ ξ,(∑ i,u i ξ^4)≤2)
    (hrep : ∀ i ξ,(w i).val ξ=b.val ξ*u i (selectedCoordinates F.e ξ)) :
    (∑ i,|D.gap (w i)|)≤D.charge (∑ i,(2*(C i:ℝ))^2) j m := by
  obtain ⟨n,hn,rfl⟩ : ∃ n,0<n ∧ d=n+(j+1+K) := ⟨d-(j+1+K),by omega,by omega⟩
  have hY := primaryEarlyAxis_disjoint D.order (J := j) (by omega)
  let g := primaryPrefixProjection coords h.length F.e
  have hg := primaryPrefixProjection_injective coords D.nodup h.length F.e F.he hY
  have he : (fun i : Fin K => g (Fin.natAdd (j+1) i))=F.e := by
    funext i
    simp only [g,primaryPrefixProjection,Fin.addCases_right]
  have hw (i : Fin (j+1)) : F.width (g (Fin.castAdd K i))=sourceYShiftWidth i.val := by
    rw [D.widths]
    simp only [g,primaryPrefixProjection,Fin.addCases_left]
    exact primaryPairedManuscriptWidths_early coords D.nodup h.length F.e hY D.az i
  have hz (i : Fin K) : F.width (F.e i)≤1/(K:ℝ) := by
    rw [D.widths,primaryPairedManuscriptWidths_retained]
    exact D.haz
  exact F.regularBandAverage hn g hg he hw hz D.hscale D.hdim hj D.hρ D.hρ' hσ (h.band hσ F.e hg)
    D.hl D.hlarge D.sign D.hs D.hp D.hf D.hR D.hproj w u C hdu hb hC hsum hrep D.hδ D.hP D.ha D.ha'

include hσ h hj in
theorem single : |D.gap b|≤D.charge 0 j m := by
  have hh := D.regular hσ h hj (fun _ : Unit => b) (fun _ _ => 1) (fun _ => 0)
    (fun _ => differentiable_const _) (by simp) (by simp) (by norm_num) (by simp)
  simpa using hh

end WindowComparison
end HighDimPolya

end
end

/-! ## Window Cut Tree -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set SourceCellMask
open scoped Classical ENNReal NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 250000

def retainedSlopeSum {K : ℕ} {ι : Type} [Fintype ι] (c : ι → RetainedCut K) :=
  ∑ i,(2*((c i).slope:ℝ))^2

namespace WindowComparison
variable {d K j m : ℕ} {F : QuantumFrame d K} {Ω : Set (Ambient d)}
  [IsFiniteMeasure (volume.restrict Ω)] {coords : List (Fin d)} {ρ δ P R : ℝ}
  (D : WindowComparison F Ω coords ρ δ P R)
  {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {b : QuantumWindow d}
  (h : RegularPrimaryWindow coords j m ρ σ b) (hj : 4*(j+K+3)≤d)

include hσ h hj
theorem family {ι : Type} [Fintype ι] (w : ι → QuantumWindow d) (c : ι → RetainedCut K)
    (hsum : ∀ ξ,(∑ i,(c i).val ξ^4)≤2)
    (hrep : ∀ i ξ,(w i).val ξ=(c i).val (selectedCoordinates F.e ξ)) :
    (∑ i,|D.gap (b.prod (w i))|)≤D.charge (retainedSlopeSum c) j m :=
  D.regular hσ h hj (fun i => b.prod (w i)) (fun i => (c i).val) (fun i => (c i).slope)
    (fun i => (c i).smooth.differentiable (by norm_num))
    (fun i z => (abs_of_nonneg ((c i).bound z).1).le.trans ((c i).bound z).2)
    (fun i => (c i).slope_bound) hsum (fun i ξ => congrArg (b.val ξ * ·) (hrep i ξ))

theorem refined (ss : List (SourceCellMask K)) (hs : DisjointFamily ss) :
    |(cutTree F.e ss).childBalance D.gap b|≤
      D.charge (retainedSlopeSum (retainedOut ss)) j m +
      D.charge (retainedSlopeSum (retainedIn ss)) j m := by
  let T := cutTree F.e ss
  apply (T.abs_balance_le (fun u => D.gap (b.prod u))).trans
  apply add_le_add
  · rw [← (leafEquiv F.e ss).sum_comp (fun i => |D.gap (b.prod (T.outputWindow i))|)]
    apply D.family hσ h hj (fun i => T.outputWindow (leafEquiv F.e ss i))
      (retainedOut ss) (retainedOut_fourth ss hs)
    intro i ξ
    cases i with
    | none => exact cutTree_residual F.e ss ξ
    | some i => exact cutTree_cell F.e ss hs i ξ
  · rw [← (nodeEquiv F.e ss).sum_comp (fun i => |D.gap (b.prod (T.overlapWindow i))|)]
    exact D.family hσ h hj (fun i => T.overlapWindow (nodeEquiv F.e ss i))
      (retainedIn ss) (retainedIn_fourth ss hs) (cutTree_overlap F.e ss hs)
end WindowComparison
end HighDimPolya

end
end

/-! ## Window Leading Bound -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set SourceCellMask Filter
open scoped Classical ENNReal NNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def windowMass := primaryPolynomialLabelMass (1/32) 20

theorem windowMass_pos (j m : ℕ) : 0<windowMass j m := by
  unfold windowMass primaryPolynomialLabelMass
  positivity

def WindowRemainderSmall (t R S : ℝ) (d j m : ℕ) :=
  primaryLabelGrowth j m*maskRemainderCoefficient t*S*R/(d:ℝ) ≤ windowMass j m

theorem eventually_windowRemainderSmall (t R S : ℝ) (J : ℕ) :
    ∀ᶠ d : ℕ in atTop,∀ j≤J,∀ m≤J,WindowRemainderSmall t R S d j m := by
  suffices ∀ᶠ d : ℕ in atTop,∀ j∈Finset.range (J+1),∀ m∈Finset.range (J+1),
      WindowRemainderSmall t R S d j m by
    simpa only [Finset.mem_range,Nat.lt_succ_iff] using this
  apply (Finset.eventually_all _).mpr
  intro j _
  apply (Finset.eventually_all _).mpr
  intro m _
  have ht : Tendsto (fun d : ℕ => primaryLabelGrowth j m*maskRemainderCoefficient t*S*R/(d:ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact (ht.eventually_lt_const (windowMass_pos j m)).mono (fun _ h => h.le)

def WindowRefinementSmall {K : ℕ} (t R : ℝ) (ss : List (SourceCellMask K)) (J d : ℕ) :=
  ∀ j≤J,∀ m≤J,WindowRemainderSmall t R (retainedSlopeSum (retainedOut ss)) d j m ∧
    WindowRemainderSmall t R (retainedSlopeSum (retainedIn ss)) d j m

theorem eventually_windowRefinementSmall {K : ℕ} (t R : ℝ) (ss : List (SourceCellMask K)) (J : ℕ) :
    ∀ᶠ d : ℕ in atTop,WindowRefinementSmall t R ss J d := by
  filter_upwards [eventually_windowRemainderSmall t R (retainedSlopeSum (retainedOut ss)) J,
    eventually_windowRemainderSmall t R (retainedSlopeSum (retainedIn ss)) J] with d h₁ h₂
  exact fun j hj m hm => ⟨h₁ j hj m hm,h₂ j hj m hm⟩

namespace WindowComparison
variable {d K j m : ℕ} {F : QuantumFrame d K} {Ω : Set (Ambient d)}
  [IsFiniteMeasure (volume.restrict Ω)] {coords : List (Fin d)} {ρ δ P R : ℝ}
  (D : WindowComparison F Ω coords ρ δ P R)

def lead := (2/(d:ℝ)+|D.a-D.a'|)*(primaryAverageConstant F.t δ*(P+1))*quantumHeatScale Ω
omit [IsFiniteMeasure (volume.restrict Ω)] in
theorem lead_nonneg : 0≤D.lead := by
  have hP := (maskLeadingCoefficient_nonneg _ _ _).trans D.hP
  unfold lead
  positivity [D.positive_heat,primaryAverageConstant_nonneg D.hδ F.t]

omit [IsFiniteMeasure (volume.restrict Ω)] in
theorem charge_le {S : ℝ} (hS : WindowRemainderSmall F.t R S d j m) :
    D.charge S j m≤D.lead*windowMass j m := by
  unfold WindowRemainderSmall at hS
  have hh := add_le_add_right hS (P*windowMass j m)
  have h₁ : primaryOscillationCharge F.t δ P R S d j m≤
      primaryAverageConstant F.t δ*((P+1)*windowMass j m) := by
    unfold primaryOscillationCharge
    rw [add_mul,one_mul]
    exact mul_le_mul_of_nonneg_left hh (primaryAverageConstant_nonneg D.hδ F.t)
  unfold charge lead
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁
    (show 0≤2/(d:ℝ)+|D.a-D.a'| by positivity)) D.positive_heat.le).trans_eq
  ring

omit [IsFiniteMeasure (volume.restrict Ω)] in
theorem charge_zero (j m : ℕ) : D.charge 0 j m≤D.lead*windowMass j m :=
  D.charge_le (by simpa [WindowRemainderSmall] using (windowMass_pos j m).le)

variable {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {b : QuantumWindow d}
  (h : RegularPrimaryWindow coords j m ρ σ b) (hj : 4*(j+K+3)≤d)

include hσ h hj in
theorem early : |D.gap b|≤D.lead*windowMass j m :=
  (D.single hσ h hj).trans (D.charge_zero _ _)

include hσ h hj in
theorem earlyRefined {J : ℕ} (ss : List (SourceCellMask K)) (hs : DisjointFamily ss)
    (hsmall : WindowRefinementSmall F.t R ss J d) (hj' : j≤J) (hm : m≤J) :
    |(cutTree F.e ss).childBalance D.gap b|≤(2*D.lead)*windowMass j m := by
  have h₀ := hsmall j hj' m hm
  apply (D.refined hσ h hj ss hs).trans
  rw [mul_assoc,two_mul]
  exact add_le_add (D.charge_le h₀.1) (D.charge_le h₀.2)

end WindowComparison
end HighDimPolya

end
end

/-! ## Window Tail -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

def WindowTailSmall (t : ℝ) (M : ℕ) (δ : ℝ) (d : ℕ) :=
  3*(primaryTailMajorantConstant t M (1001/1000)*Real.exp (-(d:ℝ)/2))/2≤δ/2

theorem eventually_windowTailSmall (t : ℝ) (M : ℕ) {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ d in atTop,WindowTailSmall t M δ d := by
  obtain ⟨N,hN⟩ := exists_primaryTail_reference_dimension t M (1001/1000) hδ
  refine eventually_atTop.mpr ⟨N,fun d hd => ?_⟩
  have hcap : 0≤primaryTailMajorantConstant t M (1001/1000)*Real.exp (-(d:ℝ)/2) :=
    mul_nonneg (mul_nonneg
      (mul_nonneg (shiftMajorantConstant_nonneg _ _) (fixedPowerShellConstant_pos _).le)
        (Real.exp_pos _).le) (Real.exp_pos _).le
  have hle : 3/2≤6*Real.exp 8 := by linarith [Real.add_one_le_exp 8]
  unfold WindowTailSmall
  linarith only [mul_le_mul_of_nonneg_right hle hcap,hN d hd]

variable {d K : ℕ} {F : QuantumFrame d K} {Ω : Set (Ambient d)}
  [IsFiniteMeasure (volume.restrict Ω)] {coords : List (Fin d)} {ρ δ P R : ℝ}

theorem QuantumFrame.average_gap_zero (F : QuantumFrame d K) (hs : MeasurableSet Ω)
    (G : QuantumParameterFamily d (Ambient d × ℝ)) (b : QuantumWindow d) {a : ℝ}
    (hδ : 0<δ) (ha : δ≤a) (h : ∀ ξ,b.val ξ≠0 → G.bound.val ξ≤δ/2) :
    F.average Ω G b a=0 := by
  have he (p : Ambient d × ℝ) : F.relative Ω G b a p=0 := by
    apply IntegrableQuantumSymbol.unitRelative_gap _ hs _ _ _ _ ((half_lt_self hδ).trans_le ha)
    intro ξ
    change (G.sym p).val ξ*b.val ξ^2≤δ/2
    by_cases hz : b.val ξ=0
    · simp [hz, (half_pos hδ).le]
    have hsq : b.val ξ^2≤1 := by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (b.bound ξ) 2
    exact (mul_le_of_le_one_right ((G.sym p).nonneg ξ) hsq).trans ((G.le p ξ).trans (h ξ hz))
  simp [average,he]

namespace WindowComparison
variable (D : WindowComparison F Ω coords ρ δ P R)

omit [IsFiniteMeasure (volume.restrict Ω)] in
theorem width_sum (D : WindowComparison F Ω coords ρ δ P R) : (∑ k,F.width k)≤1001/1000 := by
  rw [D.widths]
  exact sum_primaryPairedManuscriptWidths_le coords D.nodup D.len F.e F.he F.hK D.haz

theorem tail (hscale : 16*shiftMajorantLiftExponent F.t F.M≤(K:ℝ))
    (hsmall : WindowTailSmall F.t F.M δ d)
    (b : QuantumWindow d) (hb : ∀ ξ,b.val ξ≠0 → (d:ℝ)≤‖ξ‖^2) : D.gap b=0 := by
  have he : F.R^2=(K:ℝ)/2 := by rw [F.hR,Real.sq_sqrt (by positivity)]
  have h₁ (ξ) (h : b.val ξ≠0) : (F.corrected D.hl D.hlarge D.sign).bound.val ξ≤δ/2 := by
    have ht := sourceShiftMajorant_tail_uniform_bound F.t F.R F.M F.e F.hK he F.he hscale
      F.width (fun i => (F.hw i).le) _ D.width_sum ξ (hb ξ h)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ)≤3))
      (by norm_num : (0:ℝ)≤2)).trans hsmall
  have h₂ (ξ) (h : b.val ξ≠0) : F.trial.bound.val ξ≤δ/2 := by
    have hc : 3*F.trial.bound.val ξ/2≤δ/2 := h₁ ξ h
    linarith only [hc,F.trial.bound.nonneg ξ]
  rw [gap,F.average_gap_zero D.hs _ b D.hδ D.ha h₁,F.average_gap_zero D.hs _ b D.hδ D.ha' h₂,sub_self]

theorem tail_output (hscale : 16*shiftMajorantLiftExponent F.t F.M≤(K:ℝ))
    (hsmall : WindowTailSmall F.t F.M δ d) (count : ℕ) (hc : d≤count^2)
    (i : (primaryGlobalFlatTree coords count ρ D.hρ).Leaf) (p : PrimaryGlobalLabel)
    (hi : primaryGlobalLeafCode coords count ρ D.hρ 0 i=some p) (ht : p.isTail count) :
    D.gap ((primaryGlobalFlatTree coords count ρ D.hρ).outputWindow i)=0 := by
  obtain ⟨_,k,_,_,_,_,hs⟩ := primaryGlobalMain_support coords count ρ D.hρ i p hi ht.1
  apply D.tail hscale hsmall
  intro ξ h
  have hh := (hs ξ h).2.1
  rw [ht.2] at hh
  have hsign : primaryLabelSign p.1.2*ξ k≤|ξ k| := by
    rcases primaryLabelSign_cases p.1.2 with he | he
    · simpa [he] using le_abs_self (ξ k)
    · simpa [he] using neg_le_abs (ξ k)
  have hnorm : |ξ k|≤‖ξ‖ := PiLp.norm_apply_le ξ k
  have hle : (count:ℝ)≤‖ξ‖ := by linarith only [hh,hsign,hnorm,D.hρ]
  exact (show (d:ℝ)≤(count:ℝ)^2 by exact_mod_cast hc).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2)

end WindowComparison
end HighDimPolya

end
end

/-! ## Coarse Profile Cap -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

def coarseRadius (t : ℝ) (d : ℕ) :=
  40+4*|t|+2/profileRatio t+profile t+4*(d:ℝ)
def coarseProfileCap (t : ℝ) (d : ℕ) :=
  (4*coarseRadius t d)^4*coarseRadius t d+4^4*fixedPowerShellConstant 4

theorem coarseRadius_lower (t : ℝ) (d : ℕ) :
    40+4*(d:ℝ)≤coarseRadius t d := by
  have h : 0<2/profileRatio t := by positivity [profileRatio_pos t]
  unfold coarseRadius
  linarith [abs_nonneg t,profile_pos t]

theorem coarseRadius_pos (t : ℝ) (d : ℕ) : 0<coarseRadius t d :=
  lt_of_lt_of_le (by positivity) (coarseRadius_lower t d)

theorem coarseProfileCap_pos (t : ℝ) (d : ℕ) : 0<coarseProfileCap t d := by
  unfold coarseProfileCap
  positivity [coarseRadius_pos t d,fixedPowerShellConstant_pos 4]

theorem coarseProfileCap_aux (t : ℝ) (d : ℕ) {s B q : ℝ}
    (hs : 0≤ s) (hB : 0≤B) (hbu : B≤19+2*s)
    (hq : 0≤q) (hu : q≤coarseRadius t d)
    (hg : q≤Real.exp (coarseRadius t d-2*s)) :
    (1+B)^2*(1+|s-(d:ℝ)/2|)^2*q ≤ coarseProfileCap t d := by
  let L := coarseRadius t d
  have hL : 40+4*(d:ℝ)≤ L := coarseRadius_lower t d
  have hL0 : 0<L := coarseRadius_pos t d
  have hd : 0≤(d:ℝ) := Nat.cast_nonneg _
  have ha : |s-(d:ℝ)/2|≤ s+(d:ℝ)/2 := abs_le.mpr (by constructor <;> linarith)
  have hgen (a : ℝ) (h : L≤a) (h' : s≤a) :
      (1+B)^2*(1+|s-(d:ℝ)/2|)^2≤(4*a)^4 := by
    have h1 : 1+B≤4*a := by linarith
    have h2 : 1+|s-(d:ℝ)/2|≤4*a := by linarith
    rw [show (4*a)^4=(4*a)^2*(4*a)^2 by ring]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1 _) (pow_le_pow_left₀ (by positivity) h2 _)
      (sq_nonneg _) (sq_nonneg _)
  rcases le_total s L with h|h
  · exact (mul_le_mul (hgen L le_rfl h) hu hq (by positivity)).trans
      (le_add_of_nonneg_right (by positivity [fixedPowerShellConstant_pos 4]))
  apply le_trans _ (le_add_of_nonneg_left (a := 4^4*fixedPowerShellConstant 4)
    (show 0≤(4*L)^4*L by positivity))
  have hpow : s^4 ≤ fixedPowerShellConstant 4*Real.exp (s/4) := by
    have hp := fixedPowerShell_polynomial 4 s
    rw [abs_of_nonneg hs] at hp
    exact (pow_le_pow_left₀ hs (by linarith : s≤1+s) 4).trans hp
  calc
    _ ≤ (4*s)^4*Real.exp (L-2*s) := mul_le_mul (hgen s h le_rfl) hg hq (by positivity)
    _ ≤ 4^4*(fixedPowerShellConstant 4*Real.exp (s/4))*Real.exp (L-2*s) := by
      rw [mul_pow]
      gcongr
    _ = 4^4*fixedPowerShellConstant 4*Real.exp (s/4+(L-2*s)) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity [fixedPowerShellConstant_pos 4])
      (Real.exp_le_one_iff.mpr (by linarith))

namespace QuantumFrame
variable {d K : ℕ} (F : QuantumFrame d K)

theorem lift_sq : F.R^2=(K:ℝ)/2 := by rw [F.hR,Real.sq_sqrt (by positivity)]

theorem weighted_profile_cap {r : Ambient d} (hr : ‖r‖≤3) (ξ : Ambient d) :
    (1+gradientLiftWeight F.R F.e ξ)^2*(1+|‖ξ+r‖^2-(d:ℝ)/2|)^2*
      liftedTrialSymbol ((d:ℝ)/2) F.t F.R F.e r ξ ≤ coarseProfileCap F.t d := by
  have hL : 0<2/profileRatio F.t := by positivity [profileRatio_pos F.t]
  have hd : 0≤(d:ℝ) := Nat.cast_nonneg _
  have hK : (1:ℝ)≤K := by exact_mod_cast F.hK
  have hr2 : ‖r‖^2≤9 := by nlinarith only [hr,norm_nonneg r]
  apply coarseProfileCap_aux _ _ (sq_nonneg _)
    (gradientLiftWeight_pos _ _ _).le _ (liftedTrialSymbol_pos _ _ _ _ _ _).le
  · apply (liftedTrialSymbol_bound _ _ _ _ _ _).trans
    rw [abs_of_nonneg (by positivity : 0≤(d:ℝ)/2)]
    unfold coarseRadius
    have he := profile_le_abs_add_one (F.t+2*((d:ℝ)/2))
    have he' := abs_add_le F.t (2*((d:ℝ)/2))
    rw [abs_of_nonneg (by positivity : 0≤2*((d:ℝ)/2))] at he'
    linarith [abs_nonneg F.t]
  · apply (liftedTrialSymbol_gaussian_bound _ _ _ F.hscale _ F.he _ _).trans
    rw [abs_of_nonneg (by positivity : 0≤(d:ℝ)/2)]
    apply (div_le_self (Real.exp_pos _).le (by norm_num : (1:ℝ)≤4)).trans
    apply Real.exp_le_exp.mpr
    unfold coarseRadius
    linarith only [hr2,profile_pos F.t]
  · have h := gradientLiftWeight_le_norm F.R F.e F.he ξ
    rw [F.lift_sq,show (2:ℝ)*((K:ℝ)/2)=K by ring] at h
    have hnorm : ‖ξ‖≤‖ξ+r‖+‖r‖ := by simpa using norm_sub_le (ξ+r) r
    have hh := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith only [h,div_le_self (sq_nonneg ‖ξ‖) hK,hh,hr2,sq_nonneg (‖ξ+r‖-‖r‖)]

end QuantumFrame
end HighDimPolya

end
end

/-! ## Coarse Prefix Mass -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {d K m : ℕ}

def coarsePrefixConstant (t : ℝ) (M : ℕ) := 2*primaryShiftMajorantSliceConstant t M (1001/1000)
theorem coarsePrefixConstant_nonneg (t : ℝ) (M : ℕ) : 0≤coarsePrefixConstant t M :=
  mul_nonneg (by norm_num) (primaryShiftMajorantSliceConstant_nonneg _ _ _)

def LowPrefix (coords : List (Fin d)) (m : ℕ) (b : QuantumWindow d) : Prop :=
  ∃ pre i suffix, coords=pre++i::suffix ∧ d/8≤pre.length ∧
    ∀ ξ,b.val ξ≠0 → (∀ k∈pre,|ξ k|≤1/10) ∧ (m:ℝ)^2≤(ξ i)^2

theorem RegularPrimaryWindow.low {coords : List (Fin d)} {ρ σ : ℝ} {j : ℕ} {b : QuantumWindow d}
    (h : RegularPrimaryWindow coords j m ρ σ b) (hj : d/8≤j) (hσ : σ=1 ∨ σ=-1) :
    LowPrefix coords m b := by
  obtain ⟨pre,i,suffix,hcoords,rfl,hs⟩ := h.shape
  refine ⟨pre,i,suffix,hcoords,hj,fun ξ hb => ⟨(hs ξ hb).1,?_⟩⟩
  have hh : (m:ℝ)≤σ*ξ i := by linarith only [(hs ξ hb).2.1]
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2
  rcases hσ with rfl | rfl <;> simpa using hp

namespace QuantumFrame
variable (F : QuantumFrame d K)

def localMajorant (b : QuantumWindow d) (ξ : Ambient d) :=
  if b.val ξ≠0 then F.trial.bound.val ξ else 0

theorem localMajorant_nn (b : QuantumWindow d) (ξ : Ambient d) : 0≤F.localMajorant b ξ := by
  unfold localMajorant
  split
  · exact F.trial.bound.nonneg ξ
  · exact le_rfl

theorem localMajorant_integrable (b : QuantumWindow d) :
    Integrable (F.localMajorant b) (angularFrequencyMeasure d) :=
  by
    have hi : Integrable ({x | b.val x≠0}.indicator F.trial.bound.val) (angularFrequencyMeasure d) :=
      F.trial.bound.integrable.indicator (measurableSet_eq_fun b.meas measurable_const).compl
    apply hi.congr
    filter_upwards with ξ
    simp [localMajorant,Set.indicator]

theorem localMajorant_mass {coords : List (Fin d)} (hnd : coords.Nodup)
    (hscale : 16*shiftMajorantLiftExponent F.t F.M≤(K:ℝ))
    (hd : 24≤d) (hdim : 4*K*(K+3)≤d) (hw : (∑ i,F.width i)≤1001/1000)
    {b : QuantumWindow d} (hb : LowPrefix coords m b) :
    (∫ ξ,F.localMajorant b ξ ∂angularFrequencyMeasure d)≤
      radialWeylDensity d*coarsePrefixConstant F.t F.M*
        Real.exp (-((d/8:ℕ):ℝ)/4-(m:ℝ)^2/4) := by
  have hK := F.hK
  have hkd : K+1<d := by nlinarith
  obtain ⟨n,hn,rfl⟩ : ∃ n,0<n ∧ d=(n+K)+1 := ⟨d-(K+1),by omega,by omega⟩
  obtain ⟨pre,i,suffix,rfl,hpre,h⟩ := hb
  let d := (n+K)+1
  let q := d/8
  have hq : 4*(q+3)≤d := by dsimp [q,d]; omega
  have hlen : (pre.take q).length=q := by rw [List.length_take,min_eq_left hpre]
  have hn' : (pre.take q++[i]).Nodup := hnd.sublist
    ((List.take_sublist q pre).append (List.Sublist.cons_cons i (List.nil_sublist _)))
  let w := fun ξ => if b.val ξ≠0 then (1:ℝ) else 0
  have hm : Measurable w := Measurable.ite
    (measurableSet_eq_fun b.meas measurable_const).compl measurable_const measurable_const
  have hnw : ∀ ξ,‖w ξ‖≤1 := by intro ξ; unfold w; split <;> norm_num
  have hs (ξ) (hw' : w ξ≠0) : (∀ k∈pre.take q,|ξ k|≤1/10) ∧ (m:ℝ)^2≤(ξ i)^2 := by
    have hξ : b.val ξ≠0 := by intro he; simp [w,he] at hw'
    exact ⟨fun k hk => (h ξ hξ).1 k (List.mem_of_mem_take hk),(h ξ hξ).2⟩
  have hi := (primaryHalfRay_weight_mass hn hK F.t F.R F.M F.lift_sq hscale hdim hq F.e F.he
    (pre.take q) hlen i hn' F.width (fun i => (F.hw i).le) _ (by norm_num) hw w hm hnw hs).2
  unfold coarsePrefixConstant
  rw [show radialWeylDensity d*(2*primaryShiftMajorantSliceConstant F.t F.M (1001/1000))=
    2*radialWeylDensity d*primaryShiftMajorantSliceConstant F.t F.M (1001/1000) by ring]
  apply le_trans (le_of_eq (integral_congr_ae _)) hi
  filter_upwards with ξ
  by_cases hξ : b.val ξ=0
  · simp [localMajorant,w,hξ]
  · simp only [localMajorant,w,ite_eq_left hξ,one_pow,one_mul]
    rfl

end QuantumFrame
end HighDimPolya

end
end

/-! ## Central Window -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {d : ℕ}

theorem unit_curve_lip {f : Ambient d → ℝ} {C : ℝ}
    (h : ∀ ξ v,UnitCurveBound (fun τ : ℝ => f (ξ+τ • v)) (C*‖v‖))
    (ξ η : Ambient d) : |f ξ-f η|≤C*‖ξ-η‖ := by
  let v := ξ-η
  let g := fun x : ℝ => f (η+x • v)
  have hd (z : ℝ) : DifferentiableAt ℝ g z ∧ ‖deriv g z‖≤C*‖v‖ := by
    let G := fun x : ℝ => f (η+z • v+x • v)
    have he : g=G ∘ (fun x => x-z) := by
      funext x
      simp only [g,G,Function.comp_apply,sub_smul]
      congr 1
      abel
    have hg := h (η+z • v) v
    have hh : HasDerivAt G (deriv G 0) ((fun x => x-z) z) := by dsimp; rw [sub_self]; exact hg.1.hasDerivAt
    have hf := hh.comp z (h:=fun x => x-z) ((hasDerivAt_id' z).sub_const z)
    rw [← he,mul_one] at hf
    exact ⟨hf.differentiableAt,hf.deriv.symm ▸ hg.2.2⟩
  have hh := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hd z).1) (fun z _ => (hd z).2) (mem_univ 0) (mem_univ 1)
  simpa only [g,v,zero_smul,add_zero,one_smul,add_sub_cancel,sub_zero,norm_one,mul_one,
    Real.norm_eq_abs] using hh

structure CentralWindow (b : QuantumWindow d) (ρ : ℝ) : Prop where
  support : ∀ ξ,b.val ξ≠0 → ∀ i,|ξ i|≤1/10
  lip : ∀ ξ η,|b.val ξ-b.val η|≤primaryPathDerivativeBound d 0 ρ*‖ξ-η‖

theorem CentralWindow.low {b : QuantumWindow d} {ρ : ℝ} (h : CentralWindow b ρ)
    (coords : List (Fin d)) (hlen : coords.length=d) (hd : 8≤d) : LowPrefix coords 0 b := by
  let pre := coords.take (d/8)
  have hl : pre.length=d/8 := by simp [pre,hlen,Nat.div_le_self]
  have hne : coords.drop (d/8)≠[] := by
    intro hz
    have he := congrArg List.length hz
    rw [List.length_drop,hlen,List.length_nil] at he
    omega
  obtain ⟨i,suffix,hi⟩ := List.exists_cons_of_ne_nil hne
  exact ⟨pre,i,suffix,by rw [← hi,List.take_append_drop],hl.ge,fun ξ hb =>
    ⟨fun k _ => h.support ξ hb k,by simp [sq_nonneg]⟩⟩

variable (coords : List (Fin d)) (count : ℕ) {ρ : ℝ} (hρ : 0<ρ)
local notation "T" => primaryGlobalFlatTree coords count ρ hρ

theorem primaryOutput_center (hnd : coords.Nodup) (hlen : coords.length=d)
    (i : (T).Leaf) (hi : primaryGlobalLeafCode coords count ρ hρ 0 i=none) :
    CentralWindow ((T).outputWindow i) ρ := by
  have hd := primaryGlobalLeafCode_depth coords count ρ hρ 0 i
  rw [hi] at hd
  change ((T).leafCuts i).length=2*coords.length at hd
  have hr := regular_of_coordinateProduct (b := ((T).outputWindow i).val)
    ((T).leafCuts i) (FlatCutTree.coordinateCuts_output (primaryGlobalFlatTree_coordinateCuts coords count hρ) i)
    ((T).fromOne_leaf_weight i) (J := d) (m := 0) (by omega)
  refine ⟨?_,unit_curve_lip hr.2⟩
  intro ξ hb k
  have hcard : coords.toFinset.card = Fintype.card (Fin d) := by
    rw [List.toFinset_card_of_nodup hnd,hlen,Fintype.card_fin]
  have hk : k∈coords :=
    List.mem_toFinset.mp (by rw [coords.toFinset.eq_univ_of_card hcard]; exact Finset.mem_univ _)
  have h := primaryGlobalCenter_support coords count ρ hρ i hi ξ hb k hk
  linarith only [h,hρ]

end HighDimPolya

end
end
