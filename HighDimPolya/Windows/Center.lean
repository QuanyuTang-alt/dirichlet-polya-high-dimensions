/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Center.Localization
import Mathlib.Tactic

/-! # Coarse averages and the central window -/

/-! ## Coarse Density -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Classical ENNReal ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem eventually_sourceYShiftWidth_le {az : ℝ} (haz : 0<az) :
    ∀ᶠ d in atTop,sourceYShiftWidth d≤az := by
  have ht : Tendsto (fun d : ℕ => ((d:ℝ)+2)^2) atTop atTop :=
    tendsto_atTop_mono (fun d => by nlinarith [Nat.cast_nonneg (α := ℝ) d]) tendsto_natCast_atTop_atTop
  exact (tendsto_const_nhds.div_atTop ht |>.eventually_lt_const haz).mono (fun _ h => h.le)

variable {d K : ℕ}
theorem WindowComparison.width_bound {F : QuantumFrame d K} {Ω : Set (Ambient d)}
    {coords : List (Fin d)} {ρ δ P R : ℝ} (D : WindowComparison F Ω coords ρ δ P R)
    (hK : 4000≤K) (hsmall : sourceYShiftWidth d≤D.az) (i : Fin d) :
    sourceYShiftWidth d≤F.width i ∧ F.width i≤1/4000 := by
  rw [D.widths,primaryPairedManuscriptWidths]
  split
  · have hk : (4000:ℝ)≤K := by exact_mod_cast hK
    exact ⟨hsmall,D.haz.trans (by gcongr)⟩
  · have hle : (primaryPairedOrderedYAxes coords F.e).idxOf i≤d :=
      (List.idxOf_le_length).trans ((List.length_filter_le _ _).trans_eq D.len)
    refine ⟨sourceYShiftWidth_antitone hle,(sourceYShiftWidth_antitone (Nat.zero_le _)).trans ?_⟩
    norm_num [sourceYShiftWidth]

theorem coarseDensity_bounds {w : ℝ} (hw : sourceYShiftWidth d≤w ∧ w≤1/4000) :
    (∀ k≤6,∀ x,|iteratedDeriv k (pairedCoordinateDensity w) x|≤primaryDensityGrowth d) ∧
    -(1/2000:ℝ)∉tsupport (pairedCoordinateDensity w) ∧
    (1/2000:ℝ)∉tsupport (pairedCoordinateDensity w) := by
  have hp := (sourceYShiftWidth_pos d).trans_le hw.1
  have hu := hw.2
  constructor
  · intro k hk x
    have h := (Classical.choose_spec pairedCoordinate_uniform_derivative).2 w hp
      (by linarith) k hk x
    refine h.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (inv_anti₀ (sourceYShiftWidth_pos d) hw.1) 7)
      (Classical.choose_spec pairedCoordinate_uniform_derivative).1).trans_eq ?_)
    unfold primaryDensityGrowth primaryDensityCoefficient sourceYShiftWidth
    field_simp
  have hsub : tsupport (pairedCoordinateDensity w)⊆Icc (-(1/8000:ℝ)) (1/8000) := by
    refine closure_minimal ?_ isClosed_Icc
    intro x hx
    exact abs_le.mp ((pairedCoordinateDensity_support hp hx).le.trans (by linarith))
  constructor <;> intro h <;> have hh := hsub h <;> norm_num [Set.mem_Icc] at hh

def coarseAverageFactor (t δ : ℝ) (d : ℕ) :=
  (4*(1+2*(8*Real.exp 8)))*(4800*(Real.exp 8)^2/profileSlope t)^3*
    (δ⁻¹^2/2+δ⁻¹^3/3)*(primaryGrowthConstant*primaryLabelGrowth d d)

lemma coarseAverageFactor_nonneg (t : ℝ) {δ : ℝ} (hδ : 0<δ) (d : ℕ) :
    0≤coarseAverageFactor t δ d := by
  unfold coarseAverageFactor
  positivity [profileSlope_pos t,primaryGrowthConstant_nonneg,primaryLabelGrowth_nonneg d d]

theorem PrimaryProfileData.absoluteFactor_le {m : ℕ} (D : PrimaryProfileData d K m)
    (hm : m≤d) {δ a : ℝ} (hδ : 0<δ) (ha : δ≤a) :
    D.primaryAveragingFactor a (primaryContourHeight m) (primaryDensityGrowth d) primaryVerticalBound≤
      coarseAverageFactor D.t δ d := by
  have h1 := primaryDensityGrowth_le d m
  have h2 : primaryLabelGrowth d m≤primaryLabelGrowth d d := by unfold primaryLabelGrowth; gcongr
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 primaryGrowthConstant_nonneg)
  have hs := profileSlope_pos D.t
  have ha' := hδ.trans_le ha
  have h4 := primaryVerticalBound_nonneg
  have h5 : 0≤primaryDensityGrowth d := mul_nonneg primaryDensityCoefficient_nonneg (by positivity)
  have h6 := (primaryContourHeight_bounds m).1
  unfold primaryAveragingFactor coarseAverageFactor
  apply mul_le_mul _ h3 (by positivity) (by positivity)
  gcongr

end HighDimPolya

end
end

/-! ## Coarse Average -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Classical ENNReal ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000

variable {d K m : ℕ}
namespace PrimaryProfileData
variable (D : PrimaryProfileData d K m) {Ω : Set (Ambient d)}

theorem averagingKernelMass_le {l γ : ℝ} {B : ℝ}
    (hk : ∀ z,z∈primaryStrip m → D.weightedMatrixKernel Ω l (γ:ℂ) z≤ENNReal.ofReal B) :
    D.matrixAveragingKernelMass Ω l γ (-(1/2000)) (1/2000) (primaryContourHeight m)≤
      ENNReal.ofReal B := by
  let u₀ := primaryContourHeight m
  have hu₀ := primaryContourHeight_bounds m
  have hb : D.matrixAveragingKernelMass Ω l γ (-(1/2000)) (1/2000) u₀≤
      ∫⁻ _x in Ioc (-(1/2000:ℝ)) (1/2000),∫⁻ _u in Ioc (0:ℝ) u₀,ENNReal.ofReal B := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hz : (x:ℂ)+u*Complex.I∈primaryStrip m :=
      ⟨by simpa using abs_lt.mpr ⟨(by norm_num : -(1/1000:ℝ)< -(1/2000)).trans hx.1,
        hx.2.trans_lt (by norm_num : (1/2000:ℝ)<1/1000)⟩,
        by simpa [abs_of_pos hu.1] using hu.2.trans_lt hu₀.2.1⟩
    have h2 : u^2≤1 := by
      simpa only [one_pow] using
        pow_le_pow_left₀ hu.1.le (hu.2.trans hu₀.2.2) 2
    exact (mul_le_of_le_one_left (by positivity) (ENNReal.ofReal_le_one.mpr h2)).trans (hk _ hz)
  apply hb.trans
  simp only [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]
  apply le_trans (mul_le_of_le_one_right (by positivity) (ENNReal.ofReal_le_one.mpr (by norm_num)))
  exact mul_le_of_le_one_right (by positivity) (ENNReal.ofReal_le_one.mpr hu₀.2.2)

variable [IsFiniteMeasure (volume.restrict Ω)] (hs : MeasurableSet Ω)
  {l a γ w δ : ℝ} (hl : 0<l) (hγ : |γ| * (1+4/l)≤1/2)

include hγ in
theorem coarse_average_le (hm : m≤d) (hδ : 0<δ) (ha : δ≤a)
    (hw : sourceYShiftWidth d≤w ∧ w≤1/4000) {B : ℝ} (hB : 0≤B)
    (hk : ∀ z,z∈primaryStrip m → D.weightedMatrixKernel Ω l (γ:ℂ) z≤ENNReal.ofReal B) :
    |D.matrixRelativeCountAverage hs hl (pairedCoordinateDensity w)
      a γ (-(1/2000)) (1/2000)|≤coarseAverageFactor D.t δ d*B := by
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨v,b,_⟩ := exists_hilbertBasis ℂ (ComplexDomainL2 Ω)
  obtain ⟨v',c,_⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (angularFrequencyMeasure d))
  let : Countable v := hilbertBasis_countable_of_separable b
  let : Countable v' := hilbertBasis_countable_of_separable c
  have h0 := coarseDensity_bounds hw
  have hp := (sourceYShiftWidth_pos d).trans_le hw.1
  have hc : 0≤primaryDensityGrowth d := mul_nonneg primaryDensityCoefficient_nonneg (by positivity)
  have hh := primaryContourHeight_bounds m
  have h := D.inclusive_matrix_relative_count_cauchyGreen_kernel_bound_of_density hs b c
    (pairedCoordinateDensity_contDiff w) (pairedCoordinateDensity_compactSupport hp)
    hc primaryVerticalBound_nonneg h0.1 (Classical.choose_spec densityVerticalBump_derivative_bounded).2
    l a γ (-(1/2000)) (1/2000) _ hl (hδ.trans_le ha) hγ (by norm_num) (by norm_num) (by norm_num)
    hh.1 hh.2.1 h0.2.1 h0.2.2
  have h' := h.trans (mul_le_mul (ENNReal.ofReal_le_ofReal (D.absoluteFactor_le hm hδ ha))
    (D.averagingKernelMass_le hk) (by positivity) (by positivity))
  have hn := coarseAverageFactor_nonneg D.t hδ d
  rw [← ENNReal.ofReal_mul hn,ENNReal.ofReal_le_ofReal_iff (mul_nonneg hn hB),
    abs_mul,abs_of_pos Real.pi_pos] at h'
  exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three] : 1≤Real.pi)).trans h'

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Coarse Axis Average -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m) {Ω : Set (Ambient d)}
  [IsFiniteMeasure (volume.restrict Ω)] (hs : MeasurableSet Ω)
  {l : ℝ} (hl : 0<l) (γ : ℝ) (hg : |γ| * (1+4/l)≤1/2)
  (width : Fin d → ℝ) (hw : ∀ i,0<width i)
  (hr : AdmissibleFrozenShift {D.j} width D.r)
  (hJ : width D.j ≤ 1/1000)

include hw hr hJ in
theorem matrixRelativeCountAverage_width (a : ℝ) (f : Ambient d → ℝ)
    (hf : ∀ r∈allowedFrequencyShifts width,
      let q := physicalQuantumSymbol D.E D.t D.R D.hscale D.e D.he r hl γ hg
      f r = (q.mask D.b D.hb D.hb_bound).unitRelative Ω D.R D.radius_ne_zero D.e a) :
    axisAverage D.j D.σ (width D.j) f D.r =
      D.matrixRelativeCountAverage hs hl (pairedCoordinateDensity (width D.j)) a γ
        (-(1/2000)) (1/2000) := by
  let φ := pairedCoordinateDensity (width D.j)
  have hzero (x : ℝ) (hx : φ x≠0) : |x|<1/2000 := by
    have hp := pairedCoordinateDensity_support (hw D.j) hx
    linarith
  change (∫ x,φ x*f (D.translatedPoint x)) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-(1/2000:ℝ)) (1/2000))
    (f := fun x => φ x*f (D.translatedPoint x)) (by
      intro x hx
      have he : φ x=0 := by_contra fun h => hx (abs_le.mp (hzero x h).le)
      rw [he,zero_mul])]
  apply integral_congr_ae
  filter_upwards with x
  change φ x*f (D.translatedPoint x) = φ x*D.matrixRelativeValue hs hl γ a x
  by_cases hφ : φ x=0
  · rw [hφ,zero_mul,zero_mul]
  have ha := (pairedCoordinateDensity_support (hw D.j) hφ).le.trans (half_le_self (hw D.j).le)
  have ht : D.translatedPoint x∈allowedFrequencyShifts width :=
    hr.single_insert D.j D.hσ width ha
  exact congrArg (φ x*·) ((hf _ ht).trans
    (D.matrixRelativeValue_eq hs hl γ hg a x ((hzero x hφ).trans (by norm_num))).symm)

end PrimaryProfileData

def coarseError (t ρ δ : ℝ) (M d : ℕ) :=
  2*coarseAverageFactor t δ d*coarseKernelFactor t ρ δ M d*coarseDecay d

theorem coarseError_nonneg (t ρ : ℝ) {δ : ℝ} (hδ : 0<δ) (M d : ℕ) :
    0≤coarseError t ρ δ M d := by
  unfold coarseError coarseDecay
  positivity [coarseAverageFactor_nonneg t hδ d,coarseKernelFactor_nonneg t ρ δ M d]

namespace WindowComparison
variable {d K m : ℕ} {F : QuantumFrame d K} {Ω : Set (Ambient d)}
  [IsFiniteMeasure (volume.restrict Ω)] {coords : List (Fin d)} {ρ δ P R : ℝ}
  (D : WindowComparison F Ω coords ρ δ P R)
  (hscale : 16*shiftMajorantLiftExponent F.t F.M≤(K:ℝ))
  (hK : 4000≤K) (haz : sourceYShiftWidth d≤D.az) {b : QuantumWindow d}
  (A : CoarseAxis F m ρ b) (hb : LowPrefix coords m b) (hm : m≤d)

include hscale hK haz hb hm in
theorem average_bound (hs : AdmissibleFrozenShift {A.j} F.width A.r) (y : ℝ) :
    let f := fun p => F.relative Ω (F.corrected D.hl D.hlarge D.sign) b D.a (p,y)
    let g := fun p => F.relative Ω F.trial b D.a' (p,y)
    |axisAverage A.j A.σ (F.width A.j) f A.r - axisAverage A.j A.σ (F.width A.j) g A.r|≤
      coarseError F.t ρ δ F.M d*quantumHeatScale Ω := by
  intro f g
  let γ := physicalCenterRealGamma d D.sign (boundedCenter y)
  have hγ := boundedCenter_small F.hd D.hl D.hlarge D.sign y
  have hw : sourceYShiftWidth d≤F.width A.data.j ∧ F.width A.data.j≤1/4000 :=
    D.width_bound hK haz A.j
  have hw' := hw.2.trans (by norm_num : (1/4000:ℝ)≤1/1000)
  have h₁ := A.data.matrixRelativeCountAverage_width D.hs D.hl γ hγ F.width F.hw hs hw' D.a f
    (fun _ hx => F.relative_corrected Ω A.data rfl rfl rfl rfl (b := b) rfl D.hl D.hlarge D.sign hx D.a y)
  have h₂ := A.data.matrixRelativeCountAverage_width D.hs D.hl 0 (by norm_num) F.width F.hw hs hw' D.a' g
    (fun _ hx => F.relative_trial Ω A.data rfl rfl rfl rfl (b := b) rfl D.hl hx D.a' y)
  let B := coarseKernelFactor F.t ρ δ F.M d*coarseDecay d*quantumHeatScale Ω
  have hB : 0≤B := by
    unfold B coarseDecay
    positivity [coarseKernelFactor_nonneg F.t ρ δ F.M d,D.positive_heat]
  have hd : 24≤d := by nlinarith only [D.hdim,hK]
  have hboth (s a : ℝ) (hsg : |s| * (1+4/D.l)≤1/2) (ha : δ≤a) :
      |A.data.matrixRelativeCountAverage D.hs D.hl (pairedCoordinateDensity (F.width A.data.j))
        a s (-(1/2000)) (1/2000)|≤coarseAverageFactor F.t δ d*B := by
    have hsg' : ‖(s:ℂ)‖≤1 := by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact (directional_real_gamma_le D.hl hsg).trans (by norm_num)
    exact A.data.coarse_average_le D.hs D.hl hsg hm D.hδ ha hw hB (fun z hz =>
      A.kernel D.nodup hscale hd D.hdim hb hm D.hδ D.hδl hsg' hz D.hs D.hp D.hf)
  change |axisAverage A.data.j A.data.σ (F.width A.data.j) f A.data.r -
    axisAverage A.data.j A.data.σ (F.width A.data.j) g A.data.r|≤_
  rw [h₁,h₂]
  exact (abs_sub _ _).trans ((add_le_add (hboth γ D.a hγ D.ha) (hboth 0 D.a' (by norm_num) D.ha')).trans_eq
    (by unfold B coarseError; ring))

end WindowComparison
end HighDimPolya

end
end

/-! ## Late Window -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000

variable {d K j m : ℕ}
namespace WindowComparison
variable {F : QuantumFrame d K} {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)]
  {coords : List (Fin d)} {ρ δ P R : ℝ}
  (D : WindowComparison F Ω coords ρ δ P R)
  (hscale : 16*shiftMajorantLiftExponent F.t F.M≤(K:ℝ))
  (hK : 4000≤K) (haz : sourceYShiftWidth d≤D.az)
  {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {b : QuantumWindow d}
  (h : RegularPrimaryWindow coords j m ρ σ b)

include hscale hK haz hσ h in
theorem late_small_index (hj : d/8≤j) (hm : m≤d) :
    |D.gap b|≤coarseError F.t ρ δ F.M d*quantumHeatScale Ω := by
  have hl := h.low hj hσ
  have hjd : j≤d := by have := h.length; rw [D.len] at this; omega
  have hc (ξ v : Ambient d) :
      UnitCurveBound (fun τ : ℝ => b.val (ξ+τ • v)) (primaryPathDerivativeBound d m ρ*‖v‖) := by
    apply (h.curve ξ v).mono
    have hf := flatCutDerivativeBound_nonneg D.hρ
    unfold primaryPathDerivativeBound
    gcongr
  obtain ⟨_,k,_,_,_,hs⟩ := h.shape
  let f := F.relative Ω (F.corrected D.hl D.hlarge D.sign) b D.a
  let g := F.relative Ω F.trial b D.a'
  let B := coarseError F.t ρ δ F.M d*quantumHeatScale Ω
  have hh : (∑ _i : Unit,abs ((∫ p,f p ∂F.law)-(∫ p,g p ∂F.law)))≤B := by
    refine quantumCenter_axis_comparison k hσ F.width F.hw Finset.univ (fun _ => f) (fun _ => g)
      (fun _ => F.relative_integrable Ω _ _ (D.hδ.trans_le D.ha))
      (fun _ => F.relative_integrable Ω _ _ (D.hδ.trans_le D.ha')) ?_
    intro r hr y
    let A : CoarseAxis F m ρ b := ⟨h.continuous,hc,D.hρ,k,σ,hσ,fun ξ hb => (hs ξ hb).2,r,
      hr.single_bound k F.width F.hw,hr.single_zero k F.width,D.width_sum⟩
    rw [Fintype.sum_unique]
    exact D.average_bound hscale hK haz A hl hm hr y
  rw [Fintype.sum_unique] at hh
  exact hh

include hscale hK haz hσ h in
theorem late (htail : WindowTailSmall F.t F.M δ d) (hj : ¬4*(j+K+3)≤d) :
    |D.gap b|≤coarseError F.t ρ δ F.M d*quantumHeatScale Ω := by
  have hdim : 8*(K+3)≤d := by nlinarith only [hK,D.hdim]
  have hj' : d/8≤j := by omega
  by_cases hm : m≤d
  · exact D.late_small_index hscale hK haz hσ h hj' hm
  have he : D.gap b=0 := by
    obtain ⟨_,k,_,_,_,hs⟩ := h.low hj' hσ
    apply D.tail hscale htail
    intro ξ hb
    have hm' : (d:ℝ)≤(m:ℝ)^2 := by exact_mod_cast (show d≤ m^2 by nlinarith)
    have hh : |ξ k|≤‖ξ‖ := PiLp.norm_apply_le ξ k
    apply (hm'.trans (hs ξ hb).2).trans
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [he,abs_zero]
  exact mul_nonneg (coarseError_nonneg _ _ D.hδ _ _) D.positive_heat.le

end WindowComparison
end HighDimPolya

end
end

/-! ## Center Window -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 210000

def centerError (t ρ δ : ℝ) (M d : ℕ) :=
  pencilColumnBound δ (centerRuleCost d (centerPencilScale t d) δ) *
    (2*(40*(32*centerControlCost t ρ δ d^2*(coarsePrefixConstant t M*coarseDecay d))*δ⁻¹))

theorem centerError_nonneg (t ρ : ℝ) {δ : ℝ} (hδ : 0<δ) (M d : ℕ) :
    0≤centerError t ρ δ M d := by
  unfold centerError pencilColumnBound centerRuleCost centerSecond coarseDecay
  positivity [centerPencilScale_pos t d,centerDensityCap_nonneg,coarsePrefixConstant_nonneg t M]

namespace WindowComparison
variable {d K : ℕ} {F : QuantumFrame d K} {Ω : Set (Ambient d)}
  [IsFiniteMeasure (volume.restrict Ω)] {coords : List (Fin d)} {ρ δ P R : ℝ}
  (D : WindowComparison F Ω coords ρ δ P R)
  (hscale : 16*shiftMajorantLiftExponent F.t F.M≤(K:ℝ))
  (hK : 4000≤K) (haz : sourceYShiftWidth d≤D.az)
  (hbig : max 1 (2*D.l)≤profileSlope F.t*(d:ℝ)/4)
  {b : QuantumWindow d} (h : CentralWindow b ρ)

local instance : IsProbabilityMeasure (pairedCoordinateLaw 1) :=
  pairedCoordinateLaw_isProbability (by norm_num)

include hscale hK haz hbig h
theorem center_slice {r : Ambient d} (hr : r∈allowedFrequencyShifts F.width) :
    |∫ x,F.relative Ω (F.corrected D.hl D.hlarge D.sign) b D.a (r,x) ∂pairedCoordinateLaw 1| ≤
      centerError F.t ρ δ F.M d*quantumHeatScale Ω := by
  have hd : 24≤d := by nlinarith only [hK,D.hdim]
  let A : CenterSection F b ρ δ D.l := ⟨r,hr,fun i =>
    (D.width_bound hK haz i).2.trans (by norm_num),h,D.hδ,D.hδl,D.hρ,hbig,hd⟩
  let Z := A.distLaw D.sign
  obtain ⟨g,w,hg,h₁,h₂,he⟩ := A.realization D.hlarge D.sign
  let E := coarsePrefixConstant F.t F.M*coarseDecay d
  have hE : 0≤E := by unfold E coarseDecay; positivity [coarsePrefixConstant_nonneg F.t F.M]
  have hm : (∫ ξ,F.localMajorant b ξ ∂angularFrequencyMeasure d)≤radialWeylDensity d*E := by
    have hi := F.localMajorant_mass D.nodup hscale hd D.hdim D.width_sum (h.low coords D.len (by omega))
    simpa only [E,coarseDecay,Nat.cast_zero,zero_pow (by decide : 2≠0),zero_div,sub_zero,mul_assoc] using hi
  let X := 40*(32*centerControlCost F.t ρ δ d^2*E)*quantumHeatScale Ω
  have hX : 0≤X := by unfold X; positivity [D.positive_heat]
  have hq := Z.law.average F.R F.radius_ne F.e D.hs g w (A.actual D.hlarge D.sign) he hg
    (D.hδ.trans_le D.ha) (Z.rule D.hδ D.ha) hX
    (h₁.off F.R F.hR F.hK F.e F.he F.hd D.hs D.hp D.hf (F.localMajorant_integrable b)
      hE hm F.radius_ne)
    (h₂.off F.R F.hR F.hK F.e F.he F.hd D.hs D.hp D.hf (F.localMajorant_integrable b)
      hE hm F.radius_ne)
  refine hq.trans ?_
  have hcost := Z.rule_nn D.hδ
  have ha := D.hδ.trans_le D.ha
  have hδ := D.hδ
  have hi := inv_anti₀ D.hδ D.ha
  apply le_trans (b:=pencilColumnBound δ (centerRuleCost d Z.C δ)*(2*(X*δ⁻¹)))
  · unfold pencilColumnBound
    gcongr
  change _ ≤ pencilColumnBound δ (centerRuleCost d Z.C δ)*
    (2*(40*(32*centerControlCost F.t ρ δ d^2*E)*δ⁻¹))*quantumHeatScale Ω
  unfold X
  exact le_of_eq (by ring)

/-- Exponentially small signed relative count for the central output after
averaging its actual auxiliary coordinate. Both signs share the bound. -/
theorem center :
    |F.average Ω (F.corrected D.hl D.hlarge D.sign) b D.a| ≤
      centerError F.t ρ δ F.M d*quantumHeatScale Ω := by
  let μ := pairedCoordinateIndependentLaw F.width
  let : IsProbabilityMeasure μ := pairedCoordinateIndependentLaw_isProbability F.width F.hw
  let f := F.relative Ω (F.corrected D.hl D.hlarge D.sign) b D.a
  have hi : Integrable f (μ.prod (pairedCoordinateLaw 1)) :=
    F.relative_integrable Ω _ _ (D.hδ.trans_le D.ha)
  change |∫ p,f p ∂μ.prod (pairedCoordinateLaw 1)|≤_
  rw [integral_prod f hi,← Real.norm_eq_abs]
  have hh : ∀ᵐ r ∂μ,‖∫ x,f (r,x) ∂pairedCoordinateLaw 1‖≤
      centerError F.t ρ δ F.M d*quantumHeatScale Ω := by
    filter_upwards [ae_pairedCoordinateIndependentLaw_allowed F.width F.hw] with r hr
    rw [Real.norm_eq_abs]
    exact D.center_slice hscale hK haz hbig h hr
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const hh

end WindowComparison
end HighDimPolya

end
end
