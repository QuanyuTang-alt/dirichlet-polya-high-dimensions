/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Frame.Mask
import Mathlib.Tactic

/-! # Retained masks and summed oscillation -/

/-! ## Masked Average Estimates -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem sum_abs_le_of_pi_bound {ν : Type*} (s : Finset ν) (f : ν → ℝ)
    {A B C u v : ℝ} (ha : 0≤A) (hb : 0≤B) (hc : 0≤C) (hu : 0≤u) (hv : 0≤v)
    (h : (∑ i ∈ s,ENNReal.ofReal |Real.pi*f i|)≤
      ENNReal.ofReal A*(ENNReal.ofReal B*ENNReal.ofReal C*ENNReal.ofReal u*ENNReal.ofReal v)) :
    (∑ i ∈ s, |f i|)≤ A*(B*C*u*v)/Real.pi := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _),
    ← ENNReal.ofReal_mul hb,← ENNReal.ofReal_mul (mul_nonneg hb hc),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul ha,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  simp only [abs_mul,abs_of_pos Real.pi_pos,← Finset.mul_sum] at h
  rw [le_div_iff₀ Real.pi_pos,mul_comm]
  exact h

namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)
  {ν : Type*} (s : Finset ν) (u : ν → Ambient d → ℝ)
  (hu : ∀ i,Measurable (u i)) (hb : ∀ i ξ,|u i ξ|≤1)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
  {l : ℝ} (hl : 0<l) (B : ℂ → ℝ) (hB : ∀ w,0≤B w)
  (hkernel : ∀ w z,z∈primaryStrip m → 0≤z.im →
    (∑ i ∈ s,(D.withMask (u i) (hu i) (hb i)).weightedMatrixKernel Ω l w z)≤
      ENNReal.ofReal (B w))
  {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
  {C H : ℝ} (hC : 0≤C) (hH : 0≤H)
  (hderiv : ∀ k≤6,∀ x,|iteratedDeriv k φ x|≤C)
  (hvertical : ∀ x,|deriv (densityVerticalBump : ℝ → ℝ) x|≤H)
  {x₀ x₁ u₀ : ℝ} (hxx : x₀≤x₁) (hx₀ : -(1/1000:ℝ)<x₀) (hx₁ : x₁<(1/1000:ℝ))
  (hu₀ : 0<u₀) (huHeight : u₀<primaryStripHeight m)
  (hφ₀ : x₀∉tsupport φ) (hφ₁ : x₁∉tsupport φ)
include b c hB hkernel hφ hc hC hH hderiv hvertical hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁

theorem mask_level_sum_estimate {δ a a' : ℝ} (hδ : 0<δ) (ha : δ≤a) (ha' : δ≤a') :
    (∑ i ∈ s, abs (
      (D.withMask (u i) (hu i) (hb i)).matrixRelativeCountAverage hs hl φ a' 0 x₀ x₁-
      (D.withMask (u i) (hu i) (hb i)).matrixRelativeCountAverage hs hl φ a 0 x₀ x₁))≤
      (|a'-a| * D.matrixLevelAveragingFactor δ u₀ C H)*
        (u₀^2*B 0*u₀*(x₁-x₀))/Real.pi := by
  have h := D.withMask_relative_count_level_sum_kernel_bound hs b c hφ hc hC hH hderiv hvertical
    s u hu hb l δ a a' 0 x₀ x₁ u₀ hl hδ ha ha' (by norm_num) hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁
  have h' := D.withMask_averaging_mass_sum_le s u hu hb B hkernel 0 x₀ x₁ u₀ hx₀ hx₁ hu₀ huHeight
  rw [Real.volume_Ioc,Real.volume_Ioc,sub_zero,Complex.ofReal_zero] at h'
  exact sum_abs_le_of_pi_bound s _ (mul_nonneg (abs_nonneg _)
    (D.matrixLevelAveragingFactor_nonneg δ u₀ hC hH hδ)) (sq_nonneg _) (hB 0) hu₀.le
    (sub_nonneg.mpr hxx) (h.trans (mul_le_mul_right h' _))

theorem mask_gamma_sum_estimate {a γ : ℝ} (ha : 0<a) (hγ : |γ| * (1+4/l)≤1/2) :
    (∑ i ∈ s, abs (
      (D.withMask (u i) (hu i) (hb i)).matrixRelativeCountAverage hs hl φ a γ x₀ x₁-
      (D.withMask (u i) (hu i) (hb i)).matrixRelativeCountAverage hs hl φ a 0 x₀ x₁))≤
      (|γ| * D.gammaAveragingFactor a u₀ C H)*
        (u₀*((2*Real.pi)*8*(B 0+B 1))*u₀*(x₁-x₀))/Real.pi := by
  have h := D.withMask_relative_count_gamma_sum_kernel_bound hs b c hφ hc hC hH hderiv hvertical
    s u hu hb l a γ x₀ x₁ u₀ hl ha hγ hxx hx₀ hx₁ hu₀ huHeight hφ₀ hφ₁
  have h' := D.withMask_gamma_averaging_mass_sum_le s u hu hb hs b c hl B hB hkernel
    γ hγ x₀ x₁ u₀ hx₀ hx₁ hu₀ huHeight
  rw [Real.volume_Ioc,Real.volume_Ioc,sub_zero] at h'
  exact sum_abs_le_of_pi_bound s _ (mul_nonneg (abs_nonneg _)
    (D.gammaAveragingFactor_nonneg a u₀ hC hH ha)) hu₀.le
    (mul_nonneg (by positivity) (add_nonneg (hB 0) (hB 1))) hu₀.le
    (sub_nonneg.mpr hxx) (h.trans (mul_le_mul_right h' _))

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Retained Mask Kernel -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal NNReal
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

theorem retained_mask_kernel {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 32*((24:ℝ)+96/profileRatio t+1)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (band : PrimaryBandWindow m e he ρ σ)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    (hwidth : ∀ i : Fin K,|r (e (Fin.natAdd (J+1) i))|≤1/(K:ℝ))
    (hrnorm : ‖(primarySupportFrame e he r).1.2‖≤1)
    {l : ℝ} (hl : 0<l)
    {Ω : Set (Ambient (n+((J+1)+K)))}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    {R : ℝ} (hR : 0≤R)
    (hproj : (∫ v,coordinateGaussianProjection (1/16) (fun i : Fin K => e (Fin.natAdd (J+1) i)) v
      ∂fourierIntensityMeasure Ω)≤R*heatDeficit Ω (((n+((J+1)+K):ℕ):ℝ)/2)/((n+((J+1)+K):ℕ):ℝ))
    {ι : Type*} (s : Finset ι) (u : ι → Ambient K → ℝ) (C : ι → ℝ≥0)
    (hdu : ∀ i,Differentiable ℝ (u i)) (hb : ∀ i ξ,|u i ξ|≤1)
    (hC : ∀ i ξ,‖fderiv ℝ (u i) ξ‖₊≤C i)
    {L : ℝ} (hL : 0≤L) (hsum : ∀ ξ,(∑ i ∈ s,u i ξ^4)≤L) :
    let D := bandPrimaryProfileData (m := m) hK e he t
      (primaryProfile_scale_of_power (k := 24) (M := 24) (by norm_num)
        (primary_frozenZ_scale_twentyFour hscale)) hρ hρ' hσ band
    let T := D.freezeY r hj
    let Q := primarySupportFrame e he
    let B := fun w => jointLiftMaskHeatBound Ω J m ρ t l w L (∑ i ∈ s,(2*(C i:ℝ))^2) R
    (∀ w,0≤B w) ∧ ∀ w z, z∈primaryStrip m → 0≤z.im →
      (∑ i ∈ s,(T.withMask (fun ξ => u i (Q ξ).1.1)
        ((hdu i).continuous.measurable.comp Q.continuous.measurable.fst.fst)
        (fun ξ => hb i (Q ξ).1.1)).weightedMatrixKernel Ω l w z)≤ENNReal.ofReal (B w) := by
  intro D T Q B
  have hd : 0<n+((J+1)+K) := by omega
  let loss := heatDeficit Ω (((n+((J+1)+K):ℕ):ℝ)/2)
  have hα : 0≤loss := (heatDeficit_bounds hd hs hp hf (half_pos (Nat.cast_pos.mpr hd))).1.le
  have hframe : (∫⁻ v,ENNReal.ofReal (primaryGaussianProjection e he v) ∂fourierIntensityMeasure Ω)≤
      ENNReal.ofReal (R/((n+((J+1)+K):ℕ):ℝ)*loss) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (primaryGaussianProjection_integrable e he hs hp hf)
      (Filter.Eventually.of_forall (primaryGaussianProjection_nonneg e he))]
    apply ENNReal.ofReal_le_ofReal
    have eq : primaryGaussianProjection e he =
        coordinateGaussianProjection (1/16) (fun i : Fin K => e (Fin.natAdd (J+1) i)) := by
      ext v
      simp only [primaryGaussianProjection,coordinateGaussianProjection,EuclideanSpace.real_norm_sq_eq,
        primarySupportFrame_lift_coordinate]
      congr 2
      ring
    rw [eq]
    exact hproj.trans_eq (by unfold loss; ring)
  have hW : 0≤weylTerm Ω (((n+((J+1)+K):ℕ):ℝ)/2) := by
    convert mul_nonneg (show 0≤realVolume Ω from ENNReal.toReal_nonneg)
      (radialWeylDensity_pos hd).le using 1
    dsimp only [weylTerm,radialWeylDensity]
    ring
  have hcost : 0≤R/((n+((J+1)+K):ℕ):ℝ)*loss := by positivity
  have hlead (w : ℂ) : 0≤5*primaryFrozenZWeightedTranslationMassConstant ρ t l w*
      Real.exp (-(J:ℝ)/32-(m:ℝ)^2/16)*weylTerm Ω (((n+((J+1)+K):ℕ):ℝ)/2)*loss := by
    have hh := primaryFrozenZWeightedTranslationMassConstant_nonneg ρ t l w
    positivity
  have herr (w : ℂ) : 0≤2^12*(∑ i ∈ s,(2*(C i:ℝ))^2)*
      primaryEndpointMidpointConstant t w*weylTerm Ω (((n+((J+1)+K):ℕ):ℝ)/2) := by
    have hh := primaryEndpointMidpointConstant_nonneg t w
    positivity
  constructor
  · intro w
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hL) (hlead w))
      (mul_nonneg (by norm_num : (0:ℝ)≤2) (mul_nonneg (herr w) hcost))
  intro w z hz hzIm
  have hh := actual_primary_frozenZ_lift_mask_family_bound hn hK e he
    t hscale hdim hretain hρ hρ' hσ band r hj hwidth hrnorm hl w hz hzIm hs hp hf s u C hdu hb hC hL hsum
  have hk := hh.trans (add_le_add (le_refl _) (mul_le_mul_right (mul_le_mul_right hframe _) 2))
  exact hk.trans_eq (ofReal_mask_family_heat_bound hL (hlead w) (herr w) hcost).symm

end HighDimPolya

end
end

/-! ## Primary Label Growth -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

def primaryContourHeight (m : ℕ) := primaryStripHeight m/2

theorem primaryContourHeight_bounds (m : ℕ) :
    0<primaryContourHeight m ∧ primaryContourHeight m<primaryStripHeight m ∧ primaryContourHeight m≤1 :=
  ⟨half_pos (primaryStripHeight_pos m),half_lt_self (primaryStripHeight_pos m),
    (half_lt_self (primaryStripHeight_pos m)).le.trans (primaryStripHeight_le_one m)⟩

def primaryVerticalBound := Classical.choose densityVerticalBump_derivative_bounded

theorem primaryVerticalBound_nonneg : 0≤primaryVerticalBound :=
  (Classical.choose_spec densityVerticalBump_derivative_bounded).1

def primaryDensityGrowth (j : ℕ) := primaryDensityCoefficient*((j:ℝ)+2)^14

def primaryLabelGrowth (j m : ℕ) := (1+(j:ℝ)+(m:ℝ))^20

theorem primaryLabelGrowth_nonneg (j m : ℕ) : 0≤primaryLabelGrowth j m := by
  unfold primaryLabelGrowth
  positivity

def primaryGrowthConstant : ℝ :=
  primaryDensityCoefficient*2^14*(1+192*primaryVerticalBound*384^6)

theorem primaryGrowthConstant_nonneg : 0≤primaryGrowthConstant := by
  unfold primaryGrowthConstant
  positivity [primaryDensityCoefficient_nonneg,primaryVerticalBound_nonneg]

theorem primaryDensityGrowth_le (j m : ℕ) :
    primaryDensityGrowth j+192*primaryDensityGrowth j*primaryVerticalBound/(primaryContourHeight m)^6 ≤
      primaryGrowthConstant*primaryLabelGrowth j m := by
  let y := 1+(j:ℝ)+(m:ℝ)
  have hy : 1≤y := by unfold y; linarith [Nat.cast_nonneg (α := ℝ) j,Nat.cast_nonneg (α := ℝ) m]
  have hy' : 0<y := zero_lt_one.trans_le hy
  have hJ : (j:ℝ)+2≤2*y := by unfold y; linarith [Nat.cast_nonneg (α := ℝ) j,Nat.cast_nonneg (α := ℝ) m]
  have hM : (m:ℝ)+2≤2*y := by unfold y; linarith [Nat.cast_nonneg (α := ℝ) j,Nat.cast_nonneg (α := ℝ) m]
  have hV := primaryVerticalBound_nonneg
  have hC := primaryDensityCoefficient_nonneg
  have hu : (primaryContourHeight m)⁻¹ ≤ 384*y := by
    have he : (primaryContourHeight m)⁻¹=192*((m:ℝ)+2)/Real.pi := by
      unfold primaryContourHeight primaryStripHeight
      field_simp;
       ring
    rw [he]
    exact (div_le_self (by positivity) (by linarith [Real.pi_gt_three])).trans (by linarith only [hM])
  have hA : primaryDensityGrowth j≤primaryDensityCoefficient*2^14*y^14 := by
    unfold primaryDensityGrowth
    rw [mul_assoc,← mul_pow]
    gcongr
  have hB : 1+192*primaryVerticalBound*(primaryContourHeight m)⁻¹^6 ≤
      (1+192*primaryVerticalBound*384^6)*y^6 := by
    rw [add_mul,one_mul,mul_assoc (192*primaryVerticalBound),← mul_pow]
    have hu' := (primaryContourHeight_bounds m).1
    exact add_le_add (one_le_pow₀ hy)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu _) (by positivity))
  calc
    _ = primaryDensityGrowth j*(1+192*primaryVerticalBound*(primaryContourHeight m)⁻¹^6) := by
      rw [div_eq_mul_inv,inv_pow]; ring
    _ ≤ (primaryDensityCoefficient*2^14*y^14)*((1+192*primaryVerticalBound*384^6)*y^6) :=
      mul_le_mul hA hB (by positivity [(primaryContourHeight_bounds m).1]) (by positivity)
    _ = _ := by
      change _ = primaryGrowthConstant*y^20
      unfold primaryGrowthConstant
      rw [mul_mul_mul_comm (primaryDensityCoefficient*2^14) (y^14), ← pow_add]

theorem primaryLabelGrowth_decay (j m : ℕ) :
    primaryLabelGrowth j m*Real.exp (-(j:ℝ)/32-(m:ℝ)^2/16) ≤
      primaryPolynomialLabelMass (1/32) 20 j m := by
  apply mul_le_mul_of_nonneg_left _ (primaryLabelGrowth_nonneg j m)
  exact Real.exp_le_exp.mpr (by linarith only [sq_nonneg (m:ℝ)])

end HighDimPolya

end
end

/-! ## Primary Average Growth -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def primaryLevelConstant (t δ : ℝ) :=
  (4*(1+2*(8*Real.exp 8)))*
    (4800*(Real.exp 8)^2/profileSlope t)^3*(δ⁻¹^3+δ⁻¹^4)*primaryGrowthConstant

def primaryGammaConstant (t δ : ℝ) :=
  (4*(1+2*(8*Real.exp 8)))*
    (4800*(Real.exp 8)^2/profileSlope t)^3*(δ⁻¹^2/2+δ⁻¹^3/3)*primaryGrowthConstant*
      (800*Real.exp 8*(4*Real.exp 8+1)/(2*Real.pi*profileSlope t))

def primaryAverageConstant (t δ : ℝ) :=
  primaryLevelConstant t δ + 16*primaryGammaConstant t δ

variable {d K m : ℕ} (D : PrimaryProfileData d K m) (j : ℕ) {δ : ℝ} (hδ : 0<δ)
include hδ

theorem primaryLevelConstant_nonneg (t : ℝ) : 0≤primaryLevelConstant t δ := by
  unfold primaryLevelConstant
  positivity [primaryGrowthConstant_nonneg,profileSlope_pos t]

theorem primaryGammaConstant_nonneg (t : ℝ) : 0≤primaryGammaConstant t δ := by
  unfold primaryGammaConstant
  positivity [primaryGrowthConstant_nonneg,profileSlope_pos t]

theorem primaryAverageConstant_nonneg (t : ℝ) : 0≤primaryAverageConstant t δ :=
  add_nonneg (primaryLevelConstant_nonneg hδ t)
    (mul_nonneg (by norm_num) (primaryGammaConstant_nonneg hδ t))

theorem PrimaryProfileData.levelFactor_le :
    D.matrixLevelAveragingFactor δ (primaryContourHeight m) (primaryDensityGrowth j) primaryVerticalBound ≤
      primaryAverageConstant D.t δ*primaryLabelGrowth j m := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ)≤16) (primaryGammaConstant_nonneg hδ D.t)))
    (primaryLabelGrowth_nonneg j m))
  unfold matrixLevelAveragingFactor primaryLevelConstant
  rw [mul_assoc _ primaryGrowthConstant]
  exact mul_le_mul_of_nonneg_left (primaryDensityGrowth_le j m) (by positivity [profileSlope_pos D.t])

theorem PrimaryProfileData.gammaFactor_le {a : ℝ} (ha : δ≤a) :
    16*D.gammaAveragingFactor a (primaryContourHeight m) (primaryDensityGrowth j) primaryVerticalBound ≤
      primaryAverageConstant D.t δ*primaryLabelGrowth j m := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (primaryLevelConstant_nonneg hδ D.t)) (primaryLabelGrowth_nonneg j m))
  rw [mul_assoc (16:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold gammaAveragingFactor primaryAveragingFactor primaryGammaConstant
  rw [mul_right_comm _ (800*Real.exp 8*(4*Real.exp 8+1)/(2*Real.pi*profileSlope D.t)) (primaryLabelGrowth j m),
    mul_assoc _ primaryGrowthConstant]
  have hD : 0≤primaryDensityGrowth j := by
    unfold primaryDensityGrowth
    positivity [primaryDensityCoefficient_nonneg]
  have hs := profileSlope_pos D.t
  have hu := (primaryContourHeight_bounds m).1
  have hV := primaryVerticalBound_nonneg
  have hA := hδ.trans_le ha
  have hI := one_div_le_one_div_of_le hδ ha
  rw [one_div,one_div] at hI
  have hG := primaryDensityGrowth_le j m
  gcongr

end HighDimPolya

end
end

/-! ## Primary Mask Oscillation -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

theorem mask_level_arithmetic {x F P B B₁ h : ℝ}
    (hx : 0≤x) (hF : 0≤F) (hB : 0≤B) (hB₁ : 0≤B₁)
    (hh : 0<h) (hh' : h≤1) (hp : F≤P) :
    x*F*(h^2*B*h*((1/2000:ℝ)- -(1/2000)))/Real.pi ≤ x*P*(B+B₁) := by
  refine (div_le_self (by norm_num; positivity) (by linarith [Real.pi_gt_three])).trans ?_
  have hlt : 0≤(1/2000:ℝ)- -(1/2000) := by norm_num
  have hmul : h^2*B*h*((1/2000:ℝ)- -(1/2000))≤B := by
    calc
      _ ≤ 1^2*B*1*1 := by gcongr; norm_num
      _ = B := by ring
  exact mul_le_mul (mul_le_mul_of_nonneg_left hp hx)
    (hmul.trans (le_add_of_nonneg_right hB₁)) (by positivity) (mul_nonneg hx (hF.trans hp))

theorem mask_gamma_arithmetic {x F P B h : ℝ}
    (hx : 0≤x) (hF : 0≤F) (hB : 0≤B) (hh : 0<h) (hh' : h≤1) (hp : 16*F≤P) :
    x*F*(h*((2*Real.pi)*8*B)*h*((1/2000:ℝ)- -(1/2000)))/Real.pi ≤ x*P*B := by
  have he : x*F*(h*((2*Real.pi)*8*B)*h*((1/2000:ℝ)- -(1/2000)))/Real.pi =
      x*(16*F)*B*(h*h*(1/1000)) := by
    field_simp;
     ring
  rw [he]
  refine (mul_le_of_le_one_right (by positivity) ?_).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hx) hB)
  have hsq : h*h ≤ 1 := (mul_le_of_le_one_left hh.le hh').trans hh'
  exact (mul_le_of_le_one_left (by norm_num) hsq).trans (by norm_num)

namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)
  {ν : Type*} (s : Finset ν) (u : ν → Ambient d → ℝ)
  (hu : ∀ i,Measurable (u i)) (hb : ∀ i ξ,|u i ξ|≤1)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
  {l : ℝ} (hl : 0<l) (B : ℂ → ℝ) (hB : ∀ w,0≤B w)
  (hkernel : ∀ w z,z∈primaryStrip m → 0≤z.im →
    (∑ i ∈ s,(D.withMask (u i) (hu i) (hb i)).weightedMatrixKernel Ω l w z)≤
      ENNReal.ofReal (B w))

include b c hB hkernel in
theorem mask_oscillation (j : ℕ) {δ a a' γ : ℝ} (hδ : 0<δ) (ha : δ≤a) (ha' : δ≤a')
    (hγ : |γ| * (1+4/l)≤1/2) :
    let φ := pairedCoordinateDensity (sourceYShiftWidth j)
    let A := fun i level g => (D.withMask (u i) (hu i) (hb i)).matrixRelativeCountAverage
      hs hl φ level g (-(1/2000)) (1/2000)
    (∑ i ∈ s,|A i a γ - A i a' 0|) ≤
      (|γ| + |a-a'|)*(primaryAverageConstant D.t δ*primaryLabelGrowth j m)*(B 0+B 1) := by
  intro φ A
  have hφ := pairedCoordinateDensity_contDiff (sourceYShiftWidth j)
  have hc := pairedCoordinateDensity_compactSupport (sourceYShiftWidth_pos j)
  have hC : 0≤primaryDensityGrowth j := by unfold primaryDensityGrowth; positivity [primaryDensityCoefficient_nonneg]
  have hH := primaryVerticalBound_nonneg
  have hvert := (Classical.choose_spec densityVerticalBump_derivative_bounded).2
  obtain ⟨hu₀,hh,hle⟩ := primaryContourHeight_bounds m
  obtain ⟨h₀,h₁⟩ := primaryDensity_endpoints j
  have hx : -(1/2000:ℝ)≤1/2000 := by norm_num
  have hy : -(1/1000:ℝ)< -(1/2000) := by norm_num
  have hz : (1/2000:ℝ)<1/1000 := by norm_num
  have hg := D.mask_gamma_sum_estimate s u hu hb hs b c hl B hB hkernel hφ hc hC hH
    (primaryDensity_derivative j) hvert hx hy hz hu₀ hh h₀ h₁ (hδ.trans_le ha) hγ
  have ht := D.mask_level_sum_estimate s u hu hb hs b c hl B hB hkernel hφ hc hC hH
    (primaryDensity_derivative j) hvert hx hy hz hu₀ hh h₀ h₁ hδ ha' ha
  have h1 := hg.trans (mask_gamma_arithmetic (abs_nonneg _)
    (D.gammaAveragingFactor_nonneg _ _ hC hH (hδ.trans_le ha))
    (add_nonneg (hB 0) (hB 1)) hu₀ hle (D.gammaFactor_le j hδ ha))
  have h2 := ht.trans (mask_level_arithmetic (abs_nonneg _)
    (D.matrixLevelAveragingFactor_nonneg _ _ hC hH hδ) (hB 0) (hB 1) hu₀ hle (D.levelFactor_le j hδ))
  rw [add_mul,add_mul]
  refine le_trans ?_ (add_le_add h1 h2)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_sub_le (A i a γ) (A i a 0) (A i a' 0)
end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Mask Oscillation Scale -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def primaryOscillationCharge (t δ P R S : ℝ) (d j m : ℕ) : ℝ :=
  primaryAverageConstant t δ*
    (P*primaryPolynomialLabelMass (1/32) 20 j m+
      primaryLabelGrowth j m*maskRemainderCoefficient t*S*R/(d:ℝ))

theorem primaryOscillationCharge_nonneg (t : ℝ) {δ P R S : ℝ} (hδ : 0<δ)
    (hP : 0≤P) (hR : 0≤R) (hS : 0≤S) (d j m : ℕ) :
    0≤primaryOscillationCharge t δ P R S d j m := by
  unfold primaryOscillationCharge
  positivity [primaryAverageConstant_nonneg hδ t,primaryPolynomialLabelMass_nonneg (1/32) 20 j m,
    primaryLabelGrowth_nonneg j m,maskRemainderCoefficient_nonneg t]

theorem maskOscillation_scale {d : ℕ} (Ω : Set (Ambient d)) (hΩ : 0≤quantumHeatScale Ω)
    (j m : ℕ) (ρ t l S R : ℝ) {δ P : ℝ} (hδ : 0<δ) (hP : maskLeadingCoefficient ρ t l≤P)
    {x : ℝ} (hx : 0≤x) :
    x*(primaryAverageConstant t δ*primaryLabelGrowth j m)*
      (jointLiftMaskHeatBound Ω j m ρ t l 0 2 S R+jointLiftMaskHeatBound Ω j m ρ t l 1 2 S R) ≤
    x*primaryOscillationCharge t δ P R S d j m*quantumHeatScale Ω := by
  have h₁ := primaryLabelGrowth_nonneg j m
  have h₂ := maskLeadingCoefficient_nonneg ρ t l
  have h₃ := h₂.trans hP
  have h₄ := primaryAverageConstant_nonneg hδ t
  rw [jointLiftMaskHeatBound_sum]
  let y := Real.exp (-(j:ℝ)/32-(m:ℝ)^2/16)
  have h : maskLeadingCoefficient ρ t l*(primaryLabelGrowth j m*y)≤
      P*primaryPolynomialLabelMass (1/32) 20 j m :=
    mul_le_mul hP (primaryLabelGrowth_decay j m) (mul_nonneg h₁ (Real.exp_pos _).le) h₃
  have ht := add_le_add_left h (primaryLabelGrowth j m*maskRemainderCoefficient t*S*R/(d:ℝ))
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht h₄) hx) hΩ
  unfold primaryOscillationCharge
  unfold y at hh
  convert hh using 1; ring

end HighDimPolya

end
end

/-! ## Retained Mask Oscillation -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal NNReal
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

theorem retained_mask_oscillation {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 32*((24:ℝ)+96/profileRatio t+1)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (band : PrimaryBandWindow m e he ρ σ)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    (hwidth : ∀ i : Fin K,|r (e (Fin.natAdd (J+1) i))|≤1/(K:ℝ))
    (hrnorm : ‖(primarySupportFrame e he r).1.2‖≤1)
    {l : ℝ} (hl : 0<l)
    {Ω : Set (Ambient (n+((J+1)+K)))}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    {R : ℝ} (hR : 0≤R)
    (hproj : (∫ v,coordinateGaussianProjection (1/16) (fun i : Fin K => e (Fin.natAdd (J+1) i)) v
      ∂fourierIntensityMeasure Ω)≤R*heatDeficit Ω (((n+((J+1)+K):ℕ):ℝ)/2)/((n+((J+1)+K):ℕ):ℝ))
    {ι : Type*} (s : Finset ι) (u : ι → Ambient K → ℝ) (C : ι → ℝ≥0)
    (hdu : ∀ i,Differentiable ℝ (u i)) (hb : ∀ i ξ,|u i ξ|≤1)
    (hC : ∀ i ξ,‖fderiv ℝ (u i) ξ‖₊≤C i)
    (hsum : ∀ ξ,(∑ i ∈ s,u i ξ^4)≤2)
    {δ P a a' γ : ℝ} (hδ : 0<δ) (hP : maskLeadingCoefficient ρ t l ≤ P)
    (ha : δ≤a) (ha' : δ≤a') (hγ : |γ| * (1+4/l)≤1/2) :
    let D := bandPrimaryProfileData (m := m) hK e he t
      (primaryProfile_scale_of_power (k := 24) (M := 24) (by norm_num)
        (primary_frozenZ_scale_twentyFour hscale)) hρ hρ' hσ band
    let T := D.freezeY r hj
    let Q := primarySupportFrame e he
    let A := fun i level g => (T.withMask (fun ξ => u i (Q ξ).1.1)
      ((hdu i).continuous.measurable.comp Q.continuous.measurable.fst.fst)
      (fun ξ => hb i (Q ξ).1.1)).matrixRelativeCountAverage hs hl
        (pairedCoordinateDensity (sourceYShiftWidth J)) level g (-(1/2000)) (1/2000)
    (∑ i ∈ s,|A i a γ-A i a' 0|) ≤
      (|γ| + |a-a'|)*primaryOscillationCharge t δ P R
        (∑ i ∈ s,(2*(C i:ℝ))^2) (n+((J+1)+K)) J m*quantumHeatScale Ω := by
  intro D T Q A
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  have h := retained_mask_kernel (m := m) hn hK e he t hscale hdim hretain hρ hρ' hσ band r hj hwidth hrnorm
    hl hs hp hf hR hproj s u C hdu hb hC (by norm_num : (0:ℝ)≤2) hsum
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨v,b,_⟩ := exists_hilbertBasis ℂ (ComplexDomainL2 Ω)
  obtain ⟨w,c,_⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (angularFrequencyMeasure (n+((J+1)+K))))
  let : Countable v := hilbertBasis_countable_of_separable b
  let : Countable w := hilbertBasis_countable_of_separable c
  let U := fun i ξ => u i (Q ξ).1.1
  have hU (i) : Measurable (U i) := (hdu i).continuous.measurable.comp Q.continuous.measurable.fst.fst
  have hUb (i) (ξ) : |U i ξ|≤1 := hb i (Q ξ).1.1
  let B := fun w => jointLiftMaskHeatBound Ω J m ρ t l w 2 (∑ i ∈ s,(2*(C i:ℝ))^2) R
  have hh := T.mask_oscillation s U hU hUb hs b c hl B h.1 h.2 J hδ ha ha' hγ
  exact hh.trans (maskOscillation_scale Ω (quantumHeatScale_pos (by omega) hs hp hf).le J m ρ t l
    (∑ i ∈ s,(2*(C i:ℝ))^2) R hδ hP (by positivity : 0≤|γ|+|a-a'|))

end HighDimPolya

end
end
