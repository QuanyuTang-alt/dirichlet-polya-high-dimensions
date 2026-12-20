/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Center.Average
import Mathlib.Tactic

/-! # Center distribution and Taylor estimates -/

/-! ## Center Distribution -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

def centerCDF (s : ℝ) := ∫ x in Iic s, pairedCoordinateDensity 1 x
def centerDensityCap := Classical.choose pairedCoordinate_uniform_derivative

theorem centerDensityCap_nonneg : 0≤centerDensityCap :=
  (Classical.choose_spec pairedCoordinate_uniform_derivative).1

theorem centerDensity_bound (x : ℝ) : |pairedCoordinateDensity 1 x|≤centerDensityCap := by
  simpa [centerDensityCap] using (Classical.choose_spec pairedCoordinate_uniform_derivative).2
    1 (by norm_num) le_rfl 0 (by decide) x

theorem centerDensity_lip (x y : ℝ) :
    |pairedCoordinateDensity 1 y-pairedCoordinateDensity 1 x|≤centerDensityCap*|y-x| := by
  simp only [← Real.norm_eq_abs]
  apply Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (pairedCoordinateDensity_contDiff 1).differentiable (by simp) z) _
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (mem_univ x) (mem_univ y)
  intro z _
  simpa [centerDensityCap,iteratedDeriv_one,Real.norm_eq_abs] using
    (Classical.choose_spec pairedCoordinate_uniform_derivative).2
      1 (by norm_num) le_rfl 1 (by decide) z

theorem centerDensity_integrable : Integrable (pairedCoordinateDensity 1) :=
  (pairedCoordinateDensity_contDiff 1).continuous.integrable_of_hasCompactSupport
    (pairedCoordinateDensity_compactSupport (by norm_num : (0:ℝ)<1))

theorem centerCDF_eq (s : ℝ) :
    (pairedCoordinateLaw 1).real (Iic s)=centerCDF s := by
  rw [Measure.real,pairedCoordinateLaw,withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal (centerDensity_integrable.restrict (s:=Iic s))
      (Filter.Eventually.of_forall (pairedCoordinateDensity_nonneg (by norm_num : (0:ℝ)<1))),
    ENNReal.toReal_ofReal (integral_nonneg (pairedCoordinateDensity_nonneg (by norm_num : (0:ℝ)<1)))]
  rfl

theorem centerCDF_sub (x y : ℝ) :
    centerCDF y-centerCDF x=∫ z in x..y,pairedCoordinateDensity 1 z :=
  intervalIntegral.integral_Iic_sub_Iic centerDensity_integrable.integrableOn
    centerDensity_integrable.integrableOn

theorem centerCDF_lip (x y : ℝ) : |centerCDF y-centerCDF x|≤centerDensityCap*|y-x| := by
  rw [centerCDF_sub,← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun z _ => (Real.norm_eq_abs _).trans_le (centerDensity_bound z))

theorem centerCDF_second (x y : ℝ) :
    |centerCDF y-centerCDF x-pairedCoordinateDensity 1 x*(y-x)|≤centerDensityCap*(y-x)^2 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=x) (b:=y)
    (f:=fun z => pairedCoordinateDensity 1 z-pairedCoordinateDensity 1 x)
    (C:=centerDensityCap*|y-x|) (fun z hz =>
      (Real.norm_eq_abs _).trans_le ((centerDensity_lip x z).trans
        (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hz))
          centerDensityCap_nonneg)))
  rw [intervalIntegral.integral_sub centerDensity_integrable.intervalIntegrable
    intervalIntegrable_const,← centerCDF_sub,intervalIntegral.integral_const,smul_eq_mul,
    mul_comm (y-x),Real.norm_eq_abs,mul_assoc,← pow_two,sq_abs] at h
  exact h

end HighDimPolya

end
end

/-! ## Center Law -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

structure CenterLaw (d : ℕ) where
  hd : 8≤d
  sign : Bool
  C : ℝ
  large : 2≤C

namespace CenterLaw
variable {d : ℕ} (D : CenterLaw d)

include D in
theorem dimension : 8≤(d:ℝ) := by exact_mod_cast D.hd

theorem gamma_bound {x : ℝ} (hx : |x|<1) : |physicalCenterRealGamma d D.sign x|<1 := by
  have hd : 0<(d:ℝ) := by linarith only [D.dimension]
  rw [physicalCenterRealGamma,show
    primaryLabelSign D.sign*3/(2*(d:ℝ))-x/(d:ℝ)=(primaryLabelSign D.sign*(3/2)-x)/(d:ℝ)
      by ring,abs_div,abs_of_pos hd,div_lt_iff₀ hd]
  apply (abs_sub _ _).trans_lt
  rw [abs_mul,abs_primaryLabelSign,one_mul,abs_of_pos (by norm_num : (0:ℝ)<3/2)]
  linarith only [D.dimension,hx]

def law : PencilLaw (pairedCoordinateLaw 1) where
  scale x := D.C+physicalCenterRealGamma d D.sign x
  meas := by unfold physicalCenterRealGamma; fun_prop
  cap := D.C+1
  pos := by linarith only [D.large]
  range := by
    filter_upwards [ae_pairedCoordinateLaw_abs_lt (by norm_num : (0:ℝ)<1)] with x hx
    obtain ⟨h1,h2⟩ := abs_lt.mp (D.gamma_bound hx)
    constructor <;> linarith only [D.large,h1,h2]

local instance : IsProbabilityMeasure (pairedCoordinateLaw 1) :=
  pairedCoordinateLaw_isProbability (by norm_num)

def cut (s : ℝ) := D.C*d+primaryLabelSign D.sign*(3/2)-(d:ℝ)/s

theorem test_eq {s : ℝ} (hs : 0< s) :
    D.law.test s=centerCDF (D.cut s) := by
  have hd : 0<(d:ℝ) := by linarith only [D.dimension]
  have he : D.law.event s=(Iic (D.cut s)).indicator (1 : ℝ → ℝ) := by
    funext x
    simp only [PencilLaw.event,law,physicalCenterRealGamma,Set.indicator,Iic,Set.mem_ofPred_eq,
      cut,Pi.one_apply]
    have hi : 1 ≤ (D.C+(primaryLabelSign D.sign*3/(2*(d:ℝ))-x/(d:ℝ)))*s ↔
        x ≤ D.C*d+primaryLabelSign D.sign*(3/2)-(d:ℝ)/s := by
      field_simp
      constructor <;> intro h <;> linarith
    simp only [hi]
  rw [PencilLaw.test,he,integral_indicator_one measurableSet_Iic,centerCDF_eq]

theorem zero_boundary :
    pairedCoordinateDensity 1 (D.cut D.law.cap⁻¹)=0 ∧ D.law.test D.law.cap⁻¹=0 := by
  have hc : D.cut D.law.cap⁻¹≤ -1 := by
    unfold cut
    rw [div_inv_eq_mul]
    change D.C*d+primaryLabelSign D.sign*(3/2)-(d:ℝ)*(D.C+1)≤ -1
    linarith only [D.dimension,(abs_le.mp (abs_primaryLabelSign D.sign).le).2]
  have hz {x : ℝ} (hx : x≤D.cut D.law.cap⁻¹) : pairedCoordinateDensity 1 x=0 := by
    by_contra hn
    have h := pairedCoordinateDensity_support (by norm_num : (0:ℝ)<1) hn
    linarith only [hx,hc,neg_le_abs x,h]
  refine ⟨hz le_rfl,?_⟩
  rw [D.test_eq (inv_pos.mpr D.law.pos),centerCDF]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
  exact hz hx

end CenterLaw
end HighDimPolya

end
end

/-! ## Center Taylor -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def centerLip (d : ℕ) (C : ℝ) := centerDensityCap*(d*(C+1)^2)
def centerSecond (d : ℕ) (C : ℝ) :=
  centerDensityCap*((d*(C+1)^2)^2 + d*(C+1)^3)

namespace CenterLaw
variable {d : ℕ} (D : CenterLaw d)

local instance : IsProbabilityMeasure (pairedCoordinateLaw 1) :=
  pairedCoordinateLaw_isProbability (by norm_num)

def slope (s : ℝ) :=
  pairedCoordinateDensity 1 (D.cut s)*((d:ℝ)*s⁻¹^2)

theorem lip_nn : 0≤centerLip d D.C := by
  unfold centerLip
  positivity [centerDensityCap_nonneg]

theorem second_nn : 0≤centerSecond d D.C := by
  have hc : 0≤D.C := by linarith only [D.large]
  unfold centerSecond
  positivity [centerDensityCap_nonneg]

theorem cut_estimates {s t : ℝ} (hs : D.law.cap⁻¹≤ s) (ht : D.law.cap⁻¹≤t) :
    |D.cut t-D.cut s| ≤ (d*D.law.cap^2)*|t-s| ∧
    |D.cut t-D.cut s-((d:ℝ)*s⁻¹^2)*(t-s)| ≤ (d*D.law.cap^3)*(t-s)^2 := by
  have hc := D.law.pos
  have hs' := (inv_pos.mpr hc).trans_le hs
  have ht' := (inv_pos.mpr hc).trans_le ht
  have hs1 := inv_le_of_inv_le₀ hc hs
  have ht1 := inv_le_of_inv_le₀ hc ht
  have h₁ : D.cut t-D.cut s=d*(s⁻¹*t⁻¹)*(t-s) := by
    unfold cut
    field_simp
    ring
  have h₂ : D.cut t-D.cut s-((d:ℝ)*s⁻¹^2)*(t-s)= -(d*(s⁻¹^2*t⁻¹)*(t-s)^2) := by
    rw [h₁]
    field_simp
    ring
  constructor
  · rw [h₁,abs_mul,abs_of_nonneg (by positivity : 0≤(d:ℝ)*(s⁻¹*t⁻¹)),pow_two]
    gcongr
  rw [h₂,abs_neg,abs_of_nonneg (by positivity),show D.law.cap^3=D.law.cap^2*D.law.cap by ring]
  gcongr

theorem above {s t : ℝ} (hs : D.law.cap⁻¹≤ s) (ht : D.law.cap⁻¹≤t) :
    |D.law.test t-D.law.test s|≤centerLip d D.C*|t-s| ∧
    |D.law.test t-D.law.test s-D.slope s*(t-s)|≤centerSecond d D.C*(t-s)^2 := by
  have hc := D.law.pos
  rw [D.test_eq ((inv_pos.mpr hc).trans_le ht),D.test_eq ((inv_pos.mpr hc).trans_le hs)]
  obtain ⟨h₁,h₂⟩ := D.cut_estimates hs ht
  constructor
  · exact (centerCDF_lip _ _).trans ((mul_le_mul_of_nonneg_left h₁
      centerDensityCap_nonneg).trans_eq (mul_assoc _ _ _).symm)
  have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h₁ 2) centerDensityCap_nonneg
  rw [sq_abs,mul_pow,sq_abs] at hb
  have hd := (centerCDF_second _ _).trans hb
  have hf := mul_le_mul (centerDensity_bound (D.cut s)) h₂ (abs_nonneg _) centerDensityCap_nonneg
  rw [← abs_mul] at hf
  change _ ≤ centerDensityCap*((d*D.law.cap^2)^2 + d*D.law.cap^3)*(t-s)^2
  unfold slope
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hd).1,(abs_le.mp hd).2,(abs_le.mp hf).1,(abs_le.mp hf).2]

end CenterLaw
end HighDimPolya

end
end

/-! ## Center Extension -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem extend_constant_taylor {f v : ℝ → ℝ} {b L M : ℝ} (hl : 0≤ L) (hm : 0≤M)
    (hz : ∀ s, s≤b → f s=0) (hv : v b=0)
    (h : ∀ {s t}, b≤ s → b≤t → |f t-f s|≤L*|t-s| ∧ |f t-f s-v s*(t-s)|≤M*(t-s)^2)
    (s t : ℝ) :
    |f t-f s|≤L*|t-s| ∧ |f t-f s-v (max s b)*(t-s)|≤3*M*(t-s)^2 := by
  have hf (x : ℝ) : f (max x b)=f x := by
    rcases le_total b x with hx|hx
    · rw [max_eq_left hx]
    rw [max_eq_right hx,hz b le_rfl,hz x hx]
  obtain ⟨h₁,h₂⟩ := h (le_max_right s b) (le_max_right t b)
  rw [hf,hf] at h₁ h₂
  refine ⟨h₁.trans (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs t s b) hl),?_⟩
  have hs' := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (abs_max_sub_max_le_abs t s b) 2) hm
  rw [sq_abs,sq_abs] at hs'
  replace h₂ := h₂.trans hs'
  rcases le_or_gt s b with hs|hs
  · rw [max_eq_right hs,hv,zero_mul,sub_zero] at h₂ ⊢
    exact h₂.trans (by nlinarith only [mul_nonneg hm (sq_nonneg (t-s))])
  rw [max_eq_left hs.le] at h₂ ⊢
  rcases le_or_gt b t with ht|ht
  · rw [max_eq_left ht] at h₂
    exact h₂.trans (by nlinarith only [mul_nonneg hm (sq_nonneg (t-s))])
  have hfb := (h (s:=b) le_rfl hs.le).2
  have hfs := (h hs.le (t:=b) le_rfl).2
  rw [hv,zero_mul,sub_zero,hz b le_rfl,sub_zero] at hfb
  rw [hz b le_rfl,zero_sub] at hfs
  have hslope : |v s|≤2*M*(s-b) := by
    apply (mul_le_mul_iff_of_pos_right (sub_pos.mpr hs)).mp
    rw [← abs_of_pos (sub_pos.mpr hs)]
    rw [← abs_mul]
    rw [abs_of_pos (sub_pos.mpr hs)]
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp hfb).1,(abs_le.mp hfb).2,(abs_le.mp hfs).1,(abs_le.mp hfs).2]
  rw [hz t ht.le,zero_sub]
  apply (abs_sub _ _).trans
  rw [abs_neg,abs_mul,abs_of_neg (sub_neg.mpr (ht.trans hs))]
  have hsq : (s-b)^2≤(s-t)^2 := pow_le_pow_left₀ (by linarith) (by linarith) _
  have h3 := mul_le_mul_of_nonneg_right hslope (show 0≤ -(t-s) by linarith)
  linarith only [hfb,mul_le_mul_of_nonneg_left hsq hm,h3,
    mul_nonneg (mul_nonneg hm (show 0≤b-t by linarith)) (show 0≤ s-t by linarith)]

namespace CenterLaw
variable {d : ℕ} (D : CenterLaw d)
local instance : IsProbabilityMeasure (pairedCoordinateLaw 1) :=
  pairedCoordinateLaw_isProbability (by norm_num)

def velocity (s : ℝ) := D.slope (max s D.law.cap⁻¹)

theorem taylor (s t : ℝ) :
    |D.law.test t-D.law.test s|≤centerLip d D.C*|t-s| ∧
    |D.law.test t-D.law.test s-D.velocity s*(t-s)|≤3*centerSecond d D.C*(t-s)^2 := by
  apply extend_constant_taylor D.lip_nn D.second_nn _ _ (fun {_ _} => D.above)
  · intro s hs
    rcases hs.eq_or_lt with rfl|h
    · exact D.zero_boundary.2
    exact D.law.vanish h
  rw [slope,D.zero_boundary.1,zero_mul]

end CenterLaw
end HighDimPolya

end
end

/-! ## Center Rule -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def centerRuleCost (d : ℕ) (C δ : ℝ) :=
  (centerLip d C*δ⁻¹)^2+3*centerSecond d C*δ⁻¹

namespace CenterLaw
variable {d : ℕ} (D : CenterLaw d)
local instance : IsProbabilityMeasure (pairedCoordinateLaw 1) :=
  pairedCoordinateLaw_isProbability (by norm_num)

theorem rule_nn {δ : ℝ} (hδ : 0<δ) : 0≤centerRuleCost d D.C δ := by
  have := D.second_nn
  unfold centerRuleCost
  positivity

theorem rule {a δ : ℝ} (hδ : 0<δ) (ha : δ≤a) :
    PencilRule a (centerRuleCost d D.C δ) D.law.test D.velocity := by
  have hl := D.lip_nn
  have hm := D.second_nn
  refine ⟨D.law.vanish (inv_pos.mpr D.law.pos),D.rule_nn hδ,?_,?_⟩
  · intro g h s hg hh _ _
    have hle := ha.trans (le_add_of_nonneg_right hh)
    have hp := hδ.trans_le hle
    have he : g/(a+h)-s=(a+h)⁻¹*(g-s*(a+h)) := by field_simp
    have ht := (D.taylor s (g/(a+h))).1
    rw [he,abs_mul,abs_of_pos (inv_pos.mpr hp),← mul_assoc] at ht
    have hh' := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs,mul_pow,sq_abs] at hh'
    apply hh'.trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold centerRuleCost
    exact (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (inv_anti₀ hδ hle) hl) _).trans
      (le_add_of_nonneg_right (by positivity))
  · intro g h s hg hh _ _
    have hle := ha.trans (le_add_of_nonneg_right hh)
    have hp := hδ.trans_le hle
    have ht := mul_le_mul_of_nonneg_right (D.taylor s (g/(a+h))).2 hp.le
    rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp] at ht
    rw [show (D.law.test (g/(a+h))-D.law.test s-D.velocity s*(g/(a+h)-s))*(a+h)=
      D.law.test (g/(a+h))*(a+h)-D.law.test s*(a+h)-D.velocity s*(g-s*(a+h)) by
        field_simp,
      show 3*centerSecond d D.C*(g/(a+h)-s)^2*(a+h)=
        (3*centerSecond d D.C*(a+h)⁻¹)*(g-s*(a+h))^2 by field_simp] at ht
    apply ht.trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left (inv_anti₀ hδ hle)
      (show 0≤3*centerSecond d D.C by positivity)).trans
        (le_add_of_nonneg_left (sq_nonneg _))

end CenterLaw
end HighDimPolya

end
end
