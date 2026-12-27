/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.LineDensity
import Mathlib.Tactic

/-! # One-variable complex continuation along residual directions -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false



def LineBound16 (F : ℝ × ℝ → ℂ) (u : PlaneVelocity) (M : ℝ) : Prop :=
  ∀ a b l r : ℝ, l ≤ r → Icc l r ⊆ lineSection16 u a b →
    ∃ H : ℝ, 0 < H ∧ H ≤ 1 ∧ ∃ G : ℂ → ℂ,
      (∀ x ∈ Icc l r, G x = F (u.a*x+a,u.b*x+b)) ∧
      ContinuousOn G (Icc l r ×ℂ Icc 0 H) ∧
      (∀ z ∈ Ioo l r ×ℂ Ioo 0 H, DifferentiableAt ℂ G z) ∧
      ∀ z ∈ Icc l r ×ℂ Ioc 0 H, z.im^3 * ‖G z‖ ≤ H^3 * M

variable {F : ℝ × ℝ → ℂ} {u : PlaneVelocity} {M C : ℝ}

def lineTranslate16 (u : PlaneVelocity) (x : ℝ) (w : ℝ × ℝ) := (u.a*x+w.1,u.b*x+w.2)

def lineIntegrand16 (F : ℝ × ℝ → ℂ) (u : PlaneVelocity) (x : ℝ) (w : ℝ × ℝ) :=
  (lineDensity16 u w.1 w.2 x : ℂ) * F (lineTranslate16 u x w)

theorem lineAverage16 (hF : LineBound16 F u M) (hm : 0 ≤ M)
    (w : ℝ × ℝ) (hc : FourDerivatives16 (lineDensity16 u w.1 w.2) C) :
    ‖∫ x, lineIntegrand16 F u x w‖ ≤ 5*C*M := by
  obtain ⟨hs,hc,hder⟩ := hc
  have h₁ := lineDensity16_support u w.1 w.2
  by_cases h : (lineSection16 u w.1 w.2).Nonempty
  · obtain ⟨l,r,hlr,hwidth,he⟩ := lineSection16_interval _ _ _ h
    obtain ⟨H,hH,hH',G,hg,hg₁,hg₂,hg₃⟩ := hF w.1 w.2 l r hlr he.ge
    rw [he] at h₁
    have h₂ := cubic_boundary_average hs hc hm hder hlr hH hH' h₁ G hg₁ hg₂ hg₃
    refine le_trans (le_of_eq (congrArg norm (integral_congr_ae ?_)))
      (h₂.trans (mul_le_of_le_one_right (by positivity) hwidth))
    filter_upwards with x
    unfold lineIntegrand16
    by_cases hx : lineDensity16 u w.1 w.2 x = 0
    · simp [hx]
    rw [hg x (h₁ (subset_tsupport _ hx))]
    rfl
  · have hz (x : ℝ) : lineDensity16 u w.1 w.2 x = 0 :=
      by_contra fun hx => h ⟨x,h₁ (subset_tsupport _ hx)⟩
    simp only [lineIntegrand16,hz,Complex.ofReal_zero,zero_mul,integral_zero,norm_zero]
    positivity


def planeBox16 : Set (ℝ × ℝ) := Icc (-1) 2 ×ˢ Icc (-1) 2

lemma planeBox16_compact : IsCompact planeBox16 := isCompact_Icc.prod isCompact_Icc

lemma planeBox16_volume :
    ((volume : Measure ℝ).prod (volume : Measure ℝ)).real planeBox16 = 9 := by
  rw [Measure.real,planeBox16,Measure.prod_prod,ENNReal.toReal_mul,
    ← Measure.real,Real.volume_real_Icc]
  norm_num

theorem lineSection16_box {x : ℝ} {w : ℝ × ℝ} (hx : x ∈ lineSection16 u w.1 w.2) :
    w ∈ planeBox16 := by
  obtain ⟨hx,ha,hb⟩ := hx
  have h (v y : ℝ) (hv : |v| ≤ 1) (hy : v*x+y ∈ Icc 0 1) : y ∈ Icc (-1:ℝ) 2 := by
    have h₁ : |v*x| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg hx.1]
      exact (mul_le_of_le_one_left hx.1 hv).trans hx.2
    obtain ⟨hl,hr⟩ := abs_le.mp h₁
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  exact ⟨h _ _ (by linarith [u.unit,abs_nonneg u.b]) ha,
    h _ _ (by linarith [u.unit,abs_nonneg u.a]) hb⟩

lemma lineIntegrand16_support (F : ℝ × ℝ → ℂ) (u : PlaneVelocity) {x : ℝ} {w : ℝ × ℝ}
    (h : lineIntegrand16 F u x w ≠ 0) : x ∈ Icc (0:ℝ) 1 ∧ w ∈ planeBox16 := by
  have h₁ : lineDensity16 u w.1 w.2 x ≠ 0 := by
    intro h₁
    simp [lineIntegrand16,h₁] at h
  have hm := lineDensity16_support u w.1 w.2 (subset_tsupport _ h₁)
  exact ⟨hm.1,lineSection16_box hm⟩

theorem lineIntegrand16_integrable (h : Continuous F) (u : PlaneVelocity) :
    Integrable (Function.uncurry (lineIntegrand16 F u))
      (volume.prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
  apply Continuous.integrable_of_hasCompactSupport
  · have hc := meanSixDensity_smooth.continuous
    unfold Function.uncurry lineIntegrand16 lineDensity16 lineTranslate16
    fun_prop
  · refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod planeBox16_compact) ?_
    rintro ⟨x,w⟩ hne
    exact lineIntegrand16_support F u hne


def planeDensityValue16 (F : ℝ × ℝ → ℂ) (w : ℝ × ℝ) :=
  (meanSixDensity w.1:ℂ) * ((meanSixDensity w.2:ℂ) * F w)

lemma planeDensityValue16_integrable (h : Continuous F) :
    Integrable (planeDensityValue16 F) (volume.prod volume) := by
  apply Continuous.integrable_of_hasCompactSupport
  · have hc := meanSixDensity_smooth.continuous
    unfold planeDensityValue16
    fun_prop
  · refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))) ?_
    rintro ⟨x,y⟩ hne
    have h₁ : meanSixDensity x ≠ 0 := by
      intro h₁
      exact hne (by simp [planeDensityValue16,h₁])
    have h₂ : meanSixDensity y ≠ 0 := by
      intro h₂
      exact hne (by simp [planeDensityValue16,h₂])
    exact ⟨meanSixDensity16_mem h₁,meanSixDensity16_mem h₂⟩

theorem lineIntegrand16_integral (h : Continuous F) (u : PlaneVelocity) :
    (∫ w, ∫ x, lineIntegrand16 F u x w ∂volume ∂(volume.prod volume)) =
      ∫ w, planeDensityValue16 F w ∂(volume.prod volume) := by
  have h₁ (x : ℝ) (w : ℝ × ℝ) : lineIntegrand16 F u x w =
      (meanSixDensity x:ℂ) * planeDensityValue16 F ((u.a*x,u.b*x)+w) := by
    simp only [lineIntegrand16,lineDensity16,lineTranslate16,planeDensityValue16,Prod.fst_add,
      Prod.snd_add,Complex.ofReal_mul,mul_assoc]
    rfl
  have h₂ : (∫ x, (meanSixDensity x:ℂ)) = 1 := by
    simpa using (integral_meanSix_continuous (F := fun _ => 1) continuousOn_const).symm
  rw [← integral_integral_swap (lineIntegrand16_integrable h u)]
  simp_rw [h₁,integral_const_mul,integral_add_left_eq_self,integral_mul_const,h₂,one_mul]


theorem planeDensityValue16_integral (h : Continuous F) :
    (∫ w, planeDensityValue16 F w ∂(volume.prod volume)) =
      ∫ v, ∫ w, F (meanSix v,meanSix w) ∂blockLaw ∂blockLaw := by
  have h₁ (x : ℝ) : (∫ w, F (x,meanSix w) ∂blockLaw) =
      ∫ y, (meanSixDensity y:ℂ) * F (x,y) := by
    exact integral_meanSix_continuous (F := fun y => F (x,y)) (by fun_prop)
  let f (x y : ℝ) := (meanSixDensity y:ℂ) * F (x,y)
  have h₂ (x : ℝ) : ∫ y in Icc (0:ℝ) 1, f x y = ∫ y, f x y := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    have hz : meanSixDensity y = 0 := by_contra fun hn => hy (meanSixDensity16_mem hn)
    simp [f,hz]
  have hc : Continuous fun x => ∫ y, f x y := by
    simp_rw [← h₂]
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    have hs := meanSixDensity_smooth.continuous
    unfold Function.uncurry f
    fun_prop
  rw [integral_prod _ (planeDensityValue16_integrable h)]
  simp_rw [h₁]
  rw [integral_meanSix_continuous hc.continuousOn]
  simp only [planeDensityValue16,f,integral_const_mul]

/-- The average along one chosen direction controls the full two-coordinate
integral. The constant is independent of the direction. -/
theorem planeAverage16 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : ℝ × ℝ → ℂ} {u : PlaneVelocity} {M : ℝ},
      Continuous F → LineBound16 F u M → 0 ≤ M →
      ‖∫ v, ∫ w, F (meanSix v,meanSix w) ∂blockLaw ∂blockLaw‖ ≤ C*M := by
  obtain ⟨C,hc⟩ := lineDensity16_uniform
  have hC := (hc ⟨0,0,by norm_num⟩ 0 0).2.1
  refine ⟨45*C,by positivity,?_⟩
  intro F u M h hF hm
  rw [← planeDensityValue16_integral h,← lineIntegrand16_integral h u]
  have hz (w : ℝ × ℝ) (hw : w ∉ planeBox16) : ∫ x, lineIntegrand16 F u x w = 0 := by
    apply integral_eq_zero_of_ae
    exact ae_of_all _ fun _ => by_contra fun hne => hw (lineIntegrand16_support F u hne).2
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine (norm_setIntegral_le_of_norm_le_const planeBox16_compact.measure_lt_top
    (fun w _ => lineAverage16 hF hm w (hc u w.1 w.2))).trans ?_
  rw [planeBox16_volume]
  exact le_of_eq (by ring)

end HighDimPolya.Quantitative
end
end
