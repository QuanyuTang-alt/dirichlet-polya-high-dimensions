/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Matrix.FrozenZ
public import HighDimPolya.Matrix.Relative
import Mathlib.Tactic

/-! # Weighted translations and the heat bound -/

/-! ## The fundamental theorem of calculus along translations of the mask

Use the product rule also at cutoff zeros and isolate the finitely many
exceptional spheres on each nonconstant line. Frequency transport then
returns the original mask.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology Real InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false

theorem actual_primary_translated_mask_matrix_continuous {n J K m : ℕ}
    (hK : 1≤K) (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 4≤(K:ℝ)*profileRatio t)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
    Continuous ((D.translateYMask r hj).correctedMatrix l γ z) := by
  dsimp only
  let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
  exact (D.translateYMask r hj).continuous_correctedMatrix
    ((contDiff_primaryAmbientMainWeight e he m ρ σ (s := 1)).continuous.comp
      (continuous_id.sub continuous_const))
    (Real.sqrt_pos.mpr (by positivity : 0<(K:ℝ)/2)).ne' hl γ z

set_option maxHeartbeats 650000 in
theorem actual_primary_translated_mask_matrix_hasDerivAt_line {n J K m : ℕ}
    (hK : 1≤K) (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 4≤(K:ℝ)*profileRatio t)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (ξ v : Ambient (n+((J+1)+K))) (τ : ℝ)
    (hbranch : gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
      (fun i => e (Fin.natAdd (J+1) i)) (ξ+τ • v)≠1) :
    let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
    let A := D.translateYMask r hj
    HasDerivAt (fun s : ℝ => A.correctedMatrix l γ z (ξ+s • v))
      (A.correctedMomentumMatrix l γ z (ξ+τ • v) v) τ := by
  dsimp only
  have hh := actual_primary_translated_mask_momentum_full
    hK e he t hscale hρ hρ' hσ r hj hl γ hz (ξ+τ • v) v hbranch
  dsimp only at hh
  have hh' := hh.scomp_of_eq τ ((hasDerivAt_id τ).sub_const τ) (by simp)
  convert! hh' using 1
  · funext s
    have hvec : ξ+τ • v+(s-τ) • v=ξ+s • v := by rw [sub_smul]; abel
    simp only [Function.comp_apply,id_eq,hvec]
  · simp

set_option maxHeartbeats 750000 in
theorem actual_primary_translated_mask_matrix_line_integral {n J K m : ℕ}
    (hK : 1≤K) (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 4≤(K:ℝ)*profileRatio t)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (ξ v : Ambient (n+((J+1)+K)))
    (hbranch : gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
      (fun i => e (Fin.natAdd (J+1) i)) ξ≠1) {a b : ℝ} (hab : a≤b)
    (hi : let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
      IntervalIntegrable (fun τ => (D.translateYMask r hj).correctedMomentumMatrix
        l γ z (ξ+τ • v) v) volume a b) :
    let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
    let A := D.translateYMask r hj
    (∫ τ in a..b,A.correctedMomentumMatrix l γ z (ξ+τ • v) v)=
      A.correctedMatrix l γ z (ξ+b • v)-A.correctedMatrix l γ z (ξ+a • v) := by
  dsimp only at hi ⊢
  let D := actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ
  let A := D.translateYMask r hj
  let S := (gradientLiftWeight_line_branch_finite A.R A.e ξ v hbranch).toFinset
  have hc : Continuous (fun τ : ℝ => A.correctedMatrix l γ z (ξ+τ • v)) :=
    (actual_primary_translated_mask_matrix_continuous hK e he t hscale hρ hρ' hσ
      r hj hl γ z).comp (by fun_prop)
  apply integral_eq_sub_of_hasDerivAt_off_finset_vector S _ _ a b hab hc.continuousOn
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hi)
  intro τ hτ hτS
  apply actual_primary_translated_mask_matrix_hasDerivAt_line hK e he t hscale hρ hρ' hσ
    r hj hl γ hz ξ v τ
  simpa only [S,Finite.mem_toFinset,mem_ofPred_eq,A,D,
    PrimaryProfileData.translateYMask,actualPrimaryProfileData] using! hτS

end HighDimPolya

end
end

/-! ## Line FTC for the fixed-mask frozen lift model

The only line exceptions are the finite roots of the B=1
quadratic. The full product-rule derivative is used at every other
point, including the zero-cutoff points.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology Real InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 250000

theorem actual_primary_frozenZ_matrix_continuous {n J K m : ℕ}
    (hK : 1≤K) (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 4≤(K:ℝ)*profileRatio t)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (band : PrimaryBandWindow m e he ρ σ)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    let D := bandPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ band
    Continuous ((D.freezeY r hj).correctedMatrix l γ z) := by
  dsimp only
  let D := bandPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ band
  exact (D.freezeY r hj).continuous_correctedMatrix
    band.continuous
    (Real.sqrt_pos.mpr (by positivity : 0<(K:ℝ)/2)).ne' hl γ z

set_option maxHeartbeats 650000 in
theorem actual_primary_frozenZ_matrix_hasDerivAt_line {n J K m : ℕ}
    (hK : 1≤K) (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 4≤(K:ℝ)*profileRatio t)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (band : PrimaryBandWindow m e he ρ σ)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (ξ v : Ambient (n+((J+1)+K))) (τ : ℝ)
    (hbranch : gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
      (fun i => e (Fin.natAdd (J+1) i)) (ξ+τ • v)≠1) :
    let D := bandPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ band
    let A := D.freezeY r hj
    HasDerivAt (fun s : ℝ => A.correctedMatrix l γ z (ξ+s • v))
      (A.correctedMomentumMatrix l γ z (ξ+τ • v) v) τ := by
  dsimp only
  have hh := actual_primary_frozenZ_momentum_full
    hK e he t hscale hρ hρ' hσ band r hj hl γ hz (ξ+τ • v) v hbranch
  dsimp only at hh
  have hh' := hh.scomp_of_eq τ ((hasDerivAt_id τ).sub_const τ) (by simp)
  convert! hh' using 1
  · funext s
    have hvec : ξ+τ • v+(s-τ) • v=ξ+s • v := by rw [sub_smul]; abel
    simp only [Function.comp_apply,id_eq,hvec]
  · simp

set_option maxHeartbeats 750000 in
/-- Internal FTC lemma. Its line-integrability premise is to be
discharged from the derivative moment estimates by Fubini. -/
theorem actual_primary_frozenZ_matrix_line_integral {n J K m : ℕ}
    (hK : 1≤K) (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 4≤(K:ℝ)*profileRatio t)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (band : PrimaryBandWindow m e he ρ σ)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (ξ v : Ambient (n+((J+1)+K)))
    (hbranch : gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
      (fun i => e (Fin.natAdd (J+1) i)) ξ≠1) {a b : ℝ} (hab : a≤b)
    (hi : let D := bandPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ band
      IntervalIntegrable (fun τ => (D.freezeY r hj).correctedMomentumMatrix
        l γ z (ξ+τ • v) v) volume a b) :
    let D := bandPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ band
    let A := D.freezeY r hj
    (∫ τ in a..b,A.correctedMomentumMatrix l γ z (ξ+τ • v) v)=
      A.correctedMatrix l γ z (ξ+b • v)-A.correctedMatrix l γ z (ξ+a • v) := by
  dsimp only at hi ⊢
  let D := bandPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ band
  let A := D.freezeY r hj
  let S := (gradientLiftWeight_line_branch_finite A.R A.e ξ v hbranch).toFinset
  have hc : Continuous (fun τ : ℝ => A.correctedMatrix l γ z (ξ+τ • v)) :=
    (actual_primary_frozenZ_matrix_continuous hK e he t hscale hρ hρ' hσ band
      r hj hl γ z).comp (by fun_prop)
  apply integral_eq_sub_of_hasDerivAt_off_finset_vector S _ _ a b hab hc.continuousOn
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hi)
  intro τ hτ hτS
  apply actual_primary_frozenZ_matrix_hasDerivAt_line hK e he t hscale hρ hρ' hσ band
    r hj hl γ hz ξ v τ
  simpa only [S,Finite.mem_toFinset,mem_ofPred_eq,A,D,
    PrimaryProfileData.freezeY,bandPrimaryProfileData,actualPrimaryProfileData] using! hτS

end HighDimPolya

end
end

/-! ## Full matrix second translation moment with nonzero lift

The derivative mass discharges the FTC integrability by Fubini.
The cutoff and projector are evaluated in the original coordinates.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set MeasureTheory Filter
open scoped Topology Real InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 250000

set_option maxHeartbeats 750000 in
theorem actual_primary_frozenZ_momentum_second_mass_all_vectors {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 32*(((0+4:ℕ):ℝ)+16/profileRatio t+1)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (band : PrimaryBandWindow m e he ρ σ)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    (hr : ‖(primarySupportFrame e he r).1.1‖^2≤1/(K:ℝ))
    (hrnorm : ‖(primarySupportFrame e he r).1.2‖≤1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) :
    let D := bandPrimaryProfileData (m := m) hK e he t
      (primaryMomentum_scale_of_fourth (primary_frozenZ_scale_eight hscale)) hρ hρ' hσ band
    let T := D.freezeY r hj
    Integrable (fun ξ => ‖T.correctedMomentumMatrix l γ z ξ v‖^2)
      (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,‖T.correctedMomentumMatrix l γ z ξ v‖^2
      ∂angularFrequencyMeasure (n+((J+1)+K)))≤
        ‖v‖^2*(radialWeylDensity (n+((J+1)+K))*
          primaryFrozenZUniformSecondMassConstant ρ t l γ 0 0*
            Real.exp (-(J:ℝ)/16-(m:ℝ)^2/8)) := by
  dsimp only
  let D := bandPrimaryProfileData (m := m) hK e he t
    (primaryMomentum_scale_of_fourth (primary_frozenZ_scale_eight hscale)) hρ hρ' hσ band
  let T := D.freezeY r hj
  let u : Ambient (n+((J+1)+K)) := ‖v‖⁻¹ • v
  have hu : ‖u‖≤1 := by
    by_cases hv : v=0
    · simp only [u,hv,smul_zero,norm_zero]
      norm_num
    · exact (norm_smul_inv_norm hv).le
  have hvec : ‖v‖ • u=v := by
    by_cases hv : v=0
    · simp [u,hv]
    · dsimp only [u]
      rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv),one_smul]
  have hh := actual_primary_frozenZ_momentum_second_mass hn hK e he t 0 0 hscale
    hdim hretain hρ hρ' hσ band r hj hr hrnorm hl γ hz u hu
  dsimp only at hh
  simp only [pow_zero,one_mul] at hh
  have hbound : (∫ ξ,‖T.correctedMomentumMatrix l γ z ξ u‖^2
      ∂angularFrequencyMeasure (n+((J+1)+K)))≤
    radialWeylDensity (n+((J+1)+K))*primaryFrozenZUniformSecondMassConstant ρ t l γ 0 0*
      Real.exp (-(J:ℝ)/16-(m:ℝ)^2/8) := hh.2.trans (by
    have hx := mul_le_mul_of_nonneg_left
      (primaryFrozenZMomentumSecondMassConstant_decay J m hρ t hl γ 0 0)
        (radialWeylDensity_pos (by omega : 0<n+((J+1)+K))).le
    convert hx using 1 <;> ring)
  have heq : (fun ξ : Ambient (n+((J+1)+K)) => ‖T.correctedMomentumMatrix l γ z ξ v‖^2)=
      (fun ξ => ‖v‖^2*‖T.correctedMomentumMatrix l γ z ξ u‖^2) := by
    funext ξ
    conv_lhs => rw [← hvec,T.correctedMomentumMatrix_smul,norm_smul]
    rw [Real.norm_of_nonneg (norm_nonneg v),mul_pow]
  rw [heq]
  refine ⟨hh.1.const_mul _,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hbound (sq_nonneg _)

set_option maxHeartbeats 1400000 in
theorem actual_primary_frozenZ_matrix_translation_second_small {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 32*(((0+4:ℕ):ℝ)+16/profileRatio t+1)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (band : PrimaryBandWindow m e he ρ σ)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    (hr : ‖(primarySupportFrame e he r).1.1‖^2≤1/(K:ℝ))
    (hrnorm : ‖(primarySupportFrame e he r).1.2‖≤1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) :
    let D := bandPrimaryProfileData (m := m) hK e he t
      (primaryMomentum_scale_of_fourth (primary_frozenZ_scale_eight hscale)) hρ hρ' hσ band
    let T := D.freezeY r hj
    Integrable (fun ξ => ‖T.correctedMatrix l γ z (ξ+v)-T.correctedMatrix l γ z ξ‖^2)
      (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,‖T.correctedMatrix l γ z (ξ+v)-T.correctedMatrix l γ z ξ‖^2
      ∂angularFrequencyMeasure (n+((J+1)+K)))≤
        ‖v‖^2*(radialWeylDensity (n+((J+1)+K))*
          primaryFrozenZUniformSecondMassConstant ρ t l γ 0 0*
            Real.exp (-(J:ℝ)/16-(m:ℝ)^2/8)) := by
  dsimp only
  let D := bandPrimaryProfileData (m := m) hK e he t
    (primaryMomentum_scale_of_fourth (primary_frozenZ_scale_eight hscale)) hρ hρ' hσ band
  let T := D.freezeY r hj
  let μ := angularFrequencyMeasure (n+((J+1)+K))
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  let A := fun ξ : Ambient (n+((J+1)+K)) => T.correctedMomentumMatrix l γ z ξ v
  let H := fun p : ℝ × Ambient (n+((J+1)+K)) => ‖A (p.2+p.1 • v)‖^2
  let F := fun ξ : Ambient (n+((J+1)+K)) =>
    ‖T.correctedMatrix l γ z (ξ+v)-T.correctedMatrix l γ z ξ‖^2
  have hb : Continuous T.b := band.continuous
  have hAm : Measurable A := T.measurable_correctedMomentumMatrix hb l γ z v
  have hAi := actual_primary_frozenZ_momentum_second_mass_all_vectors hn hK e he t hscale
    hdim hretain hρ hρ' hσ band r hj hr hrnorm hl γ hz v
  dsimp only at hAi
  have hHm : Measurable H :=
    (hAm.comp (measurable_snd.add (measurable_fst.smul measurable_const))).norm.pow_const 2
  have hshift (τ : ℝ) : (∫ ξ,‖H (τ,ξ)‖ ∂μ)=(∫ ξ,‖A ξ‖^2 ∂μ) := by
    simp only [H,Real.norm_of_nonneg (sq_nonneg _)]
    exact integral_add_right_eq_self (fun ξ => ‖A ξ‖^2) (τ • v)
  have hHi : Integrable H (ν.prod μ) := by
    apply (integrable_prod_iff hHm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun τ => hAi.1.comp_add_right (τ • v)),?_⟩
    simpa only [hshift] using (integrable_const (∫ ξ,‖A ξ‖^2 ∂μ) : Integrable _ ν)
  have hG : Integrable (fun ξ => ∫ τ,H (τ,ξ) ∂ν) μ := hHi.integral_prod_right
  have hc : Continuous (T.correctedMatrix l γ z) :=
    actual_primary_frozenZ_matrix_continuous hK e he t
      (primaryMomentum_scale_of_fourth (primary_frozenZ_scale_eight hscale)) hρ hρ' hσ band r hj hl γ z
  have hFm : Measurable F := ((hc.measurable.comp
    (measurable_id.add measurable_const)).sub hc.measurable).norm.pow_const 2
  have hFG : ∀ᵐ ξ ∂μ,F ξ≤∫ τ,H (τ,ξ) ∂ν := by
    filter_upwards [hHi.prod_left_ae,primary_gradientLiftWeight_ae_ne_one hK e he] with ξ hξ hbranch
    have hAsm : AEStronglyMeasurable (fun τ : ℝ => A (ξ+τ • v)) ν :=
      (hAm.comp (measurable_const.add (measurable_id.smul measurable_const))).aestronglyMeasurable
    have hline : Integrable (fun τ : ℝ => A (ξ+τ • v)) ν :=
      (hξ.add (integrable_const 1)).mono' hAsm (Eventually.of_forall fun τ => by
        change ‖A (ξ+τ • v)‖≤‖A (ξ+τ • v)‖^2+1
        nlinarith only [sq_nonneg (‖A (ξ+τ • v)‖-1/2)])
    have hi : IntervalIntegrable (fun τ : ℝ => A (ξ+τ • v)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hline
    have hi2 : IntervalIntegrable (fun τ : ℝ => ‖A (ξ+τ • v)‖^2) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hξ
    have hFTC := actual_primary_frozenZ_matrix_line_integral hK e he t
      (primaryMomentum_scale_of_fourth (primary_frozenZ_scale_eight hscale)) hρ hρ' hσ band r hj hl γ hz
        ξ v hbranch (by norm_num : (0:ℝ)≤1) hi
    dsimp only at hFTC
    simp only [one_smul,zero_smul,add_zero] at hFTC
    have hh := unitInterval_integral_norm_sq_le hi hi2
    rw [hFTC] at hh
    simpa only [F,H,ν,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)] using! hh
  have hFi : Integrable F μ := hG.mono' hFm.aestronglyMeasurable (hFG.mono fun ξ hξ => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hξ)
  refine ⟨hFi,(integral_mono_ae hFi hG hFG).trans ?_⟩
  have heq : (∫ ξ,∫ τ,H (τ,ξ) ∂ν ∂μ)=(∫ ξ,‖A ξ‖^2 ∂μ) := by
    rw [← integral_prod_symm H hHi,integral_prod H hHi]
    have hpoint (τ : ℝ) : (∫ ξ,H (τ,ξ) ∂μ)=(∫ ξ,‖A ξ‖^2 ∂μ) :=
      integral_add_right_eq_self (fun ξ => ‖A ξ‖^2) (τ • v)
    simp only [hpoint]
    simp [ν,measureReal_def,Real.volume_Ioc]
  rw [heq]
  exact hAi.2

end HighDimPolya

end
end

/-! ## Matrix fourth translation moment with nonzero frozen lift

Fubini uses the proved derivative mass, including line integrability.
No integral estimate or trace estimate is a hypothesis.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set MeasureTheory Filter
open scoped Topology Real InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 250000

set_option maxHeartbeats 650000 in
theorem actual_primary_frozenZ_momentum_fourth_mass_all_vectors {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 32*(((0+4:ℕ):ℝ)+16/profileRatio t+1)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (band : PrimaryBandWindow m e he ρ σ)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    (hr : ‖(primarySupportFrame e he r).1.1‖^2≤1/(K:ℝ))
    (hrnorm : ‖(primarySupportFrame e he r).1.2‖≤1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) :
    let D := bandPrimaryProfileData (m := m) hK e he t
      (primaryMomentum_scale_of_fourth (primary_frozenZ_scale_eight hscale)) hρ hρ' hσ band
    let T := D.freezeY r hj
    Integrable (fun ξ => ‖T.correctedMomentumMatrix l γ z ξ v‖^4)
      (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,‖T.correctedMomentumMatrix l γ z ξ v‖^4
      ∂angularFrequencyMeasure (n+((J+1)+K)))≤
        ‖v‖^4*(radialWeylDensity (n+((J+1)+K))*
          primaryFrozenZMomentumFourthMassConstant J m ρ t l γ 0 0*
            Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4)) := by
  dsimp only
  let D := bandPrimaryProfileData (m := m) hK e he t
    (primaryMomentum_scale_of_fourth (primary_frozenZ_scale_eight hscale)) hρ hρ' hσ band
  let T := D.freezeY r hj
  let u : Ambient (n+((J+1)+K)) := ‖v‖⁻¹ • v
  have hu : ‖u‖≤1 := by
    by_cases hv : v=0
    · simp only [u,hv,smul_zero,norm_zero]
      norm_num
    · exact (norm_smul_inv_norm hv).le
  have hvec : ‖v‖ • u=v := by
    by_cases hv : v=0
    · simp [u,hv]
    · dsimp only [u]
      rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv),one_smul]
  have hh := actual_primary_frozenZ_momentum_fourth_mass hn hK e he t 0 0 hscale
    hdim hretain hρ hρ' hσ band r hj hr hrnorm hl γ hz u hu
  dsimp only at hh
  simp only [pow_zero,one_mul] at hh
  have heq : (fun ξ : Ambient (n+((J+1)+K)) => ‖T.correctedMomentumMatrix l γ z ξ v‖^4)=
      (fun ξ => ‖v‖^4*‖T.correctedMomentumMatrix l γ z ξ u‖^4) := by
    funext ξ
    conv_lhs => rw [← hvec,T.correctedMomentumMatrix_smul,norm_smul]
    rw [Real.norm_of_nonneg (norm_nonneg v),mul_pow]
  rw [heq]
  refine ⟨hh.1.const_mul _,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hh.2 (by positivity : 0≤‖v‖^4)

set_option maxHeartbeats 1100000 in
/-- True full matrix translation. The internal FTC integrability
premise is discharged by the fourth derivative mass. -/
theorem actual_primary_frozenZ_matrix_translation_fourth {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 32*(((0+4:ℕ):ℝ)+16/profileRatio t+1)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (band : PrimaryBandWindow m e he ρ σ)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    (hr : ‖(primarySupportFrame e he r).1.1‖^2≤1/(K:ℝ))
    (hrnorm : ‖(primarySupportFrame e he r).1.2‖≤1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) :
    let D := bandPrimaryProfileData (m := m) hK e he t
      (primaryMomentum_scale_of_fourth (primary_frozenZ_scale_eight hscale)) hρ hρ' hσ band
    let T := D.freezeY r hj
    Integrable (fun ξ => ‖T.correctedMatrix l γ z (ξ+v)-T.correctedMatrix l γ z ξ‖^4)
      (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,‖T.correctedMatrix l γ z (ξ+v)-T.correctedMatrix l γ z ξ‖^4
      ∂angularFrequencyMeasure (n+((J+1)+K)))≤
        ‖v‖^4*(radialWeylDensity (n+((J+1)+K))*
          primaryFrozenZMomentumFourthMassConstant J m ρ t l γ 0 0*
            Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4)) := by
  dsimp only
  let D := bandPrimaryProfileData (m := m) hK e he t
    (primaryMomentum_scale_of_fourth (primary_frozenZ_scale_eight hscale)) hρ hρ' hσ band
  let T := D.freezeY r hj
  let μ := angularFrequencyMeasure (n+((J+1)+K))
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  let A := fun ξ : Ambient (n+((J+1)+K)) => T.correctedMomentumMatrix l γ z ξ v
  let H := fun p : ℝ × Ambient (n+((J+1)+K)) => ‖A (p.2+p.1 • v)‖^4
  let F := fun ξ : Ambient (n+((J+1)+K)) =>
    ‖T.correctedMatrix l γ z (ξ+v)-T.correctedMatrix l γ z ξ‖^4
  have hb : Continuous T.b := band.continuous
  have hAm : Measurable A := T.measurable_correctedMomentumMatrix hb l γ z v
  have hAi := actual_primary_frozenZ_momentum_fourth_mass_all_vectors hn hK e he t hscale
    hdim hretain hρ hρ' hσ band r hj hr hrnorm hl γ hz v
  dsimp only at hAi
  have hHm : Measurable H :=
    (hAm.comp (measurable_snd.add (measurable_fst.smul measurable_const))).norm.pow_const 4
  have hshift (τ : ℝ) : (∫ ξ,‖H (τ,ξ)‖ ∂μ)=(∫ ξ,‖A ξ‖^4 ∂μ) := by
    simp only [H,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
    exact integral_add_right_eq_self (fun ξ => ‖A ξ‖^4) (τ • v)
  have hHi : Integrable H (ν.prod μ) := by
    apply (integrable_prod_iff hHm.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall (fun τ => hAi.1.comp_add_right (τ • v)),?_⟩
    simpa only [hshift] using (integrable_const (∫ ξ,‖A ξ‖^4 ∂μ) : Integrable _ ν)
  have hG : Integrable (fun ξ => ∫ τ,H (τ,ξ) ∂ν) μ := hHi.integral_prod_right
  have hc : Continuous (T.correctedMatrix l γ z) :=
    actual_primary_frozenZ_matrix_continuous hK e he t
      (primaryMomentum_scale_of_fourth (primary_frozenZ_scale_eight hscale)) hρ hρ' hσ band r hj hl γ z
  have hFm : Measurable F := ((hc.measurable.comp
    (measurable_id.add measurable_const)).sub hc.measurable).norm.pow_const 4
  have hFG : ∀ᵐ ξ ∂μ,F ξ≤∫ τ,H (τ,ξ) ∂ν := by
    filter_upwards [hHi.prod_left_ae,primary_gradientLiftWeight_ae_ne_one hK e he] with ξ hξ hbranch
    have hAsm : AEStronglyMeasurable (fun τ : ℝ => A (ξ+τ • v)) ν :=
      (hAm.comp (measurable_const.add (measurable_id.smul measurable_const))).aestronglyMeasurable
    have hline : Integrable (fun τ : ℝ => A (ξ+τ • v)) ν :=
      (hξ.add (integrable_const 1)).mono' hAsm (Filter.Eventually.of_forall fun τ => by
        change ‖A (ξ+τ • v)‖≤‖A (ξ+τ • v)‖^4+1
        nlinarith only [sq_nonneg (‖A (ξ+τ • v)‖-1/2),sq_nonneg (‖A (ξ+τ • v)‖^2-1/2)])
    have hline2 : Integrable (fun τ : ℝ => ‖A (ξ+τ • v)‖^2) ν :=
      (hξ.add (integrable_const 1)).mono' (hAsm.norm.pow 2) (Filter.Eventually.of_forall fun τ => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        change ‖A (ξ+τ • v)‖^2≤‖A (ξ+τ • v)‖^4+1
        nlinarith only [sq_nonneg (‖A (ξ+τ • v)‖^2-1/2)])
    have hi : IntervalIntegrable (fun τ : ℝ => A (ξ+τ • v)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hline
    have hi2 : IntervalIntegrable (fun τ : ℝ => ‖A (ξ+τ • v)‖^2) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hline2
    have hi4 : IntervalIntegrable (fun τ : ℝ => ‖A (ξ+τ • v)‖^4) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hξ
    have hFTC := actual_primary_frozenZ_matrix_line_integral hK e he t
      (primaryMomentum_scale_of_fourth (primary_frozenZ_scale_eight hscale)) hρ hρ' hσ band r hj hl γ hz
        ξ v hbranch (by norm_num : (0:ℝ)≤1) hi
    dsimp only at hFTC
    simp only [one_smul,zero_smul,add_zero] at hFTC
    have hh := unitInterval_integral_norm_fourth_le hi hi2 hi4
    rw [hFTC] at hh
    simpa only [F,H,ν,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)] using! hh
  have hFi : Integrable F μ := hG.mono' hFm.aestronglyMeasurable (hFG.mono fun ξ hξ => by
    rw [Real.norm_of_nonneg (by positivity : 0≤‖T.correctedMatrix l γ z (ξ+v)-
      T.correctedMatrix l γ z ξ‖^4)]
    exact hξ)
  refine ⟨hFi,(integral_mono_ae hFi hG hFG).trans ?_⟩
  have heq : (∫ ξ,∫ τ,H (τ,ξ) ∂ν ∂μ)=(∫ ξ,‖A ξ‖^4 ∂μ) := by
    rw [← integral_prod_symm H hHi,integral_prod H hHi]
    have hpoint (τ : ℝ) : (∫ ξ,H (τ,ξ) ∂μ)=(∫ ξ,‖A ξ‖^4 ∂μ) :=
      integral_add_right_eq_self (fun ξ => ‖A ξ‖^4) (τ • v)
    simp only [hpoint]
    simp [ν,measureReal_def,Real.volume_Ioc]
  rw [heq]
  exact hAi.2

set_option maxHeartbeats 600000 in
/-- The translation fourth mass has a coefficient independent
of n,J,K,m,z,v and the frozen translation. -/
theorem actual_primary_frozenZ_matrix_translation_fourth_uniform {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 32*(((0+4:ℕ):ℝ)+16/profileRatio t+1)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (band : PrimaryBandWindow m e he ρ σ)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    (hr : ‖(primarySupportFrame e he r).1.1‖^2≤1/(K:ℝ))
    (hrnorm : ‖(primarySupportFrame e he r).1.2‖≤1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) :
    let D := bandPrimaryProfileData (m := m) hK e he t
      (primaryMomentum_scale_of_fourth (primary_frozenZ_scale_eight hscale)) hρ hρ' hσ band
    let T := D.freezeY r hj
    Integrable (fun ξ => ‖T.correctedMatrix l γ z (ξ+v)-T.correctedMatrix l γ z ξ‖^4)
      (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,‖T.correctedMatrix l γ z (ξ+v)-T.correctedMatrix l γ z ξ‖^4
      ∂angularFrequencyMeasure (n+((J+1)+K)))≤
        ‖v‖^4*(radialWeylDensity (n+((J+1)+K))*
          primaryFrozenZUniformFourthMassConstant ρ t l γ 0 0*
            Real.exp (-(J:ℝ)/16-(m:ℝ)^2/8)) := by
  dsimp only
  have hh := actual_primary_frozenZ_matrix_translation_fourth hn hK e he t hscale
    hdim hretain hρ hρ' hσ band r hj hr hrnorm hl γ hz v
  dsimp only at hh
  refine ⟨hh.1,hh.2.trans ?_⟩
  have hdec := mul_le_mul_of_nonneg_left
    (primaryFrozenZMomentumFourthMassConstant_decay J m hρ t hl γ 0 0)
      (mul_nonneg (show 0≤‖v‖^4 by positivity)
        (radialWeylDensity_pos (by omega : 0<n+((J+1)+K))).le)
  convert hdec using 1 <;> ring

end HighDimPolya

end
end

/-! ## Nonzero frozen lift translation minimum

The small displacement bound and true full matrix mass are combined.
No zero lift transport or assumed integral estimate is used.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set MeasureTheory Filter
open scoped Topology Real InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 250000

def primaryFrozenZTranslationMassConstant (ρ t l : ℝ) (γ : ℂ) (k : ℕ) : ℝ :=
  (if k=2 then primaryFrozenZUniformSecondMassConstant ρ t l γ 0 0
    else primaryFrozenZUniformFourthMassConstant ρ t l γ 0 0)+
      (2:ℝ)^(k+1)*primaryShiftedCorrectedMassConstant t 0 0 k γ

lemma primaryFrozenZTranslationMassConstant_nonneg (ρ t l : ℝ) (γ : ℂ) (k : ℕ) :
    0≤primaryFrozenZTranslationMassConstant ρ t l γ k := by
  unfold primaryFrozenZTranslationMassConstant
  split <;> positivity [primaryFrozenZUniformSecondMassConstant_nonneg ρ t l γ 0 0,
    primaryFrozenZUniformFourthMassConstant_nonneg ρ t l γ 0 0,
    primaryShiftedCorrectedMassConstant_nonneg t 0 0 k γ]

set_option maxHeartbeats 1000000 in
theorem actual_primary_frozenZ_matrix_translation_power_large {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 32*(((0+4:ℕ):ℝ)+16/profileRatio t+1)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (band : PrimaryBandWindow m e he ρ σ)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    (hr : ‖(primarySupportFrame e he r).1.1‖^2≤1/(K:ℝ))
    {l : ℝ} (hl : 0<l) (γ z : ℂ) (v : Ambient (n+((J+1)+K)))
    {k : ℕ} (hk : k=2 ∨ k=4) :
    let D := bandPrimaryProfileData (m := m) hK e he t
      (primaryMomentum_scale_of_fourth (primary_frozenZ_scale_eight hscale)) hρ hρ' hσ band
    let T := D.freezeY r hj
    Integrable (fun ξ => ‖T.correctedMatrix l γ z (ξ+v)-T.correctedMatrix l γ z ξ‖^k)
      (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,‖T.correctedMatrix l γ z (ξ+v)-T.correctedMatrix l γ z ξ‖^k
      ∂angularFrequencyMeasure (n+((J+1)+K)))≤
        (2:ℝ)^(k+1)*(radialWeylDensity (n+((J+1)+K))*
          primaryShiftedCorrectedMassConstant t 0 0 k γ*
            Real.exp (-(J:ℝ)/4-(m:ℝ)^2/4)) := by
  dsimp only
  let D := bandPrimaryProfileData (m := m) hK e he t
    (primaryMomentum_scale_of_fourth (primary_frozenZ_scale_eight hscale)) hρ hρ' hσ band
  let T := D.freezeY r hj
  let μ := angularFrequencyMeasure (n+((J+1)+K))
  let F := fun ξ : Ambient (n+((J+1)+K)) =>
    ‖T.correctedMatrix l γ z (ξ+v)-T.correctedMatrix l γ z ξ‖^k
  let G := fun ξ : Ambient (n+((J+1)+K)) =>
    (2:ℝ)^k*(‖T.correctedMatrix l γ z (ξ+v)‖^k+‖T.correctedMatrix l γ z ξ‖^k)
  have hk1 : 1≤k := by rcases hk with rfl | rfl <;> omega
  have hk4 : (k:ℝ)≤4 := by rcases hk with rfl | rfl <;> norm_num
  have hscale₀ : 16*((0:ℝ)+4*(k:ℝ)/profileRatio t)≤K := by
    have hx := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk4 (by norm_num : (0:ℝ)≤4)) (profileRatio_pos t).le
    norm_num at hscale hx ⊢
    have hp : 0≤16/profileRatio t := by positivity [profileRatio_pos t]
    linarith only [hscale,hx,hp]
  have hsupport (ξ : Ambient (n+((J+1)+K))) (hb : T.b ξ≠0) :
      (primarySupportFrame e he ξ).1.2∈primaryBandBox J m σ 0 :=
    band.mem hb
  have hbase := primary_corrected_frozen_frame_power_mass hn hK e he T rfl rfl rfl
    0 0 hk1 (by simpa only [Nat.cast_zero,T,D,PrimaryProfileData.freezeY,
      bandPrimaryProfileData,actualPrimaryProfileData] using hscale₀) hdim hretain hσ
    (by simpa only [T,D,PrimaryProfileData.freezeY,bandPrimaryProfileData,actualPrimaryProfileData,zero_add] using hr)
    (by simpa only [T,D,PrimaryProfileData.freezeY,bandPrimaryProfileData,actualPrimaryProfileData,zero_add] using hj)
    hsupport hl γ z
  dsimp only at hbase
  simp only [pow_zero,one_mul] at hbase
  have ht : T.t=t := rfl
  rw [ht] at hbase
  have hGi : Integrable G μ :=
    ((hbase.1.comp_add_right v).add hbase.1).const_mul ((2:ℝ)^k)
  have hc : Continuous (T.correctedMatrix l γ z) :=
    actual_primary_frozenZ_matrix_continuous hK e he t
      (primaryMomentum_scale_of_fourth (primary_frozenZ_scale_eight hscale)) hρ hρ' hσ band r hj hl γ z
  have hFm : Measurable F :=
    ((hc.measurable.comp (measurable_id.add measurable_const)).sub hc.measurable).norm.pow_const k
  have hFG (ξ : Ambient (n+((J+1)+K))) : F ξ≤G ξ :=
    norm_sub_primary_power_le _ _ hk
  have hFi : Integrable F μ := hGi.mono' hFm.aestronglyMeasurable
    (Eventually.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k)]
      exact hFG ξ)
  have hcmp := integral_mono hFi hGi hFG
  dsimp only [G] at hcmp
  have hsum := integral_add (hbase.1.comp_add_right v) hbase.1
  rw [integral_const_mul,hsum,
    integral_add_right_eq_self (fun ξ => ‖T.correctedMatrix l γ z ξ‖^k) v] at hcmp
  refine ⟨hFi,hcmp.trans ?_⟩
  have hx := mul_le_mul_of_nonneg_left (add_le_add hbase.2 hbase.2)
    (by positivity : 0≤(2:ℝ)^k)
  convert hx using 1; rw [pow_succ]; ring

set_option maxHeartbeats 1100000 in
theorem actual_primary_frozenZ_matrix_translation_power_uniform {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 32*(((0+4:ℕ):ℝ)+16/profileRatio t+1)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (band : PrimaryBandWindow m e he ρ σ)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    (hr : ‖(primarySupportFrame e he r).1.1‖^2≤1/(K:ℝ))
    (hrnorm : ‖(primarySupportFrame e he r).1.2‖≤1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) {k : ℕ} (hk : k=2 ∨ k=4) :
    let D := bandPrimaryProfileData (m := m) hK e he t
      (primaryMomentum_scale_of_fourth (primary_frozenZ_scale_eight hscale)) hρ hρ' hσ band
    let T := D.freezeY r hj
    Integrable (fun ξ => ‖T.correctedMatrix l γ z (ξ+v)-T.correctedMatrix l γ z ξ‖^k)
      (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,‖T.correctedMatrix l γ z (ξ+v)-T.correctedMatrix l γ z ξ‖^k
      ∂angularFrequencyMeasure (n+((J+1)+K)))≤
        radialWeylDensity (n+((J+1)+K))*primaryFrozenZTranslationMassConstant ρ t l γ k*
          Real.exp (-(J:ℝ)/16-(m:ℝ)^2/8)*min 1 (‖v‖^k) := by
  dsimp only
  let D := bandPrimaryProfileData (m := m) hK e he t
    (primaryMomentum_scale_of_fourth (primary_frozenZ_scale_eight hscale)) hρ hρ' hσ band
  let T := D.freezeY r hj
  let w := radialWeylDensity (n+((J+1)+K))
  let Δ := Real.exp (-(J:ℝ)/16-(m:ℝ)^2/8)
  let U := if k=2 then primaryFrozenZUniformSecondMassConstant ρ t l γ 0 0
    else primaryFrozenZUniformFourthMassConstant ρ t l γ 0 0
  let P := primaryShiftedCorrectedMassConstant t 0 0 k γ
  let C := primaryFrozenZTranslationMassConstant ρ t l γ k
  have hw : 0≤w := (radialWeylDensity_pos (by omega)).le
  have hU : 0≤U := by
    dsimp only [U]
    split
    · exact primaryFrozenZUniformSecondMassConstant_nonneg _ _ _ _ _ _
    · exact primaryFrozenZUniformFourthMassConstant_nonneg _ _ _ _ _ _
  have hP : 0≤P := primaryShiftedCorrectedMassConstant_nonneg _ _ _ _ _
  have hsmall : (∫ ξ,‖T.correctedMatrix l γ z (ξ+v)-T.correctedMatrix l γ z ξ‖^k
      ∂angularFrequencyMeasure (n+((J+1)+K)))≤‖v‖^k*(w*U*Δ) := by
    rcases hk with rfl | rfl
    · have hx := actual_primary_frozenZ_matrix_translation_second_small hn hK e he t hscale
        hdim hretain hρ hρ' hσ band r hj hr hrnorm hl γ hz v
      dsimp only at hx
      simpa only [U,ite_eq_left rfl,w,Δ] using! hx.2
    · have hx := actual_primary_frozenZ_matrix_translation_fourth_uniform hn hK e he t hscale
        hdim hretain hρ hρ' hσ band r hj hr hrnorm hl γ hz v
      dsimp only at hx
      simpa only [U,ite_eq_right (by norm_num : (4:ℕ)≠2),w,Δ] using! hx.2
  have hlarge := actual_primary_frozenZ_matrix_translation_power_large (m := m) hn hK e he t hscale
    hdim hretain hρ hρ' hσ band r hj hr hl γ z v hk
  dsimp only at hlarge
  have hfast : Real.exp (-(J:ℝ)/4-(m:ℝ)^2/4)≤Δ := by
    apply Real.exp_le_exp.mpr
    nlinarith only [Nat.cast_nonneg (α := ℝ) J,sq_nonneg (m:ℝ)]
  have hmid : (2:ℝ)^(k+1)*(w*P*Real.exp (-(J:ℝ)/4-(m:ℝ)^2/4))≤
      w*((2:ℝ)^(k+1)*P)*Δ := by
    have hx := mul_le_mul_of_nonneg_left hfast
      (show 0≤(2:ℝ)^(k+1)*w*P by positivity)
    convert hx using 1 <;> ring
  have hUC : U≤C := by
    change U≤U+(2:ℝ)^(k+1)*P
    exact le_add_of_nonneg_right (by positivity)
  have hPC : (2:ℝ)^(k+1)*P≤C := by
    change (2:ℝ)^(k+1)*P≤U+(2:ℝ)^(k+1)*P
    exact le_add_of_nonneg_left hU
  have hUfull : w*U*Δ≤w*C*Δ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUC hw) (Real.exp_pos _).le
  have hPfull : w*((2:ℝ)^(k+1)*P)*Δ≤w*C*Δ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPC hw) (Real.exp_pos _).le
  refine ⟨hlarge.1,?_⟩
  by_cases hv : ‖v‖^k≤1
  · rw [min_eq_right hv]
    exact hsmall.trans ((mul_le_mul_of_nonneg_left hUfull
      (pow_nonneg (norm_nonneg _) k)).trans_eq (by dsimp only [w,C,Δ]; ring))
  · rw [min_eq_left (le_of_not_ge hv),mul_one]
    exact hlarge.2.trans (hmid.trans hPfull)

end HighDimPolya

end
end

/-! ## Frozen nonzero lift twelve-weight matrix translation

The true second/fourth translation minima and the uncut twenty-fourth
weight mass are consumed. There is no zero lift restriction.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology Real ENNReal InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 250000

lemma primary_frozenZ_scale_twentyFour {K : ℕ} {t : ℝ}
    (hscale : 32*((24:ℝ)+96/profileRatio t+1)≤K) :
    8*(((24:ℕ):ℝ)+4*((24:ℕ):ℝ)/profileRatio t)≤K := by
  have hp : 0≤96/profileRatio t := by positivity [profileRatio_pos t]
  norm_num at ⊢
  linarith only [hscale,hp]

def primaryFrozenZWeightedTranslationMassConstant (ρ t l : ℝ) (γ : ℂ) : ℝ :=
  (2:ℝ)^24*(primaryFrozenZTranslationMassConstant ρ t l γ 2+
    2*Real.sqrt (uncutLiftedPowerMassConstant t 24)*
      Real.sqrt (primaryFrozenZTranslationMassConstant ρ t l γ 4))

lemma primaryFrozenZWeightedTranslationMassConstant_nonneg (ρ t l : ℝ) (γ : ℂ) :
    0≤primaryFrozenZWeightedTranslationMassConstant ρ t l γ := by
  unfold primaryFrozenZWeightedTranslationMassConstant
  positivity [primaryFrozenZTranslationMassConstant_nonneg ρ t l γ 2]

set_option maxHeartbeats 1800000 in
theorem actual_primary_frozenZ_matrix_weighted_translation {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 32*((24:ℝ)+96/profileRatio t+1)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (band : PrimaryBandWindow m e he ρ σ)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    (hwidth : ∀ i : Fin K,|r (e (Fin.natAdd (J+1) i))|≤1/(K:ℝ))
    (hrnorm : ‖(primarySupportFrame e he r).1.2‖≤1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) :
    let D := bandPrimaryProfileData (m := m) hK e he t
      (primaryProfile_scale_of_power (k := 24) (M := 24) (by norm_num) (by
        have hp : 0≤96/profileRatio t := by positivity [profileRatio_pos t]
        norm_num at ⊢
        linarith only [hscale,hp])) hρ hρ' hσ band
    let T := D.freezeY r hj
    let F := fun ξ =>
      (T.weight z (ξ+v)+T.weight z ξ)^12*
        ‖T.correctedMatrix l γ z (ξ+v)-T.correctedMatrix l γ z ξ‖^2
    Integrable F (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,F ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      radialWeylDensity (n+((J+1)+K))*primaryFrozenZWeightedTranslationMassConstant ρ t l γ*
        Real.exp (-(J:ℝ)/32-(m:ℝ)^2/16)*min 1 (‖v‖^2) := by
  dsimp only
  have hscale4 : 32*(((0+4:ℕ):ℝ)+16/profileRatio t+1)≤K := by
    have hp : 0≤(profileRatio t)⁻¹ := inv_nonneg.mpr (profileRatio_pos t).le
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at ⊢
    simp only [div_eq_mul_inv] at hscale ⊢
    nlinarith only [hscale,hp]
  have hscale24 : 8*((24:ℝ)+96/profileRatio t)≤K := by
    have hp : 0≤96/profileRatio t := by positivity [profileRatio_pos t]
    linarith only [hscale,hp]
  let D := bandPrimaryProfileData (m := m) hK e he t
    (primaryMomentum_scale_of_fourth (primary_frozenZ_scale_eight hscale4)) hρ hρ' hσ band
  let T := D.freezeY r hj
  let μ := angularFrequencyMeasure (n+((J+1)+K))
  let w := radialWeylDensity (n+((J+1)+K))
  let δ := Real.exp (-(J:ℝ)/16-(m:ℝ)^2/8)
  let ε := Real.exp (-(J:ℝ)/32-(m:ℝ)^2/16)
  let a := fun ξ : Ambient (n+((J+1)+K)) => T.weight z (ξ+v)-1
  let b := fun ξ : Ambient (n+((J+1)+K)) => T.weight z ξ-1
  let q := fun ξ : Ambient (n+((J+1)+K)) =>
    ‖T.correctedMatrix l γ z (ξ+v)-T.correctedMatrix l γ z ξ‖^2
  let C₂ := primaryFrozenZTranslationMassConstant ρ t l γ 2
  let C₄ := primaryFrozenZTranslationMassConstant ρ t l γ 4
  let H := uncutLiftedPowerMassConstant t 24
  have hw : 0≤w := (radialWeylDensity_pos (by omega)).le
  have hdim0 : 4*K*(K+2)≤n+((J+1)+K) := by nlinarith
  have hr := primary_frozenZ_lift_norm_of_widths hK e he r hwidth
  have hmass := actual_primary_frozenZ_uncut_weight_power_mass (m := m) hK e he t
    (k := 24) (by norm_num) (by norm_num at ⊢; exact hscale24)
      hdim0 hρ hρ' hσ band r hj hwidth z
  dsimp only at hmass
  have hb24 : Integrable (fun ξ => b ξ^24) μ := hmass.1
  have ha24 : Integrable (fun ξ => a ξ^24) μ := hb24.comp_add_right v
  have hb24bound : (∫ ξ,b ξ^24 ∂μ)≤w*H := hmass.2
  have ha24bound : (∫ ξ,a ξ^24 ∂μ)≤w*H := by
    rw [integral_add_right_eq_self (fun ξ => b ξ^24) v]
    exact hb24bound
  have hq2 := actual_primary_frozenZ_matrix_translation_power_uniform (m := m) hn hK e he t
    hscale4 hdim hretain hρ hρ' hσ band r hj hr hrnorm hl γ hz v (k := 2) (Or.inl rfl)
  have hq4 := actual_primary_frozenZ_matrix_translation_power_uniform (m := m) hn hK e he t
    hscale4 hdim hretain hρ hρ' hσ band r hj hr hrnorm hl γ hz v (k := 4) (Or.inr rfl)
  dsimp only at hq2 hq4
  have hqi : Integrable q μ := hq2.1
  have hq4i : Integrable (fun ξ => q ξ^2) μ := by
    simpa only [q,← pow_mul,Nat.reduceMul] using! hq4.1
  have hqm : AEStronglyMeasurable q μ := hqi.aestronglyMeasurable
  have hbm : Measurable b := T.measurable_weight_sub_one z
  have ham : Measurable a := hbm.comp (measurable_id.add measurable_const)
  have hb0 (ξ) : 0≤b ξ := T.weight_sub_one_nonneg z ξ
  have ha0 (ξ) : 0≤a ξ := T.weight_sub_one_nonneg z (ξ+v)
  have hq0 (ξ) : 0≤q ξ := sq_nonneg _
  have hbi : Integrable (fun ξ => (b ξ^12)^2) μ := by
    simpa only [← pow_mul,Nat.reduceMul] using hb24
  have hai : Integrable (fun ξ => (a ξ^12)^2) μ := by
    simpa only [← pow_mul,Nat.reduceMul] using ha24
  have hB := integral_nonneg_product_le_sqrt (hbm.pow_const 12).aestronglyMeasurable
    hqm hbi hq4i (fun ξ => by positivity) hq0
  have hA := integral_nonneg_product_le_sqrt (ham.pow_const 12).aestronglyMeasurable
    hqm hai hq4i (fun ξ => by positivity) hq0
  have hqbound : (∫ ξ,q ξ^2 ∂μ)≤w*C₄*δ*min 1 (‖v‖^4) := by
    simpa only [q,D,μ,w,C₄,δ,← pow_mul,Nat.reduceMul] using! hq4.2
  have hC₄ : 0≤C₄ := primaryFrozenZTranslationMassConstant_nonneg _ _ _ _ _
  have hsqrt : Real.sqrt (w*H)*Real.sqrt (w*C₄*δ*min 1 (‖v‖^4))=
      w*Real.sqrt H*Real.sqrt C₄*ε*min 1 (‖v‖^2) := by
    have he : δ=ε^2 := by
      dsimp only [δ,ε]
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    rw [he,Real.sqrt_mul (mul_nonneg (mul_nonneg hw hC₄) (sq_nonneg _)),
      Real.sqrt_mul (mul_nonneg hw hC₄),
      Real.sqrt_mul hw,Real.sqrt_mul hw,Real.sqrt_sq (Real.exp_pos _).le,
      sqrt_min_norm_fourth]
    dsimp only [ε]
    calc
      _ = (Real.sqrt w)^2*Real.sqrt H*Real.sqrt C₄*
          Real.exp (-(J:ℝ)/32-(m:ℝ)^2/16)*min 1 (‖v‖^2) := by ring
      _ = _ := by rw [Real.sq_sqrt hw]
  have hAbound : (∫ ξ,a ξ^12*q ξ ∂μ)≤
      w*Real.sqrt H*Real.sqrt C₄*ε*min 1 (‖v‖^2) := by
    apply hA.2.trans
    have ha' : (∫ ξ,(a ξ^12)^2 ∂μ)≤w*H := by
      simpa only [← pow_mul,Nat.reduceMul] using ha24bound
    exact (mul_le_mul (Real.sqrt_le_sqrt ha') (Real.sqrt_le_sqrt hqbound)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq hsqrt
  have hBbound : (∫ ξ,b ξ^12*q ξ ∂μ)≤
      w*Real.sqrt H*Real.sqrt C₄*ε*min 1 (‖v‖^2) := by
    apply hB.2.trans
    have hb' : (∫ ξ,(b ξ^12)^2 ∂μ)≤w*H := by
      simpa only [← pow_mul,Nat.reduceMul] using hb24bound
    exact (mul_le_mul (Real.sqrt_le_sqrt hb') (Real.sqrt_le_sqrt hqbound)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq hsqrt
  let F := fun ξ : Ambient (n+((J+1)+K)) =>
    (T.weight z (ξ+v)+T.weight z ξ)^12*q ξ
  let G := fun ξ : Ambient (n+((J+1)+K)) =>
    (2:ℝ)^24*(q ξ+a ξ^12*q ξ+b ξ^12*q ξ)
  have hGi : Integrable G μ := ((hqi.add hA.1).add hB.1).const_mul _
  have hFG (ξ) : F ξ≤G ξ := by
    have he : T.weight z (ξ+v)+T.weight z ξ=2+a ξ+b ξ := by dsimp [a,b]; ring
    dsimp only [F,G]
    rw [he]
    exact (mul_le_mul_of_nonneg_right (primary_twelve_weight_le (ha0 ξ) (hb0 ξ)) (hq0 ξ)).trans_eq
      (by ring)
  have hFi : Integrable F μ := hGi.mono'
    ((((T.measurable_weight z).comp (measurable_id.add measurable_const)).add
      (T.measurable_weight z)).pow_const 12 |>.aestronglyMeasurable.mul hqm)
    (Eventually.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (by dsimp [F]; positivity)]
      exact hFG ξ)
  have hsum₁ := integral_add (hqi.add hA.1) hB.1
  have hsum₂ := integral_add hqi hA.1
  simp only [Pi.add_apply] at hsum₁ hsum₂
  have hcmp := integral_mono hFi hGi hFG
  dsimp only [G] at hcmp
  rw [integral_const_mul,hsum₁,hsum₂] at hcmp
  have hδ : δ≤ε := by
    apply Real.exp_le_exp.mpr
    nlinarith only [Nat.cast_nonneg (α := ℝ) J,sq_nonneg (m:ℝ)]
  have hC₂ : 0≤C₂ := primaryFrozenZTranslationMassConstant_nonneg _ _ _ _ _
  have hqfinal : (∫ ξ,q ξ ∂μ)≤w*C₂*ε*min 1 (‖v‖^2) := hq2.2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ (mul_nonneg hw hC₂))
      (le_min zero_le_one (sq_nonneg _)))
  refine ⟨hFi,hcmp.trans ?_⟩
  have hh := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hqfinal hAbound) hBbound) (by positivity : 0≤(2:ℝ)^24)
  convert hh using 1; dsimp [primaryFrozenZWeightedTranslationMassConstant,w,C₂,C₄,H,ε]; ring

end HighDimPolya

end
end

/-! ## Frozen nonzero lift weighted kernel bounded by W alpha

The full matrix and actual Fourier intensity measure are retained.
The domain may be unbounded with finite positive volume.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology Real ENNReal InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 250000

set_option maxHeartbeats 1400000 in
theorem actual_primary_frozenZ_weighted_matrix_kernel_bound {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 32*((24:ℝ)+96/profileRatio t+1)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (band : PrimaryBandWindow m e he ρ σ)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    (hwidth : ∀ i : Fin K,|r (e (Fin.natAdd (J+1) i))|≤1/(K:ℝ))
    (hrnorm : ‖(primarySupportFrame e he r).1.2‖≤1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    {Ω : Set (Ambient (n+((J+1)+K)))}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤) :
    let D := bandPrimaryProfileData (m := m) hK e he t
      (primaryProfile_scale_of_power (k := 24) (M := 24) (by norm_num) (by
        have hp : 0≤96/profileRatio t := by positivity [profileRatio_pos t]
        norm_num at ⊢
        linarith only [hscale,hp])) hρ hρ' hσ band
    let T := D.freezeY r hj
    T.weightedMatrixKernel Ω l γ z≤
      ENNReal.ofReal (5*primaryFrozenZWeightedTranslationMassConstant ρ t l γ*
        Real.exp (-(J:ℝ)/32-(m:ℝ)^2/16)*
          weylTerm Ω (((n+((J+1)+K):ℕ):ℝ)/2)*
            heatDeficit Ω (((n+((J+1)+K):ℕ):ℝ)/2)) := by
  dsimp only
  let D := bandPrimaryProfileData (m := m) hK e he t
    (primaryProfile_scale_of_power (k := 24) (M := 24) (by norm_num) (by
      have hp : 0≤96/profileRatio t := by positivity [profileRatio_pos t]
      norm_num at ⊢
      linarith only [hscale,hp])) hρ hρ' hσ band
  let T := D.freezeY r hj
  let d := n+((J+1)+K)
  let w := radialWeylDensity d
  let C := 5*w*primaryFrozenZWeightedTranslationMassConstant ρ t l γ*
    Real.exp (-(J:ℝ)/32-(m:ℝ)^2/16)
  let L := fun v : Ambient d => 1-Real.exp (-‖v‖^2/4)
  have hd : 0<d := by dsimp [d]; omega
  have hC : 0≤C := by
    dsimp [C,w]
    positivity [radialWeylDensity_pos hd,primaryFrozenZWeightedTranslationMassConstant_nonneg ρ t l γ]
  have hL (v : Ambient d) : 0≤L v := by
    dsimp [L]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg ‖v‖]))
  let : IsProbabilityMeasure (fourierIntensityMeasure Ω) :=
    fourierIntensityMeasure_isProbability hs hp hf
  have hiL : Integrable L (fourierIntensityMeasure Ω) := by
    apply Integrable.of_bound (by dsimp [L]; fun_prop) 1
    exact Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (hL v)]
      dsimp [L]
      linarith only [(Real.exp_pos (-‖v‖^2/4)).le]
  have hInt : ENNReal.ofReal (C*heatDeficit Ω ((d:ℝ)/2))=
      ∫⁻ v,ENNReal.ofReal (C*L v) ∂fourierIntensityMeasure Ω := by
    rw [heatDeficit_at_half_dimension hd hs hp hf]
    change ENNReal.ofReal (C*∫ v,L v ∂fourierIntensityMeasure Ω)=_
    rw [← integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal (hiL.const_mul C)
      (Eventually.of_forall fun v => mul_nonneg hC (hL v))
  rw [T.weightedMatrixKernel_probability hs hp hf]
  have hle : (∫⁻ v,∫⁻ ξ,ENNReal.ofReal
      ((T.weight z (ξ+v)+T.weight z ξ)^12*
        ‖T.correctedMatrix l γ z (ξ+v)-T.correctedMatrix l γ z ξ‖^2)
      ∂angularFrequencyMeasure d ∂fourierIntensityMeasure Ω)≤
      ∫⁻ v,ENNReal.ofReal (C*L v) ∂fourierIntensityMeasure Ω := by
    apply lintegral_mono
    intro v
    have hh := actual_primary_frozenZ_matrix_weighted_translation hn hK e he t hscale
      hdim hretain hρ hρ' hσ band r hj hwidth hrnorm hl γ hz v
    dsimp only at hh
    have hhi : Integrable (fun ξ : Ambient d =>
        (T.weight z (ξ+v)+T.weight z ξ)^12*
          ‖T.correctedMatrix l γ z (ξ+v)-T.correctedMatrix l γ z ξ‖^2)
        (angularFrequencyMeasure d) := hh.1
    dsimp only
    rw [← ofReal_integral_eq_lintegral_ofReal hhi
      (Eventually.of_forall fun ξ => by positivity)]
    apply ENNReal.ofReal_le_ofReal
    apply hh.2.trans
    have hmin := min_one_le_gaussianLoss (sq_nonneg ‖v‖)
    have hx := mul_le_mul_of_nonneg_left hmin
      (show 0≤w*primaryFrozenZWeightedTranslationMassConstant ρ t l γ*
        Real.exp (-(J:ℝ)/32-(m:ℝ)^2/16) by
        positivity [radialWeylDensity_pos hd,primaryFrozenZWeightedTranslationMassConstant_nonneg ρ t l γ])
    convert hx using 1; dsimp [C,L,w,d]; ring
  rw [← hInt] at hle
  have hm := mul_le_mul_right hle (volume Ω)
  have hV : ENNReal.ofReal (realVolume Ω)=volume Ω := by
    rw [realVolume,domainVolume,ENNReal.ofReal_toReal hf.ne]
  rw [← hV,← ENNReal.ofReal_mul (show 0≤realVolume Ω from ENNReal.toReal_nonneg)] at hm
  have heq : realVolume Ω*(C*heatDeficit Ω ((d:ℝ)/2))=
      5*primaryFrozenZWeightedTranslationMassConstant ρ t l γ*
        Real.exp (-(J:ℝ)/32-(m:ℝ)^2/16)*weylTerm Ω ((d:ℝ)/2)*
          heatDeficit Ω ((d:ℝ)/2) := by
    dsimp [C,w,weylTerm,radialWeylDensity]
    ring
  rw [heq,hV] at hm
  exact hm

end HighDimPolya

end
end

/-! ## Summed nonzero frozen lift mask family

The leading heat bound is independent of mask number and derivatives.
The two-endpoint remainder is explicit and not assumed small.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Topology Real InnerProductSpace ENNReal Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 250000

set_option maxHeartbeats 800000 in
/-- Leading term of the summed primary estimate.
The other term is treated by averaging over midpoints and angles. -/
theorem actual_primary_frozenZ_mask_family_heat_bound {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 32*((24:ℝ)+96/profileRatio t+1)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (band : PrimaryBandWindow m e he ρ σ)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    (hwidth : ∀ i : Fin K,|r (e (Fin.natAdd (J+1) i))|≤1/(K:ℝ))
    (hrnorm : ‖(primarySupportFrame e he r).1.2‖≤1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    {Ω : Set (Ambient (n+((J+1)+K)))}
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    {ι : Type*} (s : Finset ι)
    (u : ι → Ambient (n+((J+1)+K)) → ℝ) (hu : ∀ i,Measurable (u i))
    (hb : ∀ i ξ,|u i ξ|≤1) {L : ℝ} (hL : 0≤L)
    (hsum : ∀ ξ,(∑ i ∈ s,u i ξ^4)≤L) :
    let D := bandPrimaryProfileData (m := m) hK e he t
      (primaryProfile_scale_of_power (k := 24) (M := 24) (by norm_num)
        (primary_frozenZ_scale_twentyFour hscale)) hρ hρ' hσ band
    let T := D.freezeY r hj
    (∑ i ∈ s,(T.withMask (u i) (hu i) (hb i)).weightedMatrixKernel Ω l γ z)≤
      ENNReal.ofReal (2*L)*ENNReal.ofReal
        (5*primaryFrozenZWeightedTranslationMassConstant ρ t l γ*
          Real.exp (-(J:ℝ)/32-(m:ℝ)^2/16)*
            weylTerm Ω (((n+((J+1)+K):ℕ):ℝ)/2)*
              heatDeficit Ω (((n+((J+1)+K):ℕ):ℝ)/2))+
        2*T.matrixMaskKernelError s u Ω l γ z := by
  dsimp only
  let D := bandPrimaryProfileData (m := m) hK e he t
    (primaryProfile_scale_of_power (k := 24) (M := 24) (by norm_num)
      (primary_frozenZ_scale_twentyFour hscale)) hρ hρ' hσ band
  let T := D.freezeY r hj
  have hbase := T.withMask_weightedMatrixKernel_sum s u hu hb hL hsum hs hf l γ z
  have hk := actual_primary_frozenZ_weighted_matrix_kernel_bound hn hK e he t hscale
    hdim hretain hρ hρ' hσ band r hj hwidth hrnorm hl γ hz hs hp hf
  exact hbase.trans (add_le_add (mul_le_mul_right hk (ENNReal.ofReal (2*L))) (le_refl _))

end HighDimPolya

end
end
