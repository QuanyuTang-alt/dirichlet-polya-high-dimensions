/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Center.Average
public import HighDimPolya.Windows.Comparison
import Mathlib.Tactic

/-! # Shifted axes and coarse kernel estimates -/

/-! ## Coarse Axis -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace Matrix.Norms.Frobenius
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {d K m : ℕ}

namespace QuantumFrame
variable (F : QuantumFrame d K)

include F in
theorem selection_dim : ∃ n,d=n+K := by
  have h : K≤d := by simpa using Fintype.card_le_of_injective F.e F.he
  exact ⟨d-K,by omega⟩

theorem ae_lift_ne : ∀ᵐ ξ ∂angularFrequencyMeasure d,gradientLiftWeight F.R F.e ξ≠1 := by
  obtain ⟨n,rfl⟩ := F.selection_dim
  exact gradientLiftWeight_ae_ne_one F.hK F.R F.lift_sq F.e F.he

theorem lift_deriv_bound (ξ v : Ambient d) (hv : ‖v‖≤1) :
    ‖deriv (fun τ : ℝ => gradientLiftWeight F.R F.e (ξ+τ • v)) 0‖≤
      2*(1+gradientLiftWeight F.R F.e ξ) := by
  obtain ⟨n,rfl⟩ := F.selection_dim
  rw [(hasDerivAt_gradientLiftWeight_line F.R F.e F.he ξ v).deriv]
  apply (gradientLiftWeightDirection_norm_bound F.hK F.R F.lift_sq F.e F.he ξ v hv).trans
  have hp := gradientLiftWeight_pos F.R F.e ξ
  have hk : (1:ℝ)≤K := by exact_mod_cast F.hK
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,(div_le_self hp.le hk).trans (by nlinarith)⟩

theorem lift_projector_deriv_bound (ξ v : Ambient d) (hv : ‖v‖≤1) :
    ‖deriv (fun τ : ℝ => gradientLiftProjector F.R F.e (ξ+τ • v)) 0‖≤3 := by
  rw [F.hR]
  have hs := gradientLiftProjector_derivative_sq_source F.hK F.e F.he ξ v
  have hv2 : ‖v‖^2≤1 := by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg v) hv 2
  have hK1 : (1:ℝ)≤K := by exact_mod_cast F.hK
  have hK0 : (0:ℝ)<K := by linarith
  have hs8 := hs.trans ((div_le_iff₀ hK0).mpr (by nlinarith only [hv2,hK1] : 8*‖v‖^2≤8*(K:ℝ)))
  nlinarith only [hs8]

theorem norm_shift (hw : (∑ i,F.width i)≤1001/1000) {r : Ambient d}
    (hr : r∈allowedFrequencyShifts F.width) : ‖r‖≤1001/1000 :=
  (euclidean_norm_le_coordinate_abs_sum r).trans ((Finset.sum_le_sum (fun i _ => hr i)).trans hw)

end QuantumFrame

/-- A frozen line, allowing the moving frequency coordinate to be a retained one. -/
structure CoarseAxis (F : QuantumFrame d K) (m : ℕ) (ρ : ℝ) (b : QuantumWindow d) where
  continuous : Continuous b.val
  curve : ∀ ξ v,UnitCurveBound (fun τ : ℝ => b.val (ξ+τ • v)) (primaryPathDerivativeBound d m ρ*‖v‖)
  hρ : 0<ρ
  j : Fin d
  σ : ℝ
  hσ : σ=1 ∨ σ=-1
  support : ∀ ξ,b.val ξ≠0 → (m:ℝ)+1/40≤σ*ξ j ∧ σ*ξ j≤ m+11/10
  r : Ambient d
  hr : r∈allowedFrequencyShifts F.width
  hj : r j=0
  hw : (∑ i,F.width i)≤1001/1000

namespace CoarseAxis
variable {F : QuantumFrame d K} {ρ : ℝ} {b : QuantumWindow d} (A : CoarseAxis F m ρ b)

def data : PrimaryProfileData d K m where
  E := (d:ℝ)/2
  t := F.t
  R := F.R
  e := F.e
  he := F.he
  hscale := F.hscale
  r := A.r
  j := A.j
  σ := A.σ
  hσ := A.hσ
  b := b.val
  hb := b.meas
  hb_bound := b.bound
  hr := by rw [A.hj]; norm_num
  support := A.support

theorem shift_small : ‖A.r‖≤3 := (F.norm_shift A.hw A.hr).trans (by norm_num)
theorem real_shift_small {z : ℂ} (hz : z∈primaryStrip m) :
    ‖A.data.realTranslation z‖≤3 := by
  apply (norm_add_le _ _).trans
  change ‖A.r‖ + ‖(A.σ*z.re) • EuclideanSpace.single A.j (1:ℝ)‖≤3
  rw [norm_smul,Real.norm_eq_abs,abs_mul,EuclideanSpace.orthonormal_single.norm_eq_one A.j]
  have hσ : |A.σ|=1 := by rcases A.hσ with h|h <;> norm_num [h]
  rw [hσ,one_mul,mul_one]
  linarith only [hz.1,F.norm_shift A.hw A.hr]

theorem weight_le {z : ℂ} (hz : z∈primaryStrip m) (ξ : Ambient d) :
    A.data.weight z ξ≤1+coarseProfileCap F.t d := by
  apply add_le_add_right
  apply le_trans _ (F.weighted_profile_cap (A.real_shift_small hz) ξ)
  apply mul_le_mul_of_nonneg_right _ (liftedTrialSymbol_pos _ _ _ _ _ _).le
  have hB : 1≤1+gradientLiftWeight F.R F.e ξ := by linarith [gradientLiftWeight_pos F.R F.e ξ]
  apply (le_self_pow₀ hB (by norm_num : (2:ℕ)≠0)).trans
  apply le_mul_of_one_le_right (sq_nonneg _)
  exact one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))

end CoarseAxis
end HighDimPolya

end
end

/-! ## Coarse Slope -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace Matrix.Norms.Frobenius
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def coarseSlopeCoefficient (d : ℕ) (ρ t δ : ℝ) :=
  2+primaryMomentumMatrixCoefficient d d ρ t δ 1+
    32*primaryMomentumCorrectionCoefficient δ 1*(2+(d:ℝ))

theorem coarseSlopeCoefficient_lower (d : ℕ) {ρ δ : ℝ} (t : ℝ) (hρ : 0<ρ) (hδ : 0<δ) :
    2≤coarseSlopeCoefficient d ρ t δ := by
  unfold coarseSlopeCoefficient
  exact (le_add_of_nonneg_right (primaryMomentumMatrixCoefficient_nonneg d d hρ t hδ 1)).trans
    (le_add_of_nonneg_right (by positivity [primaryMomentumCorrectionCoefficient_nonneg hδ 1]))

theorem primaryMomentumCorrectionCoefficient_le {δ l : ℝ} (hδ : 0<δ) (hl : δ≤l)
    {γ : ℂ} (hg : ‖γ‖≤1) :
    primaryMomentumCorrectionCoefficient l γ≤primaryMomentumCorrectionCoefficient δ 1 := by
  unfold primaryMomentumCorrectionCoefficient
  have hlp := hδ.trans_le hl
  rw [norm_one]
  gcongr

theorem primaryMomentumMatrixCoefficient_le {δ ρ l : ℝ} (t : ℝ) (hρ : 0<ρ) (hδ : 0<δ) (hl : δ≤l)
    {γ : ℂ} (hg : ‖γ‖≤1) {d m : ℕ} (hm : m≤d) :
    primaryMomentumMatrixCoefficient d m ρ t l γ≤primaryMomentumMatrixCoefficient d d ρ t δ 1 := by
  have h1 : primaryPathDerivativeBound d m ρ≤primaryPathDerivativeBound d d ρ := by
    have hf := flatCutDerivativeBound_nonneg hρ
    unfold primaryPathDerivativeBound
    gcongr
  have h2 : primaryMomentumProfileCoefficient t m≤primaryMomentumProfileCoefficient t d := by
    unfold primaryMomentumProfileCoefficient
    gcongr
  have h3 := primaryMomentumCorrectionCoefficient_le hδ hl hg
  have hc := primaryMomentumCorrectionCoefficient_nonneg hδ 1
  have hp := primaryMomentumProfileCoefficient_nonneg t m
  have hD := primaryPathDerivativeBound_nonneg d d hρ
  unfold primaryMomentumMatrixCoefficient
  simp only [norm_one]
  gcongr

theorem coarse_inner_le {d : ℕ} (w v : Ambient d) (hv : ‖v‖≤1) :
    |⟪w,v⟫_ℝ|≤(2+(d:ℝ))*(1+|‖w‖^2-(d:ℝ)/2|) := by
  have hi : |⟪w,v⟫_ℝ|≤‖w‖ :=
    (norm_inner_le_norm (𝕜 := ℝ) w v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  have h0 := Nat.cast_nonneg (α := ℝ) d
  have h1 := abs_nonneg (‖w‖^2-(d:ℝ)/2)
  have h2 := le_abs_self (‖w‖^2-(d:ℝ)/2)
  nlinarith only [hi,h0,h1,h2,mul_nonneg h0 h1,sq_nonneg (‖w‖-1)]

namespace CoarseAxis
variable {d K m : ℕ} {F : QuantumFrame d K} {ρ δ l : ℝ} {b : QuantumWindow d}
  (A : CoarseAxis F m ρ b)

def scale (δ : ℝ) (ξ : Ambient d) :=
  A.data.boundConstant*coarseSlopeCoefficient d ρ F.t δ*
    ((1+gradientLiftWeight F.R F.e ξ)*(1+|‖ξ+A.r‖^2-(d:ℝ)/2|))*
      liftedTrialSymbol ((d:ℝ)/2) F.t F.R F.e A.r ξ

theorem momentum_norm (hm : m≤d) (hδ : 0<δ) (hl : δ≤l) {γ : ℂ} (hg : ‖γ‖≤1)
    {z : ℂ} (hz : z∈primaryStrip m) (ξ v : Ambient d) (hv : ‖v‖≤1) :
    ‖A.data.correctedMomentumMatrix l γ z ξ v‖≤A.scale δ ξ := by
  have hcut : ‖deriv (fun τ : ℝ => b.val (ξ+τ • v)) 0‖≤primaryPathDerivativeBound d m ρ :=
    (A.curve ξ v).2.2.trans (by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hv (primaryPathDerivativeBound_nonneg d m A.hρ))
  have hh := A.data.correctedMomentumMatrix_norm_polynomial F.radius_ne d A.hρ (hδ.trans_le hl)
    γ hz ξ v hv (F.lift_deriv_bound ξ v hv) hcut (F.lift_projector_deriv_bound ξ v hv)
  apply hh.trans
  unfold scale
  apply mul_le_mul_of_nonneg_right _ (liftedTrialSymbol_pos _ _ _ _ _ _).le
  rw [mul_assoc A.data.boundConstant (coarseSlopeCoefficient _ _ _ _)]
  have hC : 0≤A.data.boundConstant := by unfold PrimaryProfileData.boundConstant; positivity
  apply mul_le_mul_of_nonneg_left _ hC
  let B := 1+gradientLiftWeight F.R F.e ξ
  let s := 1+|‖ξ+A.r‖^2-(d:ℝ)/2|
  have hB : 1≤B := le_add_of_nonneg_right (gradientLiftWeight_pos _ _ _).le
  have hB0 : 0≤B := zero_le_one.trans hB
  have hs : 0≤ s := by unfold s; positivity
  change primaryMomentumMatrixCoefficient d m ρ F.t l γ*B*s+
    32*primaryMomentumCorrectionCoefficient l γ*|⟪ξ+A.r,v⟫_ℝ|≤coarseSlopeCoefficient d ρ F.t δ*(B*s)
  rw [coarseSlopeCoefficient,add_mul,mul_assoc _ B s]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (mul_nonneg hB0 hs)
    exact (primaryMomentumMatrixCoefficient_le F.t A.hρ hδ hl hg hm).trans
      (le_add_of_nonneg_left (by norm_num))
  · rw [mul_assoc (32*_) (2+(d:ℝ)),← mul_assoc (2+(d:ℝ)) B s,mul_comm (2+(d:ℝ)) B,
      mul_assoc B]
    apply mul_le_mul _ _ (abs_nonneg _) (by positivity [primaryMomentumCorrectionCoefficient_nonneg hδ 1])
    · exact mul_le_mul_of_nonneg_left (primaryMomentumCorrectionCoefficient_le hδ hl hg) (by norm_num)
    exact (coarse_inner_le (ξ+A.r) v hv).trans (le_mul_of_one_le_left (by positivity) hB)

theorem matrix_norm (hδ : 0<δ) (hl : δ≤l) {γ : ℂ} (hg : ‖γ‖≤1)
    (z : ℂ) (ξ : Ambient d) : ‖A.data.correctedMatrix l γ z ξ‖≤A.scale δ ξ := by
  have hh := A.data.correctedMatrix_norm_bound_square F.radius_ne (hδ.trans_le hl) γ z ξ
  have hb : A.data.b ξ^2≤1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (A.data.hb_bound ξ) 2
  have hC : 0≤A.data.boundConstant := by unfold PrimaryProfileData.boundConstant; positivity
  have hq := (liftedTrialSymbol_pos A.data.E A.data.t A.data.R A.data.e A.data.r ξ).le
  apply (hh.trans (mul_le_of_le_one_left (by positivity) hb)).trans
  unfold scale
  apply mul_le_mul_of_nonneg_right _ hq
  rw [mul_comm (1+‖γ‖)]
  have hs := coarseSlopeCoefficient_lower d F.t A.hρ hδ
  apply (mul_le_mul_of_nonneg_left (show 1+‖γ‖≤coarseSlopeCoefficient d ρ F.t δ by linarith) hC).trans
  exact le_mul_of_one_le_right (by positivity [show 0<coarseSlopeCoefficient d ρ F.t δ by linarith])
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (gradientLiftWeight_pos _ _ _).le)
      (le_add_of_nonneg_right (abs_nonneg _)))

end CoarseAxis
end HighDimPolya

end
end

/-! ## Coarse Energy -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace Matrix.Norms.Frobenius
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

def coarseEnergyFactor (t ρ δ : ℝ) (M d : ℕ) :=
  16*Real.exp 304*(coarseSlopeCoefficient d ρ t δ)^2*coarseProfileCap t d*coarsePrefixConstant t M

theorem coarseEnergyFactor_nonneg (t ρ δ : ℝ) (M d : ℕ) : 0≤coarseEnergyFactor t ρ δ M d := by
  unfold coarseEnergyFactor
  positivity [coarseProfileCap_pos t d,coarsePrefixConstant_nonneg t M]

def coarseDecay (d : ℕ) := Real.exp (-((d/8:ℕ):ℝ)/4)

namespace CoarseAxis
variable {d K m : ℕ} {F : QuantumFrame d K} {ρ δ l : ℝ} {b : QuantumWindow d}
  (A : CoarseAxis F m ρ b)

def energy (δ : ℝ) (ξ : Ambient d) :=
  (A.data.boundConstant*coarseSlopeCoefficient d ρ F.t δ)^2*
    coarseProfileCap F.t d*F.localMajorant b ξ

theorem energy_integrable (δ : ℝ) : Integrable (A.energy δ) (angularFrequencyMeasure d) :=
  (F.localMajorant_integrable b).const_mul _

theorem energy_bound (δ : ℝ) {coords : List (Fin d)} (hnd : coords.Nodup)
    (hscale : 16*shiftMajorantLiftExponent F.t F.M≤(K:ℝ)) (hd : 24≤d)
    (hdim : 4*K*(K+3)≤d) (hb : LowPrefix coords m b) :
    (∫ ξ,A.energy δ ξ ∂angularFrequencyMeasure d)≤
      radialWeylDensity d*coarseEnergyFactor F.t ρ δ F.M d*coarseDecay d := by
  have hs := F.localMajorant_mass hnd hscale hd hdim A.hw hb
  have h₁ : A.data.boundConstant^2*Real.exp (-((d/8:ℕ):ℝ)/4-(m:ℝ)^2/4)≤
      16*Real.exp 304*coarseDecay d := by
    unfold PrimaryProfileData.boundConstant coarseDecay
    rw [mul_pow,← Real.exp_natCast_mul,mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
    norm_num only [Nat.cast_ofNat,show (4:ℝ)^2=16 by norm_num]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
    nlinarith only [sq_nonneg ((m:ℝ)-32)]
  let V := radialWeylDensity d*(coarseSlopeCoefficient d ρ F.t δ)^2*
    coarseProfileCap F.t d*coarsePrefixConstant F.t F.M
  have hV : 0≤V := by
    unfold V
    positivity [radialWeylDensity_pos F.hd,coarseProfileCap_pos F.t d,coarsePrefixConstant_nonneg F.t F.M]
  unfold energy
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left hs (by positivity [coarseProfileCap_pos F.t d] :
    0≤(A.data.boundConstant*coarseSlopeCoefficient d ρ F.t δ)^2*coarseProfileCap F.t d)).trans
  convert mul_le_mul_of_nonneg_left h₁ hV using 1 <;> unfold V <;>
    simp only [coarseEnergyFactor,mul_pow] <;> ring

theorem scale_sq_le {ξ : Ambient d} (hb : b.val ξ≠0) (δ : ℝ) :
    A.scale δ ξ^2≤A.energy δ ξ := by
  let q := liftedTrialSymbol ((d:ℝ)/2) F.t F.R F.e A.r ξ
  have hu := F.weighted_profile_cap A.shift_small ξ
  have hq : q≤F.localMajorant b ξ := by
    rw [QuantumFrame.localMajorant,ite_eq_left hb]
    exact liftedTrialSymbol_le_sourceShiftMajorant _ _ _ _ F.hM F.width (fun i => (F.hw i).le) ξ _ A.hr
  have h0 : 0≤q := (liftedTrialSymbol_pos _ _ _ _ _ _).le
  have hh := mul_le_mul hu hq h0 (coarseProfileCap_pos _ _).le
  have hmul := mul_le_mul_of_nonneg_left hh
    (sq_nonneg (A.data.boundConstant*coarseSlopeCoefficient d ρ F.t δ))
  unfold scale energy
  convert hmul using 1 <;> ring

theorem matrix_energy (hδ : 0<δ) (hl : δ≤l) {γ : ℂ} (hg : ‖γ‖≤1)
    (z : ℂ) (ξ : Ambient d) :
    ‖A.data.correctedMatrix l γ z ξ‖^2≤A.energy δ ξ := by
  by_cases hb : b.val ξ=0
  · have h := A.data.correctedMatrix_norm_bound_square F.radius_ne (hδ.trans_le hl) γ z ξ
    rw [show A.data.b ξ=0 from hb,zero_pow (by decide : (2:ℕ)≠0),zero_mul] at h
    rw [le_antisymm h (norm_nonneg _)]
    simp [energy,QuantumFrame.localMajorant,hb]
  exact (pow_le_pow_left₀ (norm_nonneg _) (A.matrix_norm hδ hl hg z ξ) 2).trans (A.scale_sq_le hb δ)

theorem momentum_energy (hm : m≤d) (hδ : 0<δ) (hl : δ≤l) {γ : ℂ} (hg : ‖γ‖≤1)
    {z : ℂ} (hz : z∈primaryStrip m) (ξ v : Ambient d) :
    ‖A.data.correctedMomentumMatrix l γ z ξ v‖^2≤‖v‖^2*A.energy δ ξ := by
  by_cases hb : b.val ξ=0
  · rw [A.data.correctedMomentumMatrix_eq_zero (show A.data.b ξ=0 from hb)]
    simp [energy,QuantumFrame.localMajorant,hb]
  let u : Ambient d := ‖v‖⁻¹ • v
  have hu : ‖u‖≤1 := by
    by_cases hv : v=0
    · simp [u,hv]
    · exact (norm_smul_inv_norm hv).le
  have hvec : ‖v‖ • u=v := by
    by_cases hv : v=0
    · simp [u,hv]
    · dsimp only [u]
      rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv),one_smul]
  conv_lhs => rw [← hvec,A.data.correctedMomentumMatrix_smul,norm_smul,norm_norm,mul_pow]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _)
    (A.momentum_norm hm hδ hl hg hz ξ u hu) 2).trans (A.scale_sq_le hb δ)) (sq_nonneg _)

end CoarseAxis
end HighDimPolya

end
end

/-! ## Coarse Translation -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace Matrix.Norms.Frobenius
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

variable {d K : ℕ}

theorem translation_sq_integral_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {T A : Ambient d → X}
    (hc : Continuous T) (hAm : Measurable A)
    (hAi : Integrable (fun ξ => ‖A ξ‖^2) (angularFrequencyMeasure d)) (v : Ambient d)
    (hftc : ∀ᵐ ξ ∂angularFrequencyMeasure d,
      IntervalIntegrable (fun τ : ℝ => A (ξ+τ • v)) volume 0 1 →
        (∫ τ in (0:ℝ)..1,A (ξ+τ • v))=T (ξ+v)-T ξ) :
    Integrable (fun ξ => ‖T (ξ+v)-T ξ‖^2) (angularFrequencyMeasure d) ∧
      (∫ ξ,‖T (ξ+v)-T ξ‖^2 ∂angularFrequencyMeasure d)≤
        ∫ ξ,‖A ξ‖^2 ∂angularFrequencyMeasure d := by
  let μ := angularFrequencyMeasure d
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  let H := fun p : ℝ × Ambient d => ‖A (p.2+p.1 • v)‖^2
  let F := fun ξ => ‖T (ξ+v)-T ξ‖^2
  have hHm : Measurable H :=
    (hAm.comp (measurable_snd.add (measurable_fst.smul measurable_const))).norm.pow_const 2
  have hshift (τ : ℝ) : (∫ ξ,‖H (τ,ξ)‖ ∂μ)=(∫ ξ,‖A ξ‖^2 ∂μ) := by
    simp only [H,Real.norm_of_nonneg (sq_nonneg _)]
    exact integral_add_right_eq_self (fun ξ => ‖A ξ‖^2) (τ • v)
  have hHi : Integrable H (ν.prod μ) := by
    apply (integrable_prod_iff hHm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun τ => hAi.comp_add_right (τ • v)),?_⟩
    simpa only [hshift] using (integrable_const (∫ ξ,‖A ξ‖^2 ∂μ) : Integrable _ ν)
  have hG : Integrable (fun ξ => ∫ τ,H (τ,ξ) ∂ν) μ := hHi.integral_prod_right
  have hFm : Measurable F := ((hc.measurable.comp
    (measurable_id.add measurable_const)).sub hc.measurable).norm.pow_const 2
  have hFG : ∀ᵐ ξ ∂μ,F ξ≤∫ τ,H (τ,ξ) ∂ν := by
    filter_upwards [hHi.prod_left_ae,hftc] with ξ hξ hbranch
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
    have hFTC := hbranch hi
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
  exact heq.le

namespace CoarseAxis
variable {m : ℕ} {F : QuantumFrame d K} {ρ δ l : ℝ} {b : QuantumWindow d}
  (A : CoarseAxis F m ρ b)

theorem line_deriv (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (ξ v : Ambient d) (τ : ℝ) (hbranch : gradientLiftWeight F.R F.e (ξ+τ • v)≠1) :
    HasDerivAt (fun s : ℝ => A.data.correctedMatrix l γ z (ξ+s • v))
      (A.data.correctedMomentumMatrix l γ z (ξ+τ • v) v) τ := by
  have hh := A.data.correctedMatrix_hasDerivAt_momentum_full_of_cutoff
    F.radius_ne hl γ hz (ξ+τ • v) v hbranch (A.curve _ v).1
  have hh' := hh.scomp_of_eq τ ((hasDerivAt_id τ).sub_const τ) (by simp)
  convert! hh' using 1
  · funext s
    have hvec : ξ+τ • v+(s-τ) • v=ξ+s • v := by rw [sub_smul]; abel
    simp only [Function.comp_apply,id_eq,hvec]
  · simp

theorem line_integral (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (ξ v : Ambient d) (hbranch : gradientLiftWeight F.R F.e ξ≠1)
    (hi : IntervalIntegrable (fun τ : ℝ =>
      A.data.correctedMomentumMatrix l γ z (ξ+τ • v) v) volume 0 1) :
    (∫ τ in (0:ℝ)..1,A.data.correctedMomentumMatrix l γ z (ξ+τ • v) v)=
      A.data.correctedMatrix l γ z (ξ+v)-A.data.correctedMatrix l γ z ξ := by
  let S := (gradientLiftWeight_line_branch_finite F.R F.e ξ v hbranch).toFinset
  have hc : Continuous (fun τ : ℝ => A.data.correctedMatrix l γ z (ξ+τ • v)) :=
    (A.data.continuous_correctedMatrix A.continuous F.radius_ne hl γ z).comp (by fun_prop)
  have he := integral_eq_sub_of_hasDerivAt_off_finset_vector S
    (fun τ : ℝ => A.data.correctedMatrix l γ z (ξ+τ • v))
    (fun τ : ℝ => A.data.correctedMomentumMatrix l γ z (ξ+τ • v) v)
    0 1 zero_le_one hc.continuousOn
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hi)
    (by
      intro τ _ hτ
      exact A.line_deriv hl γ hz ξ v τ (by simpa only [S,Finite.mem_toFinset,mem_ofPred_eq] using hτ))
  simpa only [one_smul,zero_smul,add_zero] using he

theorem small_translation (hm : m≤d) (hδ : 0<δ) (hl : δ≤l) {γ : ℂ} (hg : ‖γ‖≤1)
    {z : ℂ} (hz : z∈primaryStrip m) (v : Ambient d) :
    Integrable (fun ξ => ‖A.data.correctedMatrix l γ z (ξ+v)-A.data.correctedMatrix l γ z ξ‖^2)
      (angularFrequencyMeasure d) ∧
    (∫ ξ,‖A.data.correctedMatrix l γ z (ξ+v)-A.data.correctedMatrix l γ z ξ‖^2
      ∂angularFrequencyMeasure d)≤‖v‖^2*(∫ ξ,A.energy δ ξ ∂angularFrequencyMeasure d) := by
  have hM := A.data.measurable_correctedMomentumMatrix A.continuous l γ z v
  have he := (A.energy_integrable δ).const_mul (‖v‖^2)
  have hi : Integrable (fun ξ => ‖A.data.correctedMomentumMatrix l γ z ξ v‖^2)
      (angularFrequencyMeasure d) :=
    he.mono' (hM.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact A.momentum_energy hm hδ hl hg hz ξ v)
  have ht := translation_sq_integral_le
    (A.data.continuous_correctedMatrix A.continuous F.radius_ne (hδ.trans_le hl) γ z)
    hM hi v (F.ae_lift_ne.mono (fun ξ hξ => A.line_integral (hδ.trans_le hl) γ hz ξ v hξ))
  exact ⟨ht.1,ht.2.trans ((integral_mono hi he (fun ξ => A.momentum_energy hm hδ hl hg hz ξ v)).trans_eq
    (integral_const_mul _ _))⟩

end CoarseAxis
end HighDimPolya

end
end

/-! ## Coarse Kernel -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace Matrix.Norms.Frobenius
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 230000

variable {d K : ℕ}

theorem coarse_translation_integral {X : Type*} [NormedAddCommGroup X]
    (T : Ambient d → X) (G : Ambient d → ℝ)
    (hi : Integrable G (angularFrequencyMeasure d)) (hT : ∀ ξ,‖T ξ‖^2≤G ξ)
    (v : Ambient d)
    (hv : Integrable (fun ξ => ‖T (ξ+v)-T ξ‖^2) (angularFrequencyMeasure d) ∧
      (∫ ξ,‖T (ξ+v)-T ξ‖^2 ∂angularFrequencyMeasure d)≤
        ‖v‖^2*(∫ ξ,G ξ ∂angularFrequencyMeasure d)) :
    (∫ ξ,‖T (ξ+v)-T ξ‖^2 ∂angularFrequencyMeasure d)≤
      40*(1-Real.exp (-‖v‖^2/4))*(∫ ξ,G ξ ∂angularFrequencyMeasure d) := by
  have h0 : 0≤∫ ξ,G ξ ∂angularFrequencyMeasure d :=
    integral_nonneg (fun ξ => (sq_nonneg _).trans (hT ξ))
  have hle : (∫ ξ,‖T (ξ+v)-T ξ‖^2 ∂angularFrequencyMeasure d)≤
      8*(∫ ξ,G ξ ∂angularFrequencyMeasure d) := by
    have h' := integral_mono hv.1 (((hi.comp_add_right v).add hi).const_mul ((2:ℝ)^2))
      (fun ξ => (norm_sub_primary_power_le _ _ (Or.inl rfl)).trans
        (mul_le_mul_of_nonneg_left (add_le_add (hT (ξ+v)) (hT ξ)) (sq_nonneg _)))
    apply h'.trans_eq
    simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add (hi.comp_add_right v) hi,integral_add_right_eq_self G v]
    ring
  have hmin := min_one_le_gaussianLoss (sq_nonneg ‖v‖)
  rcases le_total 1 (‖v‖^2) with h|h
  · rw [min_eq_left h] at hmin
    exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) h0)
  rw [min_eq_right h] at hmin
  exact hv.2.trans (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ‖v‖]) h0)

theorem coarse_kernel_le {X : Type*} [NormedAddCommGroup X] (hd : 0<d)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    (T : Ambient d → X) (G W : Ambient d → ℝ) {B C : ℝ} (hC : 0≤C)
    (hi : Integrable G (angularFrequencyMeasure d)) (hT : ∀ ξ,‖T ξ‖^2≤G ξ)
    (hW : ∀ ξ,0≤W ξ ∧ W ξ≤B)
    (hG : (∫ ξ,G ξ ∂angularFrequencyMeasure d)≤radialWeylDensity d*C)
    (hm : ∀ v,Integrable (fun ξ => ‖T (ξ+v)-T ξ‖^2) (angularFrequencyMeasure d) ∧
      (∫ ξ,‖T (ξ+v)-T ξ‖^2 ∂angularFrequencyMeasure d)≤
        ‖v‖^2*(∫ ξ,G ξ ∂angularFrequencyMeasure d)) :
    volume Ω*(∫⁻ v,∫⁻ ξ,ENNReal.ofReal ((W (ξ+v)+W ξ)^12*‖T (ξ+v)-T ξ‖^2)
      ∂angularFrequencyMeasure d ∂fourierIntensityMeasure Ω) ≤
        ENNReal.ofReal (40*(2*B)^12*C*quantumHeatScale Ω) := by
  let A := 40*(2*B)^12*radialWeylDensity d*C
  let L := fun v : Ambient d => 1-Real.exp (-‖v‖^2/4)
  have hA : 0≤A := by dsimp [A]; positivity [radialWeylDensity_pos hd]
  have hL (v : Ambient d) : 0≤ L v := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg ‖v‖]))
  let : IsProbabilityMeasure (fourierIntensityMeasure Ω) :=
    fourierIntensityMeasure_isProbability hs hp hf
  have hiL : Integrable L (fourierIntensityMeasure Ω) := by
    apply Integrable.of_bound (by dsimp [L]; fun_prop) 1
    exact Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (hL v)]
      exact sub_le_self _ (Real.exp_pos _).le
  have heq : 40*(2*B)^12*C*quantumHeatScale Ω=
      realVolume Ω*(A*∫ v,L v ∂fourierIntensityMeasure Ω) := by
    unfold quantumHeatScale
    rw [heatDeficit_at_half_dimension hd hs hp hf]
    dsimp [L,A]
    ring
  rw [heq,ENNReal.ofReal_mul (show 0≤realVolume Ω from ENNReal.toReal_nonneg),
    show ENNReal.ofReal (realVolume Ω)=volume Ω by
      rw [realVolume,domainVolume,ENNReal.ofReal_toReal hf.ne],
    ← integral_const_mul,ofReal_integral_eq_lintegral_ofReal (hiL.const_mul A)
      (Eventually.of_forall fun v => mul_nonneg hA (hL v))]
  apply mul_le_mul_right
  apply lintegral_mono
  intro v
  have hti := (hm v).1.const_mul ((2*B)^12)
  apply le_trans (b := ∫⁻ ξ,ENNReal.ofReal ((2*B)^12*‖T (ξ+v)-T ξ‖^2) ∂angularFrequencyMeasure d)
  · apply lintegral_mono
    intro ξ
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [two_mul]
    exact pow_le_pow_left₀ (add_nonneg (hW _).1 (hW _).1) (add_le_add (hW _).2 (hW _).2) _
  rw [← ofReal_integral_eq_lintegral_ofReal hti (Eventually.of_forall fun ξ => by positivity),
    integral_const_mul]
  apply ENNReal.ofReal_le_ofReal
  have hh := (coarse_translation_integral T G hi hT v (hm v)).trans
    (mul_le_mul_of_nonneg_left hG (mul_nonneg (by norm_num) (hL v)))
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0≤(2*B)^12)).trans_eq
  dsimp [A,L]
  ring

def coarseKernelFactor (t ρ δ : ℝ) (M d : ℕ) :=
  40*(2*(1+coarseProfileCap t d))^12*coarseEnergyFactor t ρ δ M d

theorem coarseKernelFactor_nonneg (t ρ δ : ℝ) (M d : ℕ) : 0≤coarseKernelFactor t ρ δ M d := by
  unfold coarseKernelFactor
  positivity [coarseEnergyFactor_nonneg t ρ δ M d]

theorem CoarseAxis.kernel {m : ℕ} {F : QuantumFrame d K} {ρ δ l : ℝ} {b : QuantumWindow d}
    (A : CoarseAxis F m ρ b)
    {coords : List (Fin d)} (hnd : coords.Nodup) (hscale : 16*shiftMajorantLiftExponent F.t F.M≤(K:ℝ))
    (hd : 24≤d) (hdim : 4*K*(K+3)≤d) (hb : LowPrefix coords m b)
    (hm : m≤d) (hδ : 0<δ) (hl : δ≤l) {γ : ℂ} (hg : ‖γ‖≤1)
    {z : ℂ} (hz : z∈primaryStrip m)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤) :
    A.data.weightedMatrixKernel Ω l γ z≤
      ENNReal.ofReal (coarseKernelFactor F.t ρ δ F.M d*coarseDecay d*quantumHeatScale Ω) := by
  rw [A.data.weightedMatrixKernel_probability hs hp hf]
  have hG := A.energy_bound δ hnd hscale hd hdim hb
  rw [mul_assoc] at hG
  unfold coarseKernelFactor
  rw [mul_assoc (40*_) (coarseEnergyFactor _ _ _ _ _) (coarseDecay d)]
  exact coarse_kernel_le F.hd hs hp hf _ _ _ (by
    unfold coarseDecay
    positivity [coarseEnergyFactor_nonneg F.t ρ δ F.M d])
    (A.energy_integrable δ) (A.matrix_energy hδ hl hg z)
    (fun ξ => ⟨zero_le_one.trans (A.data.weight_one_le z ξ),A.weight_le hz ξ⟩)
    hG (A.small_translation hm hδ hl hg hz)

end HighDimPolya

end
end

/-! ## Pencil Commutator -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace ENNReal Matrix.Norms.Frobenius
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

namespace PencilSymbol
variable {d K : ℕ} (q : PencilSymbol d) (R : ℝ) (hR : R≠0) (e : Fin K → Fin d)
  {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)] (hs : MeasurableSet Ω)

def mat (ξ : Ambient d) := (q.val ξ:ℂ) • gradientLiftProjector R e ξ

theorem meas_mat : Measurable (q.mat R e) :=
  (Complex.measurable_ofReal.comp q.meas).smul
    (differentiable_gradientLiftProjector R e).continuous.measurable

theorem mat_rep : ∀ᵐ ξ ∂angularFrequencyMeasure d,
    finiteMatrixSymbol (gradientMatrixEntryLp R hR e q.scalar) ξ=q.mat R e ξ := by
  have hm := ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j =>
    gradientMatrixEntryLp_coeFn R hR e q.scalar i j))
  filter_upwards [hm,q.mem.coeFn_toLp] with ξ hh hq
  change q.scalar ξ=(q.val ξ:ℂ) at hq
  ext i j
  rw [finiteMatrixSymbol,hh,hq]
  rfl

theorem self_mult : IsSelfAdjoint (q.mult R hR e) := by
  apply isSelfAdjoint_iff'.mpr
  rw [mult,gradientMatrixMultiplier_adjoint]
  apply gradientMatrixMultiplier_eq_of_ae
  filter_upwards [Lp.coeFn_star q.scalar,q.mem.coeFn_toLp] with ξ hs hq
  change q.scalar ξ=(q.val ξ:ℂ) at hq
  rw [hs,Pi.star_apply,hq]
  simp

theorem off_energy {ι : Type*} (b : HilbertBasis ι ℂ (VectorDomainL2 Ω (K+1))) :
    2*hilbertSchmidtEnergy (compressionOffDiagonal (pencilIsometry K hs) (q.mult R hR e)) b =
      ∫⁻ ξ,∫⁻ η,ENNReal.ofReal
        (‖q.mat R e η-q.mat R e ξ‖^2*‖domainFourierIndicator Ω (ξ-η)‖^2)
          ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d := by
  let : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞)≠⊤) := ⟨by norm_num⟩
  obtain ⟨κ,c,_⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (angularFrequencyMeasure d))
  let : Countable κ := hilbertBasis_countable_of_separable c
  let W := (EndpointUnitMask.one : EndpointUnitMask d).linfty
  let Q := gradientMatrixEntryLp R hR e q.scalar
  have hW : (finiteDiagonalOperator (N:=K+1) (boundedMultiplier _ W))=1 := by
    have h : boundedMultiplier _ W=1 := EndpointUnitMask.multiplier_one
    rw [h]
    apply ContinuousLinearMap.ext
    intro v
    apply PiLp.ext
    intro i
    rw [finiteDiagonalOperator_apply]
    rfl
  rw [← compression_commutator_energy _ _ (q.self_mult R hR e) b (finiteHilbertBasis c),
    pencilIsometry,finiteDiagonalIsometry_projection]
  change hilbertSchmidtEnergy (finiteMatrixFourierCommutator hs Q) (finiteHilbertBasis c)=_
  have ht := finiteMatrixFourierCommutator_energy_kernel hs Q W c
  rw [hW,show (1 : VectorFrequencyL2 d K →L[ℂ] VectorFrequencyL2 d K).comp
    (finiteMatrixFourierCommutator hs Q) = finiteMatrixFourierCommutator hs Q from rfl] at ht
  rw [ht]
  apply lintegral_congr_ae
  filter_upwards [q.mat_rep R hR e,(EndpointUnitMask.one : EndpointUnitMask d).linfty_actual]
    with ξ hx hw
  change W ξ=1 at hw
  apply lintegral_congr_ae
  filter_upwards [q.mat_rep R hR e] with η hy
  dsimp only [Q]
  rw [hw,norm_one,one_pow,one_mul,hx,hy]

theorem off_probability (hp : 0<volume Ω) (hf : volume Ω<⊤)
    {ι : Type*} (b : HilbertBasis ι ℂ (VectorDomainL2 Ω (K+1))) :
    2*hilbertSchmidtEnergy (compressionOffDiagonal (pencilIsometry K hs) (q.mult R hR e)) b =
      volume Ω*(∫⁻ v,∫⁻ ξ,ENNReal.ofReal (‖q.mat R e (ξ+v)-q.mat R e ξ‖^2)
        ∂angularFrequencyMeasure d ∂fourierIntensityMeasure Ω) := by
  let G := fun v ξ : Ambient d => ENNReal.ofReal (‖q.mat R e (ξ+v)-q.mat R e ξ‖^2)
  have hm : Measurable (fun p : Ambient d × Ambient d => G p.1 p.2) :=
    ((((q.meas_mat R e).comp (measurable_snd.add measurable_fst)).sub
      ((q.meas_mat R e).comp measurable_snd)).norm.pow_const 2).ennreal_ofReal
  have ht (ξ : Ambient d) :
      (∫⁻ η,ENNReal.ofReal (‖q.mat R e η-q.mat R e ξ‖^2*
          ‖domainFourierIndicator Ω (ξ-η)‖^2) ∂angularFrequencyMeasure d)=
      ∫⁻ v,G v ξ*ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2)
        ∂angularFrequencyMeasure d := by
    rw [← lintegral_add_left_eq_self (μ := angularFrequencyMeasure d) _ ξ]
    apply lintegral_congr
    intro v
    rw [show ξ-(ξ+v)=-v by abel,domainFourierIndicator_norm_neg,
      ENNReal.ofReal_mul (sq_nonneg _)]
  rw [q.off_energy]
  simp_rw [ht]
  rw [lintegral_lintegral_swap]
  · have he : (∫⁻ v,∫⁻ ξ,G v ξ*ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2)
        ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d)=
        ∫⁻ v,ENNReal.ofReal (‖domainFourierIndicator Ω v‖^2)*
          (∫⁻ ξ,G v ξ ∂angularFrequencyMeasure d) ∂angularFrequencyMeasure d := by
      apply lintegral_congr
      intro v
      rw [lintegral_mul_const',mul_comm]
      exact ENNReal.ofReal_ne_top
    rw [he]
    exact (lintegral_fourierIntensityMeasure hs hp hf _ hm.lintegral_prod_right').symm
  · exact (hm.comp measurable_swap |>.mul
      (((domainFourierIndicator_continuous hs hf).norm.pow 2).measurable.comp measurable_snd
        |>.ennreal_ofReal)).aemeasurable

end PencilSymbol
end HighDimPolya

end
end

/-! ## Pencil Kernel -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace ENNReal Matrix.Norms.Frobenius
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 230000

variable {d K : ℕ}

structure PencilControl (q : PencilSymbol d) (J : Ambient d → ℝ) (C : ℝ) : Prop where
  nonneg : 0≤C
  cap : ∀ ξ,q.val ξ≤C
  lip : ∀ ξ η,|q.val ξ-q.val η|≤C*‖ξ-η‖
  localize : ∀ ξ,q.val ξ≠0 → 1≤J ξ
  nn : ∀ ξ,0≤J ξ

namespace PencilControl
variable {q : PencilSymbol d} {J : Ambient d → ℝ} {C : ℝ} (D : PencilControl q J C)
  (R : ℝ) (hR : R=Real.sqrt ((K:ℝ)/2)) (hK : 1≤K) (e : Fin K → Fin d)
  (he : Function.Injective e)

include D hR hK

theorem mat_cap (ξ : Ambient d) : ‖q.mat R e ξ‖^2≤32*C^2*J ξ := by
  have hn : R≠0 := hR.trans_ne (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [PencilSymbol.mat,norm_smul,gradientLiftProjector_norm R hn,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (q.nonneg ξ)]
  by_cases h : q.val ξ=0
  · rw [h,zero_pow (by decide : 2≠0)]
    exact mul_nonneg (by positivity) (D.nn ξ)
  exact (pow_le_pow_left₀ (q.nonneg ξ) (D.cap ξ) 2).trans
    (by nlinarith only [mul_le_mul_of_nonneg_left (D.localize ξ h) (sq_nonneg C),sq_nonneg C])

include he
theorem chord (ξ η : Ambient d) : ‖q.mat R e ξ-q.mat R e η‖≤4*C*‖ξ-η‖ := by
  have hc := D.nonneg
  have hn : R≠0 := hR.trans_ne (Real.sqrt_pos.mpr (by positivity)).ne'
  have hb : ‖gradientLiftProjector R e ξ-gradientLiftProjector R e η‖ ≤ 3*‖ξ-η‖ := by
    rw [hR]
    apply le_of_sq_le_sq _ (by positivity)
    have hk : 1≤(K:ℝ) := by exact_mod_cast hK
    refine (gradientLiftProjector_sub_norm_sq_source hK e he ξ η).trans ?_
    apply (div_le_self (by positivity) hk).trans
    nlinarith only [sq_nonneg ‖ξ-η‖]
  rw [PencilSymbol.mat,PencilSymbol.mat,show
    (q.val ξ:ℂ) • gradientLiftProjector R e ξ-(q.val η:ℂ) • gradientLiftProjector R e η=
    ((q.val ξ:ℂ)-(q.val η:ℂ)) • gradientLiftProjector R e ξ+
      (q.val η:ℂ) • (gradientLiftProjector R e ξ-gradientLiftProjector R e η) by
    rw [sub_smul,smul_sub]; abel]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,gradientLiftProjector_norm R hn,mul_one,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_of_nonneg (q.nonneg η)]
  exact (add_le_add (D.lip ξ η) (mul_le_mul (D.cap η) hb (norm_nonneg _) hc)).trans_eq (by ring)

theorem shift (hi : Integrable J (angularFrequencyMeasure d)) (v : Ambient d) :
    let G := fun ξ => 32*C^2*J ξ
    let T := q.mat R e
    Integrable (fun ξ => ‖T (ξ+v)-T ξ‖^2) (angularFrequencyMeasure d) ∧
      (∫ ξ,‖T (ξ+v)-T ξ‖^2 ∂angularFrequencyMeasure d)≤
        ‖v‖^2*(∫ ξ,G ξ ∂angularFrequencyMeasure d) := by
  intro G T
  have hG : Integrable G (angularFrequencyMeasure d) := hi.const_mul _
  have hh := ((hG.comp_add_right v).add hG).const_mul (‖v‖^2/2)
  have he' (ξ : Ambient d) : ‖T (ξ+v)-T ξ‖^2 ≤ ‖v‖^2/2*(G (ξ+v)+G ξ) := by
    by_cases hz : q.val (ξ+v)=0 ∧ q.val ξ=0
    · have hz' : T (ξ+v)-T ξ=0 := by simp [T,PencilSymbol.mat,hz.1,hz.2]
      rw [hz',norm_zero,zero_pow (by decide : 2≠0)]
      have := D.nn (ξ+v)
      have := D.nn ξ
      dsimp [G]
      positivity
    have hsum : 1≤J (ξ+v)+J ξ := by
      rcases not_and_or.mp hz with h|h
      · exact (D.localize _ h).trans (le_add_of_nonneg_right (D.nn ξ))
      exact (D.localize _ h).trans (le_add_of_nonneg_left (D.nn _))
    have hc := D.chord R hR hK e he (ξ+v) ξ
    rw [add_sub_cancel_left] at hc
    refine (pow_le_pow_left₀ (norm_nonneg _) hc 2).trans ?_
    dsimp [G]
    nlinarith only [mul_le_mul_of_nonneg_left hsum (show 0≤C^2*‖v‖^2 by positivity)]
  have hm : Measurable (fun ξ => ‖T (ξ+v)-T ξ‖^2) :=
    (((q.meas_mat R e).comp (measurable_id.add_const v)).sub (q.meas_mat R e)).norm.pow_const 2
  have hti := hh.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ =>
    (Real.norm_of_nonneg (sq_nonneg _)).trans_le (he' ξ))
  refine ⟨hti,(integral_mono hti hh he').trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add (hG.comp_add_right v) hG,integral_add_right_eq_self G v]
  ring

theorem off {Ω : Set (Ambient d)} [IsFiniteMeasure (volume.restrict Ω)] (hd : 0<d)
    (hs : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    (hi : Integrable J (angularFrequencyMeasure d)) {A : ℝ} (ha : 0≤A)
    (hm : (∫ ξ,J ξ ∂angularFrequencyMeasure d)≤radialWeylDensity d*A) (hr : R≠0) :
    q.offBound R hr e hs (40*(32*C^2*A)*quantumHeatScale Ω) := by
  intro ι b
  apply le_trans (le_mul_of_one_le_left' (by norm_num : (1:ℝ≥0∞)≤2))
  rw [q.off_probability R hr e hs hp hf]
  have hG : (∫ ξ,32*C^2*J ξ ∂angularFrequencyMeasure d) ≤
      radialWeylDensity d*(32*C^2*A) := by
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hm (by positivity : 0≤32*C^2)).trans_eq (by ring)
  have hk := coarse_kernel_le hd hs hp hf (q.mat R e) (fun ξ => 32*C^2*J ξ) (fun _ => 1/2)
    (B:=1/2) (by positivity : 0≤32*C^2*A) (hi.const_mul _) (D.mat_cap R hR hK e)
    (fun _ => by norm_num) hG (D.shift R hR hK e he hi)
  norm_num only [show (1:ℝ)/2+1/2=1 by norm_num,show (2:ℝ)*(1/2)=1 by norm_num,
    one_pow,one_mul,mul_one] at hk
  exact hk

end PencilControl
end HighDimPolya

end
end
