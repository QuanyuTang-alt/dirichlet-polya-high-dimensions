/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Matrix.Integration
import Mathlib.Tactic

/-! # Classical matrix logarithms and relative boundary traces -/

/-! ## Principal logarithm on an operator corner

The complementary kernel is retained: its logarithm is zero.
All inverses are the original ring inverses on the full Hilbert space.
-/
@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped Topology InnerProductSpace
set_option backward.isDefEq.respectTransparency false
section Hilbert
variable {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

theorem principalRayLog_intertwining (X Y T : H →L[ℂ] H)
    (hX : LogRayRegular X) (hY : LogRayRegular Y) (hT : X*T=T*Y) :
    principalRayLog X*T=T*principalRayLog Y := by
  have hd (t : ℝ) : logRayDenominator X t*T=T*logRayDenominator Y t := by
    simp only [logRayDenominator,sub_mul,mul_sub,one_mul,mul_one,
      smul_mul_assoc,mul_smul_comm,hT]
  have hr (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      logRayInverse X t*T=T*logRayInverse Y t := by
    calc
      _ = logRayInverse X t*T*(logRayDenominator Y t*logRayInverse Y t) := by
        rw [logRayDenominator_mul Y hY ht,mul_one]
      _ = logRayInverse X t*(logRayDenominator X t*T)*logRayInverse Y t := by
        rw [hd]; simp only [mul_assoc]
      _ = _ := by rw [← mul_assoc,logRayInverse_mul X hX ht,one_mul]
  have hi (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      logRayIntegrand X t*T=T*logRayIntegrand Y t := by
    simp only [logRayIntegrand,mul_assoc,hr t ht]
    rw [← mul_assoc,neg_mul,hT]
    simp only [neg_mul,mul_neg,mul_assoc]
  apply ContinuousLinearMap.ext
  intro v
  have hx := logRayIntegrand_intervalIntegrable X hX
  have hy := logRayIntegrand_intervalIntegrable Y hY
  change principalRayLog X (T v)=T (principalRayLog Y v)
  simp only [principalRayLog]
  rw [ContinuousLinearMap.intervalIntegral_apply hx,
    ContinuousLinearMap.intervalIntegral_apply hy,
    ← T.intervalIntegral_comp_comm]
  · apply intervalIntegral.integral_congr
    intro t ht
    exact congrArg (fun A : H →L[ℂ] H => A v)
      (hi t (by simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using ht))
  · exact ⟨(ContinuousLinearMap.apply ℂ H v).integrable_comp hy.1,
      (ContinuousLinearMap.apply ℂ H v).integrable_comp hy.2⟩

theorem principalRayLog_corner (X P : H →L[ℂ] H)
    (hX : LogRayRegular X) (hPX : LogRayRegular (P*X))
    (hP : P*P=P) (hc : P*X=X*P) :
    principalRayLog (P*X)=P*principalRayLog X := by
  have hmp : (P*X)*P=P*X := by
    rw [mul_assoc,← hc,← mul_assoc,hP]
  have ht := principalRayLog_intertwining (P*X) X P hPX hX hmp
  apply ContinuousLinearMap.ext
  intro v
  have hk : (P*X) (v-P v)=0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg (fun A : H →L[ℂ] H => A v) hmp).symm
  have hz := principalRayLog_eigenvector (P*X) hPX
    (w := 0) (by simpa only [zero_smul] using hk) (by simp)
  have he : principalRayLog (P*X) v=principalRayLog (P*X) (P v) := by
    simpa only [map_sub,sub_zero,Complex.log_one,zero_smul,sub_eq_zero] using hz
  exact he.trans (congrArg (fun A : H →L[ℂ] H => A v) ht)
end Hilbert
end HighDimPolya

end
end

/-! ## The principal ray logarithm on the complete finite Hilbert product -/
@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped Topology InnerProductSpace
set_option backward.isDefEq.respectTransparency false
variable {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {N : ℕ}

omit [CompleteSpace H] in
lemma finiteDiagonalOperator_mul (S T : H →L[ℂ] H) :
    finiteDiagonalOperator (N := N) (S*T)=
      finiteDiagonalOperator S*finiteDiagonalOperator T := by
  ext v i
  simp

omit [CompleteSpace H] in
lemma finiteDiagonalOperator_logRayDenominator (X : H →L[ℂ] H) (t : ℝ) :
    finiteDiagonalOperator (N := N) (logRayDenominator X t)=
      logRayDenominator (finiteDiagonalOperator X) t := by
  ext v i
  simp [logRayDenominator]

omit [CompleteSpace H] in
lemma finiteDiagonalOperator_logRayRegular (X : H →L[ℂ] H) (hX : LogRayRegular X) :
    LogRayRegular (finiteDiagonalOperator (N := N) X) := by
  intro t ht
  have hl : logRayDenominator (finiteDiagonalOperator (N := N) X) t*
      finiteDiagonalOperator (logRayInverse X t)=1 := by
    rw [← finiteDiagonalOperator_logRayDenominator,← finiteDiagonalOperator_mul,
      logRayDenominator_mul X hX ht]
    ext v i
    simp
  have hr : finiteDiagonalOperator (N := N) (logRayInverse X t)*
      logRayDenominator (finiteDiagonalOperator X) t=1 := by
    rw [← finiteDiagonalOperator_logRayDenominator,← finiteDiagonalOperator_mul,
      logRayInverse_mul X hX ht]
    ext v i
    simp
  exact ⟨⟨_,_,hl,hr⟩,rfl⟩

omit [CompleteSpace H] in
lemma finiteDiagonalOperator_logRayInverse (X : H →L[ℂ] H) (hX : LogRayRegular X)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    logRayInverse (finiteDiagonalOperator (N := N) X) t=
      finiteDiagonalOperator (logRayInverse X t) := by
  let Y := finiteDiagonalOperator (N := N) X
  have hy := finiteDiagonalOperator_logRayRegular (N := N) X hX
  have hr : logRayDenominator Y t*finiteDiagonalOperator (logRayInverse X t)=1 := by
    rw [← finiteDiagonalOperator_logRayDenominator,← finiteDiagonalOperator_mul,
      logRayDenominator_mul X hX ht]
    ext v i
    simp
  calc
    _ = logRayInverse Y t*(logRayDenominator Y t*
        finiteDiagonalOperator (logRayInverse X t)) := by rw [hr,mul_one]
    _ = _ := by rw [← mul_assoc,logRayInverse_mul Y hy ht,one_mul]

theorem finiteDiagonalOperator_principalRayLog (X : H →L[ℂ] H)
    (hX : LogRayRegular X) :
    principalRayLog (finiteDiagonalOperator (N := N) X)=
      finiteDiagonalOperator (principalRayLog X) := by
  let Y := finiteDiagonalOperator (N := N) X
  have hy := finiteDiagonalOperator_logRayRegular (N := N) X hX
  have he (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      logRayIntegrand Y t=finiteDiagonalOperator (logRayIntegrand X t) := by
    rw [logRayIntegrand,finiteDiagonalOperator_logRayInverse X hX ht]
    apply ContinuousLinearMap.ext
    intro v
    apply PiLp.ext
    intro i
    simp [Y,logRayIntegrand]
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  have hi := logRayIntegrand_intervalIntegrable Y hy
  have hx := logRayIntegrand_intervalIntegrable X hX
  change (principalRayLog Y v) i=principalRayLog X (v i)
  simp only [principalRayLog]
  rw [ContinuousLinearMap.intervalIntegral_apply hi,
    ContinuousLinearMap.intervalIntegral_apply hx]
  let p : PiLp 2 (fun _ : Fin N => H) →L[ℂ] H :=
    PiLp.proj 2 (fun _ : Fin N => H) i
  change p
    (∫ t in (0:ℝ)..1,logRayIntegrand Y t v)=
      ∫ t in (0:ℝ)..1,logRayIntegrand X t (v i)
  rw [← p.intervalIntegral_comp_comm]
  · apply intervalIntegral.integral_congr
    intro t ht
    change p (logRayIntegrand Y t v)=logRayIntegrand X t (v i)
    rw [he t (by simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using ht)]
    rfl
  · exact ⟨(ContinuousLinearMap.apply ℂ (PiLp 2 (fun _ : Fin N => H)) v).integrable_comp hi.1,
      (ContinuousLinearMap.apply ℂ (PiLp 2 (fun _ : Fin N => H)) v).integrable_comp hi.2⟩
end HighDimPolya

end
end

/-! ## The full logarithm of the gradient projector multiplier -/
@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter Set
open scoped Topology InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
variable {d K : ℕ} (R : ℝ) (hR : R≠0) (e : Fin K → Fin d)

lemma gradientMatrixMultiplier_comp_diagonal
    (Q S T : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (h : ∀ᵐ ξ ∂angularFrequencyMeasure d,Q ξ*S ξ=T ξ) :
    (gradientMatrixMultiplier R hR e Q).comp
      (finiteDiagonalOperator (boundedMultiplier _ S))=
        gradientMatrixMultiplier R hR e T := by
  apply ContinuousLinearMap.ext
  intro v
  apply finiteLp_ext
  filter_upwards [gradientMatrixMultiplier_vector_coeFn R hR e Q
      (finiteDiagonalOperator (boundedMultiplier _ S) v),
    finiteDiagonalMultiplier_vector_coeFn S v,
    gradientMatrixMultiplier_vector_coeFn R hR e T v,h] with ξ hQ hS hT hx
  change finiteLpRepresentative _ (gradientMatrixMultiplier R hR e Q
    (finiteDiagonalOperator (boundedMultiplier _ S) v)) ξ=_
  rw [hQ,hS,hT,map_smul,smul_smul,hx]

lemma finiteDiagonal_comp_gradientMatrixMultiplier
    (Q S T : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (h : ∀ᵐ ξ ∂angularFrequencyMeasure d,S ξ*Q ξ=T ξ) :
    (finiteDiagonalOperator (boundedMultiplier _ S)).comp
      (gradientMatrixMultiplier R hR e Q)=
        gradientMatrixMultiplier R hR e T := by
  apply ContinuousLinearMap.ext
  intro v
  apply finiteLp_ext
  filter_upwards [finiteDiagonalMultiplier_vector_coeFn S
      (gradientMatrixMultiplier R hR e Q v),
    gradientMatrixMultiplier_vector_coeFn R hR e Q v,
    gradientMatrixMultiplier_vector_coeFn R hR e T v,h] with ξ hS hQ hT hx
  change finiteLpRepresentative _ (finiteDiagonalOperator (boundedMultiplier _ S)
    (gradientMatrixMultiplier R hR e Q v)) ξ=_
  rw [hS,hQ,hT,smul_smul,hx]

lemma gradientMatrixMultiplier_complex_smul
    (Q : Lp ℂ ⊤ (angularFrequencyMeasure d)) (s : ℂ) :
    gradientMatrixMultiplier R hR e (s • Q)=s • gradientMatrixMultiplier R hR e Q := by
  apply ContinuousLinearMap.ext
  intro v
  apply finiteLp_ext
  filter_upwards [gradientMatrixMultiplier_vector_coeFn R hR e (s • Q) v,
    gradientMatrixMultiplier_vector_coeFn R hR e Q v,
    finiteLpRepresentative_smul (angularFrequencyMeasure d) s
      (gradientMatrixMultiplier R hR e Q v),
    Lp.coeFn_smul s Q] with ξ hS hQ hsm hs
  change finiteLpRepresentative _ (gradientMatrixMultiplier R hR e (s • Q) v) ξ=
    finiteLpRepresentative _ (s • gradientMatrixMultiplier R hR e Q v) ξ
  rw [hS,hsm,hQ,hs,Pi.smul_apply,smul_eq_mul,smul_smul]

/-- Equality on every full-frequency vector; the projector's complementary
kernel has logarithm zero. The scalar log identity is consumed on the full
scalar multiplier, never on the domain compression's spectral modes. -/
theorem principalRayLog_gradientMatrixMultiplier
    (Q F : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hQ : LogRayRegular (boundedMultiplier _ Q))
    (hM : LogRayRegular (gradientMatrixMultiplier R hR e Q))
    (hlog : principalRayLog (boundedMultiplier _ Q)=boundedMultiplier _ F) :
    principalRayLog (gradientMatrixMultiplier R hR e Q)=
      gradientMatrixMultiplier R hR e F := by
  let O : Lp ℂ ⊤ (angularFrequencyMeasure d) :=
    (memLp_top_const (μ := angularFrequencyMeasure d) (1:ℂ)).toLp _
  have hO : (O : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] fun _ => 1 :=
    MemLp.coeFn_toLp _
  let P := gradientMatrixMultiplier R hR e O
  let X := finiteDiagonalOperator (N := K+1) (boundedMultiplier _ Q)
  have hPQ : P*X=gradientMatrixMultiplier R hR e Q := by
    apply gradientMatrixMultiplier_comp_diagonal
    exact hO.mono (fun ξ hx => by rw [hx,one_mul])
  have hQP : X*P=gradientMatrixMultiplier R hR e Q := by
    apply finiteDiagonal_comp_gradientMatrixMultiplier
    exact hO.mono (fun ξ hx => by rw [hx,mul_one])
  have hPP : P*P=P := by
    apply gradientMatrixMultiplier_comp_of_ae
    exact hO.mono (fun ξ hx => by rw [hx,one_mul])
  have hc : P*X=X*P := hPQ.trans hQP.symm
  have hPX : LogRayRegular (P*X) := by rw [hPQ]; exact hM
  rw [← hPQ,principalRayLog_corner X P
      (finiteDiagonalOperator_logRayRegular (N := K+1) _ hQ) hPX hPP hc,
    finiteDiagonalOperator_principalRayLog _ hQ,hlog]
  apply gradientMatrixMultiplier_comp_diagonal
  exact hO.mono (fun ξ hx => by rw [hx,one_mul])
end HighDimPolya

end
end

/-! ## The exact classical trace of the full gradient matrix multiplier -/
@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Filter Set
open scoped Topology InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

theorem gradientMatrix_compression_trace {d K : ℕ}
    (R : ℝ) (hR : R≠0) (e : Fin K → Fin d)
    {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)]
    (q : Ambient d → ℂ) (hq : Integrable q (angularFrequencyMeasure d))
    (Q : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (hQ : (Q : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] q)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω)) :
    let T := isometricCompression (finiteDiagonalIsometry (N := K+1)
      (domainFourierIsometry hs)) (gradientMatrixMultiplier R hR e Q)
    Summable (fun i => ‖⟪finiteHilbertBasis b i,T (finiteHilbertBasis b i)⟫_ℂ‖) ∧
    (∑' i,⟪finiteHilbertBasis b i,T (finiteHilbertBasis b i)⟫_ℂ)=
      (realVolume Ω:ℂ)*(∫ ξ,q ξ ∂angularFrequencyMeasure d) := by
  let μ := angularFrequencyMeasure d
  let P := gradientLiftProjector R e
  let qi (i : Fin (K+1)) (ξ : Ambient d) := q ξ*P ξ i i
  have hi (i : Fin (K+1)) : Integrable (qi i) μ := by
    apply hq.norm.mono'
      (hq.aestronglyMeasurable.mul
        (((measurable_pi_apply i).comp ((measurable_pi_apply i).comp
          (differentiable_gradientLiftProjector R e).continuous.measurable)).aestronglyMeasurable))
    apply Eventually.of_forall
    intro ξ
    change ‖q ξ*P ξ i i‖≤‖q ξ‖
    rw [norm_mul]
    have hp : ‖P ξ i i‖≤1 :=
      (frobenius_matrix_entry_norm_le _ i i).trans_eq (gradientLiftProjector_norm R hR e ξ)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  have hc (i : Fin (K+1)) := measurable_complex_compression_trace hs (qi i) (hi i)
    (gradientMatrixEntryLp R hR e Q i i)
    ((gradientMatrixEntryLp_coeFn R hR e Q i i).trans
      (hQ.mono (fun ξ hx => by
        simpa only [qi,P] using congrArg
          (fun w : ℂ => w*gradientLiftProjector R e ξ i i) hx))) b
  let T := isometricCompression (finiteDiagonalIsometry (N := K+1)
    (domainFourierIsometry hs)) (gradientMatrixMultiplier R hR e Q)
  have hd (p : Fin (K+1)×ι) :
      ⟪finiteHilbertBasis b p,T (finiteHilbertBasis b p)⟫_ℂ=
        ⟪b p.2,domainMultiplierCompression hs
          (gradientMatrixEntryLp R hR e Q p.1 p.1) (b p.2)⟫_ℂ := by
    dsimp only [T,gradientMatrixMultiplier]
    rw [finiteMatrixOperator_isometricCompression]
    simp only [finiteHilbertBasis_apply,finiteHilbertSingle_inner_right,
      finiteMatrixOperator_single]
    rfl
  have habs : Summable (fun p : Fin (K+1)×ι =>
      ‖⟪finiteHilbertBasis b p,T (finiteHilbertBasis b p)⟫_ℂ‖) := by
    simp_rw [hd]
    exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun i => (hc i).1,(hasSum_fintype _).summable⟩
  refine ⟨habs,?_⟩
  change (∑' p,⟪finiteHilbertBasis b p,T (finiteHilbertBasis b p)⟫_ℂ)=_
  rw [habs.of_norm.tsum_prod' (fun i => by simpa only [hd] using (hc i).1.of_norm),
    tsum_fintype]
  simp_rw [hd,(hc _).2]
  rw [← Finset.mul_sum,← integral_finsetSum (s := Finset.univ) (fun i _ => hi i)]
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ξ
  change (∑ i : Fin (K+1),q ξ*P ξ i i)=q ξ
  rw [← Finset.mul_sum]
  have hp : (∑ i : Fin (K+1),P ξ i i)=1 := gradientLiftProjector_trace R hR e ξ
  rw [hp,mul_one]
end HighDimPolya

end
end

/-! ## Both logarithms in the original matrix relative trace

The full vector multiplier, its kernel and the complete product basis
are retained. Correction level l and spectral level a stay independent.
-/
@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace PrimaryProfileData
variable {d K m : ℕ} (D : PrimaryProfileData d K m)

/-- The full vector multiplier logarithm is the scalar principal
log times the same gradient projector, including zero on its kernel. -/
theorem correctedMatrixMultiplier_principalRayLog {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2)
    {γ z : ℂ} (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    let F := (D.correctedClassicalLogRaw_memLp_top hl ha γ₀ hγ₀ hz hu hγ).toLp _
    principalRayLog ((a:ℂ)⁻¹ • D.correctedMatrixMultiplier hl γ z)=
      gradientMatrixMultiplier D.R D.radius_ne_zero D.e F := by
  let Q := (a:ℂ)⁻¹ • D.correctedLp hl γ D.base_memLp_top z
  let F := (D.correctedClassicalLogRaw_memLp_top hl ha γ₀ hγ₀ hz hu hγ).toLp _
  have hF : (F : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d]
      D.correctedClassicalLogRaw l γ a z := MemLp.coeFn_toLp _
  have hscalar := measurableMultiplier_ray_regular (angularFrequencyMeasure d)
    (D.correctedNormalizedRaw l γ a z) Q
    (D.correctedNormalizedRaw_representative hl γ a hz)
    (D.gammaDiskGap_pos (by norm_num) hu)
    (D.correctedNormalizedRaw_ray_separation hl ha γ₀ hγ₀ hz hu hγ)
  have hlog := principalRayLog_measurableMultiplier (angularFrequencyMeasure d)
    (D.correctedNormalizedRaw l γ a z)
    (D.measurable_correctedNormalizedRaw l γ a z) Q
    (D.correctedNormalizedRaw_representative hl γ a hz)
    (D.gammaDiskGap_pos (by norm_num) hu)
    (D.correctedNormalizedRaw_ray_separation hl ha γ₀ hγ₀ hz hu hγ)
    (D.correctedNormalizedRaw_slit hl ha γ₀ hγ₀ hz hu hγ) F hF
  have hmatrix : LogRayRegular (gradientMatrixMultiplier D.R D.radius_ne_zero D.e Q) := by
    dsimp only [Q]
    rw [gradientMatrixMultiplier_complex_smul,← D.correctedMatrixMultiplier_eq_gradient]
    exact logRayRegular_of_positive_resolvent _ ha (fun s hs' =>
      D.correctedMatrixMultiplier_disk_resolvent hl hs' γ₀ hγ₀ hz hu hγ)
  change principalRayLog ((a:ℂ)⁻¹ • D.correctedMatrixMultiplier hl γ z)=
    gradientMatrixMultiplier D.R D.radius_ne_zero D.e F
  rw [D.correctedMatrixMultiplier_eq_gradient,
    ← gradientMatrixMultiplier_complex_smul]
  exact principalRayLog_gradientMatrixMultiplier D.R D.radius_ne_zero D.e Q F
    hscalar hmatrix hlog

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))

/-- The classical trace in the original matrix G_M, with absolute diagonal
summability established before the trace is evaluated. -/
theorem correctedMatrixClassicalLog_trace {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2)
    {γ z : ℂ} (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    let T := isometricCompression (D.matrixFourierIsometry hs)
      (principalRayLog ((a:ℂ)⁻¹ • D.correctedMatrixMultiplier hl γ z))
    Summable (fun i => ‖⟪finiteHilbertBasis b i,T (finiteHilbertBasis b i)⟫_ℂ‖) ∧
    (∑' i,⟪finiteHilbertBasis b i,T (finiteHilbertBasis b i)⟫_ℂ)=
      (realVolume Ω:ℂ)*(∫ ξ,D.correctedClassicalLogRaw l γ a z ξ
        ∂angularFrequencyMeasure d) := by
  dsimp only
  rw [D.correctedMatrixMultiplier_principalRayLog hl ha γ₀ hγ₀ hz hu hγ]
  exact gradientMatrix_compression_trace D.R D.radius_ne_zero D.e hs _
    (D.correctedClassicalLogRaw_integrable hl ha γ₀ hγ₀ hz hu hγ) _
    (MemLp.coeFn_toLp _) b

variable {κ : Type*} [Countable κ]
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
/-- Exact quantum minus classical identity for the same full vector
compression and the original relative principal-log trace. No spectral
trace, inverse, range, or comparison estimate is a caller premise. -/
theorem correctedMatrixPrincipalLogTrace_eq_quantum_sub_classical {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ₀ : ℝ) (hγ₀ : |γ₀| * (1+4/l)≤1/2)
    {γ z : ℂ} (hz : z∈primaryStrip m) (hu : 0<z.im)
    (hγ : ‖γ-(γ₀:ℂ)‖≤D.gammaDiskRadius z) :
    Summable (fun i => ‖⟪finiteHilbertBasis b i,
      principalRayLog ((a:ℂ)⁻¹ • D.correctedMatrixCompression hs hl γ z)
        (finiteHilbertBasis b i)⟫_ℂ‖) ∧
    D.correctedMatrixPrincipalLogTrace hs b hl γ a z=
      D.matrixQuantumPrincipalLogTrace hs b hl γ a z-
        (realVolume Ω:ℂ)*(∫ ξ,D.correctedClassicalLogRaw l γ a z ξ
          ∂angularFrequencyMeasure d) := by
  let B := finiteHilbertBasis (N := K+1) b
  let T := principalRayLog ((a:ℂ)⁻¹ • D.correctedMatrixCompression hs hl γ z)
  let C := isometricCompression (D.matrixFourierIsometry hs)
    (principalRayLog ((a:ℂ)⁻¹ • D.correctedMatrixMultiplier hl γ z))
  have hc := D.correctedMatrixClassicalLog_trace hs b hl ha γ₀ hγ₀ hz hu hγ
  dsimp only at hc
  have hr := D.correctedMatrixPrincipalLogTrace_ray_identity hs b c hl ha γ₀ hγ₀ hz hu hγ
  have hd (i : Fin (K+1)×ι) :
      ⟪B i,D.correctedMatrixPrincipalLog hs hl γ a z (B i)⟫_ℂ=
        ⟪B i,T (B i)⟫_ℂ-⟪B i,C (B i)⟫_ℂ := by
    rw [correctedMatrixPrincipalLog,relativePrincipalRayLog,sub_apply,inner_sub_right]
    rfl
  have hqs : Summable (fun i => ‖⟪B i,T (B i)⟫_ℂ‖) := by
    apply (hr.1.add hc.1).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro i
    rw [eq_add_of_sub_eq (hd i).symm]
    exact norm_add_le _ _
  refine ⟨hqs,?_⟩
  change (∑' i,⟪B i,D.correctedMatrixPrincipalLog hs hl γ a z (B i)⟫_ℂ)=
    (∑' i,⟪B i,T (B i)⟫_ℂ)-_
  simp_rw [hd]
  rw [hqs.of_norm.tsum_sub hc.1.of_norm,hc.2]
end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Vanishing density error against the quantum real trace

The uniform real-trace L¹ bound is consumed with the five-jet
extension. In particular the imaginary part of the density times the
real trace has zero limiting integral. The quantum imaginary trace
and its multiplicity-preserving boundary count are separate steps.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
/-- Integrability of the product, before its boundary limit
is taken. This prevents relying on a nonintegrable Bochner integral. -/
lemma quantumRealTrace_density_product_integrable {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {ψ : ℝ → ℂ} (hψ : Continuous ψ) {x₀ x₁ u : ℝ}
    (hx₀ : -(1/1000:ℝ) < x₀) (hx₁ : x₁ < (1/1000:ℝ))
    (hu : 0<u) (hheight : u<primaryStripHeight n) :
    IntegrableOn (fun x : ℝ => ψ x*
      ((D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).re:ℂ))
      (Icc x₀ x₁) volume := by
  have hm : MapsTo (fun x : ℝ => (x:ℂ)+u*Complex.I)
      (Icc x₀ x₁) (primaryUpperStrip n) := by
    intro x hx
    exact ⟨⟨by simpa using abs_lt.mpr ⟨hx₀.trans_le hx.1,hx.2.trans_lt hx₁⟩,
      by simpa [abs_of_pos hu] using hheight⟩,by simpa using hu⟩
  have hQ : ContinuousOn (fun x : ℝ =>
      D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I))
      (Icc x₀ x₁) :=
    (D.quantumPrincipalLogTrace_upper_holomorphic hs b c hl ha γ hγ).continuousOn.comp
      (Complex.continuous_ofReal.add continuous_const).continuousOn hm
  have hQr := Complex.continuous_re.comp_continuousOn hQ
  exact (hψ.continuousOn.mul
    (Complex.continuous_ofReal.comp_continuousOn hQr)).integrableOn_Icc

include c in
theorem quantumDensity_realTraceError_tendsto {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {x₀ x₁ u₀ : ℝ} (hxx : x₀ ≤ x₁)
    (hx₀ : -(1/1000:ℝ) < x₀) (hx₁ : x₁ < (1/1000:ℝ)) (hu₀ : 0<u₀) :
    Tendsto (fun u : ℝ => ∫ x in Icc x₀ x₁,
      (averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+u*Complex.I)-
        (φ x:ℂ))*
        ((D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).re:ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) := by
  obtain ⟨δ,C,hδ,hC,hint⟩ :=
    D.quantumPrincipalLogTrace_re_uniform_integral hs b c hl ha γ hγ hxx hx₀ hx₁
  obtain ⟨Cφ,hCφ,hφbound⟩ := density_derivatives_bounded hφ hc
  let Q (u x : ℝ) := (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a
    ((x:ℂ)+u*Complex.I)).re
  let F (u x : ℝ) := (averagingDensityExtension densityVerticalBump φ u₀
    ((x:ℂ)+u*Complex.I)-(φ x:ℂ))*(Q u x:ℂ)
  have hψ (u : ℝ) : Continuous (fun x : ℝ =>
      averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+u*Complex.I)-(φ x:ℂ)) :=
    ((averagingDensityExtension_contDiff densityVerticalBump.contDiff hφ u₀).continuous.comp
      (Complex.continuous_ofReal.add continuous_const)).sub
        (Complex.continuous_ofReal.comp hφ.continuous)
  have hsmall : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),
      0<u ∧ u<δ ∧ u≤1 ∧ u≤u₀/2 := by
    have hd : ∀ᶠ u : ℝ in 𝓝 (0:ℝ),u<δ := gt_mem_nhds hδ
    have h1 : ∀ᶠ u : ℝ in 𝓝 (0:ℝ),u<1 := gt_mem_nhds (by norm_num)
    have h2 : ∀ᶠ u : ℝ in 𝓝 (0:ℝ),u<u₀/2 := gt_mem_nhds (by positivity)
    filter_upwards [hd.filter_mono nhdsWithin_le_nhds,
      h1.filter_mono nhdsWithin_le_nhds,h2.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := (0:ℝ))] with u hd h1 h2 hu
    exact ⟨hu,hd,h1.le,h2.le⟩
  have hnorm : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),
      ‖∫ x in Icc x₀ x₁,F u x‖ ≤ (5*Cφ*u)*C := by
    have hh : ∀ᶠ u : ℝ in 𝓝 (0:ℝ),u<primaryStripHeight n :=
      gt_mem_nhds (primaryStripHeight_pos n)
    filter_upwards [hsmall,hh.filter_mono nhdsWithin_le_nhds] with u hu hheight
    have hFi : IntegrableOn (F u) (Icc x₀ x₁) volume :=
      D.quantumRealTrace_density_product_integrable hs b c hl ha γ hγ
        (hψ u) hx₀ hx₁ hu.1 hheight
    have hi := (hint u hu.1 hu.2.1).1
    have hg : IntegrableOn (fun x : ℝ => (5*Cφ*u)*|Q u x|)
        (Icc x₀ x₁) volume := hi.const_mul (5*Cφ*u)
    have hb (x : ℝ) : ‖F u x‖ ≤ (5*Cφ*u)*|Q u x| := by
      have hd := averagingDensityExtension_sub_real_norm_le hCφ
        (fun k hk => hφbound k (by omega)) hu₀ hu.1.le hu.2.2.1 hu.2.2.2 x
      dsimp only [F]
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
    have hle : ‖∫ x in Icc x₀ x₁,F u x‖ ≤
        ∫ x in Icc x₀ x₁,(5*Cφ*u)*|Q u x| :=
      (norm_integral_le_integral_norm _).trans
        (integral_mono_ae hFi.norm hg (Eventually.of_forall hb))
    rw [integral_const_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (hint u hu.1 hu.2.1).2
      (mul_nonneg (mul_nonneg (by norm_num) hCφ) hu.1.le))
  have ht : Tendsto (fun u : ℝ => (5*Cφ*u)*C) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
    have hu : Tendsto (fun u : ℝ => u) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero,zero_mul] using (hu.const_mul (5*Cφ)).mul_const C
  exact squeeze_zero_norm' hnorm ht

include c in
/-- The potentially singular real trace contributes no imaginary
boundary error from the almost-analytic density. -/
theorem quantumDensity_im_times_realTrace_tendsto {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {x₀ x₁ u₀ : ℝ} (hxx : x₀ ≤ x₁)
    (hx₀ : -(1/1000:ℝ) < x₀) (hx₁ : x₁ < (1/1000:ℝ)) (hu₀ : 0<u₀) :
    Tendsto (fun u : ℝ => ∫ x in Icc x₀ x₁,
      (averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+u*Complex.I)).im*
        (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).re)
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
  have ht := (Complex.continuous_im.tendsto (0:ℂ)).comp
    (D.quantumDensity_realTraceError_tendsto hs b c hl ha γ hγ hφ hc hxx hx₀ hx₁ hu₀)
  apply ht.congr'
  have hh : ∀ᶠ u : ℝ in 𝓝 (0:ℝ),u<primaryStripHeight n :=
    gt_mem_nhds (primaryStripHeight_pos n)
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := (0:ℝ))] with u hheight hu
  have hΦ : Continuous (fun x : ℝ =>
      averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+u*Complex.I)-(φ x:ℂ)) :=
    ((averagingDensityExtension_contDiff densityVerticalBump.contDiff hφ u₀).continuous.comp
      (Complex.continuous_ofReal.add continuous_const)).sub
        (Complex.continuous_ofReal.comp hφ.continuous)
  have hi : IntegrableOn (fun x : ℝ =>
      (averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+u*Complex.I)-(φ x:ℂ))*
        ((D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).re:ℂ))
      (Icc x₀ x₁) volume :=
    D.quantumRealTrace_density_product_integrable hs b c hl ha γ hγ hΦ hx₀ hx₁ hu hheight
  dsimp only [Function.comp_def]
  calc
    _ = ∫ x in Icc x₀ x₁,
        ((averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+u*Complex.I)-(φ x:ℂ))*
          ((D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).re:ℂ)).im :=
      (integral_im hi).symm
    _ = _ := by
      simp only [Complex.mul_im,Complex.sub_im,Complex.ofReal_im,Complex.ofReal_re,
        sub_zero,mul_zero,zero_add]

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## Density replacement for the complex quantum trace

Both proved component bounds are consumed. The error is estimated in
complex norm before taking its imaginary part. No boundary-count
identity or trace estimate is assumed.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
lemma quantumTrace_density_product_integrable {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {ψ : ℝ → ℂ} (hψ : Continuous ψ) {x₀ x₁ u : ℝ}
    (hx₀ : -(1/1000:ℝ) < x₀) (hx₁ : x₁ < (1/1000:ℝ))
    (hu : 0 < u) (hheight : u < primaryStripHeight n) :
    IntegrableOn (fun x : ℝ => ψ x *
      D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I))
      (Icc x₀ x₁) volume := by
  have hm : MapsTo (fun x : ℝ => (x:ℂ)+u*Complex.I)
      (Icc x₀ x₁) (primaryUpperStrip n) := by
    intro x hx
    exact ⟨⟨by simpa using abs_lt.mpr ⟨hx₀.trans_le hx.1,hx.2.trans_lt hx₁⟩,
      by simpa [abs_of_pos hu] using hheight⟩,by simpa using hu⟩
  have hQ : ContinuousOn (fun x : ℝ =>
      D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I))
      (Icc x₀ x₁) :=
    (D.quantumPrincipalLogTrace_upper_holomorphic hs b c hl ha γ hγ).continuousOn.comp
      (Complex.continuous_ofReal.add continuous_const).continuousOn hm
  exact (hψ.continuousOn.mul hQ).integrableOn_Icc

include c in
theorem quantumPrincipalLogTrace_norm_uniform_integral {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {x₀ x₁ : ℝ} (hxx : x₀ ≤ x₁)
    (hx₀ : -(1/1000:ℝ) < x₀) (hx₁ : x₁ < (1/1000:ℝ)) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ u : ℝ, 0 < u → u < δ →
      IntegrableOn (fun x : ℝ =>
        ‖D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)‖)
        (Icc x₀ x₁) volume ∧
      (∫ x in Icc x₀ x₁,
        ‖D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)‖) ≤ C := by
  obtain ⟨δr,Cr,hδr,hCr,hr⟩ :=
    D.quantumPrincipalLogTrace_re_uniform_integral hs b c hl ha γ hγ hxx hx₀ hx₁
  obtain ⟨δi,Ci,hδi,hCi,hi⟩ :=
    D.quantumPrincipalLogTrace_im_uniform_integral hs b c hl ha γ hγ hx₀ hx₁
  refine ⟨min (min δr δi) (primaryStripHeight n),Cr+Ci,
    lt_min (lt_min hδr hδi) (primaryStripHeight_pos n),add_pos hCr hCi,?_⟩
  intro u hu hδu
  have hur := hδu.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hui := hδu.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have huheight := hδu.trans_le (min_le_right _ _)
  have hQ := D.quantumTrace_density_product_integrable hs b c hl ha γ hγ
    (continuous_const (y := (1:ℂ))) hx₀ hx₁ hu huheight
  simp only [one_mul] at hQ
  refine ⟨hQ.norm,?_⟩
  have hle := integral_mono_ae hQ.norm ((hr u hu hur).1.add (hi u hu hui).1)
    (Eventually.of_forall (fun x => Complex.norm_le_abs_re_add_abs_im
      (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I))))
  simp only [Pi.add_apply] at hle
  rw [integral_add (hr u hu hur).1 (hi u hu hui).1] at hle
  exact hle.trans (add_le_add (hr u hu hur).2 (hi u hu hui).2)

include c in
/-- The almost-analytic density may be replaced by the real
density in the complex trace integral on every frozen slice. -/
theorem quantumDensity_complexTraceError_tendsto {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {x₀ x₁ u₀ : ℝ} (hxx : x₀ ≤ x₁)
    (hx₀ : -(1/1000:ℝ) < x₀) (hx₁ : x₁ < (1/1000:ℝ)) (hu₀ : 0 < u₀) :
    Tendsto (fun u : ℝ => ∫ x in Icc x₀ x₁,
      (averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+u*Complex.I)-
        (φ x:ℂ)) *
        D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I))
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) := by
  obtain ⟨δ,C,hδ,hC,hint⟩ :=
    D.quantumPrincipalLogTrace_norm_uniform_integral hs b c hl ha γ hγ hxx hx₀ hx₁
  obtain ⟨Cφ,hCφ,hφbound⟩ := density_derivatives_bounded hφ hc
  let Q (u x : ℝ) := D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a
    ((x:ℂ)+u*Complex.I)
  let F (u x : ℝ) := (averagingDensityExtension densityVerticalBump φ u₀
    ((x:ℂ)+u*Complex.I)-(φ x:ℂ)) * Q u x
  have hψ (u : ℝ) : Continuous (fun x : ℝ =>
      averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+u*Complex.I)-(φ x:ℂ)) :=
    ((averagingDensityExtension_contDiff densityVerticalBump.contDiff hφ u₀).continuous.comp
      (Complex.continuous_ofReal.add continuous_const)).sub
        (Complex.continuous_ofReal.comp hφ.continuous)
  have hsmall : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),
      0 < u ∧ u < δ ∧ u ≤ 1 ∧ u ≤ u₀/2 ∧ u < primaryStripHeight n := by
    have hd : ∀ᶠ u : ℝ in 𝓝 (0:ℝ), u < δ := gt_mem_nhds hδ
    have h1 : ∀ᶠ u : ℝ in 𝓝 (0:ℝ), u < 1 := gt_mem_nhds (by norm_num)
    have h2 : ∀ᶠ u : ℝ in 𝓝 (0:ℝ), u < u₀/2 := gt_mem_nhds (by positivity)
    have hh : ∀ᶠ u : ℝ in 𝓝 (0:ℝ), u < primaryStripHeight n :=
      gt_mem_nhds (primaryStripHeight_pos n)
    filter_upwards [hd.filter_mono nhdsWithin_le_nhds,
      h1.filter_mono nhdsWithin_le_nhds,h2.filter_mono nhdsWithin_le_nhds,
      hh.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := (0:ℝ))] with u hd h1 h2 hh hu
    exact ⟨hu,hd,h1.le,h2.le,hh⟩
  have hnorm : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),
      ‖∫ x in Icc x₀ x₁,F u x‖ ≤ (5*Cφ*u)*C := by
    filter_upwards [hsmall] with u hu
    have hFi : IntegrableOn (F u) (Icc x₀ x₁) volume :=
      D.quantumTrace_density_product_integrable hs b c hl ha γ hγ
        (hψ u) hx₀ hx₁ hu.1 hu.2.2.2.2
    have hi := (hint u hu.1 hu.2.1).1
    have hg : IntegrableOn (fun x : ℝ => (5*Cφ*u)*‖Q u x‖)
        (Icc x₀ x₁) volume := hi.const_mul (5*Cφ*u)
    have hb (x : ℝ) : ‖F u x‖ ≤ (5*Cφ*u)*‖Q u x‖ := by
      have hd := averagingDensityExtension_sub_real_norm_le hCφ
        (fun k hk => hφbound k (by omega)) hu₀ hu.1.le hu.2.2.1 hu.2.2.2.1 x
      dsimp only [F]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    have hle : ‖∫ x in Icc x₀ x₁,F u x‖ ≤
        ∫ x in Icc x₀ x₁,(5*Cφ*u)*‖Q u x‖ :=
      (norm_integral_le_integral_norm _).trans
        (integral_mono_ae hFi.norm hg (Eventually.of_forall hb))
    rw [integral_const_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (hint u hu.1 hu.2.1).2
      (mul_nonneg (mul_nonneg (by norm_num) hCφ) hu.1.le))
  have ht : Tendsto (fun u : ℝ => (5*Cφ*u)*C) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
    have hu : Tendsto (fun u : ℝ => u) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero,zero_mul] using (hu.const_mul (5*Cφ)).mul_const C
  exact squeeze_zero_norm' hnorm ht

include c in
theorem quantumDensity_im_complexTraceError_tendsto {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {x₀ x₁ u₀ : ℝ} (hxx : x₀ ≤ x₁)
    (hx₀ : -(1/1000:ℝ) < x₀) (hx₁ : x₁ < (1/1000:ℝ)) (hu₀ : 0 < u₀) :
    Tendsto (fun u : ℝ => (∫ x in Icc x₀ x₁,
      (averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+u*Complex.I)-
        (φ x:ℂ)) *
        D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).im)
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
  simpa only [Complex.zero_im,Function.comp_def] using
    (Complex.continuous_im.tendsto (0:ℂ)).comp
      (D.quantumDensity_complexTraceError_tendsto hs b c hl ha γ hγ hφ hc
        hxx hx₀ hx₁ hu₀)

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## The quantum count in the density boundary integral

The original trace, the inclusive count and the literal
order-five density extension are retained throughout. Integrability
of the count is proved from its genuine boundary limit.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
set_option maxHeartbeats 1600000 in
theorem quantumPrincipalLogTrace_im_averaged_count_tendsto {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {φ : ℝ → ℝ} (hφ : Continuous φ) {x₀ x₁ : ℝ}
    (hx₀ : -(1/1000:ℝ) < x₀) (hx₁ : x₁ < (1/1000:ℝ)) :
    IntegrableOn (fun x : ℝ => φ x*(Real.pi*
      (compactInclusiveCount (D.correctedCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ)))
      (Icc x₀ x₁) volume ∧
    Tendsto (fun u : ℝ => ∫ x in Icc x₀ x₁,φ x*
      (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).im)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x in Icc x₀ x₁,φ x*(Real.pi*
        (compactInclusiveCount (D.correctedCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ)))) := by
  let μ := volume.restrict (Icc x₀ x₁)
  let L : Filter ℝ := 𝓝[>] (0:ℝ)
  let F (u x : ℝ) := φ x*
    (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).im
  let f (x : ℝ) := φ x*(Real.pi*
    (compactInclusiveCount (D.correctedCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ))
  obtain ⟨δ,C,hδ,hC,hb⟩ :=
    D.quantumPrincipalLogTrace_im_uniform_bound hs b c hl ha γ hγ hx₀ hx₁
  let bound (x : ℝ) := |φ x| * C
  have hint : Integrable bound μ := hφ.abs.continuousOn.integrableOn_Icc.mul_const C
  have hsmall : ∀ᶠ u : ℝ in L,0 < u ∧ u < δ ∧ u < primaryStripHeight n := by
    have h1 : ∀ᶠ u : ℝ in 𝓝 (0:ℝ),u < δ := gt_mem_nhds hδ
    have h2 : ∀ᶠ u : ℝ in 𝓝 (0:ℝ),u < primaryStripHeight n :=
      gt_mem_nhds (primaryStripHeight_pos n)
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds,h2.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := (0:ℝ))] with u h1 h2 hu
    exact ⟨hu,h1,h2⟩
  have hFi (u : ℝ) (hu : 0 < u) (hh : u < primaryStripHeight n) : Integrable (F u) μ := by
    have h := (D.quantumTrace_density_product_integrable hs b c hl ha γ hγ
      (Complex.continuous_ofReal.comp hφ) hx₀ hx₁ hu hh).im
    simpa only [F,Function.comp_def,RCLike.im_eq_complex_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero] using! h
  have hmeas : ∀ᶠ u : ℝ in L,AEStronglyMeasurable (F u) μ := by
    filter_upwards [hsmall] with u hu
    exact (hFi u hu.1 hu.2.2).aestronglyMeasurable
  have hbound : ∀ᶠ u : ℝ in L,∀ᵐ x : ℝ ∂μ,‖F u x‖ ≤ bound x := by
    filter_upwards [hsmall] with u hu
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    dsimp only [F,bound]
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb x hx u hu.1 hu.2.1) (abs_nonneg _)
  have hlim : ∀ᵐ x : ℝ ∂μ,Tendsto (fun u => F u x) L (𝓝 (f x)) := by
    filter_upwards [(D.quantumPrincipalLogTrace_im_ae_count_limit hs b c
      hl ha γ hγ hx₀ hx₁).filter_mono ae_restrict_le,
      ae_restrict_mem measurableSet_Icc] with x hx hxt
    exact (hx hxt).const_mul (φ x)
  -- Only the auxiliary approximants used to prove measurability are
  -- cut off outside the approach interval; the limiting count is f.
  let Fm (u x : ℝ) := if 0 < u ∧ u < primaryStripHeight n then F u x else 0
  have hFm (u : ℝ) : AEStronglyMeasurable (Fm u) μ := by
    by_cases hu : 0 < u ∧ u < primaryStripHeight n
    · simpa only [Fm,ite_eq_left hu] using (hFi u hu.1 hu.2).aestronglyMeasurable
    · simp only [Fm,ite_eq_right hu]
      exact aestronglyMeasurable_const
  have hflim : ∀ᵐ x : ℝ ∂μ,Tendsto (fun u => Fm u x) L (𝓝 (f x)) := by
    filter_upwards [hlim] with x hx
    apply hx.congr'
    filter_upwards [hsmall] with u hu
    change F u x=(if 0 < u ∧ u < primaryStripHeight n then F u x else 0)
    rw [ite_eq_left ⟨hu.1,hu.2.2⟩]
  have hfmeas : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_tendsto_ae L hFm hflim
  have hfb : ∀ᵐ x : ℝ ∂μ,‖f x‖ ≤ bound x := by
    filter_upwards [hlim,ae_restrict_mem measurableSet_Icc] with x hx hxt
    apply le_of_tendsto hx.norm
    filter_upwards [hsmall] with u hu
    dsimp only [F,bound]
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb x hxt u hu.1 hu.2.1) (abs_nonneg _)
  exact ⟨hint.mono' hfmeas hfb,
    tendsto_integral_filter_of_dominated_convergence bound hmeas hbound hint hlim⟩

include c in
lemma quantumPrincipalLogTrace_real_density_im {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {φ : ℝ → ℝ} (hφ : Continuous φ) {x₀ x₁ u : ℝ}
    (hx₀ : -(1/1000:ℝ) < x₀) (hx₁ : x₁ < (1/1000:ℝ))
    (hu : 0 < u) (hh : u < primaryStripHeight n) :
    (∫ x in Icc x₀ x₁,(φ x:ℂ)*
      D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).im=
      ∫ x in Icc x₀ x₁,φ x*
        (D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).im := by
  have hi := D.quantumTrace_density_product_integrable hs b c hl ha γ hγ
    (Complex.continuous_ofReal.comp hφ) hx₀ hx₁ hu hh
  dsimp only [Function.comp_def] at hi
  have him : (∫ x in Icc x₀ x₁,(φ x:ℂ)*
      D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).im=
      ∫ x in Icc x₀ x₁,((φ x:ℂ)*
        D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).im := by
    simpa only [RCLike.im_eq_complex_im] using (integral_im hi).symm
  rw [him]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]

include c in
set_option maxHeartbeats 1600000 in
/-- The original quantum trace with the almost analytic density
has the full inclusive compression count as its imaginary boundary. -/
theorem quantumPrincipalLogTrace_almostAnalytic_im_count_tendsto {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {x₀ x₁ u₀ : ℝ} (hxx : x₀ ≤ x₁)
    (hx₀ : -(1/1000:ℝ) < x₀) (hx₁ : x₁ < (1/1000:ℝ)) (hu₀ : 0 < u₀) :
    Tendsto (fun u : ℝ => (∫ x in Icc x₀ x₁,
      averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+u*Complex.I)*
        D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).im)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x in Icc x₀ x₁,φ x*(Real.pi*
        (compactInclusiveCount (D.correctedCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ)))) := by
  have he := D.quantumDensity_im_complexTraceError_tendsto hs b c
    hl ha γ hγ hφ hc hxx hx₀ hx₁ hu₀
  have hr := (D.quantumPrincipalLogTrace_im_averaged_count_tendsto hs b c
    hl ha γ hγ hφ.continuous hx₀ hx₁).2
  have ht := he.add hr
  simp only [zero_add] at ht
  apply ht.congr'
  have hsmall : ∀ᶠ u : ℝ in 𝓝 (0:ℝ),u < primaryStripHeight n :=
    gt_mem_nhds (primaryStripHeight_pos n)
  filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := (0:ℝ))] with u hh hu
  let Φ (x : ℝ) := averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+u*Complex.I)
  let Q (x : ℝ) := D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)
  have hΦ : Continuous Φ :=
    (averagingDensityExtension_contDiff densityVerticalBump.contDiff hφ u₀).continuous.comp
      (Complex.continuous_ofReal.add continuous_const)
  have hAi := D.quantumTrace_density_product_integrable hs b c hl ha γ hγ
    hΦ hx₀ hx₁ hu hh
  have hRi := D.quantumTrace_density_product_integrable hs b c hl ha γ hγ
    (Complex.continuous_ofReal.comp hφ.continuous) hx₀ hx₁ hu hh
  have hsub : (∫ x in Icc x₀ x₁,(Φ x-(φ x:ℂ))*Q x)=
      (∫ x in Icc x₀ x₁,Φ x*Q x)-(∫ x in Icc x₀ x₁,(φ x:ℂ)*Q x) := by
    simp_rw [sub_mul]
    exact integral_sub hAi hRi
  have him := D.quantumPrincipalLogTrace_real_density_im hs b c
    hl ha γ hγ hφ.continuous hx₀ hx₁ hu hh
  change (∫ x in Icc x₀ x₁,(Φ x-(φ x:ℂ))*Q x).im+
    (∫ x in Icc x₀ x₁,φ x*(Q x).im)=(∫ x in Icc x₀ x₁,Φ x*Q x).im
  rw [hsub,Complex.sub_im,← him]
  ring

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## The original relative trace has the count boundary

The two original logarithmic terms are integrated only after their
integrability has been proved. The classical threshold equality is
removed by the existing Fubini theorem, and the resulting formula
uses the inclusive convention on both sides.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
set_option backward.isDefEq.respectTransparency false
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)

lemma classicalCount_density_integrable {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (γ : ℝ)
    {φ : ℝ → ℝ} (hφ : Continuous φ) {x₀ x₁ : ℝ}
    (hx₀ : -(1/1000:ℝ) < x₀) (hx₁ : x₁ < (1/1000:ℝ)) :
    IntegrableOn (fun x : ℝ => φ x*(∫ ξ,
      if a < (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re then Real.pi else 0
        ∂angularFrequencyMeasure d)) (Icc x₀ x₁) volume := by
  have hi := (D.classicalImaginaryDensity_integrable hl ha γ hφ hx₀ hx₁
    (by simpa using primaryStripHeight_pos n :
      |(0:ℝ)| < primaryStripHeight n)).integral_prod_left
  simpa only [Complex.ofReal_zero,zero_mul,add_zero,
    D.correctedClassicalLog_im_real ha,integral_const_mul] using! hi

lemma classicalCount_strict_eq_inclusive_ae {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {x₀ x₁ : ℝ} (hx₀ : -(1/1000:ℝ) < x₀) (hx₁ : x₁ < (1/1000:ℝ)) :
    ∀ᵐ x : ℝ ∂volume.restrict (Icc x₀ x₁),
      (∫ ξ,if a < (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re then Real.pi else 0
        ∂angularFrequencyMeasure d)=
      Real.pi*(∫ ξ,if a ≤ (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re then (1:ℝ) else 0
        ∂angularFrequencyMeasure d) := by
  filter_upwards [(D.correctedRaw_threshold_ae_ae hl ha γ hγ).filter_mono ae_restrict_le,
    ae_restrict_mem measurableSet_Icc] with x hx hxt
  have hxs : |x| < 1/1000 := abs_lt.mpr ⟨hx₀.trans_le hxt.1,hxt.2.trans_lt hx₁⟩
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hx] with ξ hξ
  have hi : a < (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re ↔
      a ≤ (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re :=
    ⟨fun h => h.le,fun h => lt_of_le_of_ne h (Ne.symm (hξ hxs))⟩
  simp only [hi]
  split_ifs <;> simp

variable {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
set_option maxHeartbeats 1600000 in
/-- This is the corrected relative logarithmic trace, with both
original terms and the density extension. -/
theorem correctedPrincipalLogTrace_almostAnalytic_boundary_tendsto {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {x₀ x₁ u₀ : ℝ} (hxx : x₀ ≤ x₁)
    (hx₀ : -(1/1000:ℝ) < x₀) (hx₁ : x₁ < (1/1000:ℝ)) (hu₀ : 0 < u₀) :
    Tendsto (fun u : ℝ => (∫ x in Icc x₀ x₁,
      averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+u*Complex.I)*
        D.correctedPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).im)
      (𝓝[>] (0:ℝ))
      (𝓝 ((∫ x in Icc x₀ x₁,φ x*(Real.pi*
        (compactInclusiveCount (D.correctedCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ)))-
        realVolume Ω*(∫ x in Icc x₀ x₁,φ x*(∫ ξ,
          if a < (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re then Real.pi else 0
            ∂angularFrequencyMeasure d)))) := by
  have hQ := D.quantumPrincipalLogTrace_almostAnalytic_im_count_tendsto
    hs b c hl ha γ hγ hφ hc hxx hx₀ hx₁ hu₀
  have hC := (D.correctedClassicalLog_almostAnalytic_im_tendsto
    hl ha γ hγ hφ hc hx₀ hx₁ hu₀).const_mul (realVolume Ω)
  apply (hQ.sub hC).congr'
  have hsmall : ∀ᶠ u : ℝ in 𝓝 (0:ℝ),u < primaryStripHeight n :=
    gt_mem_nhds (primaryStripHeight_pos n)
  filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := (0:ℝ))] with u hh hu
  let Φ (x : ℝ) := averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+u*Complex.I)
  let Q (x : ℝ) := D.quantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)
  let C (x : ℝ) := (realVolume Ω:ℂ)*(∫ ξ,
    D.correctedClassicalLogRaw l (γ:ℂ) a ((x:ℂ)+u*Complex.I) ξ ∂angularFrequencyMeasure d)
  have hΦ : Continuous Φ :=
    (averagingDensityExtension_contDiff densityVerticalBump.contDiff hφ u₀).continuous.comp
      (Complex.continuous_ofReal.add continuous_const)
  have hiQ : IntegrableOn (fun x => Φ x*Q x) (Icc x₀ x₁) volume :=
    D.quantumTrace_density_product_integrable hs b c hl ha γ hγ hΦ hx₀ hx₁ hu hh
  have hiC : IntegrableOn (fun x => Φ x*C x) (Icc x₀ x₁) volume := by
    have hi := (D.correctedClassicalLog_density_integral hl ha γ hγ hΦ hx₀ hx₁ hu hh).1
    simpa only [C,mul_left_comm] using! hi.const_mul (realVolume Ω:ℂ)
  have he : (∫ x in Icc x₀ x₁,Φ x*
      D.correctedPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I))=
      (∫ x in Icc x₀ x₁,Φ x*Q x)-(∫ x in Icc x₀ x₁,Φ x*C x) := by
    rw [← integral_sub hiQ hiC]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    have hz : (x:ℂ)+u*Complex.I ∈ primaryStrip n :=
      ⟨by simpa using abs_lt.mpr ⟨hx₀.trans_le hx.1,hx.2.trans_lt hx₁⟩,
        by simpa [abs_of_pos hu] using hh⟩
    have him : 0 < ((x:ℂ)+u*Complex.I).im := by simpa using hu
    have hdisk : ‖(γ:ℂ)-(γ:ℂ)‖ ≤ D.gammaDiskRadius ((x:ℂ)+u*Complex.I) :=
      by simpa using (D.gammaDiskRadius_pos him).le
    have htr := (D.correctedPrincipalLogTrace_eq_quantum_sub_classical
      hs b c hl ha γ hγ hz him hdisk).2
    change D.correctedPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)=Q x-C x at htr
    dsimp only []
    rw [htr,mul_sub]
  have heC : (∫ x in Icc x₀ x₁,Φ x*C x)=
      (realVolume Ω:ℂ)*(∫ x in Icc x₀ x₁,Φ x*(∫ ξ,
        D.correctedClassicalLogRaw l (γ:ℂ) a ((x:ℂ)+u*Complex.I) ξ
          ∂angularFrequencyMeasure d)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by dsimp only [C]; ring)
  change (∫ x in Icc x₀ x₁,Φ x*Q x).im-
    realVolume Ω*(∫ x in Icc x₀ x₁,Φ x*(∫ ξ,
      D.correctedClassicalLogRaw l (γ:ℂ) a ((x:ℂ)+u*Complex.I) ξ
        ∂angularFrequencyMeasure d)).im=_
  rw [he,heC,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero]

include c in
set_option maxHeartbeats 1600000 in
/-- Both quantum and free counts are inclusive in this formula. The
complete actual compact spectral multiplicity count is displayed,
without a count estimate or an endpoint assumption as a premise. -/
theorem correctedPrincipalLogTrace_inclusive_relative_count_tendsto {l a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (γ : ℝ) (hγ : |γ| * (1+4/l) ≤ 1/2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {x₀ x₁ u₀ : ℝ} (hxx : x₀ ≤ x₁)
    (hx₀ : -(1/1000:ℝ) < x₀) (hx₁ : x₁ < (1/1000:ℝ)) (hu₀ : 0 < u₀) :
    IntegrableOn (fun x : ℝ => φ x*
      ((compactInclusiveCount (D.correctedCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ)-
        realVolume Ω*(∫ ξ,
          if a ≤ (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re then (1:ℝ) else 0
            ∂angularFrequencyMeasure d))) (Icc x₀ x₁) volume ∧
    Tendsto (fun u : ℝ => (∫ x in Icc x₀ x₁,
      averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+u*Complex.I)*
        D.correctedPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).im)
      (𝓝[>] (0:ℝ))
      (𝓝 (Real.pi*(∫ x in Icc x₀ x₁,φ x*
        ((compactInclusiveCount (D.correctedCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ)-
          realVolume Ω*(∫ ξ,
            if a ≤ (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re then (1:ℝ) else 0
              ∂angularFrequencyMeasure d))))) := by
  let N (x : ℝ) := (compactInclusiveCount (D.correctedCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ)
  let C (x : ℝ) := ∫ ξ,if a < (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re
    then Real.pi else 0 ∂angularFrequencyMeasure d
  let F (x : ℝ) := ∫ ξ,if a ≤ (D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re
    then (1:ℝ) else 0 ∂angularFrequencyMeasure d
  have hN := (D.quantumPrincipalLogTrace_im_averaged_count_tendsto hs b c
    hl ha γ hγ hφ.continuous hx₀ hx₁).1
  have hC := (D.classicalCount_density_integrable hl ha γ hφ.continuous hx₀ hx₁).const_mul
    (realVolume Ω)
  have hi : IntegrableOn (fun x => φ x*(Real.pi*N x)-realVolume Ω*(φ x*C x))
      (Icc x₀ x₁) volume := hN.sub hC
  have he : (fun x => φ x*(Real.pi*N x)-realVolume Ω*(φ x*C x))
      =ᵐ[volume.restrict (Icc x₀ x₁)]
      (fun x => Real.pi*(φ x*(N x-realVolume Ω*F x))) := by
    filter_upwards [D.classicalCount_strict_eq_inclusive_ae hl ha γ hγ hx₀ hx₁] with x hx
    change C x=Real.pi*F x at hx
    rw [hx]
    ring
  have hir : IntegrableOn (fun x => Real.pi*(φ x*(N x-realVolume Ω*F x)))
      (Icc x₀ x₁) volume := hi.congr he
  have hiR : IntegrableOn (fun x => φ x*(N x-realVolume Ω*F x))
      (Icc x₀ x₁) volume := by
    simpa only [← mul_assoc,inv_mul_cancel₀ Real.pi_ne_zero,one_mul] using!
      hir.const_mul Real.pi⁻¹
  have hv : (∫ x in Icc x₀ x₁,φ x*(Real.pi*N x))-
      realVolume Ω*(∫ x in Icc x₀ x₁,φ x*C x)=
      Real.pi*(∫ x in Icc x₀ x₁,φ x*(N x-realVolume Ω*F x)) := by
    rw [← integral_const_mul,← integral_sub hN hC,integral_congr_ae he,integral_const_mul]
  have ht := D.correctedPrincipalLogTrace_almostAnalytic_boundary_tendsto hs b c
    hl ha γ hγ hφ hc hxx hx₀ hx₁ hu₀
  change Tendsto _ _ (𝓝 ((∫ x in Icc x₀ x₁,φ x*(Real.pi*N x))-
    realVolume Ω*(∫ x in Icc x₀ x₁,φ x*C x))) at ht
  rw [hv] at ht
  exact ⟨hiR,ht⟩

end PrimaryProfileData
end HighDimPolya

end
end

/-! ## The original vector relative logarithm has the inclusive count boundary

The original full matrix compression count is retained. The classical
term uses the original rank-one eigenvalue and the exact Fourier measure.
Both thresholds are inclusive in the final identity.
-/
@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace PrimaryProfileData
variable {d K n : ℕ} (D : PrimaryProfileData d K n)
  {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
  [IsFiniteMeasure (volume.restrict Ω)]
  {ι κ : Type*} [Countable ι] [Countable κ]
  (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
  (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))

include c in
theorem correctedMatrixPrincipalLogTrace_almostAnalytic_boundary_tendsto {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {x₀ x₁ u₀ : ℝ} (hxx : x₀≤x₁)
    (hx₀ : -(1/1000:ℝ)<x₀) (hx₁ : x₁<(1/1000:ℝ)) (hu₀ : 0<u₀) :
    Tendsto (fun u : ℝ => (∫ x in Icc x₀ x₁,
      averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+u*Complex.I)*
        D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).im)
      (𝓝[>] (0:ℝ))
      (𝓝 ((∫ x in Icc x₀ x₁,φ x*(Real.pi*(compactInclusiveCount
        (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ)))-
        realVolume Ω*(∫ x in Icc x₀ x₁,φ x*(∫ ξ,
          if a<(D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re then Real.pi else 0
            ∂angularFrequencyMeasure d)))) := by
  have hQ := D.matrixQuantumPrincipalLogTrace_almostAnalytic_im_count_tendsto hs b c hl ha γ hγ
    hφ hc hxx hx₀ hx₁ hu₀
  have hC := (D.correctedClassicalLog_almostAnalytic_im_tendsto hl ha γ hγ hφ hc hx₀ hx₁ hu₀).const_mul
    (realVolume Ω)
  apply (hQ.sub hC).congr'
  have hh : ∀ᶠ u : ℝ in 𝓝 (0:ℝ),u<primaryStripHeight n :=
    gt_mem_nhds (primaryStripHeight_pos n)
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := (0:ℝ))] with u hh hu
  let Φ (x : ℝ) := averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+u*Complex.I)
  let Q (x : ℝ) := D.matrixQuantumPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)
  let C (x : ℝ) := (realVolume Ω:ℂ)*(∫ ξ,
    D.correctedClassicalLogRaw l (γ:ℂ) a ((x:ℂ)+u*Complex.I) ξ ∂angularFrequencyMeasure d)
  have hΦ : Continuous Φ :=
    (averagingDensityExtension_contDiff densityVerticalBump.contDiff hφ u₀).continuous.comp
      (Complex.continuous_ofReal.add continuous_const)
  have hiQ : IntegrableOn (fun x => Φ x*Q x) (Icc x₀ x₁) volume :=
    D.matrixQuantumTrace_density_product_integrable hs b c hl ha γ hγ hΦ hx₀ hx₁ hu hh
  have hiC : IntegrableOn (fun x => Φ x*C x) (Icc x₀ x₁) volume := by
    have hi := (D.correctedClassicalLog_density_integral hl ha γ hγ hΦ hx₀ hx₁ hu hh).1
    simpa only [C,mul_left_comm] using! hi.const_mul (realVolume Ω:ℂ)
  have he : (∫ x in Icc x₀ x₁,Φ x*
      D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I))=
      (∫ x in Icc x₀ x₁,Φ x*Q x)-(∫ x in Icc x₀ x₁,Φ x*C x) := by
    rw [← integral_sub hiQ hiC]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    have hz : (x:ℂ)+u*Complex.I∈primaryStrip n :=
      ⟨by simpa using abs_lt.mpr ⟨hx₀.trans_le hx.1,hx.2.trans_lt hx₁⟩,
        by simpa [abs_of_pos hu] using hh⟩
    have him : 0<((x:ℂ)+u*Complex.I).im := by simpa using hu
    have hdisk : ‖(γ:ℂ)-(γ:ℂ)‖≤D.gammaDiskRadius ((x:ℂ)+u*Complex.I) :=
      by simpa using (D.gammaDiskRadius_pos him).le
    have htr := (D.correctedMatrixPrincipalLogTrace_eq_quantum_sub_classical hs b c hl ha γ hγ
      hz him hdisk).2
    change D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)=Q x-C x at htr
    dsimp only []
    rw [htr,mul_sub]
  have heC : (∫ x in Icc x₀ x₁,Φ x*C x)=
      (realVolume Ω:ℂ)*(∫ x in Icc x₀ x₁,Φ x*(∫ ξ,
        D.correctedClassicalLogRaw l (γ:ℂ) a ((x:ℂ)+u*Complex.I) ξ ∂angularFrequencyMeasure d)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by dsimp only [C]; ring)
  change (∫ x in Icc x₀ x₁,Φ x*Q x).im-
    realVolume Ω*(∫ x in Icc x₀ x₁,Φ x*(∫ ξ,
      D.correctedClassicalLogRaw l (γ:ℂ) a ((x:ℂ)+u*Complex.I) ξ ∂angularFrequencyMeasure d)).im=_
  rw [he,heC,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]

include c in
theorem correctedMatrixPrincipalLogTrace_inclusive_relative_count_tendsto {l a : ℝ}
    (hl : 0<l) (ha : 0<a) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {x₀ x₁ u₀ : ℝ} (hxx : x₀≤x₁)
    (hx₀ : -(1/1000:ℝ)<x₀) (hx₁ : x₁<(1/1000:ℝ)) (hu₀ : 0<u₀) :
    IntegrableOn (fun x : ℝ => φ x*
      ((compactInclusiveCount (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ)-
        realVolume Ω*(∫ ξ,
          if a≤(D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re then (1:ℝ) else 0
            ∂angularFrequencyMeasure d))) (Icc x₀ x₁) volume ∧
    Tendsto (fun u : ℝ => (∫ x in Icc x₀ x₁,
      averagingDensityExtension densityVerticalBump φ u₀ ((x:ℂ)+u*Complex.I)*
        D.correctedMatrixPrincipalLogTrace hs b hl (γ:ℂ) a ((x:ℂ)+u*Complex.I)).im)
      (𝓝[>] (0:ℝ))
      (𝓝 (Real.pi*(∫ x in Icc x₀ x₁,φ x*
        ((compactInclusiveCount (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ)-
          realVolume Ω*(∫ ξ,
            if a≤(D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re then (1:ℝ) else 0
              ∂angularFrequencyMeasure d))))) := by
  let N (x : ℝ) := (compactInclusiveCount (D.correctedMatrixCompression hs hl (γ:ℂ) (x:ℂ)) a:ℝ)
  let C (x : ℝ) := ∫ ξ,if a<(D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re
    then Real.pi else 0 ∂angularFrequencyMeasure d
  let F (x : ℝ) := ∫ ξ,if a≤(D.correctedRaw l (γ:ℂ) (x:ℂ) ξ).re
    then (1:ℝ) else 0 ∂angularFrequencyMeasure d
  have hN := (D.matrixQuantumPrincipalLogTrace_im_averaged_count_tendsto hs b c hl ha γ hγ
    hφ.continuous hx₀ hx₁).1
  have hC := (D.classicalCount_density_integrable hl ha γ hφ.continuous hx₀ hx₁).const_mul
    (realVolume Ω)
  have hi : IntegrableOn (fun x => φ x*(Real.pi*N x)-realVolume Ω*(φ x*C x))
      (Icc x₀ x₁) volume := hN.sub hC
  have he : (fun x => φ x*(Real.pi*N x)-realVolume Ω*(φ x*C x))
      =ᵐ[volume.restrict (Icc x₀ x₁)] (fun x => Real.pi*(φ x*(N x-realVolume Ω*F x))) := by
    filter_upwards [D.classicalCount_strict_eq_inclusive_ae hl ha γ hγ hx₀ hx₁] with x hx
    change C x=Real.pi*F x at hx
    rw [hx]
    ring
  have hir : IntegrableOn (fun x => Real.pi*(φ x*(N x-realVolume Ω*F x))) (Icc x₀ x₁) volume :=
    hi.congr he
  have hiR : IntegrableOn (fun x => φ x*(N x-realVolume Ω*F x)) (Icc x₀ x₁) volume := by
    simpa only [← mul_assoc,inv_mul_cancel₀ Real.pi_ne_zero,one_mul] using! hir.const_mul Real.pi⁻¹
  have hv : (∫ x in Icc x₀ x₁,φ x*(Real.pi*N x))-realVolume Ω*(∫ x in Icc x₀ x₁,φ x*C x)=
      Real.pi*(∫ x in Icc x₀ x₁,φ x*(N x-realVolume Ω*F x)) := by
    rw [← integral_const_mul,← integral_sub hN hC,integral_congr_ae he,integral_const_mul]
  have ht := D.correctedMatrixPrincipalLogTrace_almostAnalytic_boundary_tendsto hs b c hl ha γ hγ
    hφ hc hxx hx₀ hx₁ hu₀
  change Tendsto _ _ (𝓝 ((∫ x in Icc x₀ x₁,φ x*(Real.pi*N x))-
    realVolume Ω*(∫ x in Icc x₀ x₁,φ x*C x))) at ht
  rw [hv] at ht
  exact ⟨hiR,ht⟩

end PrimaryProfileData
end HighDimPolya

end
end
