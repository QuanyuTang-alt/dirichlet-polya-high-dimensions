/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Moments.Layers
public import HighDimPolya.Quantitative.SmoothTent
import Mathlib.Tactic

/-! # A convex trace estimate from two supporting lines

All measures here are the squared Fourier densities of actual vectors.
Orthogonality allows the derivative term to be estimated by its
off-diagonal part before summing over the compressed eigenbasis.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory ContinuousLinearMap Set
open scoped InnerProductSpace ENNReal ComplexConjugate
set_option maxHeartbeats 1000000

variable {d : ℕ} {Ω : Set (Ambient d)}

/-- Spectral measure of the full Fourier multiplier at a single domain vector. -/
def spectralMeasure (hs : MeasurableSet Ω) (u : ComplexDomainL2 Ω) : Measure (Ambient d) :=
  (angularFrequencyMeasure d).withDensity (fun ξ => ENNReal.ofReal
    (‖domainFourierIsometry hs u ξ‖^2))

theorem spectralMeasure_probability (hs : MeasurableSet Ω) {u : ComplexDomainL2 Ω}
    (hu : ‖u‖ = 1) : IsProbabilityMeasure (spectralMeasure hs u) := by
  constructor
  rw [spectralMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_sq_norm_L2,LinearIsometry.norm_map,hu,one_pow,ENNReal.ofReal_one]

theorem integral_spectralMeasure (hs : MeasurableSet Ω) (u : ComplexDomainL2 Ω)
    (g : Ambient d → ℝ) :
    (∫ ξ, g ξ ∂spectralMeasure hs u) =
      ∫ ξ, g ξ * ‖domainFourierIsometry hs u ξ‖^2 ∂angularFrequencyMeasure d := by
  rw [spectralMeasure,integral_withDensity_eq_integral_toReal_smul]
  · simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,mul_comm]
  · exact ((Lp.stronglyMeasurable _).norm.measurable.pow_const 2).ennreal_ofReal
  · exact Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)

theorem spectralMeasure_mixed (hs : MeasurableSet Ω) (u : ComplexDomainL2 Ω)
    {f g : Ambient d → ℝ} {v w : Lp ℂ 2 (angularFrequencyMeasure d)}
    (hv : ∀ᵐ ξ ∂angularFrequencyMeasure d, v ξ = (f ξ : ℂ) * domainFourierIsometry hs u ξ)
    (hw : ∀ᵐ ξ ∂angularFrequencyMeasure d, w ξ = (g ξ : ℂ) * domainFourierIsometry hs u ξ) :
    (∫ ξ, f ξ * g ξ ∂spectralMeasure hs u) = Complex.re ⟪v,w⟫_ℂ := by
  rw [integral_spectralMeasure,L2.inner_def]
  change _ = RCLike.re (∫ ξ, ⟪v ξ,w ξ⟫_ℂ ∂angularFrequencyMeasure d)
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) v w)]
  apply integral_congr_ae
  filter_upwards [hv,hw] with ξ hv' hw'
  rw [hv',hw',← smul_eq_mul (f ξ : ℂ),← smul_eq_mul (g ξ : ℂ),inner_smul_left,inner_smul_right,
    inner_self_eq_norm_sq_to_K]
  simp [mul_assoc,← Complex.ofReal_pow]

variable {G D : Lp ℂ ⊤ (angularFrequencyMeasure d)} {g : Ambient d → ℝ}
  {u : ComplexDomainL2 Ω} {x : ℝ}

theorem spectralMeasure_mean (hs : MeasurableSet Ω)
    (hG : (G : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (g ξ : ℂ))
    (hu : ‖u‖ = 1) (he : domainMultiplierCompression hs G u = (x : ℂ) • u) :
    (∫ ξ, g ξ ∂spectralMeasure hs u) = x := by
  have hv : ∀ᵐ ξ ∂angularFrequencyMeasure d, boundedMultiplier _ G (domainFourierIsometry hs u) ξ =
      (g ξ : ℂ) * domainFourierIsometry hs u ξ := by
    filter_upwards [boundedMultiplier_coeFn _ G (domainFourierIsometry hs u),hG] with ξ h h'
    rw [h,h']
  have hw : ∀ᵐ ξ ∂angularFrequencyMeasure d, domainFourierIsometry hs u ξ =
      ((1:ℝ) : ℂ) * domainFourierIsometry hs u ξ := by simp
  have h := spectralMeasure_mixed hs u (f := g) (g := fun _ => 1) hv hw
  simp only [mul_one] at h
  rw [h]
  change Complex.re ⟪boundedMultiplier _ G (domainFourierIsometry hs u),
    (domainFourierIsometry hs).toContinuousLinearMap u⟫_ℂ = x
  rw [← adjoint_inner_left]
  change Complex.re ⟪domainMultiplierCompression hs G u,u⟫_ℂ = x
  rw [he,inner_smul_left,inner_self_eq_norm_sq_to_K,hu]
  simp

/-- The off-diagonal column of a compressed eigenvector equals (g-x) times
the Fourier vector. -/
theorem offDiagonal_eigen_column (hs : MeasurableSet Ω)
    (hG : (G : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (g ξ : ℂ))
    (he : domainMultiplierCompression hs G u = (x : ℂ) • u) :
    ∀ᵐ ξ ∂angularFrequencyMeasure d,
      compressionOffDiagonal (domainFourierIsometry hs) (boundedMultiplier _ G) u ξ =
        ((g ξ - x : ℝ) : ℂ) * domainFourierIsometry hs u ξ := by
  let U := domainFourierIsometry hs
  change ∀ᵐ ξ ∂angularFrequencyMeasure d,
    (boundedMultiplier _ G (U u) - U (domainMultiplierCompression hs G u)) ξ = _
  rw [he,map_smul]
  filter_upwards [Lp.coeFn_sub (boundedMultiplier _ G (U u)) ((x:ℂ) • U u),
    boundedMultiplier_coeFn _ G (U u),Lp.coeFn_smul (x:ℂ) (U u),hG] with ξ hs' hb hu h'
  rw [hs',Pi.sub_apply,hb,hu,Pi.smul_apply,h',smul_eq_mul,Complex.ofReal_sub,sub_mul]


/-- Projection removes the compressed component of the derivative. -/
theorem offDiagonal_mixed (hs : MeasurableSet Ω) {a : Ambient d → ℝ}
    (hG : (G : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (g ξ : ℂ))
    (hD : (D : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (a ξ : ℂ))
    (he : domainMultiplierCompression hs G u = (x : ℂ) • u) :
    (∫ ξ, a ξ * (g ξ - x) ∂spectralMeasure hs u) = Complex.re
      ⟪compressionOffDiagonal (domainFourierIsometry hs) (boundedMultiplier _ G) u,
        compressionOffDiagonal (domainFourierIsometry hs) (boundedMultiplier _ D) u⟫_ℂ := by
  let U := domainFourierIsometry hs
  let V := compressionOffDiagonal U (boundedMultiplier _ G) u
  have hw : ∀ᵐ ξ ∂angularFrequencyMeasure d,
      boundedMultiplier _ D (U u) ξ = (a ξ : ℂ) * U u ξ := by
    filter_upwards [boundedMultiplier_coeFn _ D (U u),hD] with ξ h h'
    rw [h,h']
  have h := spectralMeasure_mixed hs u (f := fun ξ => g ξ - x) (g := a)
    (offDiagonal_eigen_column hs hG he) hw
  simp_rw [mul_comm (a _) (g _ - x)]
  rw [h]
  change Complex.re ⟪V,boundedMultiplier _ D (U u)⟫_ℂ = Complex.re
    ⟪V,boundedMultiplier _ D (U u) - U (domainMultiplierCompression hs D u)⟫_ℂ
  rw [inner_sub_right,compressionOffDiagonal_apply_orthogonal U (boundedMultiplier _ G),
    sub_zero]

variable {ρ l r : ℝ} {k : ℝ → ℝ}

theorem loss_eigenvector (hs : MeasurableSet Ω)
    (hk : SmoothingKernel ρ k) {M : ℝ}
    (hc : Continuous g) (hb : ∀ ξ, g ξ ∈ Icc 0 M)
    (hG : (G : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (g ξ : ℂ))
    (hD : (D : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ =>
      ((deriv (truncationLoss (smoothedTent l r k)) (g ξ) : ℝ) : ℂ))
    (hu : ‖u‖ = 1) (he : domainMultiplierCompression hs G u = (x : ℂ) • u) :
    let L := truncationLoss (smoothedTent l r k)
    (∫ ξ, L (g ξ) ∂spectralMeasure hs u) - L x ∈ Icc 0 (Complex.re
      ⟪compressionOffDiagonal (domainFourierIsometry hs) (boundedMultiplier _ G) u,
        compressionOffDiagonal (domainFourierIsometry hs) (boundedMultiplier _ D) u⟫_ℂ) := by
  let := spectralMeasure_probability hs hu
  have hi : Integrable g (spectralMeasure hs u) := by
    apply Integrable.of_bound hc.aestronglyMeasurable M
    exact Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (hb ξ).1]
      exact (hb ξ).2
  have h := hk.loss_jensen l r hi (Filter.Eventually.of_forall hb)
    (spectralMeasure_mean hs hG hu he)
  dsimp only at h
  rw [offDiagonal_mixed hs hG hD he] at h
  exact h


/-- The squared norms of the two off-diagonal factors can be bounded by
the commutator energies. -/
theorem offDiagonal_energy_le (hs : MeasurableSet Ω)
    (hG : (G : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (g ξ : ℂ))
    {ι κ : Type*} (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d))) :
    hilbertSchmidtEnergy
        (compressionOffDiagonal (domainFourierIsometry hs) (boundedMultiplier _ G)) b ≤
      hilbertSchmidtEnergy (fourierMultiplierCommutator hs G) c := by
  have hr : IsSelfAdjoint (boundedMultiplier _ G) := by
    apply boundedMultiplier_isSelfAdjoint_of_real
    filter_upwards [hG] with ξ h
    change conj (G ξ) = G ξ
    rw [h,Complex.conj_ofReal]
  exact le_trans (by rw [two_mul]; exact le_self_add)
    (compression_commutator_energy (domainFourierIsometry hs) _ hr b c).ge

section Columns
variable {H K ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {S T : H →L[ℂ] K} {b : HilbertBasis ι ℂ H} {A B : ℝ}

theorem column_sum_le (hA : 0 ≤ A) (hS : hilbertSchmidtEnergy S b ≤ ENNReal.ofReal A)
    (s : Finset ι) : ∑ i ∈ s, ‖S (b i)‖^2 ≤ A := by
  have hi := hs_summable_columns S b (hS.trans_lt ENNReal.ofReal_lt_top)
  refine (hi.sum_le_tsum s (fun i _ => sq_nonneg _)).trans ?_
  apply (ENNReal.ofReal_le_ofReal_iff hA).mp
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hi]
  exact hS

theorem dominated_trace_le {z : ι → ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hS : hilbertSchmidtEnergy S b ≤ ENNReal.ofReal A)
    (hT : hilbertSchmidtEnergy T b ≤ ENNReal.ofReal B)
    (hz : ∀ i, z i ∈ Icc 0 (Complex.re ⟪S (b i),T (b i)⟫_ℂ)) :
    Summable z ∧ (∑' i, z i) ∈ Icc 0 (Real.sqrt (A*B)) := by
  have hi : Summable z := Summable.of_nonneg_of_le (fun i => (hz i).1)
    (fun i => (hz i).2.trans (Complex.re_le_norm _))
    (hs_summable_diagonal S T b (hS.trans_lt ENNReal.ofReal_lt_top)
      (hT.trans_lt ENNReal.ofReal_lt_top)).norm
  refine ⟨hi,tsum_nonneg fun i => (hz i).1,?_⟩
  apply le_of_tendsto hi.hasSum
  apply Filter.Eventually.of_forall
  intro s
  calc
    _ ≤ ∑ i ∈ s, ‖S (b i)‖ * ‖T (b i)‖ := Finset.sum_le_sum fun i _ =>
      (hz i).2.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
    _ ≤ Real.sqrt (A*B) := by
      apply Real.le_sqrt_of_sq_le
      refine (Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖S (b i)‖)
        (fun i => ‖T (b i)‖)).trans ?_
      exact mul_le_mul (column_sum_le hA hS s) (column_sum_le hB hT s)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) hA

end Columns


/-- Absolute summability and the convex trace inequality, with the actual
commutator energies as the only quantitative inputs. -/
theorem convex_trace_bound (hs : MeasurableSet Ω)
    (hk : SmoothingKernel ρ k) {M A B : ℝ}
    (hc : Continuous g) (hb : ∀ ξ, g ξ ∈ Icc 0 M)
    (hG : (G : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ => (g ξ : ℂ))
    (hD : (D : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] fun ξ =>
      ((deriv (truncationLoss (smoothedTent l r k)) (g ξ) : ℝ) : ℂ))
    {ι κ : Type*} (b : HilbertBasis ι ℂ (ComplexDomainL2 Ω))
    (c : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (e : ι → ℝ) (he : ∀ i, domainMultiplierCompression hs G (b i) = (e i : ℂ) • b i)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hS : hilbertSchmidtEnergy (fourierMultiplierCommutator hs G) c ≤ ENNReal.ofReal A)
    (hT : hilbertSchmidtEnergy (fourierMultiplierCommutator hs D) c ≤ ENNReal.ofReal B) :
    let L := truncationLoss (smoothedTent l r k)
    let z := fun i => (∫ ξ, L (g ξ) ∂spectralMeasure hs (b i)) - L (e i)
    Summable z ∧ (∑' i, z i) ∈ Icc 0 (Real.sqrt (A*B)) :=
  dominated_trace_le hA hB ((offDiagonal_energy_le hs hG b c).trans hS)
    ((offDiagonal_energy_le hs hD b c).trans hT) fun i =>
      loss_eigenvector hs hk hc hb hG hD (b.orthonormal.norm_eq_one i) (he i)

end HighDimPolya.Quantitative
end
end
