/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Moments.Fractional
import Mathlib.Tactic

/-! # Uniform layer moments and tail estimates -/

/-! ## Exact fractional positive-part layer integral

This is the scalar factor in the manuscript's gamma=3/2 moment.
-/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set

lemma positivePart_fractional_layer_integral {x : ℝ} (hx : 0 ≤ x) :
    (∫ y in Ioi (0:ℝ), y^(-1/2:ℝ)*max (x-y) 0)=(4/3:ℝ)*x^(3/2:ℝ) := by
  have he : (∫ y in Ioi (0:ℝ), y^(-1/2:ℝ)*max (x-y) 0)=
      ∫ y in Ioc (0:ℝ) x, y^(-1/2:ℝ)*max (x-y) 0 := by
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Ioi Ioc_subset_Ioi_self ?_
    apply Filter.Eventually.of_forall
    intro y hy
    have hxy : x < y := by
      rcases hy with ⟨hy0, hyx⟩
      exact lt_of_not_ge (fun h => hyx ⟨hy0, h⟩)
    rw [max_eq_right (sub_nonpos.mpr hxy.le), mul_zero]
  rw [he, ← intervalIntegral.integral_of_le hx]
  have hf : (∫ y in (0:ℝ)..x, y^(-1/2:ℝ)*max (x-y) 0)=
      ∫ y in (0:ℝ)..x, x*y^(-1/2:ℝ)-y^(1/2:ℝ) := by
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y hy
    rw [uIoc_of_le hx] at hy
    rw [max_eq_left (sub_nonneg.mpr hy.2)]
    have hp : y^(-1/2:ℝ)*y=y^(1/2:ℝ) := by
      rw [← Real.rpow_add_one hy.1.ne' (-1/2)]
      norm_num
    rw [mul_sub, hp]
    ring
  rw [hf, intervalIntegral.integral_sub
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < -1/2)).const_mul x)
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < 1/2)),
    intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -1/2)),
    integral_rpow (Or.inl (by norm_num : (-1:ℝ) < 1/2))]
  norm_num
  have hp : x*x^(1/2:ℝ)=x^(3/2:ℝ) := by
    rw [mul_comm, ← Real.rpow_add_one' hx (by norm_num : (1/2:ℝ)+1 ≠ 0)]
    norm_num
  nlinarith only [hp]

lemma integrableOn_positivePart_fractional_layer {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun y => y^(-1/2:ℝ)*max (x-y) 0) (Ioi (0:ℝ)) := by
  have hi : IntervalIntegrable (fun y : ℝ => x*y^(-1/2:ℝ)-y^(1/2:ℝ)) volume 0 x :=
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < -1/2)).const_mul x).sub
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < 1/2))
  have he : (fun y : ℝ => x*y^(-1/2:ℝ)-y^(1/2:ℝ)) =ᵐ[volume.restrict (Ioc (0:ℝ) x)]
      fun y => y^(-1/2:ℝ)*max (x-y) 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [max_eq_left (sub_nonneg.mpr hy.2)]
    have hp : y^(-1/2:ℝ)*y=y^(1/2:ℝ) := by
      rw [← Real.rpow_add_one hy.1.ne' (-1/2)]
      norm_num
    rw [mul_sub, hp]
    ring
  have hf : IntegrableOn (fun y => y^(-1/2:ℝ)*max (x-y) 0) (Ioc (0:ℝ) x) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp hi).congr he
  have hz : IntegrableOn (fun y => y^(-1/2:ℝ)*max (x-y) 0) (Ioi x) := by
    apply integrableOn_zero.congr_fun _ measurableSet_Ioi
    intro y hy
    change (0:ℝ)=y^(-1/2:ℝ)*max (x-y) 0
    rw [max_eq_right (sub_nonpos.mpr hy.le), mul_zero]
  rw [← Ioc_union_Ioi_eq_Ioi hx]
  exact integrableOn_union.mpr ⟨hf,hz⟩

lemma integrable_positivePart_fractional_product {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (f : X → ℝ) (hm : StronglyMeasurable f) (hn : ∀ x, 0 ≤ f x)
    (h3 : Integrable (fun x => f x^(3/2:ℝ)) μ) :
    Integrable (fun z : X × ℝ => z.2^(-1/2:ℝ)*max (f z.1-z.2) 0)
      (μ.prod (volume.restrict (Ioi 0))) := by
  have hsm : StronglyMeasurable (fun z : X × ℝ => z.2^(-1/2:ℝ)*max (f z.1-z.2) 0) :=
    ((measurable_snd.pow_const (-1/2:ℝ)).mul
      (((hm.measurable.comp measurable_fst).sub measurable_snd).max measurable_const)).stronglyMeasurable
  apply (integrable_prod_iff hsm.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall (fun x => integrableOn_positivePart_fractional_layer (hn x)), ?_⟩
  have he (x : X) : (∫ y in Ioi (0:ℝ), ‖y^(-1/2:ℝ)*max (f x-y) 0‖)=(4/3:ℝ)*f x^(3/2:ℝ) := by
    have hh : (fun y => ‖y^(-1/2:ℝ)*max (f x-y) 0‖) =ᵐ[volume.restrict (Ioi 0)]
        fun y => y^(-1/2:ℝ)*max (f x-y) 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hy.le _) (le_max_right _ _))
    rw [integral_congr_ae hh]
    exact positivePart_fractional_layer_integral (hn x)
  simp_rw [he]
  exact h3.const_mul (4/3)

lemma positivePart_fractional_integral_swap {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (f : X → ℝ) (hm : StronglyMeasurable f) (hn : ∀ x, 0 ≤ f x)
    (h3 : Integrable (fun x => f x^(3/2:ℝ)) μ) :
    (∫ y in Ioi (0:ℝ), ∫ x, y^(-1/2:ℝ)*max (f x-y) 0 ∂μ)=
      (4/3:ℝ)*(∫ x, f x^(3/2:ℝ) ∂μ) := by
  rw [← integral_integral_swap (integrable_positivePart_fractional_product μ f hm hn h3)]
  simp_rw [positivePart_fractional_layer_integral (hn _)]
  exact integral_const_mul _ _

end HighDimPolya

end
end

/-! ## Exact fractional moment of the positive-part trace loss -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set

lemma integrable_radialSymbol_threeHalf (d : ℕ) :
    Integrable (fun ξ => radialSymbol d ξ^(3/2:ℝ)) (angularFrequencyMeasure d) := by
  convert integrable_radialFractional_sq d using 1
  funext ξ
  unfold fractionalProfile radialSymbol
  rw [← Real.rpow_mul_natCast (profile_pos _).le (3/4) 2]
  norm_num

lemma integrable_radialSymbol_threeHalf_eigenMeasure {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex hs) :
    Integrable (fun ξ => radialSymbol d ξ^(3/2:ℝ)) (radialEigenMeasure hs i) := by
  have hc : Continuous (fun ξ => radialSymbol d ξ^(3/2:ℝ)) :=
    (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 3/2)).comp (radialSymbol_continuous d)
  apply Integrable.of_bound hc.aestronglyMeasurable (profile ((d:ℝ)/2)^(3/2:ℝ))
  apply Filter.Eventually.of_forall
  intro ξ
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (radialSymbol_pos d ξ).le _)]
  exact Real.rpow_le_rpow (radialSymbol_pos d ξ).le (radialSymbol_le d ξ) (by norm_num)

lemma radialEigenMeasure_threeHalf_jensen {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex hs) :
    i.1.re^(3/2:ℝ) ≤ ∫ ξ, radialSymbol d ξ^(3/2:ℝ) ∂radialEigenMeasure hs i := by
  have hh := (convexOn_rpow (by norm_num : (1:ℝ) ≤ 3/2)).map_integral_le
    (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 3/2)).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall (fun ξ => (radialSymbol_pos d ξ).le))
    (integrable_radialSymbol_eigenMeasure hs i) (integrable_radialSymbol_threeHalf_eigenMeasure hs i)
  rwa [radialEigenMeasure_mean] at hh

lemma radialEigenbasis_threeHalf_summable {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] : Summable (fun i : RadialEigenIndex hs => i.1.re^(3/2:ℝ)) := by
  have hc : Continuous (fun ξ => radialSymbol d ξ^(3/2:ℝ)) :=
    (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 3/2)).comp (radialSymbol_continuous d)
  exact (positiveSymbol_integrals_summable hs _ hc
    (fun ξ => Real.rpow_nonneg (radialSymbol_pos d ξ).le _) (integrable_radialSymbol_threeHalf d)).of_nonneg_of_le
      (fun i => Real.rpow_nonneg (radialEigenbasis_nonneg hs i) _) (radialEigenMeasure_threeHalf_jensen hs)

lemma radialPositivePart_fractional_free_layer (d : ℕ) :
    (∫ y in Ioi (0:ℝ), y^(-1/2:ℝ)*(∫ ξ, max (radialSymbol d ξ-y) 0 ∂angularFrequencyMeasure d)) =
      (4/3:ℝ)*(∫ ξ, radialSymbol d ξ^(3/2:ℝ) ∂angularFrequencyMeasure d) := by
  simp_rw [← integral_const_mul]
  rw [integral_const_mul (4/3:ℝ)]
  exact positivePart_fractional_integral_swap (angularFrequencyMeasure d) (radialSymbol d)
    (radialSymbol_continuous d).stronglyMeasurable (fun ξ => (radialSymbol_pos d ξ).le)
    (integrable_radialSymbol_threeHalf d)

lemma radialPositivePart_fractional_eigen_layer {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    (∫ y in Ioi (0:ℝ), y^(-1/2:ℝ)*(∑' i : RadialEigenIndex hs, max (i.1.re-y) 0)) =
      (4/3:ℝ)*(∑' i : RadialEigenIndex hs, i.1.re^(3/2:ℝ)) := by
  have hi (i : RadialEigenIndex hs) : IntegrableOn (fun y => y^(-1/2:ℝ)*max (i.1.re-y) 0) (Ioi (0:ℝ)) :=
    integrableOn_positivePart_fractional_layer (radialEigenbasis_nonneg hs i)
  have he (i : RadialEigenIndex hs) : (∫ y in Ioi (0:ℝ), ‖y^(-1/2:ℝ)*max (i.1.re-y) 0‖) =
      (4/3:ℝ)*i.1.re^(3/2:ℝ) := by
    apply (integral_congr_ae ?_).trans (positivePart_fractional_layer_integral (radialEigenbasis_nonneg hs i))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hy.le _) (le_max_right _ _))
  have hsum : Summable (fun i : RadialEigenIndex hs => ∫ y in Ioi (0:ℝ), ‖y^(-1/2:ℝ)*max (i.1.re-y) 0‖) := by
    simp_rw [he]
    exact (radialEigenbasis_threeHalf_summable hs).mul_left (4/3)
  simp_rw [← tsum_mul_left]
  rw [← integral_tsum_of_summable_integral_norm hi hsum]
  simp_rw [positivePart_fractional_layer_integral (radialEigenbasis_nonneg hs _)]

lemma integrableOn_radialPositivePart_fractional_free (d : ℕ) :
    IntegrableOn (fun y => y^(-1/2:ℝ)*(∫ ξ, max (radialSymbol d ξ-y) 0 ∂angularFrequencyMeasure d))
      (Ioi (0:ℝ)) := by
  have hi := (integrable_positivePart_fractional_product (angularFrequencyMeasure d) (radialSymbol d)
    (radialSymbol_continuous d).stronglyMeasurable (fun ξ => (radialSymbol_pos d ξ).le)
    (integrable_radialSymbol_threeHalf d)).integral_prod_right
  simp_rw [integral_const_mul] at hi
  exact hi

lemma integrableOn_radialPositivePart_fractional_eigen {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    IntegrableOn (fun y => y^(-1/2:ℝ)*(∑' i : RadialEigenIndex hs, max (i.1.re-y) 0)) (Ioi (0:ℝ)) := by
  refine ((integrableOn_radialPositivePart_fractional_free d).const_mul (realVolume Ω)).mono' ?_ ?_
  · exact ((measurable_id.pow_const (-1/2:ℝ)).mul (Measurable.tsum (fun i : RadialEigenIndex hs =>
      (measurable_const.sub measurable_id).max measurable_const))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hy.le _) (tsum_nonneg (fun _ => le_max_right _ _)))]
    have hh := sub_nonneg.mp (radialPositivePartLoss_nonneg hs hy.le)
    have hm := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hy.le (-1/2:ℝ))
    convert hm using 1; ring

lemma radialPositivePartLoss_fractional_layer {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    (∫ y in Ioi (0:ℝ), y^(-1/2:ℝ)*radialPositivePartLoss hs y) =
      (4/3:ℝ)*(realVolume Ω*(∫ ξ, radialSymbol d ξ^(3/2:ℝ) ∂angularFrequencyMeasure d)-
        ∑' i : RadialEigenIndex hs, i.1.re^(3/2:ℝ)) := by
  have he : (fun y => y^(-1/2:ℝ)*radialPositivePartLoss hs y) = fun y =>
      realVolume Ω*(y^(-1/2:ℝ)*(∫ ξ, max (radialSymbol d ξ-y) 0 ∂angularFrequencyMeasure d))-
        y^(-1/2:ℝ)*(∑' i : RadialEigenIndex hs, max (i.1.re-y) 0) := by
    funext y
    unfold radialPositivePartLoss
    ring
  rw [he, integral_sub ((integrableOn_radialPositivePart_fractional_free d).const_mul (realVolume Ω))
    (integrableOn_radialPositivePart_fractional_eigen hs), integral_const_mul,
    radialPositivePart_fractional_free_layer, radialPositivePart_fractional_eigen_layer]
  ring

lemma radialDp_fractional_layer {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    (∫ y in Ioi (0:ℝ), y^(-1/2:ℝ)*radialDp hs y) =
      ((4/3:ℝ)*(realVolume Ω*(∫ ξ, radialSymbol d ξ^(3/2:ℝ) ∂angularFrequencyMeasure d)-
        ∑' i : RadialEigenIndex hs, i.1.re^(3/2:ℝ)))/
        (weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
  have he : (fun y => y^(-1/2:ℝ)*radialDp hs y) = fun y =>
      (y^(-1/2:ℝ)*radialPositivePartLoss hs y)/(weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
    funext y
    unfold radialDp
    ring
  rw [he, integral_div, radialPositivePartLoss_fractional_layer]

lemma integrableOn_radialPositivePartLoss_fractional {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    IntegrableOn (fun y => y^(-1/2:ℝ)*radialPositivePartLoss hs y) (Ioi (0:ℝ)) := by
  have he : (fun y => y^(-1/2:ℝ)*radialPositivePartLoss hs y) = fun y =>
      realVolume Ω*(y^(-1/2:ℝ)*(∫ ξ, max (radialSymbol d ξ-y) 0 ∂angularFrequencyMeasure d))-
        y^(-1/2:ℝ)*(∑' i : RadialEigenIndex hs, max (i.1.re-y) 0) := by
    funext y
    unfold radialPositivePartLoss
    ring
  rw [he]
  exact ((integrableOn_radialPositivePart_fractional_free d).const_mul (realVolume Ω)).sub
    (integrableOn_radialPositivePart_fractional_eigen hs)

lemma integrableOn_radialDp_fractional {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    IntegrableOn (fun y => y^(-1/2:ℝ)*radialDp hs y) (Ioi (0:ℝ)) := by
  have he : (fun y => y^(-1/2:ℝ)*radialDp hs y) = fun y =>
      (y^(-1/2:ℝ)*radialPositivePartLoss hs y)/(weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2)) := by
    funext y
    unfold radialDp
    ring
  rw [he]
  exact (integrableOn_radialPositivePartLoss_fractional hs).div_const _

end HighDimPolya

end
end

/-! ## Dimension-uniform y-weighted moment bound for the D_p -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate

lemma radialSquare_multiplier_eq (d : ℕ) :
    boundedMultiplier (angularFrequencyMeasure d) (radialSquareTop d) =
      (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)).comp
        (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [boundedMultiplier_coeFn (angularFrequencyMeasure d) (radialSquareTop d) u,
    boundedMultiplier_coeFn (angularFrequencyMeasure d) (radialSymbolTop d)
      (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d) u),
    boundedMultiplier_coeFn (angularFrequencyMeasure d) (radialSymbolTop d) u,
    radialSquareTop_coeFn d, radialSymbolTop_coeFn d] with ξ hs h1 h2 hsq hg
  change boundedMultiplier (angularFrequencyMeasure d) (radialSquareTop d) u ξ =
    boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)
      (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d) u) ξ
  rw [hs, h1, h2, hsq, hg]
  ring

lemma radialSquare_multiplier_isSelfAdjoint (d : ℕ) :
    IsSelfAdjoint (boundedMultiplier (angularFrequencyMeasure d) (radialSquareTop d)) := by
  apply boundedMultiplier_isSelfAdjoint_of_real
  filter_upwards [radialSquareTop_coeFn d] with ξ hx
  change star (radialSquareTop d ξ) = radialSquareTop d ξ
  rw [hx]
  change conj ((radialSymbol d ξ : ℂ)^2) = (radialSymbol d ξ : ℂ)^2
  rw [map_pow, Complex.conj_ofReal]

lemma radial_offDiagonal_upper {d : ℕ} (hd : 4 ≤ d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    [IsFiniteMeasure (volume.restrict Ω)] :
    2*(∑' i : RadialEigenIndex hs, ‖compressionOffDiagonal (domainFourierIsometry hs)
      (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)) (radialEigenbasis hs i)‖^2) ≤
      5*radialTranslationConstant*weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2) := by
  let : Fact ((1:ENNReal) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨κ, c, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (angularFrequencyMeasure d))
  let : Countable κ := hilbertBasis_countable_of_separable c
  have hc := radial_commutator_upper_uniform hd hs hp hf c
  have he := compression_commutator_energy (domainFourierIsometry hs)
    (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d))
    (radial_multiplier_isSelfAdjoint d) (radialEigenbasis hs) c
  change hilbertSchmidtEnergy (fourierMultiplierCommutator hs (radialSymbolTop d)) c = _ at he
  rw [he, compressionOffDiagonal_real_energy _ _ _ (radial_multiplier_inclusion_energy_lt_top hs _)] at hc
  rw [show (2:ENNReal)*ENNReal.ofReal (∑' i : RadialEigenIndex hs,
      ‖compressionOffDiagonal (domainFourierIsometry hs) (boundedMultiplier (angularFrequencyMeasure d)
        (radialSymbolTop d)) (radialEigenbasis hs i)‖^2) =
    ENNReal.ofReal (2*(∑' i : RadialEigenIndex hs,
      ‖compressionOffDiagonal (domainFourierIsometry hs) (boundedMultiplier (angularFrequencyMeasure d)
        (radialSymbolTop d)) (radialEigenbasis hs i)‖^2)) by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]] at hc
  apply (ENNReal.ofReal_le_ofReal_iff ?_).mp hc
  have hdim : 0 < d := by omega
  have hdR : (0:ℝ) < d := by exact_mod_cast hdim
  have hα := (heatDeficit_bounds hdim hs hp hf (half_pos hdR)).1.le
  have hW : 0 ≤ weylTerm Ω ((d:ℝ)/2) := by
    have he : weylTerm Ω ((d:ℝ)/2) = realVolume Ω*radialWeylDensity d := by
      unfold weylTerm radialWeylDensity
      ring
    rw [he]
    exact mul_nonneg ENNReal.toReal_nonneg (radialWeylDensity_pos hdim).le
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) radialTranslationConstant_nonneg) hW) hα

lemma radialSquare_offDiagonal_upper {d : ℕ} (hd : 4 ≤ d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    [IsFiniteMeasure (volume.restrict Ω)] :
    2*(∑' i : RadialEigenIndex hs, ‖compressionOffDiagonal (domainFourierIsometry hs)
      ((boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d)).comp
        (boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d))) (radialEigenbasis hs i)‖^2) ≤
      5*radialSquareTranslationConstant*weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2) := by
  let : Fact ((1:ENNReal) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨κ, c, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (angularFrequencyMeasure d))
  let : Countable κ := hilbertBasis_countable_of_separable c
  have hc := radialSquare_commutator_upper_uniform hd hs hp hf c
  have he := compression_commutator_energy (domainFourierIsometry hs)
    (boundedMultiplier (angularFrequencyMeasure d) (radialSquareTop d))
    (radialSquare_multiplier_isSelfAdjoint d) (radialEigenbasis hs) c
  change hilbertSchmidtEnergy (fourierMultiplierCommutator hs (radialSquareTop d)) c = _ at he
  rw [he, radialSquare_multiplier_eq,
    compressionOffDiagonal_real_energy _ _ _ (radial_multiplier_square_inclusion_energy_lt_top hs)] at hc
  have he2 (x : ℝ) : (2:ENNReal)*ENNReal.ofReal x = ENNReal.ofReal (2*x) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  rw [he2] at hc
  apply (ENNReal.ofReal_le_ofReal_iff ?_).mp hc
  have hdim : 0 < d := by omega
  have hdR : (0:ℝ) < d := by exact_mod_cast hdim
  have hα := (heatDeficit_bounds hdim hs hp hf (half_pos hdR)).1.le
  have hW : 0 ≤ weylTerm Ω ((d:ℝ)/2) := by
    have he : weylTerm Ω ((d:ℝ)/2) = realVolume Ω*radialWeylDensity d := by
      unfold weylTerm radialWeylDensity
      ring
    rw [he]
    exact mul_nonneg ENNReal.toReal_nonneg (radialWeylDensity_pos hdim).le
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) radialSquareTranslationConstant_nonneg) hW) hα

lemma radial_cubic_trace_loss_uniform {d : ℕ} (hd : 4 ≤ d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    [IsFiniteMeasure (volume.restrict Ω)] :
    realVolume Ω*(∫ ξ, radialSymbol d ξ^3 ∂angularFrequencyMeasure d)-
      (∑' i : RadialEigenIndex hs, i.1.re^3) ≤
      (5/2)*(radialTranslationConstant+radialSquareTranslationConstant)*
        weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2) := by
  have h0 := radial_cubic_trace_loss_upper hs
  have h1 := radial_offDiagonal_upper hd hs hp hf
  have h2 := radialSquare_offDiagonal_upper hd hs hp hf
  nlinarith only [h0, h1, h2]

lemma radialDp_weighted_layer_upper {d : ℕ} (hd : 4 ≤ d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤) :
    (∫ y in Ioi (0:ℝ), y*radialDp hs y) ≤
      (5/12)*(radialTranslationConstant+radialSquareTranslationConstant) := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  have hdim : 0 < d := by omega
  have hdR : (0:ℝ) < d := by exact_mod_cast hdim
  have hα := (heatDeficit_bounds hdim hs hp hf (half_pos hdR)).1
  have hW : 0 < weylTerm Ω ((d:ℝ)/2) := by
    have he : weylTerm Ω ((d:ℝ)/2) = realVolume Ω*radialWeylDensity d := by
      unfold weylTerm radialWeylDensity
      ring
    rw [he]
    exact mul_pos (realVolume_pos hp hf) (radialWeylDensity_pos hdim)
  rw [radialDp_weighted_layer hs]
  apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 6) (mul_pos hW hα))).mpr
  have hh := radial_cubic_trace_loss_uniform hd hs hp hf
  nlinarith only [hh]

end HighDimPolya

end
end

/-! ## Monotonicity of Hilbert–Schmidt energy for positive ordered operators

A genuine compact eigenbasis of the lower operator proves the result, with
no commutation or simultaneous diagonalization hypothesis.
-/

public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap Module.End
open scoped InnerProductSpace ComplexConjugate ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma positive_order_eigen_column (A B : H →L[ℂ] H) (hB : B.IsPositive) (hBA : B ≤ A)
    {v : H} {μ : ℂ} (he : B v=μ • v) (hv : ‖v‖=1) : ‖B v‖^2 ≤ ‖A v‖^2 := by
  have hB0 := hB.re_inner_nonneg_left v
  have hBA0 := (le_def.mp hBA).re_inner_nonneg_left v
  have hμ : conj μ=μ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hB.isSelfAdjoint).conj_eigenvalue_eq_self
      (hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_genEigenspace_one.mpr he, fun hz => by
        rw [hz, norm_zero] at hv; norm_num at hv⟩)
  have hμr : (μ.re:ℂ)=μ := Complex.conj_eq_iff_re.mp hμ
  have hval : RCLike.re ⟪B v,v⟫_ℂ=μ.re := by
    rw [he, ← hμr, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, hv]
    norm_num
  have h0 : 0 ≤ μ.re := by simpa only [hval] using hB0
  change 0 ≤ RCLike.re ⟪A v-B v,v⟫_ℂ at hBA0
  rw [inner_sub_left, map_sub, hval] at hBA0
  have hi := norm_inner_le_norm (𝕜 := ℂ) (A v) v
  rw [hv, mul_one] at hi
  have hr := Complex.re_le_norm ⟪A v,v⟫_ℂ
  change 0 ≤ Complex.re ⟪A v,v⟫_ℂ-μ.re at hBA0
  have hn : μ.re ≤ ‖A v‖ := by linarith only [hBA0, hr, hi]
  rw [he, norm_smul, hv, mul_one, ← hμr, Complex.norm_real, Real.norm_of_nonneg h0]
  exact pow_le_pow_left₀ h0 hn 2

lemma positive_hilbertSchmidtEnergy_mono {ι : Type*} (A B : H →L[ℂ] H)
    (hB : B.IsPositive) (hBA : B ≤ A) (b : HilbertBasis ι ℂ H)
    (hBhs : hilbertSchmidtEnergy B b < ⊤) :
    hilbertSchmidtEnergy B b ≤ hilbertSchmidtEnergy A b := by
  have hc := isCompactOperator_of_hilbertSchmidtEnergy_lt_top B b hBhs
  let c := compactEigenbasis B hc hB.isSelfAdjoint
  rw [hilbertSchmidtEnergy_basis_independent B b c, hilbertSchmidtEnergy_basis_independent A b c]
  unfold hilbertSchmidtEnergy
  apply tsum_le_tsum
  intro i
  exact ENNReal.ofReal_le_ofReal (positive_order_eigen_column A B hB hBA
    (compactEigenbasis_eigen B hc hB.isSelfAdjoint i) (c.orthonormal.norm_eq_one i))

lemma positive_square_column_sum_mono {ι : Type*} (A B : H →L[ℂ] H)
    (hB : B.IsPositive) (hBA : B ≤ A) (b : HilbertBasis ι ℂ H)
    (hAhs : hilbertSchmidtEnergy A b < ⊤) (hBhs : hilbertSchmidtEnergy B b < ⊤) :
    (∑' i, ‖B (b i)‖^2) ≤ ∑' i, ‖A (b i)‖^2 := by
  have hh := positive_hilbertSchmidtEnergy_mono A B hB hBA b hBhs
  rw [hilbertSchmidtEnergy_ofReal_sum B b hBhs, hilbertSchmidtEnergy_ofReal_sum A b hAhs] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg (fun i => sq_nonneg ‖A (b i)‖))).mp hh

end HighDimPolya

end
end

/-! ## Fractional trace loss bounded by the three-quarter commutator -/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set ContinuousLinearMap
open scoped ENNReal InnerProductSpace

lemma radialFractional_column_sq {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (i : RadialEigenIndex hs) :
    ‖boundedMultiplier (angularFrequencyMeasure d) (radialFractionalTop d)
      (domainFourierIsometry hs (radialEigenbasis hs i))‖^2 =
        ∫ ξ, radialSymbol d ξ^(3/2:ℝ) ∂radialEigenMeasure hs i := by
  rw [integral_radialEigenMeasure, sq_norm_L2_eq_integral]
  apply integral_congr_ae
  filter_upwards [boundedMultiplier_coeFn (angularFrequencyMeasure d) (radialFractionalTop d)
    (domainFourierIsometry hs (radialEigenbasis hs i)), radialFractionalTop_coeFn d] with ξ hM hg
  rw [hM, hg, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold fractionalProfile radialSymbol
  rw [← Real.rpow_mul_natCast (profile_pos _).le (3/4) 2]
  norm_num

lemma radialFractional_inclusion_finite {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    hilbertSchmidtEnergy ((boundedMultiplier (angularFrequencyMeasure d) (radialFractionalTop d)).comp
      (domainFourierIsometry hs).toContinuousLinearMap) (radialEigenbasis hs) < ⊤ := by
  have hsum := positiveSymbol_integrals_summable hs (fun ξ => radialSymbol d ξ^(3/2:ℝ))
    ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 3/2)).comp (radialSymbol_continuous d))
    (fun ξ => Real.rpow_nonneg (radialSymbol_pos d ξ).le _) (integrable_radialSymbol_threeHalf d)
  have he : hilbertSchmidtEnergy ((boundedMultiplier (angularFrequencyMeasure d) (radialFractionalTop d)).comp
      (domainFourierIsometry hs).toContinuousLinearMap) (radialEigenbasis hs) =
      ENNReal.ofReal (∑' i : RadialEigenIndex hs, ∫ ξ, radialSymbol d ξ^(3/2:ℝ) ∂radialEigenMeasure hs i) := by
    unfold hilbertSchmidtEnergy
    change (∑' i : RadialEigenIndex hs, ENNReal.ofReal (‖boundedMultiplier (angularFrequencyMeasure d)
      (radialFractionalTop d) (domainFourierIsometry hs (radialEigenbasis hs i))‖^2)) = _
    simp_rw [radialFractional_column_sq hs]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg (fun ξ =>
      Real.rpow_nonneg (radialSymbol_pos d ξ).le _)) hsum).symm
  rw [he]
  exact ENNReal.ofReal_lt_top

lemma radialFractional_free_columns {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    (∑' i : RadialEigenIndex hs, ‖boundedMultiplier (angularFrequencyMeasure d) (radialFractionalTop d)
      (domainFourierIsometry hs (radialEigenbasis hs i))‖^2) =
      realVolume Ω*(∫ ξ, radialSymbol d ξ^(3/2:ℝ) ∂angularFrequencyMeasure d) := by
  simp_rw [radialFractional_column_sq hs]
  exact positiveSymbol_integrals_trace hs _
    ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 3/2)).comp (radialSymbol_continuous d))
    (fun ξ => Real.rpow_nonneg (radialSymbol_pos d ξ).le _) (integrable_radialSymbol_threeHalf d)

lemma radialFractional_cfc_finite {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    hilbertSchmidtEnergy (CFC.rpow (domainMultiplierCompression hs (radialSymbolTop d)) (3/4))
      (radialEigenbasis hs) < ⊤ := by
  unfold hilbertSchmidtEnergy
  simp_rw [radialFractional_cfc_column_sq hs]
  have he := ENNReal.ofReal_tsum_of_nonneg (fun i : RadialEigenIndex hs =>
    Real.rpow_nonneg (radialEigenbasis_nonneg hs i) (3/2:ℝ)) (radialEigenbasis_threeHalf_summable hs)
  rw [← he]
  exact ENNReal.ofReal_lt_top

lemma radialFractional_compression_finite {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    hilbertSchmidtEnergy (domainMultiplierCompression hs (radialFractionalTop d)) (radialEigenbasis hs) < ⊤ := by
  exact (hilbertSchmidtEnergy_comp_left (adjoint (domainFourierIsometry hs).toContinuousLinearMap)
    ((boundedMultiplier (angularFrequencyMeasure d) (radialFractionalTop d)).comp
      (domainFourierIsometry hs).toContinuousLinearMap) (radialEigenbasis hs)).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (radialFractional_inclusion_finite hs))

lemma radialFractional_square_trace_order {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    (∑' i : RadialEigenIndex hs, ‖domainMultiplierCompression hs (radialFractionalTop d) (radialEigenbasis hs i)‖^2) ≤
      ∑' i : RadialEigenIndex hs, i.1.re^(3/2:ℝ) := by
  have hp : (domainMultiplierCompression hs (radialFractionalTop d)).IsPositive := by
    have h := (radialPower_multiplier_positive d (by norm_num : (0:ℝ) ≤ 3/4)).adjoint_conj
      (domainFourierIsometry hs).toContinuousLinearMap
    have ht : radialPowerTop d (by norm_num : (0:ℝ) ≤ 3/4) = radialFractionalTop d := by
      apply Lp.ext
      filter_upwards [radialPowerTop_coeFn d (by norm_num : (0:ℝ) ≤ 3/4), radialFractionalTop_coeFn d] with ξ hx hy
      rw [hx, hy]
      rfl
    rw [ht] at h
    exact h
  have ho := radial_fractional_compression_jensen hs (by norm_num : (3/4:ℝ) ∈ Icc 0 1)
  rw [← radialFractional_multiplier_eq_rpow] at ho
  have hh := positive_square_column_sum_mono
    (CFC.rpow (domainMultiplierCompression hs (radialSymbolTop d)) (3/4))
    (domainMultiplierCompression hs (radialFractionalTop d)) hp ho (radialEigenbasis hs)
    (radialFractional_cfc_finite hs) (radialFractional_compression_finite hs)
  simpa only [radialFractional_cfc_column_sq hs] using hh

lemma radialFractional_trace_loss_offDiagonal {d : ℕ} {Ω : Set (Ambient d)} (hs : MeasurableSet Ω)
    [IsFiniteMeasure (volume.restrict Ω)] :
    realVolume Ω*(∫ ξ, radialSymbol d ξ^(3/2:ℝ) ∂angularFrequencyMeasure d)-
      (∑' i : RadialEigenIndex hs, i.1.re^(3/2:ℝ)) ≤
        ∑' i : RadialEigenIndex hs, ‖compressionOffDiagonal (domainFourierIsometry hs)
          (boundedMultiplier (angularFrequencyMeasure d) (radialFractionalTop d)) (radialEigenbasis hs i)‖^2 := by
  have he := compression_variance_energy (domainFourierIsometry hs)
    (boundedMultiplier (angularFrequencyMeasure d) (radialFractionalTop d)) (radialEigenbasis hs)
    (radialFractional_inclusion_finite hs)
  rw [compressionOffDiagonal_real_energy _ _ _ (radialFractional_inclusion_finite hs)] at he
  have hn : 0 ≤ (∑' i : RadialEigenIndex hs,
      ‖boundedMultiplier (angularFrequencyMeasure d) (radialFractionalTop d)
        (domainFourierIsometry hs (radialEigenbasis hs i))‖^2)-
      ∑' i : RadialEigenIndex hs, ‖domainMultiplierCompression hs (radialFractionalTop d) (radialEigenbasis hs i)‖^2 := by
    rw [radialFractional_free_columns hs]
    have hsumm := hs_summable_columns _ _ (radialFractional_inclusion_finite hs)
    have hle (i : RadialEigenIndex hs) :
        ‖domainMultiplierCompression hs (radialFractionalTop d) (radialEigenbasis hs i)‖^2 ≤
          ‖boundedMultiplier (angularFrequencyMeasure d) (radialFractionalTop d)
            (domainFourierIsometry hs (radialEigenbasis hs i))‖^2 := by
      exact sub_nonneg.mp (by
        have hh := sq_nonneg ‖compressionOffDiagonal (domainFourierIsometry hs)
          (boundedMultiplier (angularFrequencyMeasure d) (radialFractionalTop d)) (radialEigenbasis hs i)‖
        change 0 ≤ ‖boundedMultiplier (angularFrequencyMeasure d) (radialFractionalTop d)
          (domainFourierIsometry hs (radialEigenbasis hs i))-
          domainFourierIsometry hs (adjoint (domainFourierIsometry hs).toContinuousLinearMap
            (boundedMultiplier (angularFrequencyMeasure d) (radialFractionalTop d)
              (domainFourierIsometry hs (radialEigenbasis hs i))))‖^2 at hh
        rwa [isometric_inclusion_variance_norm] at hh)
    have hsumc := hs_summable_columns _ _ (radialFractional_compression_finite hs)
    exact sub_nonneg.mpr (by
      rw [← radialFractional_free_columns hs]
      exact hsumc.tsum_le_tsum hle hsumm)
  have heR := (ENNReal.ofReal_eq_ofReal_iff hn (tsum_nonneg (fun i => sq_nonneg _))).mp he
  change (∑' i : RadialEigenIndex hs,
      ‖boundedMultiplier (angularFrequencyMeasure d) (radialFractionalTop d)
        (domainFourierIsometry hs (radialEigenbasis hs i))‖^2)-
      (∑' i : RadialEigenIndex hs, ‖domainMultiplierCompression hs (radialFractionalTop d) (radialEigenbasis hs i)‖^2) = _ at heR
  rw [radialFractional_free_columns hs] at heR
  have ho := radialFractional_square_trace_order hs
  linarith only [heR, ho]

lemma radialFractional_offDiagonal_upper {d : ℕ} (hd : 4 ≤ d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    [IsFiniteMeasure (volume.restrict Ω)] :
    2*(∑' i : RadialEigenIndex hs, ‖compressionOffDiagonal (domainFourierIsometry hs)
      (boundedMultiplier (angularFrequencyMeasure d) (radialFractionalTop d)) (radialEigenbasis hs i)‖^2) ≤
      5*fractionalCommutatorConstant*weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2) := by
  let : Fact ((1:ENNReal) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨κ, c, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (angularFrequencyMeasure d))
  let : Countable κ := hilbertBasis_countable_of_separable c
  have hM : IsSelfAdjoint (boundedMultiplier (angularFrequencyMeasure d) (radialFractionalTop d)) := by
    rw [radialFractional_multiplier_eq_rpow]
    change IsSelfAdjoint ((boundedMultiplier (angularFrequencyMeasure d) (radialSymbolTop d))^(3/4:ℝ))
    exact IsSelfAdjoint.of_nonneg (CFC.rpow_nonneg (a := boundedMultiplier (angularFrequencyMeasure d)
      (radialSymbolTop d)) (y := (3/4:ℝ)))
  have hc := radialFractional_commutator_upper_uniform hd hs hp hf c
  have he := compression_commutator_energy (domainFourierIsometry hs)
    (boundedMultiplier (angularFrequencyMeasure d) (radialFractionalTop d)) hM (radialEigenbasis hs) c
  change hilbertSchmidtEnergy (fourierMultiplierCommutator hs (radialFractionalTop d)) c = _ at he
  rw [he, compressionOffDiagonal_real_energy _ _ _ (radialFractional_inclusion_finite hs)] at hc
  have he2 (x : ℝ) : (2:ENNReal)*ENNReal.ofReal x = ENNReal.ofReal (2*x) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  rw [he2] at hc
  apply (ENNReal.ofReal_le_ofReal_iff ?_).mp hc
  have hdim : 0 < d := by omega
  have hdR : (0:ℝ) < d := by exact_mod_cast hdim
  have hα := (heatDeficit_bounds hdim hs hp hf (half_pos hdR)).1.le
  have hW : 0 ≤ weylTerm Ω ((d:ℝ)/2) := by
    have heW : weylTerm Ω ((d:ℝ)/2) = realVolume Ω*radialWeylDensity d := by
      unfold weylTerm radialWeylDensity
      ring
    rw [heW]
    exact mul_nonneg ENNReal.toReal_nonneg (radialWeylDensity_pos hdim).le
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) fractionalCommutatorConstant_nonneg) hW) hα

lemma radialFractional_trace_loss_uniform {d : ℕ} (hd : 4 ≤ d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    [IsFiniteMeasure (volume.restrict Ω)] :
    realVolume Ω*(∫ ξ, radialSymbol d ξ^(3/2:ℝ) ∂angularFrequencyMeasure d)-
      (∑' i : RadialEigenIndex hs, i.1.re^(3/2:ℝ)) ≤
      (5/2)*fractionalCommutatorConstant*weylTerm Ω ((d:ℝ)/2)*heatDeficit Ω ((d:ℝ)/2) := by
  have h0 := radialFractional_trace_loss_offDiagonal hs
  have h1 := radialFractional_offDiagonal_upper hd hs hp hf
  linarith only [h0, h1]

lemma radialDp_fractional_layer_upper {d : ℕ} (hd : 4 ≤ d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤) :
    (∫ y in Ioi (0:ℝ), y^(-1/2:ℝ)*radialDp hs y) ≤ (10/3)*fractionalCommutatorConstant := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  have hdim : 0 < d := by omega
  have hdR : (0:ℝ) < d := by exact_mod_cast hdim
  have hα := (heatDeficit_bounds hdim hs hp hf (half_pos hdR)).1
  have hW : 0 < weylTerm Ω ((d:ℝ)/2) := by
    have he : weylTerm Ω ((d:ℝ)/2) = realVolume Ω*radialWeylDensity d := by
      unfold weylTerm radialWeylDensity
      ring
    rw [he]
    exact mul_pos (realVolume_pos hp hf) (radialWeylDensity_pos hdim)
  rw [radialDp_fractional_layer hs]
  apply (div_le_iff₀ (mul_pos hW hα)).mpr
  have hh := radialFractional_trace_loss_uniform hd hs hp hf
  nlinarith only [hh]

lemma radialDp_weighted_moment_uniform {d : ℕ} (hd : 4 ≤ d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤) :
    (∫ y in Ioi (0:ℝ), (y^(-1/2:ℝ)+y)*radialDp hs y) ≤
      (10/3)*fractionalCommutatorConstant+(5/12)*(radialTranslationConstant+radialSquareTranslationConstant) := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  simp_rw [add_mul]
  rw [integral_add (integrableOn_radialDp_fractional hs) (integrableOn_radialDp_weighted hs)]
  exact add_le_add (radialDp_fractional_layer_upper hd hs hp hf) (radialDp_weighted_layer_upper hd hs hp hf)

end HighDimPolya

end
end

/-! ## Tail localization of the normalized positive-part loss

The small and large tails use the two integrable weighted moments.
No counting estimate is supplied as a premise.
-/

public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set

lemma radialDp_small_tail {d : ℕ} (hd : 0 < d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {a : ℝ} (ha : 0 < a) :
    (∫ y in Ioo 0 a, radialDp hs y) ≤
      a^(1/2:ℝ)*(∫ y in Ioi (0:ℝ), y^(-1/2:ℝ)*radialDp hs y) := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  have hsub : Ioo (0:ℝ) a ⊆ Ioi 0 := fun y hy => hy.1
  have hiD := (integrableOn_radialDp hs).mono_set hsub
  have hiF := (integrableOn_radialDp_fractional hs).mono_set hsub
  have he (y : ℝ) (hy : y ∈ Ioo 0 a) :
      radialDp hs y ≤ a^(1/2:ℝ)*(y^(-1/2:ℝ)*radialDp hs y) := by
    have hh := Real.rpow_le_rpow_of_nonpos hy.1 (le_of_lt hy.2) (by norm_num : (-1/2:ℝ) ≤ 0)
    have hm := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg ha.le (1/2:ℝ))
    have heq : a^(1/2:ℝ)*a^(-1/2:ℝ)=1 := by
      rw [← Real.rpow_add ha]
      norm_num
    rw [heq] at hm
    have hx := mul_le_mul_of_nonneg_right hm (radialDp_nonneg hd hs hp hf hy.1.le)
    simpa only [one_mul, mul_assoc] using hx
  have h1 := setIntegral_mono_on hiD (hiF.const_mul (a^(1/2:ℝ))) measurableSet_Ioo he
  rw [integral_const_mul] at h1
  have h2 : (∫ y in Ioo 0 a, y^(-1/2:ℝ)*radialDp hs y) ≤
      ∫ y in Ioi (0:ℝ), y^(-1/2:ℝ)*radialDp hs y := by
    apply setIntegral_mono_set (integrableOn_radialDp_fractional hs) ?_ (Filter.Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (Real.rpow_nonneg hy.le _) (radialDp_nonneg hd hs hp hf hy.le)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg ha.le _))

lemma radialDp_large_tail {d : ℕ} (hd : 0 < d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {R : ℝ} (hR : 0 < R) :
    (∫ y in Ioi R, radialDp hs y) ≤
      R⁻¹*(∫ y in Ioi (0:ℝ), y*radialDp hs y) := by
  let : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hf⟩
  have hsub : Ioi R ⊆ Ioi (0:ℝ) := fun y hy => hR.trans hy
  have hiD := (integrableOn_radialDp hs).mono_set hsub
  have hiF := (integrableOn_radialDp_weighted hs).mono_set hsub
  have he (y : ℝ) (hy : y ∈ Ioi R) : radialDp hs y ≤ R⁻¹*(y*radialDp hs y) := by
    have hm := mul_le_mul_of_nonneg_left hy.le (inv_nonneg.mpr hR.le)
    rw [inv_mul_cancel₀ hR.ne'] at hm
    have hx := mul_le_mul_of_nonneg_right hm (radialDp_nonneg hd hs hp hf (hR.trans hy).le)
    simpa only [one_mul, mul_assoc] using hx
  have h1 := setIntegral_mono_on hiD (hiF.const_mul R⁻¹) measurableSet_Ioi he
  rw [integral_const_mul] at h1
  have h2 : (∫ y in Ioi R, y*radialDp hs y) ≤ ∫ y in Ioi (0:ℝ), y*radialDp hs y := by
    apply setIntegral_mono_set (integrableOn_radialDp_weighted hs) ?_ (Filter.Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg hy.le (radialDp_nonneg hd hs hp hf hy.le)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hR.le))

lemma radialDp_small_tail_uniform {d : ℕ} (hd : 4 ≤ d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {a : ℝ} (ha : 0 < a) :
    (∫ y in Ioo 0 a, radialDp hs y) ≤ a^(1/2:ℝ)*((10/3)*fractionalCommutatorConstant) := by
  have hdim : 0 < d := by omega
  exact (radialDp_small_tail hdim hs hp hf ha).trans
    (mul_le_mul_of_nonneg_left (radialDp_fractional_layer_upper hd hs hp hf) (Real.rpow_nonneg ha.le _))

lemma radialDp_large_tail_uniform {d : ℕ} (hd : 4 ≤ d) {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hp : 0 < volume Ω) (hf : volume Ω < ⊤)
    {R : ℝ} (hR : 0 < R) :
    (∫ y in Ioi R, radialDp hs y) ≤ R⁻¹*((5/12)*(radialTranslationConstant+radialSquareTranslationConstant)) := by
  have hdim : 0 < d := by omega
  exact (radialDp_large_tail hdim hs hp hf hR).trans
    (mul_le_mul_of_nonneg_left (radialDp_weighted_layer_upper hd hs hp hf) (inv_nonneg.mpr hR.le))

end HighDimPolya

end
end

/-! ## Joint uniform moment statement for the D_p

The cutoff argument uses the two uniform moment estimates at t = 0.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set

def scalarMomentConstant : ℝ :=
  (10/3)*fractionalCommutatorConstant+(5/12)*(radialTranslationConstant+radialSquareTranslationConstant)

lemma scalarMomentConstant_nonneg : 0 ≤ scalarMomentConstant := by
  exact add_nonneg (mul_nonneg (by norm_num) fractionalCommutatorConstant_nonneg)
    (mul_nonneg (by norm_num) (add_nonneg radialTranslationConstant_nonneg radialSquareTranslationConstant_nonneg))

lemma radialDp_joint_moments {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 4 ≤ D ∧ ∀ d ≥ D, ∀ Ω : Set (Ambient d), ∀ hs : MeasurableSet Ω,
      ∀ _hp : 0 < volume Ω, ∀ _hf : volume Ω < ⊤,
        profileSquareMass/2-ε ≤ (∫ y in Ioi (0:ℝ), radialDp hs y) ∧
        (∫ y in Ioi (0:ℝ), (y^(-1/2:ℝ)+y)*radialDp hs y) ≤ scalarMomentConstant := by
  obtain ⟨D,hD⟩ := radialDp_layer_lower_epsilon hε
  refine ⟨max D 4, le_max_right _ _, fun d hd Ω hs hp hf => ?_⟩
  exact ⟨hD d ((le_max_left D 4).trans hd) Ω hs hp hf,
    radialDp_weighted_moment_uniform ((le_max_right D 4).trans hd) hs hp hf⟩

end HighDimPolya

end
end
