/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.SegmentTrace

/-! # Fourth Gaussian difference along the selected frame -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {Ω : Set (Ambient d)}
open scoped ComplexConjugate SchwartzMap

lemma projectedGaussian16_integral (J : Ambient d →L[ℝ] Ambient d)
    (hJ : ∀ x y, ⟪J x,y⟫_ℝ = ⟪x,J y⟫_ℝ) (b : ℝ) (v : Ambient d) :
    (∫ y, (freeHeatKernel d (1/4) y:ℂ) * planeWave v (projectedShift16 J b y)) =
      (exp (-(b^2 * ‖J v‖^2)):ℂ) := by
  let w := (2*b) • J v
  have he (y : Ambient d) : (freeHeatKernel d (1/4) y:ℂ) * planeWave v (projectedShift16 J b y) =
      ((π ^ (-(d:ℝ)/2):ℝ):ℂ) * Complex.exp (-1 * (‖y‖:ℂ)^2 + Complex.I * (⟪w,y⟫_ℝ:ℂ)) := by
    rw [freeHeatKernel_quarter,planeWave,projectedShift16,real_inner_smul_left,hJ,
      real_inner_comm (J v) y,Complex.ofReal_mul,Complex.ofReal_exp,mul_assoc,← Complex.exp_add]
    unfold w
    rw [real_inner_smul_left]
    congr 2
    push_cast
    ring
  simp_rw [he]
  rw [integral_const_mul,
    GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by norm_num : 0 < (1:ℂ).re),
    finrank_euclideanSpace_fin,div_one,Complex.I_sq]
  have hm : (π:ℂ) ^ ((d:ℂ) / 2) = ((π ^ ((d:ℝ) / 2):ℝ):ℂ) := by
    rw [Complex.ofReal_cpow pi_pos.le]
    push_cast
    rfl
  have hw : (-1:ℂ) * (‖w‖:ℂ)^2 / (4*1) = ((-(b^2 * ‖J v‖^2):ℝ):ℂ) := by
    unfold w
    rw [← Complex.ofReal_pow,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    push_cast
    ring
  rw [hm,hw,← mul_assoc,← Complex.ofReal_mul,← Real.rpow_add pi_pos]
  simp [show -(d:ℝ)/2 + d/2 = 0 by ring,Complex.ofReal_exp]

theorem smoothPosition16_fourier (J : Ambient d →L[ℝ] Ambient d)
    (hJ : ∀ x y, ⟪J x,y⟫_ℝ = ⟪x,J y⟫_ℝ) (b : ℝ)
    (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (v : Ambient d) :
    angularFourier (fun x => ((smoothPosition16 J b hs hf).value x:ℂ)) v =
      (exp (-(b^2 * ‖J v‖^2)):ℂ) * domainFourierIndicator Ω v := by
  unfold smoothPosition16 projectedSmooth16
  dsimp only
  rw [weightedShift16_angular J b hs hf (by unfold freeHeatKernel;fun_prop)
    (integrable_freeHeatKernel _ (by norm_num)),projectedGaussian16_integral J hJ]

def heatTime16 (j : ℕ) (ρ : ℝ) := Real.sqrt j / ρ

lemma heatTime16_pos {ρ : ℝ} (hρ : 0 < ρ) {j : ℕ} (hj : 0 < j) :
    0 < heatTime16 j ρ := by unfold heatTime16;positivity

lemma heatTime16_sq (j : ℕ) (ρ : ℝ) : heatTime16 j ρ ^ 2 = j / ρ^2 := by
  rw [heatTime16,div_pow,Real.sq_sqrt (by positivity)]

def signedCombination16 (α β : ℝ) (r s : SignedPositionData d) : SignedPositionData d :=
  ⟨fun x => α * r.value x + β * s.value x,
   (measurable_const.mul r.measurable).add (measurable_const.mul s.measurable),
   (r.integrable.const_mul α).add (s.integrable.const_mul β)⟩

lemma signedCombination16_fourier (α β : ℝ) (r s : SignedPositionData d) (v : Ambient d) :
    angularFourier (fun x => ((signedCombination16 α β r s).value x:ℂ)) v =
      α * angularFourier (fun x => (r.value x:ℂ)) v +
      β * angularFourier (fun x => (s.value x:ℂ)) v := by
  have hi (q : SignedPositionData d) :=
    angular_phase_integrable16 (f := fun x => (q.value x:ℂ)) (Complex.ofRealCLM.integrable_comp q.integrable) v
  rw [angularFourier,angularFourier,angularFourier,← integral_const_mul,← integral_const_mul,
    ← integral_add ((hi r).const_mul _) ((hi s).const_mul _)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp only [signedCombination16,Complex.ofReal_add,Complex.ofReal_mul];ring

lemma signedCombination16_norm (α β : ℝ) (r s : SignedPositionData d) :
    (∫ x, |(signedCombination16 α β r s).value x|) ≤
      |α| * (∫ x, |r.value x|) + |β| * (∫ x, |s.value x|) := by
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    (r.integrable.abs.const_mul _) (s.integrable.abs.const_mul _)]
  apply integral_mono (signedCombination16 α β r s).integrable.abs
    ((r.integrable.abs.const_mul _).add (s.integrable.abs.const_mul _))
  exact fun x => by simpa [signedCombination16,abs_mul] using abs_add_le (α * r.value x) (β * s.value x)

def fourthLow16 (q : ℕ → SignedPositionData d) :=
  signedCombination16 1 1 (signedCombination16 4 (-6) (q 1) (q 2))
    (signedCombination16 4 (-1) (q 3) (q 4))

lemma fourthLow16_norm {q : ℕ → SignedPositionData d} {C : ℝ}
    (h : ∀ j, 1 ≤ j → j ≤ 4 → (∫ x, |(q j).value x|) ≤ C) :
    (∫ x, |(fourthLow16 q).value x|) ≤ 15*C := by
  apply (signedCombination16_norm _ _ _ _).trans
  have ha := signedCombination16_norm 4 (-6) (q 1) (q 2)
  have hb := signedCombination16_norm 4 (-1) (q 3) (q 4)
  norm_num at ha hb ⊢
  linarith only [ha,hb,h 1 (by decide) (by decide), h 2 (by decide) (by decide),
    h 3 (by decide) (by decide), h 4 (by decide) (by decide)]

lemma FourierGradient16.linear {r r' s s' : SignedPositionData d} {e : Ambient d}
    (hr : FourierGradient16 r r' e) (hs : FourierGradient16 s s' e) (α β : ℝ) :
    FourierGradient16 (signedCombination16 α β r s) (signedCombination16 α β r' s') e := by
  intro v
  rw [signedCombination16_fourier,signedCombination16_fourier,hr,hs]
  ring

lemma FourierGradient16.fourth_low {q q' : ℕ → SignedPositionData d} {e : Ambient d}
    (h : ∀ j, 1 ≤ j → j ≤ 4 → FourierGradient16 (q j) (q' j) e) :
    FourierGradient16 (fourthLow16 q) (fourthLow16 q') e :=
  ((h 1 (by decide) (by decide)).linear (h 2 (by decide) (by decide)) 4 (-6)).linear
    ((h 3 (by decide) (by decide)).linear (h 4 (by decide) (by decide)) 4 (-1)) 1 1

variable {L : ℕ} (a : Fin L → Fin d) (ρ : ℝ)

def lowPosition16 (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :=
  fourthLow16 (fun j => smoothPosition16 (frameProj16 a) (heatTime16 j ρ) hs hf)

def highPosition16 (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) :=
  signedCombination16 1 (-1) (domainPositionData hs hf) (lowPosition16 a ρ hs hf)

def highFactor16 (v : Ambient d) := (1 - exp (-(‖frameProj16 a v‖^2 / ρ^2)))^4

theorem highPosition16_fourier (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (v : Ambient d) :
    angularFourier (fun x => ((highPosition16 a ρ hs hf).value x:ℂ)) v =
      (highFactor16 a ρ v:ℂ) * domainFourierIndicator Ω v := by
  have he (j : ℕ) :
      angularFourier (fun x => ((smoothPosition16 (frameProj16 a) (heatTime16 j ρ) hs hf).value x:ℂ)) v =
        (exp (-(‖frameProj16 a v‖^2/ρ^2)):ℂ)^j * domainFourierIndicator Ω v := by
    rw [smoothPosition16_fourier _ (frameProj16_symmetric a),heatTime16_sq,← Complex.ofReal_pow,
      ← Real.exp_natCast_mul]
    congr 3
    ring
  have hd : angularFourier (fun x => ((domainPositionData hs hf).value x:ℂ)) v =
      domainFourierIndicator Ω v := by
    rw [domainFourierIndicator_eq hs]
    congr 1
    funext x
    by_cases hx : x∈Ω <;> simp [domainPositionData,hx]
  simp only [highPosition16,lowPosition16,fourthLow16,signedCombination16_fourier,hd,he,highFactor16]
  push_cast
  ring

lemma highFactor16_bounds (v : Ambient d) :
    0 ≤ highFactor16 a ρ v ∧
    highFactor16 a ρ v ≤ min 1 (‖frameProj16 a v‖^2 / ρ^2)^4 := by
  have h : 0 ≤ ‖frameProj16 a v‖^2 / ρ^2 := by positivity
  have hn := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)
  unfold highFactor16
  refine ⟨by positivity,pow_le_pow_left₀ (sub_nonneg.mpr hn) (le_min ?_ ?_) 4⟩
  · exact sub_le_self _ (exp_pos _).le
  · linarith only [Real.add_one_le_exp (-(‖frameProj16 a v‖^2 / ρ^2))]

lemma highFactor16_zero {v : Ambient d} (hv : frameProj16 a v = 0) :
    highFactor16 a ρ v = 0 := by simp [highFactor16,hv]

lemma highPosition16_split (hs : MeasurableSet Ω) (hf : volume Ω < ⊤) (x : Ambient d) :
    (domainPositionData hs hf).value x =
      (highPosition16 a ρ hs hf).value x + (lowPosition16 a ρ hs hf).value x := by
  dsimp only [highPosition16,signedCombination16]
  ring

end HighDimPolya.Quantitative
end
end
