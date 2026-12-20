/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Center.Coarse
public import HighDimPolya.Center.Distribution
import Mathlib.Tactic

/-! # Localizing the central contribution -/

/-! ## Center Section -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

private theorem center_sum_sq {ι : Type*} [Fintype ι] (value : ι→ℝ)
    (h : ∀ index, |value index|≤1/4) :
    (∑ index, value index^2)≤(Fintype.card ι:ℝ)/16 := by
  calc
    _ ≤ ∑ _index : ι, (1/4:ℝ)^2 := by
      apply Finset.sum_le_sum
      intro index _
      rw [← sq_abs (value index)]
      exact pow_le_pow_left₀ (abs_nonneg _) (h index) 2
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

theorem center_geometry {d K : ℕ} (hK : 0<K)
    (retained : Fin K → Fin d) (t R : ℝ) (hR : R^2=(K:ℝ)/2) (width : Fin d → ℝ)
    (hw : ∀ coord, width coord≤1/10)
    (r : Ambient d) (hr : r∈allowedFrequencyShifts width) {ξ : Ambient d}
    (hcenter : ∀ coord,|ξ coord|≤1/10) :
    ‖ξ+r‖^2≤(d:ℝ)/16 ∧ gradientLiftWeight R retained ξ≤1 ∧
      profileSlope t*(d:ℝ)/4 ≤ liftedTrialSymbol ((d:ℝ)/2) t R retained r ξ := by
  have hshift (coord : Fin d) : |(ξ+r) coord|≤1/4 := by
    rw [PiLp.add_apply]
    have h := (abs_add_le (ξ coord) (r coord)).trans (add_le_add (hcenter coord) ((hr coord).trans (hw coord)))
    linarith only [h]
  have hnorm : ‖ξ+r‖^2≤(d:ℝ)/16 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs]
    simpa only [Fintype.card_fin] using center_sum_sq (fun coord => (ξ+r) coord) hshift
  have hB : gradientLiftWeight R retained ξ≤1 := by
    have hK' : 0<(K:ℝ) := by exact_mod_cast hK
    have hsq (idx : Fin K) : |⟪ξ,coordinate (retained idx)⟫_ℝ|≤1/4 := by
      rw [inner_primary_axis]
      exact (hcenter (retained idx)).trans (by norm_num)
    have hsum : ∑ idx : Fin K, ⟪ξ,coordinate (retained idx)⟫_ℝ^2 ≤ (K:ℝ)/16 := by
      simpa only [Fintype.card_fin] using center_sum_sq _ hsq
    unfold gradientLiftWeight
    rw [hR,show (2:ℝ)*((K:ℝ)/2)=K by ring]
    have hh : (∑ idx : Fin K, ⟪ξ,coordinate (retained idx)⟫_ℝ^2)/(K:ℝ) ≤ 1/16 :=
      (div_le_iff₀ hK').2 (by linarith only [hsum])
    linarith only [hh]
  refine ⟨hnorm,hB,?_⟩
  let B := (⟨gradientLiftWeight R retained ξ,gradientLiftWeight_pos R retained ξ⟩ : {b : ℝ // 0<b})
  let s := ‖ξ+r‖^2-(d:ℝ)/2
  let q := liftedTrialSymbol ((d:ℝ)/2) t R retained r ξ
  have hb : B.val≤1 := hB
  have hq : 0<q := liftedTrialSymbol_pos _ _ _ _ _ _
  have hs : (d:ℝ)/4≤-s := by dsimp only [s]; linarith only [hnorm,Nat.cast_nonneg (α := ℝ) d]
  have ht := liftedProfile_tangent t B s
  have ht' : profileSlope t*(-s)≤B.val*(q-profile t) := by
    change -profileSlope t*s ≤ B.val*(q-profile t) at ht
    simpa only [mul_neg,neg_mul] using ht
  have htop : B.val*(q-profile t)≤q :=
    (mul_le_mul_of_nonneg_left (sub_le_self _ (profile_pos t).le) B.property.le).trans
      (mul_le_of_le_one_left hq.le hb)
  have h := (mul_le_mul_of_nonneg_left hs (profileSlope_pos t).le).trans (ht'.trans htop)
  calc
    _ = profileSlope t*((d:ℝ)/4) := by ring
    _ ≤ _ := h

variable {d K : ℕ}

structure CenterSection (F : QuantumFrame d K) (b : QuantumWindow d) (ρ δ l : ℝ) where
  r : Ambient d
  hr : r∈allowedFrequencyShifts F.width
  hw : ∀ i,F.width i≤1/10
  central : CentralWindow b ρ
  hδ : 0<δ
  hδl : δ≤l
  hρ : 0<ρ
  large : max 1 (2*l)≤profileSlope F.t*(d:ℝ)/4
  hd : 24≤d

def centerPencilScale (t : ℝ) (d : ℕ) := 36*coarseRadius t d + 2

namespace CenterSection
variable {F : QuantumFrame d K} {b : QuantumWindow d} {ρ δ l : ℝ} (D : CenterSection F b ρ δ l)

def q := liftedTrialSymbol ((d:ℝ)/2) F.t F.R F.e D.r
def p (ξ : Ambient d) := realRationalCorrection l (D.q ξ)/(1+gradientLiftWeight F.R F.e ξ)
def distLaw (D : CenterSection F b ρ δ l) (sign : Bool) : CenterLaw d where
  hd := le_trans (by decide) D.hd
  sign := sign
  C := centerPencilScale F.t d
  large := le_add_of_nonneg_left (mul_nonneg (by norm_num) (coarseRadius_pos _ _).le)

theorem hl (D : CenterSection F b ρ δ l) : 0<l := D.hδ.trans_le D.hδl

theorem geometry {ξ : Ambient d} (hξ : b.val ξ≠0) :
    ‖ξ+D.r‖^2≤(d:ℝ)/16 ∧ gradientLiftWeight F.R F.e ξ≤1 ∧ max 1 (2*l)≤D.q ξ := by
  obtain ⟨h1,h2,h3⟩ := center_geometry F.hK F.e F.t F.R F.lift_sq F.width D.hw D.r D.hr
    (D.central.support ξ hξ)
  exact ⟨h1,h2,D.large.trans h3⟩

theorem q_pos (ξ : Ambient d) : 0<D.q ξ := liftedTrialSymbol_pos _ _ _ _ _ _

theorem q_le (ξ : Ambient d) : D.q ξ≤coarseRadius F.t d := by
  have hL : 0<2/profileRatio F.t := by positivity [profileRatio_pos F.t]
  apply (liftedTrialSymbol_bound _ _ _ _ _ _).trans
  rw [abs_of_nonneg (by positivity : 0≤(d:ℝ)/2)]
  unfold coarseRadius
  have he := profile_le_abs_add_one (F.t+2*((d:ℝ)/2))
  have he' := abs_add_le F.t (2*((d:ℝ)/2))
  rw [abs_of_nonneg (by positivity : 0≤2*((d:ℝ)/2))] at he'
  linarith [abs_nonneg F.t,profile_pos F.t]

theorem p_nn (ξ : Ambient d) : 0≤D.p ξ :=
  div_nonneg (realRationalCorrection_nonneg (D.q_pos ξ).le)
    (add_nonneg zero_le_one (gradientLiftWeight_pos _ _ _).le)

theorem p_le (ξ : Ambient d) : D.p ξ≤ min 1 (D.q ξ) :=
  (div_le_self (realRationalCorrection_nonneg (D.q_pos ξ).le)
    (le_add_of_nonneg_right (gradientLiftWeight_pos _ _ _).le)).trans
    (realRationalCorrection_le D.hl (D.q_pos ξ).le)

theorem p_large {ξ : Ambient d} (hξ : b.val ξ≠0) : 1/36≤D.p ξ := by
  obtain ⟨_,hB,h⟩ := D.geometry hξ
  apply (le_div_iff₀ (add_pos zero_lt_one (gradientLiftWeight_pos _ _ _))).mpr
  have hh := realRationalCorrection_large_lower D.hl ((le_max_left _ _).trans h)
    ((le_max_right _ _).trans h)
  linarith only [hB,hh]

include D in
theorem local_ge {ξ : Ambient d} (hξ : b.val ξ≠0) : 1≤F.localMajorant b ξ := by
  rw [QuantumFrame.localMajorant,ite_eq_left hξ]
  exact ((le_max_left _ _).trans (D.geometry hξ).2.2).trans
    (liftedTrialSymbol_le_sourceShiftMajorant _ _ _ _ F.hM _ (fun i => (F.hw i).le) ξ _ D.hr)

end CenterSection
end HighDimPolya

end
end

/-! ## Center Chords -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

lemma center_profile_lip (x y : ℝ) : |profile x-profile y|≤|x-y| := by
  wlog h : y≤x generalizing x y
  · rw [abs_sub_comm,abs_sub_comm x]
    exact this y x (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr (strictMono_profile.monotone h)),
    abs_of_nonneg (sub_nonneg.mpr h)]
  exact (profile_sub_le_slope h).trans
    (mul_le_of_le_one_right (sub_nonneg.mpr h) (profileSlope_lt_one _).le)

lemma center_ratio_lip (x y : ℝ) {B C : ℝ} (hb : 1/2≤B) (hc : 1/2≤C) :
    |x/B-y/C|≤2*|x-y|+4*|y| *|B-C| := by
  have hb' : 0<B := by linarith
  have hc' : 0<C := by linarith
  rw [show x/B-y/C=(x-y)/B-y*(B-C)/(B*C) by field_simp; ring]
  apply (abs_sub _ _).trans
  rw [abs_div,abs_div,abs_of_pos hb',abs_of_pos (mul_pos hb' hc'),abs_mul]
  apply add_le_add
  · rw [div_le_iff₀ hb']
    nlinarith only [mul_le_mul_of_nonneg_right hb (abs_nonneg (x-y))]
  rw [div_le_iff₀ (mul_pos hb' hc')]
  have hh := mul_le_mul hb hc (by norm_num) hb'.le
  nlinarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg (abs_nonneg y) (abs_nonneg (B-C)))]

def centerQChord (d : ℕ) := 10*((d:ℝ)+2)
def centerPChord (d : ℕ) (δ : ℝ) := 2*(1+4/δ)*centerQChord d+4

namespace CenterSection
variable {d K : ℕ} {F : QuantumFrame d K} {b : QuantumWindow d} {ρ δ l : ℝ}
  (D : CenterSection F b ρ δ l) {ξ η : Ambient d}

include D in
theorem weight_chord (hx : b.val ξ≠0) (hy : b.val η≠0) :
    |gradientLiftWeight F.R F.e ξ-gradientLiftWeight F.R F.e η|≤‖ξ-η‖ := by
  have hk : 0<(K:ℝ) := by exact_mod_cast F.hK
  simp only [gradientLiftWeight,F.lift_sq,inner_primary_axis,add_sub_add_left_eq_sub,
    ← sub_div,show (2:ℝ)*((K:ℝ)/2)=K by ring,abs_div,abs_of_pos hk,← Finset.sum_sub_distrib]
  rw [div_le_iff₀ hk]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin K,‖ξ-η‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [sq_sub_sq,abs_mul]
      have he := (abs_add_le (ξ (F.e i)) (η (F.e i))).trans (add_le_add
        (D.central.support _ hx _) (D.central.support _ hy _))
      apply (mul_le_of_le_one_left (abs_nonneg _) (he.trans (by norm_num))).trans
      simpa only [PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (ξ-η) (F.e i)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

theorem q_chord (hx : b.val ξ≠0) (hy : b.val η≠0) :
    |D.q ξ-D.q η|≤centerQChord d*‖ξ-η‖ := by
  obtain ⟨hx1,hx2,_⟩ := D.geometry hx
  obtain ⟨hy1,hy2,_⟩ := D.geometry hy
  have hr : |‖ξ+D.r‖^2-‖η+D.r‖^2|≤((d:ℝ)+2)*‖ξ-η‖ := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hh := abs_norm_sub_norm_le (ξ+D.r) (η+D.r)
    rw [add_sub_add_right_eq_sub] at hh
    exact mul_le_mul (by nlinarith only [hx1,hy1,sq_nonneg (‖ξ+D.r‖-1),sq_nonneg (‖η+D.r‖-1),Nat.cast_nonneg (α:=ℝ) d]) hh (abs_nonneg _) (by positivity)
  have hs : |‖η+D.r‖^2-(d:ℝ)/2|≤(d:ℝ) := by
    rw [abs_le]
    constructor <;> linarith only [hy1,sq_nonneg ‖η+D.r‖,Nat.cast_nonneg (α:=ℝ) d]
  simp only [q,liftedTrialSymbol,liftedProfile,dite_eq_left hx2,dite_eq_left hy2,smallLiftedProfile]
  apply (center_profile_lip _ _).trans
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  apply (center_ratio_lip _ _ (gradientLiftWeight_half_le _ _ _) (gradientLiftWeight_half_le _ _ _)).trans
  rw [sub_sub_sub_cancel_right]
  have h' := mul_le_mul hs (D.weight_chord hx hy) (abs_nonneg _) (Nat.cast_nonneg _)
  unfold centerQChord
  nlinarith only [h',hr,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (norm_nonneg (ξ-η)),norm_nonneg (ξ-η)]

theorem p_chord (hx : b.val ξ≠0) (hy : b.val η≠0) :
    |D.p ξ-D.p η|≤centerPChord d δ*‖ξ-η‖ := by
  have hr := rationalCorrection_lipschitz D.hl (z:=(D.q ξ:ℂ)) (w:=(D.q η:ℂ))
    (D.q_pos ξ).le (D.q_pos η).le
  rw [rationalCorrection_ofReal,rationalCorrection_ofReal,← Complex.ofReal_sub,
    ← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at hr
  have ht := hr.trans (mul_le_mul (add_le_add_right (div_le_div_of_nonneg_left
    (by norm_num : (0:ℝ)≤4) D.hδ D.hδl) 1) (D.q_chord hx hy) (abs_nonneg _)
      (by positivity [D.hδ]))
  have hu := (realRationalCorrection_le D.hl (D.q_pos η).le).trans (min_le_left _ _)
  unfold p
  apply (center_ratio_lip _ _ (by linarith [gradientLiftWeight_pos F.R F.e ξ])
    (by linarith [gradientLiftWeight_pos F.R F.e η])).trans
  rw [add_sub_add_left_eq_sub,abs_of_nonneg (realRationalCorrection_nonneg (D.q_pos η).le)]
  unfold centerPChord
  nlinarith only [ht,mul_le_mul hu (D.weight_chord hx hy) (abs_nonneg _) zero_le_one]

end CenterSection
end HighDimPolya

end
end

/-! ## Center Localization -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {d K : ℕ}

lemma center_window_product_lip (b : QuantumWindow d) (u : Ambient d → ℝ) {C L : ℝ}
    (hc : 0≤C) (hl : 0≤ L)
    (hu : ∀ ξ,b.val ξ≠0 → |u ξ|≤C)
    (hd : ∀ ξ η,b.val ξ≠0 → b.val η≠0 → |u ξ-u η|≤L*‖ξ-η‖)
    (ξ η : Ambient d) :
    |u ξ*b.val ξ^2-u η*b.val η^2|≤2*C*|b.val ξ-b.val η|+L*‖ξ-η‖ := by
  have hb : |b.val ξ^2-b.val η^2|≤2*|b.val ξ-b.val η| := by
    rw [sq_sub_sq,abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
      ((add_le_add (b.bound ξ) (b.bound η)).trans_eq (by norm_num))) (abs_nonneg _)
  have hh := mul_nonneg hl (norm_nonneg (ξ-η))
  by_cases hy : b.val η=0
  · by_cases hx : b.val ξ=0
    · rw [hx,hy]; simp [hh]
    have h := mul_le_mul (hu ξ hx) hb (abs_nonneg _) hc
    rw [hy,zero_pow (by decide : 2≠0),mul_zero,sub_zero,abs_mul]
    rw [hy,zero_pow (by decide : 2≠0),sub_zero] at h
    nlinarith only [h,hh]
  have h := mul_le_mul (hu η hy) hb (abs_nonneg _) hc
  rw [show u ξ*b.val ξ^2-u η*b.val η^2=
    u η*(b.val ξ^2-b.val η^2)+(u ξ-u η)*b.val ξ^2 by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  refine add_le_add (h.trans_eq (by ring)) ?_
  by_cases hx : b.val ξ=0
  · simpa [hx] using hh
  apply (mul_le_of_le_one_right (abs_nonneg _) _).trans (hd ξ η hx hy)
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (b.bound ξ)

def centerChord (t δ : ℝ) (d : ℕ) :=
  (centerPencilScale t d+1)*centerPChord d δ+centerQChord d

def centerControlCost (t ρ δ : ℝ) (d : ℕ) :=
  centerPencilScale t d + 2*centerPencilScale t d*primaryPathDerivativeBound d 0 ρ + centerChord t δ d

theorem centerPencilScale_pos (t : ℝ) (d : ℕ) : 0<centerPencilScale t d := by
  unfold centerPencilScale
  positivity [coarseRadius_pos t d]

theorem centerPChord_nn (d : ℕ) {δ : ℝ} (hδ : 0<δ) : 0≤centerPChord d δ := by
  unfold centerPChord centerQChord
  positivity

theorem centerChord_nn (t : ℝ) (d : ℕ) {δ : ℝ} (hδ : 0<δ) : 0≤centerChord t δ d := by
  have := centerPChord_nn d hδ
  unfold centerChord centerQChord
  positivity [centerPencilScale_pos t d]

namespace CenterSection
variable {F : QuantumFrame d K} {b : QuantumWindow d} {ρ δ l : ℝ} (D : CenterSection F b ρ δ l)

include D in
theorem localize (u : Ambient d → ℝ) (hm : Measurable u)
    (hu : ∀ ξ,b.val ξ≠0 → 0≤u ξ ∧ u ξ≤centerPencilScale F.t d)
    (hd : ∀ ξ η,b.val ξ≠0 → b.val η≠0 → |u ξ-u η|≤centerChord F.t δ d*‖ξ-η‖) :
    ∃ g : PencilSymbol d,(∀ ξ,g.val ξ=u ξ*b.val ξ^2) ∧
      PencilControl g (F.localMajorant b) (centerControlCost F.t ρ δ d) := by
  let C := centerPencilScale F.t d
  let f := fun ξ => u ξ*b.val ξ^2
  have hc : 0≤C := (centerPencilScale_pos _ _).le
  have hf : Measurable f := hm.mul (b.meas.pow_const 2)
  have hn (ξ) : 0≤f ξ ∧ f ξ≤C := by
    by_cases h : b.val ξ=0
    · simp [f,h,hc]
    obtain ⟨hl,hh⟩ := hu ξ h
    refine ⟨mul_nonneg hl (sq_nonneg _),(mul_le_of_le_one_right hl ?_).trans hh⟩
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (b.bound ξ)
  have hj (ξ) (hx : f ξ≠0) : 1≤F.localMajorant b ξ := by
    exact D.local_ge (fun h => hx (by simp [f,h]))
  have hi : Integrable f (angularFrequencyMeasure d) := by
    apply ((F.localMajorant_integrable b).const_mul C).mono' hf.aestronglyMeasurable
    filter_upwards with ξ
    rw [Real.norm_of_nonneg (hn ξ).1]
    by_cases hx : f ξ=0
    · rw [hx]; exact mul_nonneg hc (F.localMajorant_nn b _)
    exact (hn ξ).2.trans (le_mul_of_one_le_right hc (hj ξ hx))
  have hl := centerChord_nn F.t d D.hδ
  have hp := primaryPathDerivativeBound_nonneg d 0 D.hρ
  have hu' (ξ) (h : b.val ξ≠0) : |u ξ|≤C := by
    rw [abs_of_nonneg (hu ξ h).1]
    exact (hu ξ h).2
  let g : PencilSymbol d := ⟨⟨f,hf,fun ξ => (hn ξ).1,hi⟩,C,fun ξ => (hn ξ).2⟩
  have hk : C≤centerControlCost F.t ρ δ d :=
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hc) hp)).trans
      (le_add_of_nonneg_right hl)
  refine ⟨g,fun _ => rfl,hc.trans hk,fun ξ => (hn ξ).2.trans hk,?_,hj,F.localMajorant_nn b⟩
  intro ξ η
  refine (center_window_product_lip b u hc hl hu' hd ξ η).trans ?_
  have hh := mul_le_mul_of_nonneg_left (D.central.lip ξ η) (show 0≤2*C by positivity)
  change _ ≤ (C+2*C*primaryPathDerivativeBound d 0 ρ+centerChord F.t δ d)*‖ξ-η‖
  nlinarith only [hh,mul_nonneg hc (norm_nonneg (ξ-η))]

end CenterSection
end HighDimPolya

end
end

/-! ## Center Realization -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

namespace CenterSection
variable {d K : ℕ} {F : QuantumFrame d K} {b : QuantumWindow d} {ρ δ l : ℝ}
  (D : CenterSection F b ρ δ l)

def actual (hdim : 4*(1+4/l)≤(d:ℝ)) (sign : Bool) (x : ℝ) :=
  ((F.corrected D.hl hdim sign).sym (D.r,x)).mask b.val b.meas b.bound

theorem actual_eq (hdim : 4*(1+4/l)≤(d:ℝ)) (sign : Bool) :
    ∀ᵐ x ∂pairedCoordinateLaw 1,∀ ξ,(D.actual hdim sign x).val ξ =
      (D.q ξ+physicalCenterRealGamma d sign x*D.p ξ)*b.val ξ^2 := by
  have hX : ∀ᵐ x ∂pairedCoordinateLaw 1, |x|≤1/2 := by
    apply (ae_withDensity_iff (pairedCoordinateDensity_contDiff 1).continuous.measurable.ennreal_ofReal).2
    filter_upwards with x hx
    exact (pairedCoordinateDensity_support (by norm_num : (0:ℝ)<1)
      (fun he => hx (by rw [he,ENNReal.ofReal_zero]))).le
  filter_upwards [hX] with x hx ξ
  simp only [actual,QuantumFrame.corrected,physicalCenterFamily,IntegrableQuantumSymbol.mask,
    physicalQuantumSymbol,physicalQuantumValue,realCorrectedProfile,boundedFrequency_eq _ D.hr,
    boundedCenter_eq hx,p,q]
  ring

theorem realization (hdim : 4*(1+4/l)≤(d:ℝ)) (sign : Bool) :
    let Y := centerControlCost F.t ρ δ d
    ∃ g h : PencilSymbol d, (∀ ξ,g.val ξ≤1) ∧
      PencilControl g (F.localMajorant b) Y ∧ PencilControl h (F.localMajorant b) Y ∧
      ∀ᵐ x ∂pairedCoordinateLaw 1,∀ ξ,(D.actual hdim sign x).val ξ =
        (D.distLaw sign).law.scale x*g.val ξ-h.val ξ := by
  intro Y
  let C := centerPencilScale F.t d
  have hc : 0<C := centerPencilScale_pos _ _
  have hc' : 2≤C := (D.distLaw sign).large
  have hq : Measurable D.q := measurable_liftedTrialSymbol _ _ _ _ _
  have hp : Measurable D.p := by
    have hh := (continuous_gradientLiftWeight F.R F.e).measurable
    unfold p realRationalCorrection
    fun_prop
  have h₁ := centerPChord_nn d D.hδ
  have h₂ : 0≤centerQChord d := by unfold centerQChord; positivity
  obtain ⟨g,hg,ht⟩ := D.localize D.p hp
    (fun ξ _ => ⟨D.p_nn ξ,((D.p_le ξ).trans (min_le_left _ _)).trans (by linarith only [hc'])⟩)
    (fun ξ η hx hy => (D.p_chord hx hy).trans
      (mul_le_mul_of_nonneg_right (by
        change _ ≤ (C+1)*centerPChord d δ+centerQChord d
        nlinarith only [mul_nonneg hc.le h₁,h₂]) (norm_nonneg _)))
  have hu (ξ) (hx : b.val ξ≠0) : 0≤C*D.p ξ-D.q ξ ∧ C*D.p ξ-D.q ξ≤C := by
    constructor
    · have hh := mul_le_mul_of_nonneg_left (D.p_large hx) hc.le
      have he : coarseRadius F.t d ≤ C*(1/36) := by dsimp only [C,centerPencilScale]; linarith
      exact sub_nonneg.mpr ((D.q_le ξ).trans (he.trans hh))
    · exact (sub_le_self _ (D.q_pos ξ).le).trans
        (mul_le_of_le_one_right hc.le ((D.p_le ξ).trans (min_le_left _ _)))
  have hd (ξ η) (hx : b.val ξ≠0) (hy : b.val η≠0) :
      |C*D.p ξ-D.q ξ-(C*D.p η-D.q η)|≤centerChord F.t δ d*‖ξ-η‖ := by
    rw [show C*D.p ξ-D.q ξ-(C*D.p η-D.q η)=C*(D.p ξ-D.p η)-(D.q ξ-D.q η) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos hc]
    change _ ≤ ((C+1)*centerPChord d δ+centerQChord d)*‖ξ-η‖
    nlinarith only [mul_le_mul_of_nonneg_left (D.p_chord hx hy) hc.le,D.q_chord hx hy,
      mul_nonneg h₁ (norm_nonneg (ξ-η))]
  obtain ⟨h,hh,hu'⟩ := D.localize (fun ξ => C*D.p ξ-D.q ξ) ((hp.const_mul _).sub hq) hu hd
  refine ⟨g,h,?_,ht,hu',?_⟩
  · intro ξ
    rw [hg]
    refine (mul_le_of_le_one_right (D.p_nn ξ) ?_).trans ((D.p_le ξ).trans (min_le_left _ _))
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (b.bound ξ)
  filter_upwards [D.actual_eq hdim sign] with x hx ξ
  rw [hx,hg,hh]
  change _ = (C+physicalCenterRealGamma d sign x)*_ - _
  ring

end CenterSection
end HighDimPolya

end
end
