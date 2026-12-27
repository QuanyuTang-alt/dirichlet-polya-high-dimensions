/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.ComplexProfile
import Mathlib.Tactic

/-! # Sectorial continuation along quadratic lines -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology Real ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

def directionBox16 : Set ℂ := Ioo (-1) 2 ×ℂ Ioo (-2) 2

lemma parameterBox_subset : parameterBox ⊆ directionBox16 := by
  intro z hz
  exact ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,
    ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩

def phase16 (a b c : ℝ) (z : ℂ) : ℂ := (a:ℂ) - b*z - c*z^2

theorem phase16_real (a b c x : ℝ) : phase16 a b c x = ((a-b*x-c*x^2:ℝ):ℂ) := by
  simp [phase16]

theorem phase16_re (a b c : ℝ) (z : ℂ) :
    (phase16 a b c z).re = a-b*z.re-c*z.re^2+c*z.im^2 := by
  simp only [phase16,Complex.sub_re,Complex.ofReal_im,Complex.ofReal_re,pow_two,
    Complex.mul_re]
  ring

theorem phase16_im (a b c : ℝ) (z : ℂ) :
    (phase16 a b c z).im = -(b+2*c*z.re)*z.im := by
  simp only [phase16,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,pow_two,
    Complex.mul_im]
  ring

lemma phase16_deriv (a b c : ℝ) (z : ℂ) :
    HasDerivAt (phase16 a b c) (-(b:ℂ)-c*(2*z)) z := by
  have h := (((hasDerivAt_id' z).const_mul (b:ℂ)).const_sub (a:ℂ)).sub
    (((hasDerivAt_id' z).pow 2).const_mul (c:ℂ))
  simpa only [mul_one,Nat.cast_ofNat,Nat.reduceSub,pow_one] using! h

lemma phase16_im_bound {z : ℂ} (hz : z ∈ directionBox16) (a : ℝ) {b c : ℝ}
    (hbc : |b|+4*|c| ≤ 1/2) : |(phase16 a b c z).im| ≤ 1 := by
  have hx : |z.re| ≤ 2 := abs_le.mpr ⟨by linarith [hz.1.1],hz.1.2.le⟩
  have hy : |z.im| ≤ 2 := abs_le.mpr ⟨hz.2.1.le,hz.2.2.le⟩
  rw [phase16_im,abs_mul,abs_neg]
  have h : |b+2*c*z.re| ≤ 1/2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [mul_le_mul_of_nonneg_left hx (abs_nonneg c)]
  exact (mul_le_mul h hy (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

lemma phase16_re_bound {z : ℂ} (hz : z ∈ directionBox16) (a : ℝ) {b c : ℝ}
    (hbc : |b|+4*|c| ≤ 1/2) : (phase16 a b c z).re ≤ a+1 := by
  have hx : |z.re| ≤ 2 := abs_le.mpr ⟨by linarith [hz.1.1],hz.1.2.le⟩
  have hy : |z.im| ≤ 2 := abs_le.mpr ⟨hz.2.1.le,hz.2.2.le⟩
  have h (x : ℝ) (hx : |x| ≤ 2) : |c*x^2| ≤ |c| * 4 := by
    rw [abs_mul,abs_pow]
    gcongr
    exact (pow_le_pow_left₀ (abs_nonneg _) hx 2).trans_eq (by norm_num)
  have hb : |b*z.re| ≤ |b| * 2 := by rw [abs_mul]; gcongr
  rw [phase16_re]
  linarith [(abs_le.mp hb).1,(abs_le.mp (h _ hx)).1,(abs_le.mp (h _ hy)).2]

theorem phase16_sector {z : ℂ} (hz : z ∈ parameterBox) (a : ℝ) {b c β : ℝ}
    (hβ : 0 ≤ β) (hbc : |b|+4*|c| ≤ 1/2) (hlo : 8*β ≤ b + 2*c*z.re) :
    sectorWeight (β*z.im) (complexProfile16 (phase16 a b c z)) ≤ 0 := by
  apply complexProfile16_sector (mul_nonneg hβ hz.2.1) _
    (neg_le_abs _ |>.trans (phase16_im_bound (parameterBox_subset hz) a hbc))
  rw [phase16_im]
  linarith [mul_le_mul_of_nonneg_right hlo hz.2.1]

section
variable {d : ℕ}

def quadraticSymbol16 (p a b c : Ambient d → ℝ) (z : ℂ) (ξ : Ambient d) : ℂ :=
  (p ξ:ℂ) * complexProfile16 (phase16 (a ξ) (b ξ) (c ξ) z)

def quadraticSlope16 (p a b c : Ambient d → ℝ) (z : ℂ) (ξ : Ambient d) : ℂ :=
  let w := phase16 (a ξ) (b ξ) (c ξ) z
  (p ξ:ℂ) * ((complexQ16 w * complexProfile16 w) * (-(b ξ:ℂ)-c ξ*(2*z)))

theorem quadraticSymbol16_deriv {p a b c : Ambient d → ℝ} {z : ℂ}
    (hz : z ∈ directionBox16) {ξ : Ambient d}
    (hbc : p ξ ≠ 0 → |b ξ| + 4*|c ξ| ≤ 1/2) :
    HasDerivAt (fun w => quadraticSymbol16 p a b c w ξ)
      (quadraticSlope16 p a b c z ξ) z := by
  by_cases h : p ξ = 0
  · simp only [quadraticSymbol16,quadraticSlope16,h,Complex.ofReal_zero,zero_mul]
    exact hasDerivAt_const _ _
  exact ((complexProfile16_deriv (phase16_im_bound hz (a ξ) (hbc h))).comp z
    (phase16_deriv _ _ _ _)).const_mul _

/-- A path for a cutoff times the analytic profile of a quadratic argument.
There are no phase restrictions where the cutoff is zero. -/
theorem quadraticSymbol16_path {p a b c : Ambient d → ℝ} {g : ℝ → Ambient d → ℝ}
    (hp : Continuous p) (hp' : ∀ ξ, p ξ ∈ Icc 0 1) (hs : HasCompactSupport p)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hg : ∀ x ∈ Icc (0:ℝ) 1, ∀ ξ, g x ξ = p ξ * profile16 (a ξ - b ξ*x - c ξ*x^2))
    {β : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1)
    (hbc : ∀ ξ, p ξ ≠ 0 → |b ξ| + 4*|c ξ| ≤ 1/2)
    (hlo : ∀ ξ, p ξ ≠ 0 → ∀ x ∈ Icc (0:ℝ) 1, 8*β ≤ b ξ + 2*c ξ*x) :
    ∃ D : SectorialSymbol g β, ∀ z ∈ parameterBox,
      (D.Q z : Ambient d → ℂ) =ᵐ[angularFrequencyMeasure d] quadraticSymbol16 p a b c z := by
  let μ := angularFrequencyMeasure d
  obtain ⟨C,hC⟩ := (show IsCompact (tsupport p) from hs).exists_bound_of_continuousOn ha.continuousOn
  let f := quadraticSymbol16 p a b c
  let slope := quadraticSlope16 p a b c
  have hf (z : ℂ) : Measurable (f z) := by
    unfold f quadraticSymbol16 complexProfile16 phase16 profileDen16
    fun_prop
  have hm (z : ℂ) : Measurable (slope z) := by
    unfold slope quadraticSlope16
    simp only [complexQ16,complexProfile16,phase16,profileDen16]
    fun_prop
  have ht : IsOpen directionBox16 := isOpen_Ioo.reProdIm isOpen_Ioo
  have hbase : (0:ℂ) ∈ directionBox16 := ⟨by norm_num,by norm_num⟩
  have hbd (z : ℂ) (hz : z ∈ directionBox16) (ξ : Ambient d) :
      ‖f z ξ‖ ≤ 2 * profile16 (C+1) := by
    by_cases hx : p ξ = 0
    · simp only [f,quadraticSymbol16,hx,Complex.ofReal_zero,zero_mul,norm_zero]
      exact mul_nonneg (by norm_num) (profile16_pos _).le
    have ha' : a ξ ≤ C :=
      (le_abs_self (a ξ)).trans (by simpa using hC ξ (subset_tsupport p hx))
    unfold f
    rw [quadraticSymbol16,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (hp' ξ).1]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hp' ξ).2).trans
      ((complexProfile16_norm (phase16_im_bound hz (a ξ) (hbc ξ hx))).trans ?_)
    exact mul_le_mul_of_nonneg_left (strictMono_profile16.monotone
      ((phase16_re_bound hz _ (hbc ξ hx)).trans (by linarith))) (by norm_num)
  have he := complex_lp_top_holomorphic_restrict μ MeasurableSet.univ ht 0 hbase f slope hf hm
    (fun _ hz ξ _ => quadraticSymbol16_deriv hz (hbc ξ))
    (mul_nonneg (by norm_num) (profile16_pos _).le) (fun z hz ξ _ => hbd z hz ξ)
  dsimp only at he
  rw [Measure.restrict_univ] at he
  obtain ⟨Q,hQ,hfQ⟩ := he
  have hq (z : ℂ) (hz : z ∈ parameterBox) : (Q z : Ambient d → ℂ) =ᵐ[μ] f z :=
    (hfQ z (parameterBox_subset hz)).1
  have hμ : angularFrequencyMeasure d (tsupport p) < ⊤ := by
    rw [angularFrequencyMeasure,smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (show IsCompact (tsupport p) from hs).measure_lt_top
  refine ⟨⟨Q,?_,tsupport p,(isClosed_tsupport _).measurableSet,
    hμ,?_,
    hQ.continuousOn.mono parameterBox_subset,?_,hβ,hβ',?_⟩,hq⟩
  · intro x hx
    filter_upwards [hq x (parameterBox_real hx)] with ξ hξ
    rw [hξ,hg x hx]
    simp only [f,quadraticSymbol16,phase16_real,complexProfile16_real,Complex.ofReal_mul]
  · intro z hz
    filter_upwards [hq z hz] with ξ hξ h
    rw [hξ]
    simp [f,quadraticSymbol16,image_eq_zero_of_notMem_tsupport h]
  · intro z hz
    have h := parameterBox_subset (show z ∈ parameterBox from mem_of_mem_nhds
      (parameterBox_mem hz))
    exact (hQ z h).differentiableAt (ht.mem_nhds h)
  · intro z hz
    filter_upwards [hq z hz] with ξ hξ
    rw [hξ]
    by_cases hx : p ξ = 0
    · simp [f,quadraticSymbol16,sectorWeight,hx]
    exact sectorWeight_mul (hp' ξ).1
      (phase16_sector hz _ hβ.le (hbc ξ hx) (hlo ξ hx _ hz.1))
end

end HighDimPolya.Quantitative
