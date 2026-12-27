/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.Scales
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The level window, dilation factor and dyadic costs in the quantitative estimate -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Filter Set
open scoped Topology

/-- Left endpoint of the interval of centers for the averaging kernels. -/
def leftLevel (d : ℕ) := 2 / scale d

/-- Right endpoint of the interval of centers for the averaging kernels. -/
def rightLevel (d : ℕ) := scale d - 1 / scale d

def levelInterval (d : ℕ) := Icc (leftLevel d) (rightLevel d)
def levelRange (d : ℕ) := Icc (1 / scale d) (scale d)

/-- Factor multiplying the squared frequency at time t. -/
def timeFactor (d : ℕ) (t : ℝ) := 1 - t / ((d : ℝ) / 2)

theorem width_inv_eq (d : ℕ) : (width d)⁻¹ = (⌈scale d ^ 32⌉₊ : ℝ) := by
  unfold scale width
  rw [inv_inv, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem width_upper {d : ℕ} (hs : 2 ≤ scale d) : width d ≤ (1 / scale d) / 2 := by
  have hp : 0 < scale d := by linarith
  have hl : 2 * scale d ≤ (width d)⁻¹ := by
    rw [width_inv_eq]
    calc
      _ ≤ scale d ^ 2 := by rw [sq]; gcongr
      _ ≤ scale d ^ 32 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ _ := Nat.le_ceil _
  have h := inv_anti₀ (by positivity) hl
  rw [inv_inv] at h
  exact h.trans_eq (by rw [mul_inv,one_div,div_eq_mul_inv,mul_comm])

/-- The entire closed neighborhood of every center stays in the allowed level window. -/
theorem window_bounds :
    ∀ᶠ d : ℕ in atTop, 0 < leftLevel d ∧ leftLevel d < rightLevel d ∧
      rightLevel d ≤ scale d ∧
      (∀ a ∈ levelInterval d, ∀ y : ℝ, |y - a| ≤ width d → y ∈ levelRange d) := by
  filter_upwards [scale_tendsto.eventually_ge_atTop 2] with d hs
  have hp : 0 < scale d := by linarith
  have hu := width_upper hs
  have h₁ : 0 < 1 / scale d := by positivity
  have h₂ : 1 / scale d ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hs
  have hl : leftLevel d = 2 * (1 / scale d) := by unfold leftLevel; ring
  refine ⟨by rw [hl]; positivity,?_,sub_le_self _ h₁.le,?_⟩
  · rw [hl,rightLevel]
    linarith
  · intro a ha y hy
    change leftLevel d ≤ a ∧ a ≤ rightLevel d at ha
    rw [hl,rightLevel] at ha
    rw [abs_le] at hy
    exact ⟨by linarith, by linarith⟩

/-- At each level in the central region every contributing center lies on
the increasing half of the tent. -/
theorem window_rising {d : ℕ} (hs : 2 ≤ scale d) {y a : ℝ}
    (hy : y ∈ Icc (4 / scale d) (scale d / 2)) (ha : |y - a| ≤ width d) :
    leftLevel d ≤ a ∧ a ≤ (leftLevel d + rightLevel d) / 2 := by
  have hp : 0 < scale d := by linarith
  have hu := width_upper hs
  have h₁ : 0 < 1 / scale d := by positivity
  rw [mem_Icc] at hy
  rw [abs_le] at ha
  unfold leftLevel rightLevel
  rw [show 4 / scale d = 4 * (1 / scale d) by ring] at hy
  rw [show 2 / scale d = 2 * (1 / scale d) by ring]
  constructor <;> linarith

theorem time_bounds :
    ∀ᶠ d : ℕ in atTop, ∀ t : ℝ, |t| ≤ 8 * Real.log (scale d) →
      9 / 10 ≤ timeFactor d t ∧ timeFactor d t ≤ 11 / 10 ∧
      timeFactor d t ^ ((d : ℝ) / 2 - 1) ≤ scale d ^ 8 := by
  filter_upwards [scale_tendsto.eventually_ge_atTop 160,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 : ℝ)] with d hs hd
  intro t ht
  have hp : 0 < scale d := by linarith
  have hd' : 2 ≤ (d : ℝ) := hd
  have hp' : 0 < (d : ℝ) / 2 := by linarith
  have hb : 160 * scale d ≤ (d : ℝ) := by
    calc
      _ ≤ scale d ^ 2 := by rw [sq]; gcongr
      _ ≤ scale d ^ 512 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = _ := scale_pow d
  have hlog := Real.log_le_sub_one_of_pos hp
  have hlog' : 0 ≤ Real.log (scale d) := Real.log_nonneg (by linarith)
  rw [abs_le] at ht
  have ht₁ : -(1 : ℝ) / 10 ≤ t / ((d : ℝ) / 2) := (le_div_iff₀ hp').mpr (by linarith)
  have ht₂ : t / ((d : ℝ) / 2) ≤ 1 / 10 := (div_le_iff₀ hp').mpr (by linarith)
  have hlo : 9 / 10 ≤ timeFactor d t := by unfold timeFactor; linarith
  have hhi : timeFactor d t ≤ 11 / 10 := by unfold timeFactor; linarith
  have hcp : 0 < timeFactor d t := by linarith
  refine ⟨hlo, hhi, ?_⟩
  have hct : Real.log (timeFactor d t) ≤ (8 * Real.log (scale d)) / ((d : ℝ) / 2) := by
    apply (Real.log_le_sub_one_of_pos hcp).trans
    unfold timeFactor
    rw [sub_right_comm, sub_self,zero_sub,← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) hp'.le
  calc
    _ = Real.exp (Real.log (timeFactor d t) * ((d : ℝ) / 2 - 1)) :=
      Real.rpow_def_of_pos hcp _
    _ ≤ Real.exp (8 * Real.log (scale d)) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ (8 * Real.log (scale d) / ((d : ℝ) / 2)) * ((d : ℝ) / 2 - 1) :=
          mul_le_mul_of_nonneg_right hct (by linarith)
        _ ≤ (8 * Real.log (scale d) / ((d : ℝ) / 2)) * ((d : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := div_mul_cancel₀ _ hp'.ne'
    _ = scale d ^ 8 := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hp]

/-- Dyadic mesh at depth n. -/
def dyadicStep (ρ : ℝ) (n : ℕ) := ρ * ((1 : ℝ) / 2) ^ n

/-- The product of the inverse mesh loss and the overlap gain. -/
def dyadicLoss (ρ : ℝ) (n : ℕ) := (dyadicStep ρ n)⁻¹ ^ 12 * ((1 : ℝ) / 2) ^ (16 * n)

theorem dyadicStep_sum (ρ : ℝ) : HasSum (dyadicStep ρ) (ρ * 2) :=
  hasSum_geometric_two.mul_left ρ

theorem dyadicLoss_eq (ρ : ℝ) (n : ℕ) :
    dyadicLoss ρ n = ρ⁻¹ ^ 12 * ((1 : ℝ) / 16) ^ n := by
  rw [dyadicLoss, dyadicStep, mul_inv, mul_pow, ← inv_pow, ← pow_mul, Nat.mul_comm n 12,
    pow_mul, pow_mul (1/2 : ℝ), mul_assoc, ← mul_pow]
  norm_num

theorem dyadicLoss_sum (ρ : ℝ) :
    HasSum (dyadicLoss ρ) (ρ⁻¹ ^ 12 * (16 / 15)) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1 : ℝ) / 16)
    (by norm_num)).mul_left (ρ⁻¹ ^ 12)
  rw [show (1 - (1 : ℝ) / 16)⁻¹ = 16 / 15 by norm_num] at h
  simpa only [funext (dyadicLoss_eq ρ)] using h


/-- The estimate for the second term before the dyadic scales are summed. -/
def pairCost (d : ℕ) (K H : ℝ) (n : ℕ) : ℝ :=
  K * scale d ^ 22 * H / ((d : ℝ) * width d ^ 2) * dyadicLoss (width d) n

theorem pairCost_sum (d : ℕ) (K H : ℝ) :
    HasSum (pairCost d K H)
      ((16/15) * K * scale d ^ 22 * H / ((d : ℝ) * width d ^ 14)) := by
  have h := (dyadicLoss_sum (width d)).mul_left
    (K * scale d ^ 22 * H / ((d : ℝ) * width d ^ 2))
  convert h using 1
  · rfl
  · simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
    ring

theorem summed_pair_cost {d : ℕ} {K H : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hw : 0 < width d) (hsize : 1 ≤ (d : ℝ) * width d ^ 15)
    {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) (hcost : ∀ n, x n ≤ pairCost d K H n) :
    Summable x ∧ ∑' n, x n ≤ (16/15) * K * scale d ^ 22 * width d * H := by
  have hd : 0 < (d : ℝ) :=
    pos_of_mul_pos_left (zero_lt_one.trans_le hsize) (by positivity)
  have h := pairCost_sum d K H
  have hx' := Summable.of_nonneg_of_le hx hcost h.summable
  refine ⟨hx', (hx'.tsum_le_tsum hcost h.summable).trans ?_⟩
  rw [h.tsum_eq, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ((16:ℝ)/15 * K * scale d ^ 22 * H) * ((d : ℝ) * width d ^ 15) :=
      le_mul_of_one_le_right (by positivity) hsize
    _ = _ := by ring

/-- An identical estimate holds for every finite set of scales, and the
consecutive partial sums converge to the full nonnegative cost. -/
theorem finite_pair_cost {d : ℕ} {K H : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hw : 0 < width d) (hsize : 1 ≤ (d : ℝ) * width d ^ 15)
    {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) (hcost : ∀ n, x n ≤ pairCost d K H n) :
    (∀ s : Finset ℕ, ∑ n ∈ s, x n ≤ (16/15) * K * scale d ^ 22 * width d * H) ∧
    Tendsto (fun N => ∑ n ∈ Finset.range N, x n) atTop (𝓝 (∑' n, x n)) := by
  obtain ⟨h,ht⟩ := summed_pair_cost hK hH hw hsize hx hcost
  exact ⟨fun s => (h.sum_le_tsum s (fun i _ => hx i)).trans ht,h.hasSum.tendsto_sum_nat⟩

/-- After averaging, let the positive regularization parameter tend to zero.
The dyadic bounds are uniform in that parameter. The perturbation only has
to converge for the fixed dimension and domain. -/
theorem remove_regularization {d : ℕ} {K H target : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hs : 1 ≤ scale d) (hw : 0 < width d) (hsize : 1 ≤ (d : ℝ) * width d ^ 15)
    {error : ℝ → ℝ} (he : Tendsto error (𝓝[>] (0 : ℝ)) (𝓝 0))
    {x : ℝ → ℕ → ℝ}
    (h : ∀ᶠ δ : ℝ in 𝓝[>] 0, (∀ n, 0 ≤ x δ n) ∧ (∀ n, x δ n ≤ pairCost d K H n) ∧
      target ≤ K * scale d ^ 11 * width d * H + error δ + ∑' n, x δ n) :
    target ≤ 3 * K * scale d ^ 25 * width d * H := by
  have h₁ : K * scale d ^ 11 * width d * H ≤ K * scale d ^ 25 * width d * H := by
    gcongr; norm_num
  have h₂ : 16/15 * K * scale d ^ 22 * width d * H ≤
      2 * K * scale d ^ 25 * width d * H := by
    gcongr <;> norm_num
  have ht : Tendsto (fun δ => 3 * K * scale d ^ 25 * width d * H + error δ)
      (𝓝[>] (0 : ℝ)) (𝓝 (3 * K * scale d ^ 25 * width d * H)) := by
    simpa only [add_zero] using he.const_add (3 * K * scale d ^ 25 * width d * H)
  apply ge_of_tendsto ht
  filter_upwards [h] with δ hδ
  have hx := (summed_pair_cost hK hH hw hsize hδ.1 hδ.2.1).2
  linarith only [hδ.2.2, hx, h₁, h₂]

/-- Rounded meshes for the full range of exponents in the final scale comparison. -/
def meshAt (d : ℕ) (θ : ℝ) := ((⌈(d : ℝ) ^ θ⌉₊ : ℝ))⁻¹

theorem meshAt_nominal (d : ℕ) : meshAt d (1 / 16) = width d := rfl

/-- For a whole interval of mesh exponents the same threshold suffices.
The factor 8 accounts for rounding the inverse width before cubing it. -/
theorem mesh_estimates :
    ∀ᶠ d : ℕ in atTop, ∀ θ : ℝ, 1/18 ≤ θ → θ ≤ 1/16 →
      0 < meshAt d θ ∧ 1 ≤ (d : ℝ) * meshAt d θ ^ 15 ∧
      scale d ^ 25 * meshAt d θ ≤ scale d ^ (-(31 : ℝ)/9) ∧
      scale d ^ 32 * (d : ℝ) ^ (-(1 : ℝ)/2) * (meshAt d θ)⁻¹ ^ 3 ≤
        8 * scale d ^ (-(128 : ℝ)) := by
  filter_upwards [scale_estimates 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ)] with d hh hd
  intro θ hlo hhi
  have hd' : 1 ≤ (d : ℝ) := hd
  have hp : 0 < (d : ℝ) := zero_lt_one.trans_le hd'
  have hθ : 1 ≤ (d : ℝ) ^ θ := Real.one_le_rpow hd' (by linarith)
  have hl := Nat.le_ceil ((d : ℝ) ^ θ)
  have hc : 0 < (⌈(d : ℝ) ^ θ⌉₊ : ℝ) := zero_lt_one.trans_le (hθ.trans hl)
  have h₁ : width d ≤ meshAt d θ := by
    unfold width meshAt
    exact inv_anti₀ hc (Nat.cast_le.mpr (Nat.ceil_le_ceil
      (Real.rpow_le_rpow_of_exponent_le hd' hhi)))
  have h₂ : meshAt d θ ≤ (d : ℝ) ^ (-θ) := by
    rw [Real.rpow_neg hp.le]
    exact inv_anti₀ (zero_lt_one.trans_le hθ) hl
  have h₃ : (meshAt d θ)⁻¹ ≤ 2 * (d : ℝ) ^ (1 / (16 : ℝ)) := by
    rw [meshAt,inv_inv]
    calc
      _ ≤ (d : ℝ) ^ θ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ _ := by linarith only [hθ,Real.rpow_le_rpow_of_exponent_le hd' hhi]
  obtain ⟨hw,hs,hsize,_⟩ := hh
  refine ⟨hw.trans_le h₁, hsize.trans ?_, ?_, ?_⟩
  · gcongr
  · calc
      _ ≤ scale d ^ 25 * (d : ℝ) ^ (-θ) := by gcongr
      _ ≤ _ := by
        unfold scale
        rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp, ← Real.rpow_mul hp.le]
        apply Real.rpow_le_rpow_of_exponent_le hd'
        norm_num
        linarith only [hlo]
  · calc
      _ ≤ scale d ^ 32 * (d : ℝ) ^ (-(1 : ℝ)/2) * (2 * (d : ℝ) ^ (1 / (16 : ℝ))) ^ 3 := by
        have hm := hw.trans_le h₁
        gcongr
      _ = 8 * (scale d ^ 32 * (d : ℝ) ^ (-(1 : ℝ)/2) *
          ((d : ℝ) ^ (1 / (16 : ℝ))) ^ 3) := by ring
      _ = _ := by
        unfold scale
        rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_mul_natCast hp.le,
          ← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_mul hp.le]
        norm_num

/-- Number of retained coordinates in the localization. -/
def retainedDim (d : ℕ) : ℕ := ⌈(Real.log d) ^ 2⌉₊

theorem retainedDim_le {d : ℕ} (hd : 1 ≤ (d : ℝ)) :
    (retainedDim d : ℝ) ≤ (1 + Real.log d) ^ 2 := by
  apply (Nat.ceil_lt_add_one (sq_nonneg _)).le.trans
  linarith only [Real.log_nonneg hd]

/-- The dyadic grid really is an integer subdivision of the unit interval. -/
theorem dyadicStep_inv_nat (d n : ℕ) :
    (dyadicStep (width d) n)⁻¹ = ((⌈scale d ^ 32⌉₊ * (2 ^ n : ℕ) : ℕ) : ℝ) := by
  rw [dyadicStep,mul_inv,width_inv_eq,← inv_pow]
  norm_num

/-- There is enough room in the base mesh to absorb the number of retained
coordinate choices in the sum of cutoff costs. -/
theorem cutoff_scale (B : ℝ) :
    ∀ᶠ d : ℕ in atTop, B * (retainedDim d : ℝ) ^ 4 * (width d * 2) ≤ 1 := by
  filter_upwards [log_pow_le_scale 8, scale_tendsto.eventually_ge_atTop 2,
    scale_tendsto.eventually_ge_atTop (2 * B), scale_estimates 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ)] with d hlog hs hB' he hd
  have hw := he.1
  have hs' : 0 < scale d := by linarith
  have hr : (retainedDim d : ℝ) ^ 4 ≤ scale d := by
    apply le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (retainedDim_le hd) 4)
    rw [← pow_mul]
    exact hlog
  have hl : scale d ^ 2 ≤ (width d)⁻¹ := by
    rw [width_inv_eq]
    exact (pow_le_pow_right₀ (by linarith : 1 ≤ scale d) (by decide : 2 ≤ 32)).trans
      (Nat.le_ceil _)
  calc
    _ = (2 * B) * (retainedDim d : ℝ) ^ 4 * width d := by ring
    _ ≤ scale d * scale d * width d := by gcongr
    _ ≤ (width d)⁻¹ * width d := mul_le_mul_of_nonneg_right (by rwa [← sq]) hw.le
    _ = _ := inv_mul_cancel₀ hw.ne'

/-- The total cutoff weight is at most one half. Even after a cost
proportional to one inverse mesh size in each summand the sum is at most
one. The hypotheses involve only the cardinality at each scale. -/
theorem cutoff_budget (B : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ count : ℕ → ℕ,
      (∀ n, (count n : ℝ) ≤ B * (retainedDim d : ℝ) ^ 4 * (dyadicStep (width d) n)⁻¹ ^ 2) →
      (Summable fun n => (count n : ℝ) * dyadicStep (width d) n ^ 3) ∧
      (∑' n, (count n : ℝ) * dyadicStep (width d) n ^ 3) ≤ 1 ∧
      (Summable fun n => (count n : ℝ) * dyadicStep (width d) n ^ 4) ∧
      (∑' n, (count n : ℝ) * dyadicStep (width d) n ^ 4) ≤ 1 / 2 := by
  filter_upwards [cutoff_scale B,scale_tendsto.eventually_ge_atTop 2,
    scale_estimates 0] with d he hs hh
  intro count hcount
  have hw := hh.1
  have hstep (n : ℕ) : 0 < dyadicStep (width d) n := by unfold dyadicStep; positivity
  have hlow (n : ℕ) : 0 ≤ (count n : ℝ) * dyadicStep (width d) n ^ 3 :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hstep _).le _)
  have hcost (n : ℕ) : (count n : ℝ) * dyadicStep (width d) n ^ 3 ≤
      B * (retainedDim d : ℝ) ^ 4 * dyadicStep (width d) n := by
    apply (mul_le_mul_of_nonneg_right (hcount n) (pow_nonneg (hstep n).le 3)).trans_eq
    have hn := hstep n
    field_simp
  have hsum := (dyadicStep_sum (width d)).mul_left (B * (retainedDim d : ℝ) ^ 4)
  have h₃ := Summable.of_nonneg_of_le hlow hcost hsum.summable
  have h₃' := (h₃.tsum_le_tsum hcost hsum.summable).trans (hsum.tsum_eq.le.trans he)
  have h₄up (n : ℕ) : (count n : ℝ) * dyadicStep (width d) n ^ 4 ≤
      (count n : ℝ) * dyadicStep (width d) n ^ 3 * (1/2) := by
    rw [pow_succ,← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hlow n)
    have hw' : width d ≤ 1 / 2 := by
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hs
      linarith only [width_upper hs,this]
    exact (mul_le_of_le_one_right hw.le
      (pow_le_one₀ (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num) (n := n))).trans hw'
  have hhalf := h₃.hasSum.mul_right (1/2)
  have h₄ := Summable.of_nonneg_of_le
    (fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hstep n).le 4)) h₄up hhalf.summable
  exact ⟨h₃,h₃',h₄, (h₄.tsum_le_tsum h₄up hhalf.summable).trans (hhalf.tsum_eq.le.trans
    (mul_le_of_le_one_left (by norm_num) h₃'))⟩

end HighDimPolya.Quantitative
end
end
