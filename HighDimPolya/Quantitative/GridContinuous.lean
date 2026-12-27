/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.PairLine
public import HighDimPolya.Quantitative.GridPencil
import Mathlib.Tactic

/-! # Operator-norm continuity of the local multiplier under real draws -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Set Filter MeasureTheory
open scoped Topology Real ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {d L : ℕ} {e : Fin L → Fin d} {k j : Fin L} {t h y l r σ : ℝ} {u : PlaneVelocity}
  {i : AllRows16 d L}

def clipGridDraw16 (z : Draw d) : Draw d :=
  fun j k => max 0 (min 1 (z j k))

lemma clipGridDraw16_mem (z : Draw d) (j) (k) :
    clipGridDraw16 z j k ∈ Icc 0 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

lemma clipGridDraw16_eq {z : Draw d} (hz : ∀ j k, z j k ∈ Icc (0:ℝ) 1) :
    clipGridDraw16 z = z := by
  funext j k
  exact (congrArg (max 0) (min_eq_right (hz j k).2)).trans (max_eq_right (hz j k).1)

lemma clipGridDraw16_continuous (d : ℕ) : Continuous (clipGridDraw16 (d := d)) := by
  unfold clipGridDraw16
  fun_prop

variable (hd : trialStart ≤ d) (ht : |t| ≤ 8 * Real.log (scale d))
  (hy : y ∈ levelRange d) (he : Function.Injective e)
  (J : PlaneList L) (p : GridIndex16 d L)

def gridLocalSquare16 (z : Draw d) :
    RestrictedRows16 (retainedRow16 e) →L[ℂ] RestrictedRows16 (retainedRow16 e) :=
  let T := gridDraw16 hd ht hy he (clipGridDraw16_mem z)
  gridLocal16 e J T p * gridLocal16 e J T p

theorem gridLocalSquare16_eq {z : Draw d} (hz : ∀ j k, z j k ∈ Icc (0:ℝ) 1) :
    gridLocalSquare16 hd ht hy he J p z =
      gridLocal16 e J (gridDraw16 hd ht hy he hz) p * gridLocal16 e J (gridDraw16 hd ht hy he hz) p := by
  have h (w : Draw d) (hw : ∀ j k, w j k ∈ Icc (0:ℝ) 1) (hew : w = z) :
      gridDraw16 hd ht hy he hw = gridDraw16 hd ht hy he hz := by subst w; rfl
  exact congrArg (fun T => gridLocal16 e J T p * gridLocal16 e J T p)
    (h _ (clipGridDraw16_mem z) (clipGridDraw16_eq hz))

private def gridRatio16 (i : AllRows16 d L) (z : Draw d) :=
  (gridDraw16 hd ht hy he (clipGridDraw16_mem z)).quotient i

private lemma gridRatio16_eq (i : AllRows16 d L) (z : Draw d) (ξ : Ambient d) :
    gridRatio16 hd ht hy he i z ξ =
      rotationRow16 e false i ξ * trialSymbol d t (randomShift e (clipGridDraw16 z))
        (innerParameter (clipGridDraw16 z)) ξ / (y * envelope16 (coordinateAverage16 e) ξ) :=
  rotationData16_quotient hd ht (meanSix_mem (clipGridDraw16_mem z none)).1 he
    (fun j => meanSix_mem (clipGridDraw16_mem z (some j))) hy i ξ

private lemma gridRatio16_continuous (i : AllRows16 d L) :
    Continuous (Function.uncurry (gridRatio16 hd ht hy he i)) := by
  have h := clipGridDraw16_continuous d
  have hp : Continuous fun z : Draw d × Ambient d =>
      (innerParameter (clipGridDraw16 z.1), randomShift e (clipGridDraw16 z.1),z.2) :=
    ((innerParameter_continuous d).comp (h.comp continuous_fst)).prodMk
      (((randomShift_continuous e).comp (h.comp continuous_fst)).prodMk continuous_snd)
  have hq := (trialSymbol_joint_smooth d t).continuous.comp hp
  have hy' : 0 < y := lt_of_lt_of_le (one_div_pos.mpr (by linarith [(trialLarge hd).2.1])) hy.1
  rw [show Function.uncurry (gridRatio16 hd ht hy he i) = fun p : Draw d × Ambient d =>
    rotationRow16 e false i p.2 * trialSymbol d t (randomShift e (clipGridDraw16 p.1))
      (innerParameter (clipGridDraw16 p.1)) p.2 /
      (y * envelope16 (coordinateAverage16 e) p.2) from funext (fun _ => gridRatio16_eq hd ht hy he i _ _)]
  exact (((rotationRow16_continuous e false i).comp continuous_snd).mul hq).div
    (continuous_const.mul ((continuous_envelope16 (continuous_coordinateAverage16 e)).comp continuous_snd))
    (fun ξ => (mul_pos hy' (envelope16_pos (trialLarge_pos hd) _ _)).ne')


private lemma uniform_from_compact {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (q : X → Y → ℝ) (hq : Continuous (Function.uncurry q))
    (K : Set Y) (hk : IsCompact K) (hs : ∀ y ∉ K, ∀ x, q x y = 0)
    (z : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 z, ∀ ξ, |q w ξ - q z ξ| ≤ ε := by
  have hq' : Continuous fun p : X × Y => q z p.2 :=
    hq.comp (show Continuous (fun p : X × Y => (z,p.2)) by fun_prop)
  have h : IsOpen {p : X × Y | |q p.1 p.2 - q z p.2| < ε} :=
    isOpen_lt (hq.sub hq').abs continuous_const
  obtain ⟨U,V,hU,_,hz,hV,hUV⟩ := generalized_tube_lemma
    (isCompact_singleton (x := z)) hk h (by
      rintro ⟨a,b⟩ ⟨ha,_⟩
      change a = z at ha
      subst a
      simpa using hε)
  filter_upwards [hU.mem_nhds (hz (mem_singleton z))] with w hw ξ
  by_cases hξ : ξ ∈ K
  · exact (show |q w ξ - q z ξ| < ε from hUV (show (w,ξ) ∈ U ×ˢ V from ⟨hw,hV hξ⟩)).le
  · simpa [hs ξ hξ] using hε.le

private lemma gridRatio16_uniform (z : Draw d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 z, ∀ (i : AllRows16 d L) (ξ : Ambient d),
      |gridRatio16 hd ht hy he i w ξ - gridRatio16 hd ht hy he i z ξ| ≤ ε := by
  rw [eventually_all]
  intro i
  refine uniform_from_compact _ (gridRatio16_continuous hd ht hy he i)
    (Metric.closedBall (0:Ambient d) (2*(d:ℝ))) (isCompact_closedBall _ _) ?_ z hε
  intro ξ hξ w
  have h₀ : rowCut16 e false i ξ = 0 := by
    by_contra hh
    exact hξ (by simpa [Metric.mem_closedBall] using rowCut16_norm (trialLarge_pos hd) hh)
  unfold rowCut16 at h₀
  rw [gridRatio16_eq,trialSymbol,← mul_assoc,h₀,zero_mul,zero_div]

private lemma gridLocalSquare16_sub_norm {z w : Draw d} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ (i : AllRows16 d L) (ξ : Ambient d),
      |gridRatio16 hd ht hy he i w ξ - gridRatio16 hd ht hy he i z ξ| ≤ ε) :
    ‖gridLocalSquare16 hd ht hy he J p w - gridLocalSquare16 hd ht hy he J p z‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [show (gridLocalSquare16 hd ht hy he J p w - gridLocalSquare16 hd ht hy he J p z) x =
      gridLocalSquare16 hd ht hy he J p w x - gridLocalSquare16 hd ht hy he J p z x from rfl,
    PiLp.sub_apply]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have hC (r : Draw d) : (gridLocalSquare16 hd ht hy he J p r x i : Ambient d → ℂ)
      =ᵐ[(angularFrequencyMeasure d).restrict (retainedRow16 e i)] fun ξ =>
        Complex.ofReal ((gridZone16 e J p i).indicator (gridRatio16 hd ht hy he i r) ξ) * x i ξ :=
    gridLocal16_square_coe e J (gridDraw16 hd ht hy he (clipGridDraw16_mem r)) p x i
  filter_upwards [Lp.coeFn_sub (gridLocalSquare16 hd ht hy he J p w x i)
    (gridLocalSquare16 hd ht hy he J p z x i),hC w,hC z] with ξ h₀ hw hz
  rw [h₀,Pi.sub_apply]
  rw [hw,hz,← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  by_cases hξ : ξ ∈ gridZone16 e J p i
  · rw [indicator_of_mem hξ,indicator_of_mem hξ]
    exact h i ξ
  · simpa [hξ] using hε

theorem gridLocalSquare16_continuous : Continuous (gridLocalSquare16 hd ht hy he J p) := by
  rw [continuous_iff_continuousAt]
  intro z
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [gridRatio16_uniform hd ht hy he z (half_pos hε)] with w hw
  rw [dist_eq_norm]
  exact (gridLocalSquare16_sub_norm hd ht hy he J p (half_pos hε).le hw).trans_lt
    (half_lt_self hε)

end HighDimPolya.Quantitative
