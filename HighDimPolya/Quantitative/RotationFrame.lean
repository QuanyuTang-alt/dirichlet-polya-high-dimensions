/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.RotationCutoff
public import HighDimPolya.Quantitative.EnvelopeTail
public import HighDimPolya.Pairing.Masks
import Mathlib.Tactic

/-! # The selected coordinates followed by all signed axes -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Set Real MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

variable {d L : ℕ}

abbrev RotationIndex16 (d L : ℕ) := Fin (L+2*d)

def firstSlot16 (d : ℕ) (i : Fin L) : RotationIndex16 d L := ⟨i.val,by omega⟩
def positiveSlot16 (L : ℕ) (j : Fin d) : RotationIndex16 d L := ⟨L+j.val,by omega⟩
def negativeSlot16 (L : ℕ) (j : Fin d) : RotationIndex16 d L := ⟨L+d+j.val,by omega⟩

def rotationForm16 (e : Fin L → Fin d) (i : RotationIndex16 d L) (ξ : Ambient d) : ℝ :=
  if h : i.val < L then ξ (e ⟨i.val,h⟩)
  else if k : i.val < L+d then ξ ⟨i.val-L,by omega⟩
  else -ξ ⟨i.val-L-d,by omega⟩

theorem rotationForm16_first (e : Fin L → Fin d) (i : Fin L) (ξ : Ambient d) :
    rotationForm16 e (firstSlot16 d i) ξ = ξ (e i) := by
  simp [rotationForm16,firstSlot16]

theorem rotationForm16_positive (e : Fin L → Fin d) (j : Fin d) (ξ : Ambient d) :
    rotationForm16 e (positiveSlot16 L j) ξ = ξ j := by
  simp [rotationForm16,positiveSlot16]

theorem rotationForm16_negative (e : Fin L → Fin d) (j : Fin d) (ξ : Ambient d) :
    rotationForm16 e (negativeSlot16 L j) ξ = -ξ j := by
  simp [rotationForm16,negativeSlot16,show ¬ L+d+j.val < L by omega,
    show L+d+j.val-L-d = j.val by omega]

theorem continuous_rotationForm16 (e : Fin L → Fin d) (i : RotationIndex16 d L) :
    Continuous (rotationForm16 e i) := by
  unfold rotationForm16
  split_ifs <;> fun_prop

def rotationPlan16 (e : Fin L → Fin d) (ξ : Ambient d) : RotationPlan (L+2*d) where
  phi i := RotationCutoff.phi (decide (i.val < L)) (rotationForm16 e i ξ)
  theta i := RotationCutoff.theta (decide (i.val < L)) (rotationForm16 e i ξ)
  parameter i := RotationCutoff.parameter (decide (i.val < L)) (rotationForm16 e i ξ)
  phi_mem _ := RotationCutoff.phi_mem _ _
  theta_mem _ := RotationCutoff.theta_mem _ _
  turn _ := RotationCutoff.turn
  rest _ := RotationCutoff.rest

theorem rotationPlan16_phi (e : Fin L → Fin d) (i : RotationIndex16 d L) :
    Continuous (fun ξ => (rotationPlan16 e ξ).phi i) :=
  (RotationCutoff.phi_smooth _).continuous.comp (continuous_rotationForm16 e i)

theorem rotationPlan16_theta (e : Fin L → Fin d) (i : RotationIndex16 d L) :
    Continuous (fun ξ => (rotationPlan16 e ξ).theta i) :=
  (RotationCutoff.theta_smooth _).continuous.comp (continuous_rotationForm16 e i)

theorem rotationPlan16_parameter (e : Fin L → Fin d) (i : RotationIndex16 d L) :
    Continuous (fun ξ => (rotationPlan16 e ξ).parameter i) :=
  (RotationCutoff.parameter_smooth _).continuous.comp (continuous_rotationForm16 e i)

def rotationSystem16 (e : Fin L → Fin d) : FlatPartitionSystem d (Option (RotationIndex16 d L)) :=
  RotationPlan.toFlat (rotationPlan16 e) (rotationPlan16_phi e)
    (rotationPlan16_theta e) (rotationPlan16_parameter e)

theorem rotationPlan16_stage (e : Fin L → Fin d) (n : ℕ) (i : Option (RotationIndex16 d L)) :
    Continuous (fun ξ => (rotationPlan16 e ξ).stage n i) :=
  RotationPlan.stage_continuous _ (rotationPlan16_phi e) (rotationPlan16_theta e) n i

theorem rotationPlan16_precedes (e : Fin L → Fin d) (ξ : Ambient d) (hξ : ξ ∉ bad16 e)
    {n : ℕ} (hn : L ≤ n) : (rotationPlan16 e ξ).prefixWeight n = 0 := by
  change ¬ ∀ j, ξ (e j) ∉ Icc (1/8:ℝ) 1 at hξ
  push Not at hξ
  obtain ⟨j,hj⟩ := hξ
  apply RotationPlan.prefixWeight_zero (i := firstSlot16 d j) _ _ (lt_of_lt_of_le j.isLt hn)
  simp only [rotationPlan16,rotationForm16_first]
  exact RotationCutoff.phi_zero hj.1 (fun _ => hj.2)

theorem rotationPlan16_off_bad (e : Fin L → Fin d) (ξ : Ambient d) (hξ : ξ ∉ bad16 e) :
    (rotationPlan16 e ξ).b₀ = 0 ∧ ∀ i : RotationIndex16 d L, L ≤ i.val →
      (rotationPlan16 e ξ).a i = 0 ∧ (rotationPlan16 e ξ).b i = 0 := by
  refine ⟨rotationPlan16_precedes e ξ hξ (Nat.le_add_right _ _),?_⟩
  intro i hi
  simp only [RotationPlan.a,RotationPlan.b,rotationPlan16_precedes e ξ hξ hi,
    rotationPlan16_precedes e ξ hξ (Nat.le.step hi),zero_mul,and_self]


theorem rotationPlan16_central_coordinate (e : Fin L → Fin d) {ξ : Ambient d}
    (hξ : (rotationPlan16 e ξ).b₀ ≠ 0) (j : Fin d) : |ξ j| < 1/8 := by
  have hu (i : RotationIndex16 d L) (hi : L ≤ i.val) : rotationForm16 e i ξ < 1/8 := by
    by_contra! hc
    apply hξ
    apply RotationPlan.prefixWeight_zero _ _ i.isLt
    simp only [rotationPlan16,decide_eq_false (not_lt.mpr hi)]
    exact RotationCutoff.phi_zero hc (by simp)
  have h₁ := hu (positiveSlot16 L j) (Nat.le_add_right _ _)
  have h₂ := hu (negativeSlot16 L j) (by unfold negativeSlot16; simp; omega)
  rw [rotationForm16_positive] at h₁
  rw [rotationForm16_negative] at h₂
  exact abs_lt.mpr ⟨by linarith,h₁⟩

theorem rotationPlan16_central_support (e : Fin L → Fin d) :
    tsupport (fun ξ => (rotationPlan16 e ξ).b₀) ⊆ {ξ | ‖ξ‖^2 ≤ (d:ℝ)/64} := by
  apply closure_minimal _ (isClosed_le (continuous_norm.pow 2) continuous_const)
  intro ξ hξ
  change ‖ξ‖^2 ≤ (d:ℝ)/64
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin d, (1/8:ℝ)^2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        (rotationPlan16_central_coordinate e hξ j).le 2
    _ = _ := by simp; ring

theorem rotationPlan16_row_support (e : Fin L → Fin d) {ξ : Ambient d} {i : RotationIndex16 d L}
    (hi : (rotationPlan16 e ξ).a i ≠ 0 ∨ (rotationPlan16 e ξ).b i ≠ 0) :
    1/32 < rotationForm16 e i ξ ∧
      (i.val < L → rotationForm16 e i ξ < 3) := by
  have hθ : (rotationPlan16 e ξ).theta i ≠ 0 := by
    intro h
    simp [RotationPlan.a,RotationPlan.b,h] at hi
  have h := RotationCutoff.theta_support (decide (i.val < L))
    (subset_closure (show rotationForm16 e i ξ ∈ Function.support
      (RotationCutoff.theta (decide (i.val < L))) from hθ))
  exact ⟨h.1,fun hi' => h.2 (decide_eq_true hi')⟩

theorem rotationPlan16_conjugates (e : Fin L → Fin d) (ξ : Ambient d) :
    let p := rotationPlan16 e ξ
    let O := (rotationSystem16 e).rotation ξ
    O * Matrix.diagonal (p.stage 0) * O.transpose = Matrix.diagonal (p.stage (L+2*d)) :=
  (rotationPlan16 e ξ).conjugates le_rfl

theorem rotationPlan16_count (e : Fin L → Fin d) (q : Ambient d → ℝ) (ξ : Ambient d) (y : ℝ) :
    let p := rotationPlan16 e ξ
    (if y ≤ q ξ then 1 else 0 : ℕ) + (∑ i, if y ≤ q ξ * p.a i then 1 else 0) =
      (if y ≤ q ξ * p.b₀ then 1 else 0) + ∑ i, if y ≤ q ξ * p.b i then 1 else 0 :=
  (rotationPlan16 e ξ).inclusive_count _ _


/-- Free count of a weighted multiplier, before subtraction from the
spectral count. -/
def rotationFreeMass (Ω : Set (Ambient d)) (q : IntegrableQuantumSymbol d)
    (f : Ambient d → ℝ) (y : ℝ) :=
  realVolume Ω * ∫ ξ, {η | y ≤ f η * q.val η}.indicator (fun _ => (1:ℝ)) ξ
    ∂angularFrequencyMeasure d

theorem rotationPlan16_free_cancel (e : Fin L → Fin d) (Ω : Set (Ambient d))
    (q : IntegrableQuantumSymbol d) {y : ℝ} (hy : 0 < y) :
    rotationFreeMass Ω q (fun _ => 1) y +
      (∑ i, rotationFreeMass Ω q (fun ξ => (rotationPlan16 e ξ).a i) y) =
    rotationFreeMass Ω q (fun ξ => (rotationPlan16 e ξ).b₀) y +
      ∑ i, rotationFreeMass Ω q (fun ξ => (rotationPlan16 e ξ).b i) y := by
  let P := rotationPlan16 e
  let S := rotationSystem16 e
  have hf (s : Bool) (i : Option (RotationIndex16 d L)) :
      q.freeCount Ω (S.sideWeight s i) y =
        rotationFreeMass Ω q (fun ξ => (P ξ).stage (if s then 0 else L+2*d) i) y := by
    unfold IntegrableQuantumSymbol.freeCount rotationFreeMass
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    have hm : S.sideWeight s i ξ ^ 2 = (P ξ).stage (if s then 0 else L+2*d) i := by
      cases s
      · exact Real.sq_sqrt ((P ξ).stage_mem _ _).1
      · exact Real.sq_sqrt ((P ξ).stage_mem _ _).1
    simp [IntegrableQuantumSymbol.freeIndicator,hm,Set.indicator,mul_comm]
  have h := S.sideFreeBalance Ω q hy
  rw [Fintype.sum_option,Fintype.sum_option] at h
  simp only [hf,ite_true,Bool.false_eq_true,ite_false,
    RotationPlan.stage_left,RotationPlan.stage_right] at h
  exact h

/-- The unweighted trial symbol is a genuine integrable quantum symbol. -/
def trialQuantum16 (hd : 0 < d) (t : ℝ) (r : Ambient d) (x : ℝ) : IntegrableQuantumSymbol d where
  val := trialSymbol d t r x
  meas := (trialSymbol_continuous d t r x).measurable
  nonneg := trialSymbol_nonneg d t r x
  integrable := trialSymbol_integrable hd t r x

end HighDimPolya.Quantitative
end
end
