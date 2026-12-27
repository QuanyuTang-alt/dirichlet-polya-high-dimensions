/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.WindowResolvent
import Mathlib.Tactic

/-! # Trace against a fixed positive weight -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate Topology NNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {κ : Type*} {B : H →L[ℂ] H} {r : ℝ}

/-- A bounded linear functional representing the trace against a positive operator. -/
structure TraceProbe16 {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (B : E →L[ℂ] E) (r : ℝ) where
  ι : Type u
  X : ι → E
  L : (E →L[ℂ] E) →L[ℂ] ℂ
  coeff : ∀ v, HasSum (fun j => ‖⟪v,X j⟫_ℂ‖^2) (opForm16 B v)
  eval : ∀ R, HasSum (fun j => ⟪X j,R (X j)⟫_ℂ) (L R)
  bound : ∀ R, ‖L R‖ ≤ r * ‖R‖

lemma traceProbe16_coeff (hB : B.IsPositive) (b : HilbertBasis κ ℂ H) (v : H) :
    HasSum (fun j => ‖⟪v,CFC.sqrt B (b j)⟫_ℂ‖^2) (opForm16 B v) := by
  let T := CFC.sqrt B
  have ht := (isSelfAdjoint_iff_isSymmetric.mp (nonneg_iff_isPositive.mp
    (CFC.sqrt_nonneg B)).isSelfAdjoint).apply_clm
  have h : opForm16 B v = (⟪T v,T v⟫_ℂ).re := by
    unfold T opForm16
    rw [← ht,← mul_apply_eq_comp,CFC.sqrt_mul_sqrt_self _ (nonneg_iff_isPositive.mpr hB)]
  rw [h]
  refine (Complex.hasSum_re (b.hasSum_inner_mul_inner _ _)).congr_fun fun i => ?_
  unfold T
  rw [← ht,← inner_conj_symm (b i) (CFC.sqrt B v),Complex.mul_conj]
  simp [Complex.normSq_eq_norm_sq,-Complex.ofReal_pow]

lemma traceProbe16_size (hB : TraceBudget16 B r) (b : HilbertBasis κ ℂ H) :
    HasSum (fun i => ‖CFC.sqrt B (b i)‖^2) (extendedTraceNorm B).toReal := by
  have hf := hB.finite
  rw [tracePositive16_eq_diagonal hB.pos b,positiveDiagonalTrace] at hf ⊢
  rw [ENNReal.tsum_toReal_eq (fun i => ENNReal.ofReal_ne_top)]
  refine (ENNReal.hasSum_toReal hf.ne).congr_fun fun i => ?_
  rw [ENNReal.toReal_ofReal (show 0 ≤ (⟪B (b i),b i⟫_ℂ).re from hB.pos.re_inner_nonneg_left _)]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← (isSelfAdjoint_iff_isSymmetric.mp
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg B)).isSelfAdjoint).apply_clm,
    ← mul_apply_eq_comp,CFC.sqrt_mul_sqrt_self _ (nonneg_iff_isPositive.mpr hB.pos)]
  rfl


theorem TraceBudget16.exists_probe (hB : TraceBudget16 B r) : Nonempty (TraceProbe16 B r) := by
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ H
  let X := fun i => CFC.sqrt B (b i)
  let f := fun (R : H →L[ℂ] H) i => ⟪X i,R (X i)⟫_ℂ
  have hs := traceProbe16_size hB b
  have hn (R : H →L[ℂ] H) (i : ι) : ‖f R i‖ ≤ ‖X i‖^2 * ‖R‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (R.le_opNorm (X i)) (norm_nonneg _)).trans_eq ?_
    ring
  have hsum (R : H →L[ℂ] H) : Summable (f R) :=
    Summable.of_norm_bounded (hs.summable.mul_right ‖R‖) (hn R)
  let L : (H →L[ℂ] H) →ₗ[ℂ] ℂ :=
    { toFun := fun R => ∑' i, f R i
      map_add' := fun R S => by
        rw [← (hsum R).tsum_add (hsum S)]
        simp only [f,add_apply,inner_add_right]
      map_smul' := fun c R => by
        simp only [RingHom.id_apply,smul_eq_mul,f,smul_apply,inner_smul_right,tsum_mul_left] }
  have hL (R : H →L[ℂ] H) : ‖L R‖ ≤ r * ‖R‖ :=
    ((hsum R).hasSum.norm_le_of_bounded (hs.mul_right _) (hn R)).trans
      (mul_le_mul_of_nonneg_right hB.real_le (norm_nonneg _))
  exact ⟨ι,X,L.mkContinuous r hL,traceProbe16_coeff hB.pos b,fun R => (hsum R).hasSum,hL⟩


section Block

variable {I : Type*} [Fintype I] {E : I → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  {B S U : ∀ i, E i →L[ℂ] E i} {r s : I → ℝ}

open scoped Classical

omit [∀ i, CompleteSpace (E i)] in
lemma inner_single16 (v : PiLp 2 E) (i : I) (x : E i) :
    ⟪v,PiLp.single 2 i x⟫_ℂ = ⟪v i,x⟫_ℂ := by
  rw [PiLp.inner_apply,Fintype.sum_eq_single i,PiLp.single_eq_same]
  intro j hj
  rw [PiLp.single_eq_of_ne _ hj,inner_zero_right]

omit [∀ i, CompleteSpace (E i)] in
lemma TraceProbe16.block_coeff (Q : ∀ i, TraceProbe16 (B i) (r i)) (v : PiLp 2 E) :
    HasSum (fun j : Σ i, (Q i).ι => ‖⟪v,PiLp.single 2 j.1 ((Q j.1).X j.2)⟫_ℂ‖^2)
      (opForm16 (pairedFiniteBlockDiagonal B) v) := by
  let f := fun j : Σ i, (Q i).ι => ‖⟪v,PiLp.single 2 j.1 ((Q j.1).X j.2)⟫_ℂ‖^2
  have hi (i : I) : HasSum (fun j => f ⟨i,j⟩) (opForm16 (B i) (v i)) := by
    simp only [f,inner_single16]
    exact (Q i).coeff (v i)
  have h : Summable f := (summable_sigma_of_nonneg (fun _ => sq_nonneg _)).mpr
    ⟨fun i => (hi i).summable,Summable.of_finite⟩
  rw [← show ∑' j, f j = opForm16 (pairedFiniteBlockDiagonal B) v from h.tsum_sigma.trans (by
    rw [tsum_fintype,opForm16_block]; exact Finset.sum_congr rfl fun i _ => (hi i).tsum_eq)]
  exact h.hasSum


theorem windowTrace16_blocks {a δ : ℝ} (ha : 0 < a) (hd : 0 < δ)
    (hB : ∀ i, TraceBudget16 (B i) (r i)) (hS : ∀ i, TraceBudget16 (S i) (s i))
    {T : PiLp 2 E →L[ℂ] PiLp 2 E} (hT : T*T = pairedFiniteBlockDiagonal U)
    (ht : IsSelfAdjoint T) (P : PencilRoot (T*pairedFiniteBlockDiagonal B*T) δ)
    (Q : ∀ i, TraceProbe16 (B i + δ • S i) (r i + δ*s i))
    (R : ∀ i, E i →L[ℂ] E i) (hR : ∀ i x, Resolves16 (U i) (S i) (B i) a δ x (R i x)) :
    (∑' i : CompactEigenIndex (normalized16 P (T*pairedFiniteBlockDiagonal S*T)),
      windowTraceWeight a δ i.1.re) = ∑ i, -((Q i).L (R i)).im := by
  let X := fun j : Σ i, (Q i).ι => (PiLp.single 2 j.1 ((Q j.1).X j.2) : PiLp 2 E)
  let Y := fun j => pairedFiniteBlockDiagonal R (X j)
  have he (j) : Resolves16 (pairedFiniteBlockDiagonal U) (pairedFiniteBlockDiagonal S)
      (pairedFiniteBlockDiagonal B) a δ (X j) (Y j) := by
    apply PiLp.ext
    intro i
    exact hR i (X j i)
  have hx (v) : HasSum (fun j => ‖⟪v,X j⟫_ℂ‖^2)
      (opForm16 (pairedFiniteBlockDiagonal B + δ • pairedFiniteBlockDiagonal S) v) := by
    rw [show pairedFiniteBlockDiagonal B + δ • pairedFiniteBlockDiagonal S =
      pairedFiniteBlockDiagonal (fun i => B i + δ • S i) from rfl]
    exact TraceProbe16.block_coeff Q v
  have h := windowTrace16_frame (traceBudget16_diagonal hB) (traceBudget16_diagonal hS)
    hT ht ha hd P X Y hx he
  have hi (i) : HasSum (fun j => -(⟪X ⟨i,j⟩,Y ⟨i,j⟩⟫_ℂ).im) (-((Q i).L (R i)).im) := by
    refine (Complex.hasSum_im ((Q i).eval (R i))).neg.congr_fun fun j => ?_
    change -(⟪PiLp.single 2 i ((Q i).X j),Y ⟨i,j⟩⟫_ℂ).im = _
    rw [← inner_conj_symm,inner_single16,inner_conj_symm]
    simp only [Y,X,pairedFiniteBlockDiagonal_apply,PiLp.single_eq_same]
  exact ((h.sigma hi).tsum_eq.symm.trans (tsum_fintype _))

end Block

end HighDimPolya.Quantitative
end
end
