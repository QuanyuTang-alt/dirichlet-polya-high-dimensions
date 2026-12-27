/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.PencilTrace
public import HighDimPolya.Quantitative.TraceAssembly
import Mathlib.Tactic

/-! # Resolvent representation of the linear spectral term -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate Topology NNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {S B T U : H →L[ℂ] H} {a δ : ℝ}

/-- Scalar coefficient multiplying the identity in the continued resolvent. -/
def pencilPole16 (a δ : ℝ) : ℂ := 1 + a * δ * Complex.I

lemma pencilPole16_ne (a δ : ℝ) : pencilPole16 a δ ≠ 0 := by
  intro h
  simpa [pencilPole16] using congrArg Complex.re h

/-- The equation for a vector of the continued resolvent in the positive sign convention. -/
def Resolves16 (U S B : H →L[ℂ] H) (a δ : ℝ) (x y : H) :=
  pencilPole16 a δ • y = U (x + S y - ((a:ℂ)*Complex.I) • B y)

omit [CompleteSpace H] in
lemma Resolves16.lift {x y : H} (h : Resolves16 U S B a δ x y) (hT : T * T = U) :
    ∃ w, T w = y ∧ pencilPole16 a δ • w =
      T x + (T*S*T) w - ((a:ℂ)*Complex.I) • (T*B*T) w := by
  let v := x + S y - ((a:ℂ)*Complex.I) • B y
  let w := (pencilPole16 a δ)⁻¹ • T v
  have h₁ : T w = y := by
    rw [show T w = (pencilPole16 a δ)⁻¹ • (T*T) v from T.map_smul _ _, hT,
      show U v = pencilPole16 a δ • y from h.symm,inv_smul_smul₀ (pencilPole16_ne _ _)]
  refine ⟨w,h₁,?_⟩
  change pencilPole16 a δ • w = T x + T (S (T w)) - _ • T (B (T w))
  rw [h₁,show pencilPole16 a δ • w = T v from smul_inv_smul₀ (pencilPole16_ne _ _) _]
  simp [v]

def windowDensity16 (a δ y : ℝ) := a*δ^2 / ((1-y)^2+(a*δ)^2)

lemma windowDensity16_im (ha : 0 < a) (hd : 0 < δ) {y : ℝ} {u v : ℂ}
    (h : (pencilPole16 a δ - y) * v = δ * u) :
    -(conj u * v).im = windowDensity16 a δ y * ‖u‖^2 := by
  have hz : pencilPole16 a δ - y ≠ 0 := by
    intro h₀
    have h₁ := congrArg Complex.im h₀
    simp [pencilPole16] at h₁
    aesop
  rw [show v = δ * u / (pencilPole16 a δ - y) from (eq_div_iff hz).mpr ((mul_comm _ _).trans h),
    ← mul_div_assoc,← mul_assoc,mul_comm (conj u),mul_assoc,Complex.conj_mul',Complex.div_im]
  simp [pencilPole16,windowDensity16,Complex.normSq_apply,← Complex.ofReal_pow]
  ring


lemma normalized16_equation (R : PencilRoot B δ) (A : H →L[ℂ] H)
    {x w : H} (h : pencilPole16 a δ • w = x + A w - ((a:ℂ)*Complex.I) • B w) :
    pencilPole16 a δ • R.W w - normalized16 R A (R.W w) = (δ:ℂ) • R.Z x := by
  have hv := congrArg R.Z h
  simp only [map_smul,map_sub,map_add] at hv
  have hw : R.W w = (δ:ℂ) • R.Z w + R.Z (B w) := by
    rw [Complex.coe_smul,← R.ZW (R.W w),R.square,map_add,R.Z.map_smul_of_tower]
  have he := normalized16_sub_id R A (R.W w)
  rw [R.ZW,map_sub,← Complex.coe_smul] at he
  rw [sub_eq_iff_eq_add.mp he,hw]
  rw [show R.Z x = pencilPole16 a δ • R.Z w - R.Z (A w) + ((a:ℂ)*Complex.I) • R.Z (B w)
    by rw [hv];abel]
  unfold pencilPole16
  module


theorem Resolves16.hasSum {x y : H} (h : Resolves16 U S B a δ x y) (hT : T * T = U)
    (ht : IsSelfAdjoint T) (ha : 0 < a) (hd : 0 < δ) (P : PencilRoot (T*B*T) δ)
    (hc : IsCompactOperator (normalized16 P (T*S*T)))
    (hs : IsSelfAdjoint (normalized16 P (T*S*T))) :
    HasSum (fun i : CompactEigenIndex (normalized16 P (T*S*T)) =>
      windowDensity16 a δ i.1.re *
        ‖⟪compactEigenbasis _ hc hs i,P.Z (T x)⟫_ℂ‖^2) (-(⟪x,y⟫_ℂ).im) := by
  obtain ⟨w,rfl,hw⟩ := h.lift hT
  have he := normalized16_equation P (T*S*T) hw
  let b := compactEigenbasis _ hc hs
  have hi : ⟪x,T w⟫_ℂ = ⟪P.Z (T x),P.W w⟫_ℂ := by
    rw [P.innerZ,P.ZW,(isSelfAdjoint_iff_isSymmetric.mp ht).apply_clm]
  rw [hi]
  refine (Complex.hasSum_im (b.hasSum_inner_mul_inner _ _)).neg.congr_fun fun i => ?_
  have hi' := congrArg (fun z => ⟪b i,z⟫_ℂ) he
  have hb : normalized16 P (T*S*T) (b i) = i.1 • b i := compactEigenbasis_eigen _ _ _ _
  simp only [inner_sub_right,inner_smul_right,← (isSelfAdjoint_iff_isSymmetric.mp hs).apply_clm,
    hb,inner_smul_left] at hi'
  change _ = -(⟪P.Z (T x),b i⟫_ℂ * ⟪b i,P.W w⟫_ℂ).im
  rw [← windowDensity16_im ha hd (v := ⟪b i,P.W w⟫_ℂ),inner_conj_symm]
  rw [show conj i.1 = i.1 from compactEigenbasis_conj _ hc hs i] at hi'
  rw [Complex.conj_eq_iff_re.mp (compactEigenbasis_conj _ hc hs i),sub_mul]
  exact hi'


theorem windowTrace16_frame {r s : ℝ}
    (hB : TraceBudget16 B r) (hS : TraceBudget16 S s)
    (hT : T * T = U) (ht : IsSelfAdjoint T) (ha : 0 < a) (hd : 0 < δ)
    (P : PencilRoot (T*B*T) δ) {κ : Type*} (X Y : κ → H)
    (hX : ∀ v, HasSum (fun j => ‖⟪v,X j⟫_ℂ‖^2) (opForm16 (B + δ • S) v))
    (hY : ∀ j, Resolves16 U S B a δ (X j) (Y j)) :
    HasSum (fun j => -(⟪X j,Y j⟫_ℂ).im)
      (∑' i : CompactEigenIndex (normalized16 P (T*S*T)),windowTraceWeight a δ i.1.re) := by
  let A := normalized16 P (T*S*T)
  have hb := hB.weighted ht
  have hs := hS.weighted ht
  have hp : A.IsPositive := normalized16_positive P hd hb.pos hs.pos
  have hc := normalized16_compact P hb.compact hs.compact
  let b := compactEigenbasis A hc hp.isSelfAdjoint
  let F := fun i : CompactEigenIndex A => fun j =>
    windowDensity16 a δ i.1.re * ‖⟪b i,P.Z (T (X j))⟫_ℂ‖^2
  have hi (i : CompactEigenIndex A) :
      HasSum (F i) (windowTraceWeight a δ i.1.re) := by
    have h₁ : opForm16 (B + δ • S) (T (P.Z (b i))) = i.1.re := by
      have h₂ : normalized16 P (T*S*T) (b i) = i.1 • b i := compactEigenbasis_eigen _ _ _ _
      have h₃ : (⟪normalized16 P (T*S*T) (b i),b i⟫_ℂ).re = i.1.re := by
        rw [h₂,inner_smul_left,inner_self_eq_norm_sq_to_K,b.orthonormal.norm_eq_one]
        simp
      rw [← h₃]
      change _ = (⟪P.Z (T (B (T (P.Z (b i)))) + δ • T (S (T (P.Z (b i))))),b i⟫_ℂ).re
      rw [opForm16,← (isSelfAdjoint_iff_isSymmetric.mp ht).apply_clm,add_apply,smul_apply,
        map_add,T.map_smul_of_tower,P.innerZ]
    have h₁' := (hX (T (P.Z (b i)))).mul_left (windowDensity16 a δ i.1.re)
    rw [h₁,mul_comm] at h₁'
    refine h₁'.congr_fun fun j => ?_
    unfold F
    rw [← P.innerZ,← (isSelfAdjoint_iff_isSymmetric.mp ht).apply_clm]
  have hj (j : κ) : HasSum (fun i => F i j) (-(⟪X j,Y j⟫_ℂ).im) :=
    (hY j).hasSum hT ht ha hd P hc hp.isSelfAdjoint
  have hF : Summable (Function.uncurry F) := by
    have hn (i) := positive_compactEigenIndex_nonneg A hc hp i
    refine (summable_prod_of_nonneg fun p => ?_).mpr ⟨fun i => (hi i).summable,?_⟩
    · simp only [Function.uncurry,F,windowDensity16]
      positivity
    · simp only [Function.uncurry,(hi _).tsum_eq]
      exact Summable.of_nonneg_of_le (fun i => windowTraceWeight_nonneg ha (hn i))
        (fun i => windowTraceWeight_upper ha hd (hn i))
        ((normalized16_summable P hd hs hb).mul_right _)
  have h := hF.prod_symm.prod.hasSum
  change HasSum (fun j => ∑' i, F i j) (∑' j, ∑' i, F i j) at h
  rw [hF.tsum_comm] at h
  simp_rw [(hj _).tsum_eq,(hi _).tsum_eq] at h
  exact h

end HighDimPolya.Quantitative
end
end
