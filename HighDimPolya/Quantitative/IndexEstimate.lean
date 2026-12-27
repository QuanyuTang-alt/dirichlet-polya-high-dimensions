/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.BlockEnergy
public import HighDimPolya.Quantitative.LocalInverse
import Mathlib.Tactic

/-! # Variational comparison with countably many local resolvents -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false


open ContinuousLinearMap Module
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H} {a δ : ℝ}

open scoped Topology
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable {ι κ : Type*}

def localColumn16 {B : G →L[ℂ] G} (P : PencilRoot B δ) (A : G →L[ℂ] G) (t : ℝ) :=
  (Real.sqrt t:ℂ) • graphMap16 P A

theorem localColumn16_unit {C D : G →L[ℂ] G} (P : PencilRoot D δ) (hc : IsSelfAdjoint C)
    {t : ℝ} (ht : 0 < t) : IsUnit (localColumn16 P C t) := by
  have hi : IsUnit ((Real.sqrt t:ℂ) • (1:G →L[ℂ] G)) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (isUnit_iff_ne_zero.mpr (by exact_mod_cast (Real.sqrt_pos.mpr ht).ne' :
      (Real.sqrt t:ℂ) ≠ 0)).map _
  have h := hi.mul (graphMap_unit16 P hc)
  rw [smul_mul_assoc,one_mul] at h
  exact h

/-- The weighted column absorbs the factors √τ from the localization budget. -/
lemma localColumn16_sq {C D : G →L[ℂ] G} (P : PencilRoot D δ)
    (hc : IsSelfAdjoint C) {t : ℝ} (ht : 0 ≤ t) (x : G) :
    ‖localColumn16 P C t x‖^2 = t * graphEnergy16 P C x := by
  rw [localColumn16,smul_apply,norm_smul,mul_pow,graphMap16_norm _ hc,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt ht]

def weightedBlock16 (L : ι → G →L[ℂ] G) (R : ι → ι → G →L[ℂ] G) (i j : ι) :=
  adjoint (Ring.inverse (L i)) * R i j * Ring.inverse (L j)

omit [CompleteSpace H] in
theorem cancel_columns16 (L : ι → G →L[ℂ] G) (hu : ∀ i, IsUnit (L i))
    (R : ι → ι → G →L[ℂ] G) (s : Finset ι) (Y : ι → H →L[ℂ] G) (x : H)
    (v : ι → G) (hv : ∀ i, Y i x = L i (v i)) :
    blockDiagonal16 s Y (weightedBlock16 L R) x =
      ∑ i ∈ s, ∑ j ∈ s, ⟪R i j (v j),v i⟫_ℂ := by
  have h (i) : Ring.inverse (L i) (Y i x) = v i := by
    rw [hv]
    exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hu i)) (v i)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ⟪adjoint (Ring.inverse (L i)) (R i j (Ring.inverse (L j) (Y j x))),Y i x⟫_ℂ = _
  rw [adjoint_inner_left,h,h]

/-- The index estimate in graph coordinates. A, A' are the reference
and perturbed compact operators, B is the conjugated majorant. The local
operators C i are the unregularized local pencils. The expansion need
only converge on each diagonal form. -/
theorem indexEstimate16 {A' : H →L[ℂ] H} (P : PencilRoot B δ) (hd : 0 < δ)
    (hb : B.IsPositive) (cb : IsCompactOperator B)
    (ha : A.IsPositive) (ca : IsCompactOperator A) (ha' : IsSelfAdjoint A') (ca' : IsCompactOperator A')
    (hdom : ∀ x, |(⟪(A'-A) x,x⟫_ℂ).re| ≤ (⟪B x,x⟫_ℂ).re)
    (hp : 0 < a) (hs : a*δ ≤ 1/2)
    (ht : Summable (fun i : CompactEigenIndex (normalized16 P A) => i.1.re))
    (F : H →L[ℂ] H) (hf : ∀ x, |(⟪F x,x⟫_ℂ).re| ≤ (a/2)*(⟪B x,x⟫_ℂ).re)
    (u : HilbertBasis κ ℂ G) (K : ι → H →L[ℂ] G) (C D : ι → G →L[ℂ] G)
    (Q : ∀ i, PencilRoot (D i) δ) (hc : ∀ i, IsSelfAdjoint (C i))
    (t : ι → ℝ) (htp : ∀ i, 0 < t i) (hts : ∀ s : Finset ι, ∑ i ∈ s, t i ≤ 1)
    (h : H → ι → ℝ) (hh : ∀ x i, 0 ≤ h x i)
    (hl : ∀ i y, ‖P.W (adjoint (K i) y)‖ ≤ ‖(Q i).W y‖)
    (he : ∀ x i y, ‖⟪C i (K i x) - K i (x - A x),y⟫_ℂ‖ ≤ Real.sqrt (h x i) * ‖(Q i).W y‖)
    (hbudget : ∀ (x : H) (s : Finset ι),
      ∑ i ∈ s, t i * (‖(Q i).W (K i x)‖^2 + h x i) ≤ ‖P.W x‖^2)
    (R : ι → ι → G →L[ℂ] G)
    (hexp : ∀ x : H, Tendsto (fun s : Finset ι =>
      ∑ i ∈ s, ∑ j ∈ s, ⟪R i j (K j x),K i x⟫_ℂ) atTop (𝓝 ⟪(A'-A-F) x,x⟫_ℂ))
    (w : ι → ι → ℝ)
    (hw : ∀ i j, HasSum (fun k =>
      ‖adjoint (weightedBlock16 (fun i => localColumn16 (Q i) (C i) (t i)) R i j) (u k)‖^2) (w i j))
    {M : ℝ} (hm : ∀ s : Finset ι, ∑ i ∈ s, ∑ j ∈ s, w i j ≤ M) :
    |(compactInclusiveCount A' 1 : ℝ) - (compactInclusiveCount A 1 : ℝ)| ≤
        4*a * (∑' i : CompactEigenIndex (normalized16 P A), windowTraceWeight a δ i.1.re) +
        400 / a^2 * M := by
  obtain ⟨V,hV,hx,hr⟩ := normalized16_crossing P hd hb cb ha ca ha' ca' hdom hp hs ht F hf
  let L := fun i => localColumn16 (Q i) (C i) (t i)
  let Y := fun i => (L i).comp ((K i).comp (P.Z.comp V.subtypeL))
  have hy (s : Finset ι) (x : V) : ∑ i ∈ s, ‖Y i x‖^2 ≤ 10 * ‖x‖^2 := by
    have hu := graph_budget16 P (1-A) D C Q K t (fun i => (htp i).le) s (hts s)
      (P.Z x) (h (P.Z x)) (hh _) hl (he _) (hbudget _ s)
    have hv : graphEnergy16 P (1-A) (P.Z x) ≤ 5 * ‖x‖^2 := (hx x x.property).1
    refine le_trans (le_of_eq ?_) (hu.trans (by linarith))
    exact Finset.sum_congr rfl fun i _ => localColumn16_sq (Q i) (hc i) (htp i).le _
  let f := fun x : V => ⟪(A'-A-F) (P.Z x),P.Z x⟫_ℂ
  have hf' (x : V) : a/2*‖x‖^2 ≤ |(f x).re| := (hx x x.property).2
  have hconv (x : V) : Tendsto (fun s => blockDiagonal16 s Y (weightedBlock16 L R) x)
      atTop (𝓝 (f x)) := by
    refine (hexp (P.Z x)).congr' (Eventually.of_forall fun s => ?_)
    exact (cancel_columns16 L (fun i => localColumn16_unit (Q i) (hc i) (htp i)) R s Y x
      (fun i => K i (P.Z x)) (fun _ => rfl)).symm
  exact hr.trans (add_le_add_right (block_rank16 u Y hy (weightedBlock16 L R) w hw hm f hconv hp hf') _)

end HighDimPolya.Quantitative
end
end
