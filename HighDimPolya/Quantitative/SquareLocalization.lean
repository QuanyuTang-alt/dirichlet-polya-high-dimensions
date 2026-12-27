/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.SquareIdentity

/-! # The cutoff error in the weighted index estimate -/

@[expose] public section
noncomputable section
namespace HighDimPolya.Quantitative
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ENNReal Topology
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {Ω : Set (Ambient d)}
open scoped ComplexConjugate SchwartzMap

open ContinuousLinearMap

variable {L m : ℕ} {h : ℝ} {a : Fin L → Fin d} {ρ : ℝ}
local notation "Rι" => AllRows16 d L

section
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {K S H U V : G →L[ℂ] G}

lemma traceAbs16_commutator (hk : IsSelfAdjoint K) (hs : IsSelfAdjoint S)
    (hh : H = traceAbs16 (K.comp S - S.comp K)) (x y : G) :
    ‖⟪(K.comp S - S.comp K) x,y⟫_ℂ‖ ≤
      √((⟪H x,x⟫_ℂ).re) * √((⟪H y,y⟫_ℂ).re) := by
  have ha : adjoint (K.comp S - S.comp K) = -(K.comp S - S.comp K) := by
    rw [map_sub,adjoint_comp,adjoint_comp,isSelfAdjoint_iff'.mp hk,isSelfAdjoint_iff'.mp hs,
      neg_sub]
  have hn (T : G →L[ℂ] G) : traceAbs16 (-T) = traceAbs16 T := by
    rw [traceAbs16,map_neg,neg_comp,comp_neg,neg_neg]
    rfl
  have h := traceAbs16_cross (K.comp S - S.comp K) x y
  rwa [ha,hn,← hh] at h

/-- The local and global frequency weights need only agree on the cutoff. -/
theorem localized_error16 (hk : IsSelfAdjoint K) (hs : IsSelfAdjoint S)
    (hh : H = traceAbs16 (K.comp S - S.comp K)) (hv : IsSelfAdjoint V)
    (he : V.comp K = K.comp U) (x y : G) :
    ‖⟪(1 - V.comp (S.comp V)) (K x) - K (x - U.comp (S.comp U) x),y⟫_ℂ‖ ≤
      √((⟪H (U x),U x⟫_ℂ).re) * √((⟪H (V y),V y⟫_ℂ).re) := by
  have he' (v : G) : V (K v) = K (U v) := DFunLike.congr_fun he v
  have e : (1 - V.comp (S.comp V)) (K x) - K (x - U.comp (S.comp U) x) =
      V ((K.comp S - S.comp K) (U x)) := by
    simp only [sub_apply,comp_apply,map_sub,he']
    rw [show (1 : G →L[ℂ] G) (K x) = K x from rfl]
    abel
  rw [e,← adjoint_inner_right,isSelfAdjoint_iff'.mp hv]
  exact traceAbs16_commutator hk hs hh _ _

end

lemma restrictedS16_selfAdjoint (hd : 0 < d) (a : Fin L → Fin d) (Ω : Set (Ambient d))
    [IsFiniteMeasure (volume.restrict Ω)] : IsSelfAdjoint (restrictedS16 hd a Ω) :=
  rowCompression16_selfAdjoint _ ((envelopeData16 hd a).S_positive Ω).isSelfAdjoint

theorem squareK16_localize (a : Fin L → Fin d) (k j : Fin L) (h : ℝ) (s : Square16 L m)
    (U V : RestrictedRows16 (retainedRow16 a) →L[ℂ] RestrictedRows16 (retainedRow16 a))
    (u v : Rι → Ambient d → ℂ)
    (hu : ∀ x i, (U x i : Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d).restrict (retainedRow16 a i)]
      fun ξ => u i ξ * x i ξ)
    (hv : ∀ x i, (V x i : Ambient d → ℂ) =ᵐ[(angularFrequencyMeasure d).restrict (retainedRow16 a i)]
      fun ξ => v i ξ * x i ξ)
    (he : ∀ i ∈ headRows16 d L, ∀ ξ ∈ retainedRow16 a i,
      squareCut16 a k j h s ξ ≠ 0 → v i ξ = u i ξ) :
    V.comp (squareK16 a k j h s) = (squareK16 a k j h s).comp U := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro i
  apply Lp.ext
  rw [comp_apply,comp_apply]
  by_cases hi : i ∈ headRows16 d L
  · filter_upwards [hv (squareK16 a k j h s x) i,hu x i,
        ae_restrict_mem (μ := angularFrequencyMeasure d) (retainedRow16_open a i).measurableSet,
        squareRow16_coe a k j h s hi (x i),squareRow16_coe a k j h s hi (U x i)]
      with ξ h₁ h₂ hξ h₃ h₄
    rw [h₁,squareK16,pairedFiniteBlockDiagonal_apply,pairedFiniteBlockDiagonal_apply,h₃,h₄,h₂]
    by_cases he' : squareCut16 a k j h s ξ = 0
    · simp [he']
    · rw [he i hi ξ hξ he',mul_left_comm]
  · filter_upwards [hv (squareK16 a k j h s x) i,
      Lp.coeFn_zero ℂ 2 ((angularFrequencyMeasure d).restrict (retainedRow16 a i))] with ξ h₁ hz
    rw [h₁,squareK16,pairedFiniteBlockDiagonal_apply,pairedFiniteBlockDiagonal_apply]
    rw [squareRow16,ite_eq_right hi,zero_apply,zero_apply,hz]
    exact mul_zero _

theorem squareK16_commute (a : Fin L → Fin d) (k j : Fin L) (h : ℝ) (s : Square16 L m)
    (T : RotationData16 d (AllRows16 d L)) :
    (T.restrictedU (retainedRow16 a)).comp (squareK16 a k j h s) =
      (squareK16 a k j h s).comp (T.restrictedU (retainedRow16 a)) :=
  squareK16_localize a k j h s _ _ (fun i ξ => (T.quotient i ξ : ℂ))
    (fun i ξ => (T.quotient i ξ : ℂ)) (T.restrictedU_coe _) (T.restrictedU_coe _)
    (fun _ _ _ _ _ => rfl)

theorem square_localized_error16 (hd : 0 < d) (a : Fin L → Fin d)
    [IsFiniteMeasure (volume.restrict Ω)] (hs : MeasurableSet Ω) (hf : volume Ω < ⊤)
    (k j : Fin L) (h : ℝ) (s : Square16 L m)
    (U V : RestrictedRows16 (retainedRow16 a) →L[ℂ] RestrictedRows16 (retainedRow16 a))
    (hv : IsSelfAdjoint V) (he : V.comp (squareK16 a k j h s) = (squareK16 a k j h s).comp U)
    (x y : RestrictedRows16 (retainedRow16 a)) :
    let K := squareK16 a k j h s
    let S := restrictedS16 hd a Ω
    let H := squareAbs16 hd a Ω k j h s
    ‖⟪(1 - V.comp (S.comp V)) (K x) - K (x - U.comp (S.comp U) x),y⟫_ℂ‖ ≤
      √((⟪H (U x),U x⟫_ℂ).re) * √((⟪H (V y),V y⟫_ℂ).re) :=
  localized_error16 (squareK16_selfAdjoint a k j h s) (restrictedS16_selfAdjoint hd a Ω)
    (squareAbs16_eq hd a hs hf k j h s) hv he x y

end HighDimPolya.Quantitative
end
end
