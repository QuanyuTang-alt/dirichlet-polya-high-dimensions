/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Quantitative.PencilCost
import Mathlib.Tactic

/-! # Localized index estimate after conjugation by multiplication weights -/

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

variable {S T V K D : H →L[ℂ] H}


variable {ι κ : Type*}
open scoped Topology

def localPencil16 (S V : H →L[ℂ] H) := 1 - V*S*V

def regularizer16 (B K D V : H →L[ℂ] H) := V*localMajorant16 K D B*V

def columnMap16 (S B : H →L[ℂ] H) (K D V : ι → H →L[ℂ] H) (t : ι → ℝ)
    (Q : ∀ i, PencilRoot (regularizer16 B (K i) (D i) (V i)) δ) (i : ι) :=
  localColumn16 (Q i) (localPencil16 S (V i)) (t i)

theorem weighted_index16 {F : H →L[ℂ] H} {r s : ℝ}
    (hd : 0 < δ) (hb : TraceBudget16 B r)
    (hs : TraceBudget16 S s) (ha : IsSelfAdjoint (S+A)) (ca : IsCompactOperator (S+A))
    (hdom : ∀ x, |(⟪A x,x⟫_ℂ).re| ≤ (⟪B x,x⟫_ℂ).re)
    (hp : 0 < a) (had : a*δ ≤ 1/2)
    (hf : ∀ x, |(⟪F x,x⟫_ℂ).re| ≤ (a/2)*(⟪B x,x⟫_ℂ).re)
    (u : HilbertBasis κ ℂ H) (K D V : ι → H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (hk : ∀ i, ‖K i‖ ≤ 1) (hK : ∀ i, IsSelfAdjoint (K i))
    (hv : ∀ i, IsSelfAdjoint (V i)) (hl : ∀ i, K i * V i = T * K i)
    (hr : ∀ i, V i * K i = K i * T)
    (hD : ∀ i, D i = traceAbs16 ((K i).comp S - S.comp (K i)))
    (t : ι → ℝ) (htp : ∀ i, 0 < t i) (hts : ∀ s : Finset ι, ∑ i ∈ s, t i ≤ 1)
    (hbudget : ∀ (s : Finset ι) x, ∑ i ∈ s,
      t i * ((⟪localMajorant16 (K i) (D i) B (K i x),K i x⟫_ℂ).re +
        (⟪D i x,x⟫_ℂ).re) ≤ (⟪B x,x⟫_ℂ).re)
    (R : ι → ι → H →L[ℂ] H)
    (hexp : ∀ x : H, Tendsto (fun s : Finset ι =>
      ∑ i ∈ s, ∑ j ∈ s, ⟪R i j (K j x),K i x⟫_ℂ) atTop (𝓝 ⟪(A-F) x,x⟫_ℂ))
    (P : PencilRoot (T*B*T) δ)
    (Q : ∀ i, PencilRoot (regularizer16 B (K i) (D i) (V i)) δ)
    (hm : pencilCost16 u (weightedBlock16 (columnMap16 S B K D V t Q) (liftedPieces16 V R)) < ⊤) :
    |(compactInclusiveCount (T*(S+A)*T) 1 : ℝ) - (compactInclusiveCount (T*S*T) 1 : ℝ)| ≤
      4*a * (∑' i : CompactEigenIndex (normalized16 P (T*S*T)), windowTraceWeight a δ i.1.re) +
      400 / a^2 * (pencilCost16 u
        (weightedBlock16 (columnMap16 S B K D V t Q) (liftedPieces16 V R))).toReal := by
  have hbase := hs.weighted hT
  have hmaj := hb.weighted hT
  have hdiff : T*(S+A)*T - T*S*T = T*A*T := by rw [mul_add,add_mul,add_sub_cancel_left]
  have hrem : T*(S+A)*T - T*S*T - T*F*T = T*(A-F)*T := by rw [hdiff,mul_sub,sub_mul]
  have hnc (i) : (D i).IsPositive := by rw [hD]; exact traceAbs16_positive _
  obtain ⟨hw,hw'⟩ := pencilCost16_le _ _ hm
  refine indexEstimate16 P hd hmaj.pos hmaj.compact hbase.pos hbase.compact (ha.conjugate_self hT)
    ((ca.clm_comp T).comp_clm T) ?_ hp had (normalized16_summable P hd hbase hmaj)
    (T*F*T) ?_ u K (fun i => localPencil16 S (V i)) _ Q
    (fun i => (show IsSelfAdjoint (1 : H →L[ℂ] H) from star_one _).sub (hs.pos.isSelfAdjoint.conjugate_self (hv i))) t htp hts
    (fun x i => (⟪D i (T x),T x⟫_ℂ).re) (fun _ i => (hnc i).re_inner_nonneg_left _)
    (fun i => localRoot16_le hd.le hT (hv i) (hK i) (hk i) (hnc i) (hl i) P (Q i))
    (fun x i => localRoot16_comm hd.le hb.pos hs.pos.isSelfAdjoint (hv i) (hK i) (hD i) (hr i) (Q i) x)
    (fun x s => localRoot16_budget hd.le hT K D V hv hk hr P Q t (fun i => (htp i).le)
      s (hts s) (hbudget s) x)
    (liftedPieces16 V R) ?_ _ hw hw'
  · intro x
    rw [hdiff,sandwich_inner16 hT,sandwich_inner16 hT]
    exact hdom _
  · intro x
    rw [sandwich_inner16 hT,sandwich_inner16 hT]
    exact hf _
  · rw [hrem]
    exact liftedPieces16_tendsto K V R hT hv hr hexp

end HighDimPolya.Quantitative
end
end
