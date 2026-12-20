/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Matrix.FrozenY
import Mathlib.Tactic

/-! # Estimates for the second frozen matrix family -/

/-! ## Directional moments of the exponential radial envelope

The spherical denominator is retained before the radial cost is bounded.
The lift-radius cost is absorbed by a tilt of size 1/(4K).
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 500000 in
lemma radial_fourth_comparison {d : ℕ} (hd : 0<d)
    (h : ℝ → ℝ) (hh : Measurable h) (hh0 : ∀ s,0≤h s)
    (g : Ambient d → ℝ) (hg : Integrable g (angularFrequencyMeasure d))
    (_hg0 : ∀ x,0≤g x) {L : ℝ} (_hL : 0≤L)
    (hpoint : ∀ x : Ambient d,h (‖x‖^2)*‖x‖^4≤L*g x)
    (v : Ambient d) :
    Integrable (fun x : Ambient d => h (‖x‖^2)*⟪x,v⟫_ℝ^4)
      (angularFrequencyMeasure d) ∧
    (d:ℝ)*((d:ℝ)+2)*(∫ x,h (‖x‖^2)*⟪x,v⟫_ℝ^4
      ∂angularFrequencyMeasure d)≤3*‖v‖^4*L*∫ x,g x ∂angularFrequencyMeasure d := by
  have hi : Integrable (fun x : Ambient d => h (‖x‖^2)*‖x‖^4)
      (angularFrequencyMeasure d) := by
    apply (hg.const_mul L).mono'
      ((hh.comp (continuous_norm.pow 2).measurable).mul
        (continuous_norm.pow 4).measurable).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      change ‖h (‖x‖^2)*‖x‖^4‖≤L*g x
      rw [Real.norm_of_nonneg (mul_nonneg (hh0 _) (by positivity))]
      exact hpoint x
  refine ⟨integrable_radial_direction_fourth h hh hi v,?_⟩
  rw [radial_direction_fourth_moment hd h hh hi v]
  have hm := mul_le_mul_of_nonneg_left (integral_mono hi (hg.const_mul L) hpoint)
    (show 0≤3*‖v‖^4 by positivity)
  rw [integral_const_mul] at hm
  convert hm using 1; ring

lemma integrable_exp_fixedPowerShell {d : ℕ} (M : ℕ) (H A : ℝ) (hA : A≤1/8) :
    Integrable (fun x : Ambient d =>
      Real.exp (A*‖x‖^2)*fixedPowerShell M (‖x‖^2+H))
        (angularFrequencyMeasure d) := by
  let C := fixedPowerShellConstant M*Real.exp (-H/4)
  apply ((integrable_angular_gaussian (d := d)
    (by norm_num : (0:ℝ)<1/8)).const_mul C).mono'
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).mul
        ((continuous_fixedPowerShell M).comp (by fun_prop))).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    change ‖Real.exp (A*‖x‖^2)*fixedPowerShell M (‖x‖^2+H)‖≤
      C*Real.exp (-(1/8:ℝ)*‖x‖^2)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (fixedPowerShell_pos _ _).le)]
    have hh := mul_le_mul_of_nonneg_left (fixedPowerShell_gaussian M (‖x‖^2+H))
      (Real.exp_pos (A*‖x‖^2)).le
    apply hh.trans
    have he : A*‖x‖^2-(‖x‖^2+H)/4≤-H/4-(1/8:ℝ)*‖x‖^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hA (sq_nonneg ‖x‖)]
    have hm := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
      (fixedPowerShellConstant_pos M).le
    convert hm using 1 <;> (try dsimp only [C]) <;>
      simp only [sub_eq_add_neg,Real.exp_add] <;> ring_nf

lemma fixedPowerShell_radius_fourth_le {d : ℕ} {p H : ℝ}
    (hp : 0≤p) (hH : 0≤H) (M : ℕ) (x : Ambient d) :
    fixedPowerShell M (‖x‖^2-p+H)*‖x‖^4≤
      (p+1)^2*fixedPowerShell (M+2) (‖x‖^2-p+H) := by
  have hh := mul_le_mul_of_nonneg_left (radial_shift_radius_fourth_le hp hH x)
    (fixedPowerShell_pos M (‖x‖^2-p+H)).le
  convert hh using 1; unfold fixedPowerShell; rw [pow_add]; ring

set_option maxHeartbeats 500000 in
lemma fixedPowerShell_direction_fourth {d : ℕ} (hd : 0<d) {p H : ℝ}
    (hp : 0≤p) (hH : 0≤H) (hpd : p+1≤(d:ℝ)) (M : ℕ) (v : Ambient d) :
    Integrable (fun x : Ambient d =>
      fixedPowerShell M (‖x‖^2-p+H)*⟪x,v⟫_ℝ^4) (angularFrequencyMeasure d) ∧
    (∫ x : Ambient d,fixedPowerShell M (‖x‖^2-p+H)*⟪x,v⟫_ℝ^4
      ∂angularFrequencyMeasure d)≤
      3*‖v‖^4*∫ x : Ambient d,fixedPowerShell (M+2) (‖x‖^2-p+H)
        ∂angularFrequencyMeasure d := by
  have hh := radial_fourth_comparison hd (fun s => fixedPowerShell M (s-p+H))
    ((continuous_fixedPowerShell M).comp (by fun_prop)).measurable
    (fun s => (fixedPowerShell_pos M _).le)
    (fun x => fixedPowerShell (M+2) (‖x‖^2-p+H))
    (integrable_angular_fixedPowerShell (M+2) p H)
    (fun x => (fixedPowerShell_pos (M+2) _).le) (sq_nonneg (p+1))
    (fixedPowerShell_radius_fourth_le hp hH M) v
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have hf : (p+1)^2≤(d:ℝ)*((d:ℝ)+2) := by nlinarith only [hpd,hp,hdR]
  have hI := integral_nonneg (fun x : Ambient d =>
    (fixedPowerShell_pos (M+2) (‖x‖^2-p+H)).le) (μ := angularFrequencyMeasure d)
  refine ⟨hh.1,?_⟩
  apply (mul_le_mul_iff_of_pos_left (mul_pos hdR (by linarith : (0:ℝ)<(d:ℝ)+2))).mp
  apply hh.2.trans
  convert mul_le_mul_of_nonneg_left hf (mul_nonneg (show 0≤3*‖v‖^4 by positivity) hI)
    using 1 <;> ring

lemma retained_radius_fourth_exponential {K : ℕ} (hK : 1≤K) (z : Ambient K) :
    ‖z‖^4≤(K:ℝ)^2*fixedPowerShellConstant 2*
      Real.exp (‖z‖^2/(4*(K:ℝ))) := by
  have hK0 : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  have hs : 0≤‖z‖^2/(K:ℝ) := by positivity
  have hh := fixedPowerShell_polynomial 2 (‖z‖^2/(K:ℝ))
  rw [abs_of_nonneg hs] at hh
  have hp : (‖z‖^2/(K:ℝ))^2≤(1+‖z‖^2/(K:ℝ))^2 := by nlinarith only [hs]
  have hm := mul_le_mul_of_nonneg_left (hp.trans hh) (sq_nonneg (K:ℝ))
  convert hm using 1 <;> field_simp

set_option maxHeartbeats 500000 in
lemma exp_fixedPowerShell_direction_fourth {K : ℕ} (hK : 1≤K)
    (M : ℕ) (H A : ℝ) (hA : A+1/(4*(K:ℝ))≤1/8) (v : Ambient K) :
    Integrable (fun z : Ambient K =>
      Real.exp (A*‖z‖^2)*fixedPowerShell M (‖z‖^2+H)*⟪z,v⟫_ℝ^4)
        (angularFrequencyMeasure K) ∧
    (∫ z : Ambient K,Real.exp (A*‖z‖^2)*fixedPowerShell M (‖z‖^2+H)*⟪z,v⟫_ℝ^4
      ∂angularFrequencyMeasure K)≤
      3*‖v‖^4*fixedPowerShellConstant 2*
        ∫ z : Ambient K,Real.exp ((A+1/(4*(K:ℝ)))*‖z‖^2)*
          fixedPowerShell M (‖z‖^2+H) ∂angularFrequencyMeasure K := by
  let h := fun s : ℝ => Real.exp (A*s)*fixedPowerShell M (s+H)
  let g := fun z : Ambient K => Real.exp ((A+1/(4*(K:ℝ)))*‖z‖^2)*
    fixedPowerShell M (‖z‖^2+H)
  have hh : Measurable h := by
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_fixedPowerShell M).comp (continuous_id.add continuous_const))).measurable
  have hh0 (s : ℝ) : 0≤h s := mul_nonneg (Real.exp_pos _).le (fixedPowerShell_pos _ _).le
  have hg := integrable_exp_fixedPowerShell (d := K) M H (A+1/(4*(K:ℝ))) hA
  have hp (z : Ambient K) : h (‖z‖^2)*‖z‖^4≤
      ((K:ℝ)^2*fixedPowerShellConstant 2)*g z := by
    have hm := mul_le_mul_of_nonneg_left (retained_radius_fourth_exponential hK z)
      (hh0 (‖z‖^2))
    convert hm using 1; dsimp only [h,g]
    rw [add_mul,Real.exp_add]
    have he : 1/(4*(K:ℝ))*‖z‖^2=‖z‖^2/(4*(K:ℝ)) := by ring
    rw [he]
    ring
  have hc := radial_fourth_comparison (by omega : 0<K) h hh hh0 g hg
    (fun z => mul_nonneg (Real.exp_pos _).le (fixedPowerShell_pos _ _).le)
    (mul_nonneg (sq_nonneg (K:ℝ)) (fixedPowerShellConstant_pos 2).le) hp v
  have hK0 : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  have hfac : (K:ℝ)^2≤(K:ℝ)*((K:ℝ)+2) := by nlinarith only [hK0]
  have hI : 0≤∫ z,g z ∂angularFrequencyMeasure K :=
    integral_nonneg fun z => mul_nonneg (Real.exp_pos _).le (fixedPowerShell_pos _ _).le
  refine ⟨hc.1,?_⟩
  apply (mul_le_mul_iff_of_pos_left (mul_pos hK0 (by linarith : (0:ℝ)<(K:ℝ)+2))).mp
  apply hc.2.trans
  convert mul_le_mul_of_nonneg_left hfac
    (mul_nonneg (mul_nonneg (show 0≤3*‖v‖^4 by positivity)
      (fixedPowerShellConstant_pos 2).le) hI) using 1 <;> dsimp [g] <;> ring

end HighDimPolya

end
end

/-! ## Fixed-mask directional bounds on the original angular measure -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false

def primaryFixedPowerChart {n J K : ℕ} (p A : ℝ) (M : ℕ)
    (S : Set (Ambient (J+1))) (q : (Ambient K × Ambient (J+1)) × Ambient n) : ℝ :=
  if q.1.2∈S then Real.exp (A*‖q.1.1‖^2)*
    fixedPowerShell M (‖q.2‖^2-p+‖q.1.2‖^2+‖q.1.1‖^2) else 0

lemma primaryFixedPowerChart_nonneg {n J K : ℕ} (p A : ℝ) (M : ℕ)
    (S : Set (Ambient (J+1))) (q : (Ambient K × Ambient (J+1)) × Ambient n) :
    0≤primaryFixedPowerChart p A M S q := by
  unfold primaryFixedPowerChart
  split
  · exact mul_nonneg (Real.exp_pos _).le (fixedPowerShell_pos _ _).le
  · exact le_rfl

lemma primaryFixedPowerChart_comp_frame {n J K : ℕ}
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (p A : ℝ) (M : ℕ) (S : Set (Ambient (J+1))) (ξ : Ambient (n+((J+1)+K))) :
    primaryFixedPowerChart p A M S (primarySupportFrame e he ξ)=
      if (primarySupportFrame e he ξ).1.2∈S then
        Real.exp (A*‖(primarySupportFrame e he ξ).1.1‖^2)*
          fixedPowerShell M (‖ξ‖^2-p) else 0 := by
  unfold primaryFixedPowerChart
  have hn := primarySupportFrame_norm_sq e he ξ
  split
  · congr 2
    linarith only [hn]
  · rfl

lemma primaryFixedPowerChart_integrable {n J K : ℕ}
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (p A : ℝ) (M : ℕ) (hA : A≤1/8)
    {S : Set (Ambient (J+1))} (hS : MeasurableSet S) :
    Integrable (primaryFixedPowerChart (n := n) p A M S)
      (((angularFrequencyMeasure K).prod (angularFrequencyMeasure (J+1))).prod
        (angularFrequencyMeasure n)) := by
  let Q := primarySupportFrame e he
  apply ((primarySupportFrame_measurePreserving e he).integrable_comp_emb
    Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mp
  have hi := (primary_frame_fixedPower_integrable e he p M hA).indicator
    (hS.preimage Q.continuous.measurable.fst.snd)
  simpa only [Function.comp_def,primaryFixedPowerChart_comp_frame,
    Set.indicator,Set.mem_preimage] using! hi

set_option maxHeartbeats 700000 in
theorem primaryFixedPowerChart_y_fourth {n J K : ℕ} (hn : 0<n)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    {p A : ℝ} (hp : 0≤p) (hpn : p+1≤(n:ℝ)) (M : ℕ) (hA : A≤1/8)
    {S : Set (Ambient (J+1))} (hS : MeasurableSet S) (v : Ambient n) :
    Integrable (fun q : (Ambient K × Ambient (J+1)) × Ambient n =>
      primaryFixedPowerChart p A M S q*⟪q.2,v⟫_ℝ^4)
      (((angularFrequencyMeasure K).prod (angularFrequencyMeasure (J+1))).prod
        (angularFrequencyMeasure n)) ∧
    (∫ q,primaryFixedPowerChart p A M S q*⟪q.2,v⟫_ℝ^4
      ∂(((angularFrequencyMeasure K).prod (angularFrequencyMeasure (J+1))).prod
        (angularFrequencyMeasure n)))≤
      3*‖v‖^4*∫ q,primaryFixedPowerChart p A (M+2) S q
        ∂(((angularFrequencyMeasure K).prod (angularFrequencyMeasure (J+1))).prod
          (angularFrequencyMeasure n)) := by
  let F := primaryFixedPowerChart (n := n) (J := J) (K := K) p A M S
  let H := primaryFixedPowerChart (n := n) (J := J) (K := K) p A (M+2) S
  let G := fun q : (Ambient K × Ambient (J+1)) × Ambient n => F q*⟪q.2,v⟫_ℝ^4
  have hH := primaryFixedPowerChart_integrable e he p A (M+2) hA hS
  have hsm : Measurable G := by
    have hf : Measurable F := by
      unfold F primaryFixedPowerChart
      exact (((Real.continuous_exp.comp (by fun_prop)).mul
        ((continuous_fixedPowerShell M).comp (by fun_prop))).measurable).ite
        (hS.preimage (by fun_prop)) measurable_const
    exact hf.mul (by fun_prop)
  have hpoint (q : (Ambient K × Ambient (J+1)) × Ambient n) :
      G q≤(‖v‖^4*(p+1)^2)*H q := by
    dsimp [G,F,H,primaryFixedPowerChart]
    split
    · have hi := pow_le_pow_left₀ (abs_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) q.2 v) 4
      rw [Real.norm_eq_abs,← abs_pow,abs_of_nonneg (by positivity : 0≤⟪q.2,v⟫_ℝ^4),mul_pow] at hi
      have hr := fixedPowerShell_radius_fourth_le hp
        (by positivity : 0≤‖q.1.2‖^2+‖q.1.1‖^2) M q.2
      have h₁ := mul_le_mul_of_nonneg_left hi
        (mul_nonneg (Real.exp_pos (A*‖q.1.1‖^2)).le
          (fixedPowerShell_pos M (‖q.2‖^2-p+‖q.1.2‖^2+‖q.1.1‖^2)).le)
      have h₂ := mul_le_mul_of_nonneg_left hr
        (mul_nonneg (Real.exp_pos (A*‖q.1.1‖^2)).le (show 0≤‖v‖^4 by positivity))
      simp only [← add_assoc] at h₂
      exact h₁.trans (by convert h₂ using 1 <;> ring)
    · simp only [zero_mul,mul_zero,le_refl]
  have hGi : Integrable G _ := (hH.const_mul (‖v‖^4*(p+1)^2)).mono'
    hsm.aestronglyMeasurable (Filter.Eventually.of_forall fun q => by
      change ‖G q‖≤_
      rw [Real.norm_of_nonneg (mul_nonneg (primaryFixedPowerChart_nonneg _ _ _ _ _) (by positivity))]
      exact hpoint q)
  have hs (zu : Ambient K × Ambient (J+1)) :
      (∫ y,G (zu,y) ∂angularFrequencyMeasure n)≤
        3*‖v‖^4*∫ y,H (zu,y) ∂angularFrequencyMeasure n := by
    by_cases hu : zu.2∈S
    · have hh := (fixedPowerShell_direction_fourth hn hp
        (by positivity : 0≤‖zu.2‖^2+‖zu.1‖^2) hpn M v).2
      have hm := mul_le_mul_of_nonneg_left hh (Real.exp_pos (A*‖zu.1‖^2)).le
      dsimp only [G,F,H,primaryFixedPowerChart]
      simp only [ite_eq_left hu]
      simp only [mul_assoc,integral_const_mul,add_assoc] at hm ⊢
      convert hm using 1; ring
    · simp only [G,F,H,primaryFixedPowerChart,ite_eq_right hu,zero_mul,integral_zero,mul_zero,le_refl]
  have hm := integral_mono hGi.integral_prod_left (hH.integral_prod_left.const_mul (3*‖v‖^4)) hs
  rw [integral_const_mul,← integral_prod G hGi,← integral_prod H hH] at hm
  exact ⟨hGi,hm⟩

set_option maxHeartbeats 700000 in
theorem primaryFixedPowerChart_z_fourth {n J K : ℕ} (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (p A : ℝ) (M : ℕ) (hA : A+1/(4*(K:ℝ))≤1/8)
    {S : Set (Ambient (J+1))} (hS : MeasurableSet S) (v : Ambient K) :
    Integrable (fun q : (Ambient K × Ambient (J+1)) × Ambient n =>
      primaryFixedPowerChart p A M S q*⟪q.1.1,v⟫_ℝ^4)
      (((angularFrequencyMeasure K).prod (angularFrequencyMeasure (J+1))).prod
        (angularFrequencyMeasure n)) ∧
    (∫ q,primaryFixedPowerChart p A M S q*⟪q.1.1,v⟫_ℝ^4
      ∂(((angularFrequencyMeasure K).prod (angularFrequencyMeasure (J+1))).prod
        (angularFrequencyMeasure n)))≤
      3*‖v‖^4*fixedPowerShellConstant 2*
        ∫ q,primaryFixedPowerChart p (A+1/(4*(K:ℝ))) M S q
          ∂(((angularFrequencyMeasure K).prod (angularFrequencyMeasure (J+1))).prod
            (angularFrequencyMeasure n)) := by
  let F := primaryFixedPowerChart (n := n) (J := J) (K := K) p A M S
  let H := primaryFixedPowerChart (n := n) (J := J) (K := K) p (A+1/(4*(K:ℝ))) M S
  let G := fun q : (Ambient K × Ambient (J+1)) × Ambient n => F q*⟪q.1.1,v⟫_ℝ^4
  have hH := primaryFixedPowerChart_integrable e he p (A+1/(4*(K:ℝ))) M hA hS
  have hsm : Measurable G := by
    have hf : Measurable F := by
      unfold F primaryFixedPowerChart
      exact (((Real.continuous_exp.comp (by fun_prop)).mul
        ((continuous_fixedPowerShell M).comp (by fun_prop))).measurable).ite
        (hS.preimage (by fun_prop)) measurable_const
    exact hf.mul (by fun_prop)
  have hpoint (q : (Ambient K × Ambient (J+1)) × Ambient n) :
      G q≤(‖v‖^4*(K:ℝ)^2*fixedPowerShellConstant 2)*H q := by
    dsimp only [G,F,H,primaryFixedPowerChart]
    split
    · have hi := pow_le_pow_left₀ (abs_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) q.1.1 v) 4
      rw [Real.norm_eq_abs,← abs_pow,abs_of_nonneg (by positivity : 0≤⟪q.1.1,v⟫_ℝ^4),mul_pow] at hi
      have h₁ := mul_le_mul_of_nonneg_left hi (mul_nonneg (Real.exp_pos (A*‖q.1.1‖^2)).le
        (fixedPowerShell_pos M (‖q.2‖^2-p+‖q.1.2‖^2+‖q.1.1‖^2)).le)
      have h₂ := mul_le_mul_of_nonneg_left (retained_radius_fourth_exponential hK q.1.1)
        (mul_nonneg (mul_nonneg (Real.exp_pos (A*‖q.1.1‖^2)).le
          (fixedPowerShell_pos M (‖q.2‖^2-p+‖q.1.2‖^2+‖q.1.1‖^2)).le)
          (show 0≤‖v‖^4 by positivity))
      apply h₁.trans
      rw [add_mul,Real.exp_add]
      have heq : 1/(4*(K:ℝ))*‖q.1.1‖^2=‖q.1.1‖^2/(4*(K:ℝ)) := by ring
      rw [heq]
      convert h₂ using 1 <;> ring
    · simp only [zero_mul,mul_zero,le_refl]
  have hGi : Integrable G _ :=
    (hH.const_mul (‖v‖^4*(K:ℝ)^2*fixedPowerShellConstant 2)).mono'
      hsm.aestronglyMeasurable (Filter.Eventually.of_forall fun q => by
        change ‖G q‖≤_
        rw [Real.norm_of_nonneg (mul_nonneg (primaryFixedPowerChart_nonneg _ _ _ _ _) (by positivity))]
        exact hpoint q)
  let G' := fun q : Ambient K × (Ambient (J+1) × Ambient n) => G ((q.1,q.2.1),q.2.2)
  let H' := fun q : Ambient K × (Ambient (J+1) × Ambient n) => H ((q.1,q.2.1),q.2.2)
  have hmp := measurePreserving_prodAssoc (angularFrequencyMeasure K)
    (angularFrequencyMeasure (J+1)) (angularFrequencyMeasure n)
  have hG' : Integrable G' _ :=
    (hmp.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mp hGi
  have hH' : Integrable H' _ :=
    (hmp.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mp hH
  have hs (uy : Ambient (J+1) × Ambient n) :
      (∫ z,G' (z,uy) ∂angularFrequencyMeasure K)≤
        3*‖v‖^4*fixedPowerShellConstant 2*∫ z,H' (z,uy) ∂angularFrequencyMeasure K := by
    by_cases hu : uy.1∈S
    · have hh := (exp_fixedPowerShell_direction_fourth hK M
        (‖uy.2‖^2-p+‖uy.1‖^2) A hA v).2
      have heF : (fun z : Ambient K => G' (z,uy))=
          (fun z : Ambient K => Real.exp (A*‖z‖^2)*
            fixedPowerShell M (‖z‖^2+(‖uy.2‖^2-p+‖uy.1‖^2))*⟪z,v⟫_ℝ^4) := by
        funext z
        dsimp only [G',G,F,primaryFixedPowerChart]
        rw [ite_eq_left hu]
        congr 2
        ring_nf
      have heH : (fun z : Ambient K => H' (z,uy))=
          (fun z : Ambient K => Real.exp ((A+1/(4*(K:ℝ)))*‖z‖^2)*
            fixedPowerShell M (‖z‖^2+(‖uy.2‖^2-p+‖uy.1‖^2))) := by
        funext z
        dsimp only [H',H,primaryFixedPowerChart]
        rw [ite_eq_left hu]
        congr 2
        ring
      rw [heF,heH]
      exact hh
    · simp only [G',H',G,F,H,primaryFixedPowerChart,ite_eq_right hu,zero_mul,integral_zero,mul_zero,le_refl]
  have hm := integral_mono hG'.integral_prod_right
    (hH'.integral_prod_right.const_mul (3*‖v‖^4*fixedPowerShellConstant 2)) hs
  rw [integral_const_mul,← integral_prod_symm G' hG',← integral_prod_symm H' hH'] at hm
  have heG := hmp.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding G'
  have heH := hmp.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding H'
  rw [← heG,← heH] at hm
  exact ⟨hGi,hm⟩

end HighDimPolya

end
end

/-! ## Full ambient fourth moment with the primary band -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false

def fixedPowerFullFourthMassConstant (M : ℕ) (L : ℝ) : ℝ :=
  64*((3+256)*fixedPowerShellConstant 2*
    (2*fixedPowerShellMass M*Real.exp (1/2+L))+
      3*(2*fixedPowerShellMass (M+2)*Real.exp (1/2+L)))

lemma fixedPowerFullFourthMassConstant_nonneg (M : ℕ) (L : ℝ) :
    0≤fixedPowerFullFourthMassConstant M L := by
  unfold fixedPowerFullFourthMassConstant
  positivity [fixedPowerShellConstant_pos 2,fixedPowerShellMass_nonneg M,
    fixedPowerShellMass_nonneg (M+2)]

set_option maxHeartbeats 1100000 in
theorem primary_frame_fixedPower_full_fourth_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (M : ℕ) {A L : ℝ} (hA0 : 0≤A) (hA : A+1/(4*(K:ℝ))≤1/8) (hL : (K:ℝ)*A≤L)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (r : Ambient (J+1))
    (hr : |r (Fin.last J)|≤1/1000) (hrnorm : ‖r‖≤1)
    (v : Ambient (n+((J+1)+K))) (hv : ‖v‖≤1) :
    let F := fun ξ : Ambient (n+((J+1)+K)) =>
      if (primarySupportFrame e he ξ).1.2∈primaryBandBox J m σ r then
        Real.exp (A*‖(primarySupportFrame e he ξ).1.1‖^2)*
          fixedPowerShell M (‖ξ‖^2-((n+((J+1)+K):ℕ):ℝ)/2)*⟪ξ,v⟫_ℝ^4 else 0
    Integrable F (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,F ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      radialWeylDensity (n+((J+1)+K))*fixedPowerFullFourthMassConstant M L*
        Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4) := by
  dsimp only
  let Q := primarySupportFrame e he
  let p : ℝ := ((n+((J+1)+K):ℕ):ℝ)/2
  let S := primaryBandBox J m σ r
  let F := primaryFixedPowerChart (n := n) (J := J) (K := K) p A M S
  let Z := fun ξ => F (Q ξ)*⟪(Q ξ).1.1,(Q v).1.1⟫_ℝ^4
  let U := fun ξ => F (Q ξ)*⟪(Q ξ).1.2,(Q v).1.2⟫_ℝ^4
  let Y := fun ξ => F (Q ξ)*⟪(Q ξ).2,(Q v).2⟫_ℝ^4
  let w := radialWeylDensity (n+((J+1)+K))
  let δ := Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2)
  let Δ := Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4)
  let C := fun b => 2*fixedPowerShellMass b*Real.exp (1/2+L)
  let P : ℝ := (1+(J:ℝ)+(m:ℝ)^2)^2
  have hK0 : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  have hA₀ : A≤1/8 := by
    have hh : 0≤1/(4*(K:ℝ)) := by positivity
    linarith
  have hS : MeasurableSet S := measurableSet_euclideanBox _ _
  have hp : 0≤p := by dsimp [p]; positivity
  have hpn : p+1≤(n:ℝ) := by
    have hh : 4*((J:ℝ)+(K:ℝ)+3)≤((n+((J+1)+K):ℕ):ℝ) := by exact_mod_cast hretain
    dsimp [p]
    push_cast at hh ⊢
    linarith only [hh]
  have hFi := primaryFixedPowerChart_integrable e he p A M hA₀ hS
  have hbase : Integrable (fun ξ => F (Q ξ)) (angularFrequencyMeasure (n+((J+1)+K))) :=
    (primarySupportFrame_measurePreserving e he).integrable_comp_of_integrable hFi
  have hY := primaryFixedPowerChart_y_fourth hn e he hp hpn M hA₀ hS (Q v).2
  have hZ := primaryFixedPowerChart_z_fourth hK e he p A M hA hS (Q v).1.1
  have hYi : Integrable Y _ :=
    (primarySupportFrame_measurePreserving e he).integrable_comp_of_integrable hY.1
  have hZi : Integrable Z _ :=
    (primarySupportFrame_measurePreserving e he).integrable_comp_of_integrable hZ.1
  have hnorm := primarySupportFrame_component_norms e he v
  have hZn : ‖(Q v).1.1‖^4≤1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hnorm.1.trans hv) 4
  have hUn : ‖(Q v).1.2‖^4≤1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hnorm.2.1.trans hv) 4
  have hYn : ‖(Q v).2‖^4≤1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hnorm.2.2.trans hv) 4
  have hUpoint (ξ : Ambient (n+((J+1)+K))) : U ξ≤(64*P)*F (Q ξ) := by
    by_cases hu : (Q ξ).1.2∈S
    · have hh := (primaryBandBox_direction_fourth σ r hrnorm hu (Q v).1.2).trans
        (by
          have hm := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hUn (by norm_num : (0:ℝ)≤64))
            (sq_nonneg (1+(J:ℝ)+(m:ℝ)^2))
          simpa only [mul_one] using hm)
      have hm := mul_le_mul_of_nonneg_left hh (primaryFixedPowerChart_nonneg p A M S (Q ξ))
      convert hm using 1; dsimp only [U,P]; ring
    · simp only [U,F,primaryFixedPowerChart,ite_eq_right hu,zero_mul,mul_zero,le_refl]
  have hUi : Integrable U _ := (hbase.const_mul (64*P)).mono'
    (hbase.aestronglyMeasurable.mul ((by fun_prop : Continuous
      (fun ξ : Ambient (n+((J+1)+K)) => ⟪(Q ξ).1.2,(Q v).1.2⟫_ℝ^4)).aestronglyMeasurable))
      (Filter.Eventually.of_forall fun ξ => by
        change ‖U ξ‖≤_
        rw [Real.norm_of_nonneg (mul_nonneg (primaryFixedPowerChart_nonneg p A M S (Q ξ)) (by positivity))]
        exact hUpoint ξ)
  have hpoint (ξ : Ambient (n+((J+1)+K))) :
      F (Q ξ)*⟪ξ,v⟫_ℝ^4≤64*(Z ξ+U ξ+Y ξ) := by
    rw [primarySupportFrame_inner e he]
    convert mul_le_mul_of_nonneg_left
      (real_three_fourth_le ⟪(Q ξ).1.1,(Q v).1.1⟫_ℝ
        ⟪(Q ξ).1.2,(Q v).1.2⟫_ℝ ⟪(Q ξ).2,(Q v).2⟫_ℝ)
          (primaryFixedPowerChart_nonneg p A M S (Q ξ)) using 1;
      dsimp only [Z,U,Y,Q]; ring
  have hi : Integrable (fun ξ => F (Q ξ)*⟪ξ,v⟫_ℝ^4) _ :=
    (((hZi.add hUi).add hYi).const_mul (64:ℝ)).mono'
      (hbase.aestronglyMeasurable.mul ((by fun_prop : Continuous
        (fun ξ : Ambient (n+((J+1)+K)) => ⟪ξ,v⟫_ℝ^4)).aestronglyMeasurable))
      (Filter.Eventually.of_forall fun ξ => by
        rw [Real.norm_of_nonneg (mul_nonneg (primaryFixedPowerChart_nonneg p A M S (Q ξ)) (by positivity))]
        exact hpoint ξ)
  have hmass (b : ℕ) {a : ℝ} (ha0 : 0≤a) (ha : a≤1/8) (hka : (K:ℝ)*a≤L+1/4) :
      (∫ q,primaryFixedPowerChart (n := n) p a b S q
        ∂(((angularFrequencyMeasure K).prod (angularFrequencyMeasure (J+1))).prod
          (angularFrequencyMeasure n)))≤w*C b*δ := by
    have heq := (primarySupportFrame_measurePreserving e he).integral_comp
      Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (primaryFixedPowerChart (n := n) p a b S)
    rw [← heq]
    have hh := (primary_frame_band_fixedPower_mass (m := m) hn hK e he b ha0 ha hka
      hdim hretain hσ r hr).2
    simpa only [primaryFixedPowerChart_comp_frame,w,C,δ,p,S,
      show (1:ℝ)/4+(L+1/4)=1/2+L by ring] using! hh
  have hM := hmass M hA0 hA₀ (by linarith only [hL])
  have hM₂ := hmass (M+2) hA0 hA₀ (by linarith only [hL])
  have htilt := hmass M (by positivity : 0≤A+1/(4*(K:ℝ))) hA (by
    have heq : (K:ℝ)*(A+1/(4*(K:ℝ)))=(K:ℝ)*A+1/4 := by field_simp
    rw [heq]
    linarith only [hL])
  have hQG (G : ((Ambient K × Ambient (J+1)) × Ambient n) → ℝ) :=
    (primarySupportFrame_measurePreserving e he).integral_comp
      Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding G
  have hw : 0≤w := (radialWeylDensity_pos (by omega)).le
  have hCM : 0≤C M := mul_nonneg (mul_nonneg (by norm_num) (fixedPowerShellMass_nonneg M)) (Real.exp_pos _).le
  have hCM₂ : 0≤C (M+2) :=
    mul_nonneg (mul_nonneg (by norm_num) (fixedPowerShellMass_nonneg (M+2))) (Real.exp_pos _).le
  have hδ : 0≤δ := (Real.exp_pos _).le
  have hYm : (∫ ξ,Y ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤3*w*C (M+2)*δ := by
    rw [hQG (fun q => F q*⟪q.2,(Q v).2⟫_ℝ^4)]
    apply hY.2.trans
    have hm := mul_le_mul_of_nonneg_left hM₂ (show 0≤3*‖(Q v).2‖^4 by positivity)
    apply hm.trans
    convert mul_le_mul_of_nonneg_left hYn
      (show 0≤3*w*C (M+2)*δ by positivity)
      using 1 <;> ring
  have hZm : (∫ ξ,Z ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      3*fixedPowerShellConstant 2*w*C M*δ := by
    rw [hQG (fun q => F q*⟪q.1.1,(Q v).1.1⟫_ℝ^4)]
    apply hZ.2.trans
    have hm := mul_le_mul_of_nonneg_left htilt
      (show 0≤3*‖(Q v).1.1‖^4*fixedPowerShellConstant 2 by positivity [fixedPowerShellConstant_pos 2])
    apply hm.trans
    convert mul_le_mul_of_nonneg_left hZn
      (show 0≤3*fixedPowerShellConstant 2*w*C M*δ by positivity [fixedPowerShellConstant_pos 2])
      using 1 <;> ring
  have hUm : (∫ ξ,U ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤64*P*(w*C M*δ) := by
    have hh := integral_mono hUi (hbase.const_mul (64*P)) hUpoint
    rw [integral_const_mul,hQG F] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hM (by dsimp [P]; positivity))
  have hdec : δ≤Δ := by
    apply Real.exp_le_exp.mpr
    nlinarith only [Nat.cast_nonneg (α := ℝ) J,sq_nonneg (m:ℝ)]
  have hZfin := hZm.trans (mul_le_mul_of_nonneg_left hdec (by positivity [fixedPowerShellConstant_pos 2]))
  have hYfin := hYm.trans (mul_le_mul_of_nonneg_left hdec (by positivity))
  have hUfin : (∫ ξ,U ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      256*fixedPowerShellConstant 2*w*C M*Δ := by
    have hh := mul_le_mul_of_nonneg_left (primary_band_quadratic_decay J m)
      (show 0≤64*w*C M by positivity)
    exact hUm.trans (by convert hh using 1 <;> dsimp only [P,δ,Δ] <;> ring)
  have hm := integral_mono hi (((hZi.add hUi).add hYi).const_mul (64:ℝ)) hpoint
  have hs₁ := integral_add (hZi.add hUi) hYi
  have hs₂ := integral_add hZi hUi
  simp only [Pi.add_apply] at hm hs₁ hs₂
  rw [integral_const_mul,hs₁,hs₂] at hm
  have hfin := hm.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hZfin hUfin) hYfin)
    (by norm_num : (0:ℝ)≤64))
  have heF : (fun ξ : Ambient (n+((J+1)+K)) => F (Q ξ)*⟪ξ,v⟫_ℝ^4)=
      (fun ξ => if (Q ξ).1.2∈S then Real.exp (A*‖(Q ξ).1.1‖^2)*
        fixedPowerShell M (‖ξ‖^2-p)*⟪ξ,v⟫_ℝ^4 else 0) := by
    funext ξ
    dsimp only [F,Q]
    rw [primaryFixedPowerChart_comp_frame e he]
    simp only [ite_mul,zero_mul]
  refine ⟨by simpa only [heF] using! hi,?_⟩
  rw [← heF]
  convert hfin using 1; dsimp only [w,C,Δ,fixedPowerFullFourthMassConstant]; ring

end HighDimPolya

end
end

/-! ## Primary profile powers with the small lift translation

After eta = xi + r the lift remains evaluated at eta - r.
Its change is bounded, never set to zero. The original fixed mask,
radial argument and full-dimensional angular measure are retained.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false

lemma primary_frozenZ_lift_norm_of_widths {n J K : ℕ} (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (r : Ambient (n+((J+1)+K)))
    (hwidth : ∀ i : Fin K,|r (e (Fin.natAdd (J+1) i))|≤1/(K:ℝ)) :
    ‖(primarySupportFrame e he r).1.1‖^2≤1/(K:ℝ) := by
  have hK0 : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  rw [primarySupportFrame_lift_selection]
  simp only [coordinate,EuclideanSpace.inner_single_right,one_mul,
    starRingEnd_apply,star_trivial]
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (f := fun i : Fin K => r (e (Fin.natAdd (J+1) i))^2)
    (g := fun _ : Fin K => (1/(K:ℝ))^2)
    (fun i _ => by
      have hh := pow_le_pow_left₀ (abs_nonneg _) (hwidth i) 2
      simpa only [sq_abs] using hh)
  apply hs.trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

lemma primary_frame_shifted_lift_bound {n J K : ℕ} (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (r : Ambient (n+((J+1)+K)))
    (hr : ‖(primarySupportFrame e he r).1.1‖^2≤1/(K:ℝ))
    (ξ : Ambient (n+((J+1)+K))) :
    gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
        (fun i => e (Fin.natAdd (J+1) i)) (ξ-r) ≤
      5/2+(2/(K:ℝ))*‖(primarySupportFrame e he ξ).1.1‖^2 := by
  let Q := primarySupportFrame e he
  have hK1 : (1:ℝ)≤K := by exact_mod_cast hK
  have hK0 : (0:ℝ)<K := by linarith
  have hr1 : ‖(Q r).1.1‖^2≤1 := hr.trans (by
    apply (div_le_iff₀ hK0).mpr
    linarith)
  have hs : ‖(Q (ξ-r)).1.1‖^2≤2*‖(Q ξ).1.1‖^2+2 := by
    have ht := norm_sub_le (Q ξ).1.1 (Q r).1.1
    have ht' := pow_le_pow_left₀ (norm_nonneg _) ht 2
    simp only [map_sub,Prod.fst_sub] at *
    nlinarith only [ht',hr1,sq_nonneg (‖(Q ξ).1.1‖-‖(Q r).1.1‖)]
  have hh := div_le_div_of_nonneg_right hs hK0.le
  have hsmall : 2/(K:ℝ)≤2 := by
    apply (div_le_iff₀ hK0).mpr
    linarith
  have hB := congrArg Subtype.val (primaryPowerLift_eq_actual hK e he (ξ-r))
  dsimp only [primaryPowerLift] at hB
  rw [← hB]
  change 1/2+‖(Q (ξ-r)).1.1‖^2/(K:ℝ)≤_
  calc
    _ ≤ 1/2+(2*‖(Q ξ).1.1‖^2+2)/(K:ℝ) := by linarith only [hh]
    _ = 1/2+2/(K:ℝ)+(2/(K:ℝ))*‖(Q ξ).1.1‖^2 := by ring
    _ ≤ _ := by linarith only [hsmall]

def primaryShiftedPowerMassConstant (t : ℝ) (M N k : ℕ) : ℝ :=
  let L : ℝ := (M:ℝ)+4*(k:ℝ)/profileRatio t
  (liftedEnvelopeConstant t^k*Real.exp (5*L/2))*
    (2*fixedPowerShellMass (N+k)*Real.exp (1/4+2*L))

lemma primaryShiftedPowerMassConstant_nonneg (t : ℝ) (M N k : ℕ) :
    0≤primaryShiftedPowerMassConstant t M N k :=
  mul_nonneg (mul_nonneg (pow_nonneg (liftedEnvelopeConstant_pos t).le k)
    (Real.exp_pos _).le)
    (mul_nonneg (mul_nonneg (by norm_num) (fixedPowerShellMass_nonneg _))
      (Real.exp_pos _).le)

set_option maxHeartbeats 900000 in
/-- The frequency-translated primary band, with the lift at eta-r.
All small-lift geometry is consumed. No integral estimate is a premise. -/
theorem primary_shifted_lift_band_profile_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ) {k : ℕ} (hk : 1≤k)
    (hscale : 16*((M:ℝ)+4*(k:ℝ)/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1)
    (r : Ambient (n+((J+1)+K)))
    (hr : ‖(primarySupportFrame e he r).1.1‖^2≤1/(K:ℝ))
    (hband : |(primarySupportFrame e he r).1.2 (Fin.last J)|≤1/1000) :
    let p : ℝ := ((n+((J+1)+K):ℕ):ℝ)/2
    let B := fun ξ => gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
      (fun i => e (Fin.natAdd (J+1) i)) (ξ-r)
    let F := fun ξ : Ambient (n+((J+1)+K)) =>
      if (primarySupportFrame e he ξ).1.2∈
          primaryBandBox J m σ (primarySupportFrame e he r).1.2 then
        (1+B ξ)^M*(1+|‖ξ‖^2-p|)^N*
          liftedProfile t ⟨B ξ,gradientLiftWeight_pos _ _ _⟩ (‖ξ‖^2-p)^k
      else 0
    Integrable F (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,F ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      radialWeylDensity (n+((J+1)+K))*primaryShiftedPowerMassConstant t M N k*
        Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2) := by
  dsimp only
  let p : ℝ := ((n+((J+1)+K):ℕ):ℝ)/2
  let Q := primarySupportFrame e he
  let B := fun ξ => gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
    (fun i => e (Fin.natAdd (J+1) i)) (ξ-r)
  let S := primaryBandBox J m σ (Q r).1.2
  let L : ℝ := (M:ℝ)+4*(k:ℝ)/profileRatio t
  let A : ℝ := 2*L/(K:ℝ)
  let C := liftedEnvelopeConstant t^k*Real.exp (5*L/2)
  let H := fun ξ : Ambient (n+((J+1)+K)) =>
    if (Q ξ).1.2∈S then
      Real.exp (A*‖(Q ξ).1.1‖^2)*fixedPowerShell (N+k) (‖ξ‖^2-p) else 0
  let F := fun ξ : Ambient (n+((J+1)+K)) =>
    if (Q ξ).1.2∈S then
      (1+B ξ)^M*(1+|‖ξ‖^2-p|)^N*
        liftedProfile t ⟨B ξ,gradientLiftWeight_pos _ _ _⟩ (‖ξ‖^2-p)^k else 0
  have hK0 : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  have hL : 0≤L := by dsimp [L]; positivity [profileRatio_pos t]
  have hA0 : 0≤A := by dsimp [A]; positivity
  have hA : A≤1/8 := by
    apply (div_le_iff₀ hK0).mpr
    change 16*L≤(K:ℝ) at hscale
    linarith only [hscale]
  have hKA : (K:ℝ)*A=2*L := by dsimp [A]; field_simp
  have hC : 0≤C := by dsimp [C]; positivity [liftedEnvelopeConstant_pos t]
  have hm := primary_frame_band_fixedPower_mass (m := m) hn hK e he (N+k)
    hA0 hA hKA.le hdim hretain hσ (Q r).1.2 hband
  have hF0 (ξ : Ambient (n+((J+1)+K))) : 0≤F ξ := by
    dsimp [F]
    split
    · exact mul_nonneg (mul_nonneg (pow_nonneg (by
        dsimp [B]; linarith [gradientLiftWeight_pos (Real.sqrt ((K:ℝ)/2))
          (fun i => e (Fin.natAdd (J+1) i)) (ξ-r)]) M) (by positivity))
        (pow_nonneg (liftedProfile_pos _ _ _).le k)
    · exact le_rfl
  have hFH (ξ : Ambient (n+((J+1)+K))) : F ξ≤C*H ξ := by
    dsimp only [F,H]
    split
    · have hq := liftedProfile_weighted_power_shell t
        ⟨B ξ,gradientLiftWeight_pos _ _ _⟩
        (gradientLiftWeight_half_le _ _ _) (‖ξ‖^2-p) M N hk
      have hB := primary_frame_shifted_lift_bound hK e he r hr ξ
      have hex : L*B ξ≤5*L/2+A*‖(Q ξ).1.1‖^2 := by
        have hh := mul_le_mul_of_nonneg_left hB hL
        convert hh using 1; dsimp [B,A,Q]; ring
      have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex)
        (pow_nonneg (liftedEnvelopeConstant_pos t).le k)
      have hh' := mul_le_mul_of_nonneg_right hh
        (fixedPowerShell_pos (N+k) (‖ξ‖^2-p)).le
      apply hq.trans
      convert hh' using 1; dsimp [C,L]; rw [Real.exp_add]; ring
    · simp only [mul_zero,le_refl]
  have hFsm : Measurable F := by
    have hB : Measurable B :=
      (continuous_gradientLiftWeight _ _).measurable.comp (measurable_id.sub measurable_const)
    have hs : Measurable (fun ξ : Ambient (n+((J+1)+K)) => ‖ξ‖^2-p) := by fun_prop
    have hw : Measurable (fun ξ : Ambient (n+((J+1)+K)) =>
        (1+B ξ)^M*(1+|‖ξ‖^2-p|)^N) :=
      ((measurable_const.add hB).pow_const M).mul
        ((measurable_const.add hs.abs).pow_const N)
    exact (hw.mul ((measurable_liftedProfile t
      (fun ξ => ⟨B ξ,gradientLiftWeight_pos _ _ _⟩)
      (fun ξ => ‖ξ‖^2-p) hB hs).pow_const k)).ite
        ((measurableSet_euclideanBox _ _).preimage
          Q.continuous.measurable.fst.snd) measurable_const
  have hi : Integrable F (angularFrequencyMeasure (n+((J+1)+K))) :=
    (hm.1.const_mul C).mono' hFsm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => by
        rw [Real.norm_of_nonneg (hF0 ξ)]
        exact hFH ξ)
  refine ⟨hi,(integral_mono hi (hm.1.const_mul C) hFH).trans ?_⟩
  rw [integral_const_mul]
  have hh := mul_le_mul_of_nonneg_left hm.2 hC
  convert hh using 1; dsimp [C,primaryShiftedPowerMassConstant,L]; ring

set_option maxHeartbeats 900000 in
/-- Fixed original primary mask with a real radial translation that may
have nonzero lift coordinates. The weight is still evaluated at xi. -/
theorem primary_frame_frozen_profile_power_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ) {k : ℕ} (hk : 1≤k)
    (hscale : 16*((M:ℝ)+4*(k:ℝ)/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1)
    (r : Ambient (n+((J+1)+K)))
    (hr : ‖(primarySupportFrame e he r).1.1‖^2≤1/(K:ℝ))
    (hj : r (e (Fin.castAdd K (Fin.last J)))=0) :
    let p : ℝ := ((n+((J+1)+K):ℕ):ℝ)/2
    let B := fun ξ => gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
      (fun i => e (Fin.natAdd (J+1) i)) ξ
    let F := fun ξ : Ambient (n+((J+1)+K)) =>
      if (primarySupportFrame e he ξ).1.2∈primaryBandBox J m σ 0 then
        (1+B ξ)^M*(1+|‖ξ+r‖^2-p|)^N*
          liftedTrialSymbol p t (Real.sqrt ((K:ℝ)/2))
            (fun i => e (Fin.natAdd (J+1) i)) r ξ^k else 0
    Integrable F (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,F ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      radialWeylDensity (n+((J+1)+K))*primaryShiftedPowerMassConstant t M N k*
        Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2) := by
  dsimp only
  let Q := primarySupportFrame e he
  have hband : |(Q r).1.2 (Fin.last J)|≤1/1000 := by
    simp only [Q,primarySupportFrame_band_coordinate,hj,abs_zero]
    norm_num
  have hh := primary_shifted_lift_band_profile_mass (m := m) hn hK e he t M N hk
    hscale hdim hretain hσ r hr hband
  dsimp only at hh
  have hident (ξ : Ambient (n+((J+1)+K))) :
      (primarySupportFrame e he (ξ+r)).1.2∈
          primaryBandBox J m σ (primarySupportFrame e he r).1.2 ↔
        (primarySupportFrame e he ξ).1.2∈primaryBandBox J m σ 0 := by
    rw [map_add,Prod.fst_add,Prod.snd_add]
    exact mem_primaryBandBox_add σ _ _
  have htrans := hh.1.comp_add_right r
  have hmass := hh.2
  rw [← integral_add_right_eq_self (μ := angularFrequencyMeasure (n+((J+1)+K)))
    _ r] at hmass
  simp only [add_sub_cancel_right,hident,liftedTrialSymbol] at htrans hmass ⊢
  exact ⟨htrans,hmass⟩

end HighDimPolya

end
end

/-! ## Nonzero-lift shifted profile directional fourth mass -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false

def primaryShiftedFourthMassConstant (t : ℝ) (M N k : ℕ) : ℝ :=
  let L : ℝ := (M:ℝ)+4*(k:ℝ)/profileRatio t
  (liftedEnvelopeConstant t^k*Real.exp (5*L/2))*
    fixedPowerFullFourthMassConstant (N+k) (2*L)

lemma primaryShiftedFourthMassConstant_nonneg (t : ℝ) (M N k : ℕ) :
    0≤primaryShiftedFourthMassConstant t M N k :=
  mul_nonneg (mul_nonneg (pow_nonneg (liftedEnvelopeConstant_pos t).le k)
    (Real.exp_pos _).le) (fixedPowerFullFourthMassConstant_nonneg _ _)

set_option maxHeartbeats 1000000 in
theorem primary_shifted_lift_band_profile_fourth_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ) {k : ℕ} (hk : 1≤k)
    (hscale : 32*((M:ℝ)+4*(k:ℝ)/profileRatio t+1)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1)
    (r : Ambient (n+((J+1)+K)))
    (hr : ‖(primarySupportFrame e he r).1.1‖^2≤1/(K:ℝ))
    (hband : |(primarySupportFrame e he r).1.2 (Fin.last J)|≤1/1000)
    (hrnorm : ‖(primarySupportFrame e he r).1.2‖≤1)
    (v : Ambient (n+((J+1)+K))) (hv : ‖v‖≤1) :
    let p : ℝ := ((n+((J+1)+K):ℕ):ℝ)/2
    let B := fun ξ => gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
      (fun i => e (Fin.natAdd (J+1) i)) (ξ-r)
    let F := fun ξ : Ambient (n+((J+1)+K)) =>
      if (primarySupportFrame e he ξ).1.2∈
          primaryBandBox J m σ (primarySupportFrame e he r).1.2 then
        (1+B ξ)^M*(1+|‖ξ‖^2-p|)^N*
          liftedProfile t ⟨B ξ,gradientLiftWeight_pos _ _ _⟩ (‖ξ‖^2-p)^k*⟪ξ,v⟫_ℝ^4
      else 0
    Integrable F (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,F ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      radialWeylDensity (n+((J+1)+K))*primaryShiftedFourthMassConstant t M N k*
        Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4) := by
  dsimp only
  let p : ℝ := ((n+((J+1)+K):ℕ):ℝ)/2
  let Q := primarySupportFrame e he
  let B := fun ξ => gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
    (fun i => e (Fin.natAdd (J+1) i)) (ξ-r)
  let S := primaryBandBox J m σ (Q r).1.2
  let L : ℝ := (M:ℝ)+4*(k:ℝ)/profileRatio t
  let A : ℝ := 2*L/(K:ℝ)
  let C : ℝ := liftedEnvelopeConstant t^k*Real.exp (5*L/2)
  let F₀ := fun ξ : Ambient (n+((J+1)+K)) =>
    if (Q ξ).1.2∈S then (1+B ξ)^M*(1+|‖ξ‖^2-p|)^N*
      liftedProfile t ⟨B ξ,gradientLiftWeight_pos _ _ _⟩ (‖ξ‖^2-p)^k else 0
  let F := fun ξ => F₀ ξ*⟪ξ,v⟫_ℝ^4
  let H := fun ξ : Ambient (n+((J+1)+K)) =>
    if (Q ξ).1.2∈S then Real.exp (A*‖(Q ξ).1.1‖^2)*
      fixedPowerShell (N+k) (‖ξ‖^2-p)*⟪ξ,v⟫_ℝ^4 else 0
  have hK0 : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  have hL : 0≤L := by dsimp [L]; positivity [profileRatio_pos t]
  have hscale₀ : 16*L≤(K:ℝ) := by change 32*(L+1)≤(K:ℝ) at hscale; linarith only [hscale,hL]
  have hA0 : 0≤A := by dsimp [A]; positivity
  have hA : A+1/(4*(K:ℝ))≤1/8 := by
    have heq : A+1/(4*(K:ℝ))=(2*L+1/4)/(K:ℝ) := by dsimp [A]; ring
    rw [heq]
    apply (div_le_iff₀ hK0).mpr
    change 32*(L+1)≤(K:ℝ) at hscale
    linarith only [hscale,hL]
  have hKA : (K:ℝ)*A=2*L := by dsimp [A]; field_simp
  have hC : 0≤C := by dsimp [C]; positivity [liftedEnvelopeConstant_pos t]
  have hbase := primary_shifted_lift_band_profile_mass (m := m) hn hK e he t M N hk
    hscale₀ hdim hretain hσ r hr hband
  have hF₀i : Integrable F₀ (angularFrequencyMeasure (n+((J+1)+K))) := hbase.1
  have hm := primary_frame_fixedPower_full_fourth_mass (m := m) hn hK e he (N+k)
    hA0 hA hKA.le hdim hretain hσ (Q r).1.2 hband hrnorm v hv
  have hF₀0 (ξ : Ambient (n+((J+1)+K))) : 0≤F₀ ξ := by
    dsimp [F₀]
    split
    · exact mul_nonneg (mul_nonneg (pow_nonneg (by
        dsimp [B]
        linarith [gradientLiftWeight_pos (Real.sqrt ((K:ℝ)/2))
          (fun i => e (Fin.natAdd (J+1) i)) (ξ-r)]) M) (by positivity))
        (pow_nonneg (liftedProfile_pos t _ _).le k)
    · exact le_rfl
  have hFH (ξ : Ambient (n+((J+1)+K))) : F ξ≤C*H ξ := by
    dsimp only [F,F₀,H]
    split
    · have hq := liftedProfile_weighted_power_shell t
        ⟨B ξ,gradientLiftWeight_pos _ _ _⟩ (gradientLiftWeight_half_le _ _ _)
          (‖ξ‖^2-p) M N hk
      have hB := primary_frame_shifted_lift_bound hK e he r hr ξ
      have hex : L*B ξ≤5*L/2+A*‖(Q ξ).1.1‖^2 := by
        convert mul_le_mul_of_nonneg_left hB hL using 1; dsimp [L,B,A,Q]; ring
      have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex)
        (pow_nonneg (liftedEnvelopeConstant_pos t).le k)
      have hh' := mul_le_mul_of_nonneg_right hh (fixedPowerShell_pos (N+k) (‖ξ‖^2-p)).le
      have hh'' : (1+B ξ)^M*(1+|‖ξ‖^2-p|)^N*
          liftedProfile t ⟨B ξ,gradientLiftWeight_pos _ _ _⟩ (‖ξ‖^2-p)^k≤
            C*(Real.exp (A*‖(Q ξ).1.1‖^2)*fixedPowerShell (N+k) (‖ξ‖^2-p)) := by
        apply hq.trans
        convert hh' using 1; dsimp [C,L]; rw [Real.exp_add]; ring
      convert mul_le_mul_of_nonneg_right hh'' (show 0≤⟪ξ,v⟫_ℝ^4 by positivity)
        using 1; ring
    · simp only [zero_mul,mul_zero,le_refl]
  have hi : Integrable F (angularFrequencyMeasure (n+((J+1)+K))) :=
    (hm.1.const_mul C).mono'
      (hF₀i.aestronglyMeasurable.mul ((by fun_prop : Continuous
        (fun ξ : Ambient (n+((J+1)+K)) => ⟪ξ,v⟫_ℝ^4)).aestronglyMeasurable))
      (Filter.Eventually.of_forall fun ξ => by
        change ‖F ξ‖≤_
        rw [Real.norm_of_nonneg (mul_nonneg (hF₀0 ξ) (by positivity))]
        exact hFH ξ)
  have hcmp := integral_mono hi (hm.1.const_mul C) hFH
  rw [integral_const_mul] at hcmp
  have hfin := hcmp.trans (mul_le_mul_of_nonneg_left hm.2 hC)
  have heF : F=(fun ξ : Ambient (n+((J+1)+K)) =>
      if (Q ξ).1.2∈S then (1+B ξ)^M*(1+|‖ξ‖^2-p|)^N*
        liftedProfile t ⟨B ξ,gradientLiftWeight_pos _ _ _⟩ (‖ξ‖^2-p)^k*⟪ξ,v⟫_ℝ^4 else 0) := by
    funext ξ
    dsimp [F,F₀]
    simp only [ite_mul,zero_mul]
  refine ⟨by simpa only [heF] using! hi,?_⟩
  rw [← heF]
  convert hfin using 1; dsimp only [C,primaryShiftedFourthMassConstant,L]; ring

set_option maxHeartbeats 600000 in
/-- Fixed original mask, actual B at xi, radial momentum xi+r.
Nonzero lift translation is permitted; no projector is transported. -/
theorem primary_frame_frozen_profile_fourth_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ) {k : ℕ} (hk : 1≤k)
    (hscale : 32*((M:ℝ)+4*(k:ℝ)/profileRatio t+1)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (r : Ambient (n+((J+1)+K)))
    (hr : ‖(primarySupportFrame e he r).1.1‖^2≤1/(K:ℝ))
    (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    (hrnorm : ‖(primarySupportFrame e he r).1.2‖≤1)
    (v : Ambient (n+((J+1)+K))) (hv : ‖v‖≤1) :
    let p : ℝ := ((n+((J+1)+K):ℕ):ℝ)/2
    let B := fun ξ => gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
      (fun i => e (Fin.natAdd (J+1) i)) ξ
    let F := fun ξ : Ambient (n+((J+1)+K)) =>
      if (primarySupportFrame e he ξ).1.2∈primaryBandBox J m σ 0 then
        (1+B ξ)^M*(1+|‖ξ+r‖^2-p|)^N*liftedTrialSymbol p t (Real.sqrt ((K:ℝ)/2))
          (fun i => e (Fin.natAdd (J+1) i)) r ξ^k*⟪ξ+r,v⟫_ℝ^4 else 0
    Integrable F (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,F ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      radialWeylDensity (n+((J+1)+K))*primaryShiftedFourthMassConstant t M N k*
        Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4) := by
  dsimp only
  let Q := primarySupportFrame e he
  have hband : |(Q r).1.2 (Fin.last J)|≤1/1000 := by
    simp only [Q,primarySupportFrame_band_coordinate,hj,abs_zero]
    norm_num
  have hh := primary_shifted_lift_band_profile_fourth_mass (m := m) hn hK e he t M N hk
    hscale hdim hretain hσ r hr hband hrnorm v hv
  dsimp only at hh
  have hident (ξ : Ambient (n+((J+1)+K))) :
      (primarySupportFrame e he (ξ+r)).1.2∈
          primaryBandBox J m σ (primarySupportFrame e he r).1.2 ↔
        (primarySupportFrame e he ξ).1.2∈primaryBandBox J m σ 0 := by
    rw [map_add,Prod.fst_add,Prod.snd_add]
    exact mem_primaryBandBox_add σ _ _
  have htrans := hh.1.comp_add_right r
  have hmass := hh.2
  rw [← integral_add_right_eq_self (μ := angularFrequencyMeasure (n+((J+1)+K))) _ r] at hmass
  simp only [add_sub_cancel_right,hident,liftedTrialSymbol] at htrans hmass ⊢
  exact ⟨htrans,hmass⟩

end HighDimPolya

end
end

/-! ## Primary Band Window -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- The geometric data used by the frozen-coordinate matrix estimates.
The cutoff may be a main band, a buffer, or an auxiliary overlap. -/
structure PrimaryBandWindow {n J K : ℕ} (m : ℕ)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (ρ σ : ℝ) where
  val : Ambient (n+((J+1)+K)) → ℝ
  continuous : Continuous val
  bound : ∀ ξ,|val ξ|≤1
  support : ∀ ξ,val ξ≠0 → (m:ℝ)+1/40≤σ*ξ (e (Fin.castAdd K (Fin.last J))) ∧
    σ*ξ (e (Fin.castAdd K (Fin.last J)))≤ m+11/10
  mem : ∀ {ξ},val ξ≠0 → (primarySupportFrame e he ξ).1.2∈primaryBandBox J m σ 0
  curve : ∀ ξ v,UnitCurveBound (fun τ : ℝ => val (ξ+τ • v)) (primaryPathDerivativeBound J m ρ*‖v‖)

variable {n J K m : ℕ} (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
  {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)

def standardBandWindow (m : ℕ) (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1) :
    PrimaryBandWindow m e he ρ σ where
  val := primaryAmbientMainWeight e he m ρ σ
  continuous := (contDiff_primaryAmbientMainWeight e he m ρ σ (s := 1)).continuous
  bound ξ := by
    have h := primaryMainWeight_bounds J m ρ σ (primarySupportFrame e he ξ).1.2
    exact (abs_of_nonneg h.1).le.trans h.2
  support ξ hb := by
    have hh := primaryMainWeight_support hρ hb
    rw [primarySupportFrame_band_coordinate e he] at hh
    push_cast at hh
    constructor <;> linarith only [hh.2.1,hh.2.2,hρ,hρ']
  mem := primaryAmbientMainWeight_support e he hρ hρ' hσ
  curve := primaryAmbientMainWeight_curve_bound (m := m) e he hρ hσ

def bandPrimaryProfileData {n J K m : ℕ} (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 4≤(K:ℝ)*profileRatio t)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (band : PrimaryBandWindow m e he ρ σ) : PrimaryProfileData (n+((J+1)+K)) K m :=
  { actualPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ with
    b := band.val
    hb := band.continuous.measurable
    hb_bound := band.bound
    support := band.support }

end HighDimPolya

end
end

/-! ## Full matrix mass with nonzero frozen lift translation

The existing `freezeY` constructor adds any real shift with zero active
coordinate. Its y-only transport lemmas are not used here. In particular
the matrix projector remains the projector at the original xi.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real ENNReal InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 250000

def primaryShiftedCorrectedMassConstant (t : ℝ) (M N k : ℕ) (γ : ℂ) : ℝ :=
  ((1+‖γ‖)*4)^k*primaryShiftedPowerMassConstant t M N k*
    Real.exp (64*(k:ℝ)^2+24*(k:ℝ))

lemma primaryShiftedCorrectedMassConstant_nonneg (t : ℝ) (M N k : ℕ) (γ : ℂ) :
    0≤primaryShiftedCorrectedMassConstant t M N k γ :=
  mul_nonneg (mul_nonneg (by positivity) (primaryShiftedPowerMassConstant_nonneg _ _ _ _))
    (Real.exp_pos _).le

set_option maxHeartbeats 900000 in
theorem primary_corrected_frozen_frame_power_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (D : PrimaryProfileData (n+((J+1)+K)) K m)
    (hE : D.E=(((n+((J+1)+K):ℕ):ℝ)/2))
    (hR : D.R=Real.sqrt ((K:ℝ)/2))
    (hde : D.e=(fun i => e (Fin.natAdd (J+1) i)))
    (M N : ℕ) {k : ℕ} (hk : 1≤k)
    (hscale : 16*((M:ℝ)+4*(k:ℝ)/profileRatio D.t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1)
    (hr : ‖(primarySupportFrame e he D.r).1.1‖^2≤1/(K:ℝ))
    (hj : D.r (e (Fin.castAdd K (Fin.last J)))=0)
    (hsupport : ∀ ξ,D.b ξ≠0 →
      (primarySupportFrame e he ξ).1.2∈primaryBandBox J m σ 0)
    {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    let W := fun ξ : Ambient (n+((J+1)+K)) =>
      (1+gradientLiftWeight D.R D.e ξ)^M*(1+|‖ξ+D.r‖^2-D.E|)^N
    Integrable (fun ξ => W ξ*‖D.correctedMatrix l γ z ξ‖^k)
      (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,W ξ*‖D.correctedMatrix l γ z ξ‖^k
      ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      radialWeylDensity (n+((J+1)+K))*primaryShiftedCorrectedMassConstant D.t M N k γ*
        Real.exp (-(J:ℝ)/4-(m:ℝ)^2/4) := by
  dsimp only
  let p : ℝ := (((n+((J+1)+K):ℕ):ℝ)/2)
  let B (ξ : Ambient (n+((J+1)+K))) := gradientLiftWeight D.R D.e ξ
  let q := liftedTrialSymbol D.E D.t D.R D.e D.r
  let w (ξ : Ambient (n+((J+1)+K))) := (1+B ξ)^M*(1+|‖ξ+D.r‖^2-D.E|)^N
  let S := primaryBandBox J m σ 0
  let g (ξ : Ambient (n+((J+1)+K))) :=
    if (primarySupportFrame e he ξ).1.2∈S then w ξ*q ξ^k else 0
  let f (ξ : Ambient (n+((J+1)+K))) := w ξ*‖D.correctedMatrix l γ z ξ‖^k
  let C := (1+‖γ‖)*D.boundConstant
  have hR0 : D.R≠0 := by rw [hR]; exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hw (ξ : Ambient (n+((J+1)+K))) : 0≤w ξ := by
    dsimp [w,B]
    exact mul_nonneg (pow_nonneg (by linarith [gradientLiftWeight_pos D.R D.e ξ]) M)
      (by positivity)
  have hg (ξ : Ambient (n+((J+1)+K))) : 0≤g ξ := by
    dsimp [g]
    split
    · exact mul_nonneg (hw ξ) (pow_nonneg (liftedTrialSymbol_pos _ _ _ _ _ _).le k)
    · exact le_rfl
  have hf (ξ : Ambient (n+((J+1)+K))) : 0≤f ξ :=
    mul_nonneg (hw ξ) (pow_nonneg (norm_nonneg _) k)
  have hC : 0≤C := by dsimp [C,PrimaryProfileData.boundConstant]; positivity
  have hfg (ξ : Ambient (n+((J+1)+K))) : f ξ≤C^k*g ξ := by
    by_cases hb : D.b ξ=0
    · have hz : D.correctedMatrix l γ z ξ=0 := by
        simp [PrimaryProfileData.correctedMatrix,PrimaryProfileData.correctedExtension,
          PrimaryProfileData.correctedRaw,hb]
      dsimp [f]
      rw [hz,norm_zero,zero_pow (by omega : k≠0),mul_zero]
      exact mul_nonneg (pow_nonneg hC k) (hg ξ)
    · have hh : ‖D.correctedMatrix l γ z ξ‖≤C*q ξ := by
        rw [D.correctedMatrix_norm hR0]
        exact D.correctedExtension_norm_bound hl γ z ξ
      have hp := pow_le_pow_left₀ (norm_nonneg _) hh k
      rw [mul_pow] at hp
      dsimp [g,f]
      rw [ite_eq_left (hsupport ξ hb)]
      exact (mul_le_mul_of_nonneg_left hp (hw ξ)).trans_eq (by ring)
  have hmass := primary_frame_frozen_profile_power_mass (m := m) hn hK e he D.t M N hk
    hscale hdim hretain hσ D.r hr hj
  have hgi : Integrable g (angularFrequencyMeasure (n+((J+1)+K))) := by
    simpa only [g,w,q,B,S,hE,hR,hde] using! hmass.1
  have hgm : (∫ ξ,g ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      radialWeylDensity (n+((J+1)+K))*primaryShiftedPowerMassConstant D.t M N k*
        Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2) := by
    simpa only [g,w,q,B,S,hE,hR,hde] using! hmass.2
  have hwsm : Measurable w := by
    have hB := continuous_gradientLiftWeight D.R D.e
    exact (((continuous_const.add hB).pow M).mul
      ((continuous_const.add (by fun_prop : Continuous
        (fun ξ : Ambient (n+((J+1)+K)) => |‖ξ+D.r‖^2-D.E|))).pow N)).measurable
  have hfi : Integrable f (angularFrequencyMeasure (n+((J+1)+K))) := by
    apply (hgi.const_mul (C^k)).mono'
      (hwsm.aestronglyMeasurable.mul
        ((D.measurable_correctedMatrix l γ z).norm.pow_const k).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun ξ => by
      change ‖f ξ‖≤C^k*g ξ
      rw [Real.norm_of_nonneg (hf ξ)]
      exact hfg ξ
  refine ⟨hfi,?_⟩
  have hi := integral_mono hfi (hgi.const_mul (C^k)) hfg
  rw [integral_const_mul] at hi
  have hi' := hi.trans (mul_le_mul_of_nonneg_left hgm (pow_nonneg hC k))
  have hh := mul_le_mul_of_nonneg_left (primary_complex_band_decay k m J)
    (show 0≤radialWeylDensity (n+((J+1)+K))*(1+‖γ‖)^k*
      primaryShiftedPowerMassConstant D.t M N k from
        mul_nonneg (mul_nonneg (radialWeylDensity_pos (by omega)).le (by positivity))
          (primaryShiftedPowerMassConstant_nonneg _ _ _ _))
  apply hi'.trans
  convert hh using 1 <;> dsimp [C,PrimaryProfileData.boundConstant,
    primaryShiftedCorrectedMassConstant] <;> rw [mul_pow] <;> ring

set_option maxHeartbeats 900000 in
/-- The source widths in z are consumed for the full corrected
matrix. There is no zero-lift restriction and no projector transport. -/
theorem actual_primary_frozenZ_matrix_power_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ) {k : ℕ} (hk : 1≤k)
    (hscale : 16*((M:ℝ)+4*(k:ℝ)/profileRatio t)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (band : PrimaryBandWindow m e he ρ σ)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    (hwidth : ∀ i : Fin K,|r (e (Fin.natAdd (J+1) i))|≤1/(K:ℝ))
    {l : ℝ} (hl : 0<l) (γ z : ℂ) :
    let D := bandPrimaryProfileData (m := m) hK e he t
      (primaryProfile_scale_of_power (M := M) hk (by
        have _hL : 0≤(M:ℝ)+4*(k:ℝ)/profileRatio t := by positivity [profileRatio_pos t]
        linarith)) hρ hρ' hσ band
    let A := D.freezeY r hj
    let W := fun ξ : Ambient (n+((J+1)+K)) =>
      (1+(A.B ξ).val)^M*(1+|‖ξ+r‖^2-A.E|)^N
    Integrable (fun ξ => W ξ*‖A.correctedMatrix l γ z ξ‖^k)
      (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,W ξ*‖A.correctedMatrix l γ z ξ‖^k
      ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      radialWeylDensity (n+((J+1)+K))*primaryShiftedCorrectedMassConstant t M N k γ*
        Real.exp (-(J:ℝ)/4-(m:ℝ)^2/4) := by
  dsimp only
  let D := bandPrimaryProfileData (m := m) hK e he t
    (primaryProfile_scale_of_power (M := M) hk (by
      have hL : 0≤(M:ℝ)+4*(k:ℝ)/profileRatio t := by positivity [profileRatio_pos t]
      linarith)) hρ hρ' hσ band
  let A := D.freezeY r hj
  have hr := primary_frozenZ_lift_norm_of_widths hK e he r hwidth
  have hsupport (ξ : Ambient (n+((J+1)+K))) (hb : A.b ξ≠0) :
      (primarySupportFrame e he ξ).1.2∈primaryBandBox J m σ 0 :=
    band.mem hb
  have hh := primary_corrected_frozen_frame_power_mass hn hK e he A rfl rfl rfl
    M N hk hscale hdim hretain hσ
    (by simpa only [A,D,PrimaryProfileData.freezeY,bandPrimaryProfileData,actualPrimaryProfileData,zero_add] using hr)
    (by simpa only [A,D,PrimaryProfileData.freezeY,bandPrimaryProfileData,actualPrimaryProfileData,zero_add] using hj)
    hsupport hl γ z
  simpa only [PrimaryProfileData.B,A,D,PrimaryProfileData.freezeY,
    bandPrimaryProfileData,actualPrimaryProfileData,zero_add] using! hh

end HighDimPolya

end
end

/-! ## Uncut twenty-fourth weight mass with frozen lift translation

The active real translation has zero lift component. The pre-existing
retained mass theorem uses the source widths, including nonzero z.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 250000

set_option maxHeartbeats 600000 in
lemma actual_primary_frozenZ_realTranslation_lift_selection {n J K m : ℕ}
    (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 4≤(K:ℝ)*profileRatio t)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (band : PrimaryBandWindow m e he ρ σ)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    (z : ℂ) :
    let D := bandPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ band
    let A := D.freezeY r hj
    (∑ i : Fin K,⟪A.realTranslation z,coordinate (A.e i)⟫_ℝ^2)=
      ‖(primarySupportFrame e he r).1.1‖^2 := by
  dsimp only
  let D := bandPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ band
  let A := D.freezeY r hj
  rw [primarySupportFrame_lift_selection]
  apply Finset.sum_congr rfl
  intro i _
  have hne : e (Fin.castAdd K (Fin.last J))≠e (Fin.natAdd (J+1) i) := by
    intro hh
    have hv := congrArg Fin.val (he hh)
    simp only [Fin.val_castAdd,Fin.val_last,Fin.val_natAdd] at hv
    omega
  simp only [PrimaryProfileData.freezeY,bandPrimaryProfileData,actualPrimaryProfileData,
    PrimaryProfileData.realTranslation,zero_add,coordinate,
    EuclideanSpace.inner_single_right,one_mul,starRingEnd_apply,star_trivial,
    PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,PiLp.single_apply,
    ite_eq_right (Ne.symm hne),mul_zero,add_zero]

set_option maxHeartbeats 900000 in
/-- In particular k=24 supplies the twelve-weight matrix kernel.
No orthogonality of the frozen real translation to the lift is assumed. -/
theorem actual_primary_frozenZ_uncut_weight_power_mass {n J K m : ℕ}
    (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) {k : ℕ} (hk : 1≤k)
    (hscale : 8*((k:ℝ)+4*(k:ℝ)/profileRatio t)≤K)
    (hdim : 4*K*(K+2)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (band : PrimaryBandWindow m e he ρ σ)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    (hwidth : ∀ i : Fin K,|r (e (Fin.natAdd (J+1) i))|≤1/(K:ℝ)) (z : ℂ) :
    let D := bandPrimaryProfileData (m := m) hK e he t
      (primaryProfile_scale_of_power (M := k) hk hscale) hρ hρ' hσ band
    let A := D.freezeY r hj
    Integrable (fun ξ => (A.weight z ξ-1)^k)
      (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,(A.weight z ξ-1)^k ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      radialWeylDensity (n+((J+1)+K))*uncutLiftedPowerMassConstant t k := by
  dsimp only
  let D := bandPrimaryProfileData (m := m) hK e he t
    (primaryProfile_scale_of_power (M := k) hk hscale) hρ hρ' hσ band
  let A := D.freezeY r hj
  have hR : A.R^2=(K:ℝ)/2 := Real.sq_sqrt (by positivity)
  have hr : (∑ i : Fin K,⟪A.realTranslation z,coordinate (A.e i)⟫_ℝ^2)≤1/(K:ℝ) := by
    rw [actual_primary_frozenZ_realTranslation_lift_selection hK e he t
      (primaryProfile_scale_of_power (M := k) hk hscale) hρ hρ' hσ band r hj z]
    exact primary_frozenZ_lift_norm_of_widths hK e he r hwidth
  have hh := uncut_lifted_weight_power_mass hK t A.R hk hR hscale hdim
    A.e A.he (A.realTranslation z) hr
  simpa only [PrimaryProfileData.weight,PrimaryProfileData.realProfile,PrimaryProfileData.B,
    add_sub_cancel_left] using! hh

end HighDimPolya

end
end

/-! ## Full product-rule derivative with frozen lift translation

The fixed mask is differentiated directly. Both B derivatives
and the matrix projector derivative are retained. At cutoff zeros the
derivative is proved zero from the squared-cutoff estimate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology Real InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 250000

set_option maxHeartbeats 700000 in
theorem actual_primary_frozenZ_momentum_full {n J K m : ℕ}
    (hK : 1≤K) (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 4≤(K:ℝ)*profileRatio t)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (band : PrimaryBandWindow m e he ρ σ)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (ξ v : Ambient (n+((J+1)+K)))
    (hbranch : gradientLiftWeight (Real.sqrt ((K:ℝ)/2))
      (fun i => e (Fin.natAdd (J+1) i)) ξ≠1) :
    let D := bandPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ band
    let A := D.freezeY r hj
    HasDerivAt (fun τ : ℝ => A.correctedMatrix l γ z (ξ+τ • v))
      (A.correctedMomentumMatrix l γ z ξ v) 0 := by
  dsimp only
  let D := bandPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ band
  let A := D.freezeY r hj
  have hcut : DifferentiableAt ℝ (fun τ : ℝ => A.b (ξ+τ • v)) 0 :=
    (band.curve ξ v).1
  exact A.correctedMatrix_hasDerivAt_momentum_full_of_cutoff
    (Real.sqrt_pos.mpr (by positivity : 0<(K:ℝ)/2)).ne' hl γ hz ξ v hbranch hcut

theorem actual_primary_frozenZ_momentum_ae {n J K m : ℕ}
    (hK : 1≤K) (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 4≤(K:ℝ)*profileRatio t)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (band : PrimaryBandWindow m e he ρ σ)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) :
    let D := bandPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ band
    let A := D.freezeY r hj
    ∀ᵐ ξ ∂angularFrequencyMeasure (n+((J+1)+K)),
      HasDerivAt (fun τ : ℝ => A.correctedMatrix l γ z (ξ+τ • v))
        (A.correctedMomentumMatrix l γ z ξ v) 0 ∧
      deriv (fun τ : ℝ => A.correctedMatrix l γ z (ξ+τ • v)) 0=
        A.correctedMomentumMatrix l γ z ξ v := by
  dsimp only
  filter_upwards [primary_gradientLiftWeight_ae_ne_one hK e he] with ξ hξ
  have hh := actual_primary_frozenZ_momentum_full
    hK e he t hscale hρ hρ' hσ band r hj hl γ hz ξ v hξ
  exact ⟨hh,hh.deriv⟩

set_option maxHeartbeats 900000 in
/-- Pointwise derivative bound for the original matrix. It displays
the shifted momentum and needs no zero-lift equality. -/
theorem actual_primary_frozenZ_momentum_norm {n J K m : ℕ}
    (hK : 1≤K) (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (hscale : 4≤(K:ℝ)*profileRatio t)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (band : PrimaryBandWindow m e he ρ σ)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (ξ v : Ambient (n+((J+1)+K))) (hv : ‖v‖≤1) :
    let D := bandPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ band
    let A := D.freezeY r hj
    ‖A.correctedMomentumMatrix l γ z ξ v‖≤A.boundConstant*
      (primaryMomentumMatrixCoefficient J m ρ t l γ*(1+(A.B ξ).val)*
        (1+|‖ξ+r‖^2-A.E|)+
          32*primaryMomentumCorrectionCoefficient l γ*|⟪ξ+r,v⟫_ℝ|)*
            liftedTrialSymbol A.E A.t A.R A.e r ξ := by
  dsimp only
  let D := bandPrimaryProfileData (m := m) hK e he t hscale hρ hρ' hσ band
  let A := D.freezeY r hj
  have hparam : ‖A.parameterMomentumSlope ξ v‖≤2*(1+(A.B ξ).val) := by
    change ‖D.parameterMomentumSlope ξ v‖≤2*(1+(D.B ξ).val)
    have heq : D.parameterMomentumSlope ξ v =
        2*⟪(primarySupportFrame e he ξ).1.1,(primarySupportFrame e he v).1.1⟫_ℝ/(K:ℝ) :=
      actual_primary_parameterMomentumSlope_eq (m := m) hK e he t hscale hρ hρ' hσ ξ v
    rw [heq]
    exact primary_parameter_direction_norm hK e he ξ v hv
  have hcut : ‖deriv (fun τ : ℝ => A.b (ξ+τ • v)) 0‖≤primaryPathDerivativeBound J m ρ :=
    (band.curve ξ v).2.2.trans
      (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hv (primaryPathDerivativeBound_nonneg J m hρ))
  have hPi : ‖deriv (fun τ : ℝ => gradientLiftProjector A.R A.e (ξ+τ • v)) 0‖≤3 := by
    have hs := gradientLiftProjector_derivative_sq_source hK D.e D.he ξ v
    have hv2 : ‖v‖^2≤1 := by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg v) hv 2
    have hK1 : (1:ℝ)≤K := by exact_mod_cast hK
    have hK0 : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
    have hs8 : ‖deriv (fun τ : ℝ =>
        gradientLiftProjector A.R A.e (ξ+τ • v)) 0‖^2≤8 :=
      hs.trans ((div_le_iff₀ hK0).mpr (by nlinarith only [hv2,hK1]))
    nlinarith only [hs8,norm_nonneg
      (deriv (fun τ : ℝ => gradientLiftProjector A.R A.e (ξ+τ • v)) 0)]
  have hh := A.correctedMomentumMatrix_norm_polynomial
    (Real.sqrt_pos.mpr (by positivity : 0<(K:ℝ)/2)).ne'
    J hρ hl γ hz ξ v hv hparam hcut hPi
  simpa only [A,D,PrimaryProfileData.freezeY,bandPrimaryProfileData,actualPrimaryProfileData,zero_add] using! hh

end HighDimPolya

end
end

/-! ## Complete matrix derivative mass for nonzero frozen lift

The cutoff, parameter derivative and projector derivative are retained.
The two proved actual profile masses discharge all integral bounds.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology Real InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 250000

lemma primary_frozenZ_scale_eight {M K : ℕ} {t : ℝ}
    (h : 32*(((M+4:ℕ):ℝ)+16/profileRatio t+1)≤K) :
    8*(((M+4:ℕ):ℝ)+16/profileRatio t)≤K := by
  have hp : 0≤16/profileRatio t := by positivity [profileRatio_pos t]
  push_cast at h ⊢
  linarith only [h,hp,Nat.cast_nonneg (α := ℝ) M]

def primaryFrozenZMomentumFourthMassConstant (J m : ℕ) (ρ t l : ℝ) (γ : ℂ)
    (M N : ℕ) : ℝ :=
  8*(4*Real.exp (8*((m:ℝ)+3)))^4*
    ((primaryMomentumMatrixCoefficient J m ρ t l γ)^4*
      primaryShiftedPowerMassConstant t (M+4) (N+4) 4+
        (32*primaryMomentumCorrectionCoefficient l γ)^4*
          primaryShiftedFourthMassConstant t M N 4)

def primaryFrozenZUniformFourthMassConstant (ρ t l : ℝ) (γ : ℂ) (M N : ℕ) : ℝ :=
  8*primaryMomentumIndexConstant*primaryMomentumUniformCoefficient ρ t l γ^4*
    (primaryShiftedPowerMassConstant t (M+4) (N+4) 4+primaryShiftedFourthMassConstant t M N 4)

lemma primaryFrozenZUniformFourthMassConstant_nonneg (ρ t l : ℝ) (γ : ℂ) (M N : ℕ) :
    0≤primaryFrozenZUniformFourthMassConstant ρ t l γ M N := by
  unfold primaryFrozenZUniformFourthMassConstant
  positivity [primaryMomentumIndexConstant_nonneg,primaryShiftedPowerMassConstant_nonneg t (M+4) (N+4) 4,
    primaryShiftedFourthMassConstant_nonneg t M N 4]

lemma primaryFrozenZMomentumFourthMassConstant_decay (J m : ℕ) {ρ l : ℝ}
    (hρ : 0<ρ) (t : ℝ) (hl : 0<l) (γ : ℂ) (M N : ℕ) :
    primaryFrozenZMomentumFourthMassConstant J m ρ t l γ M N*
      Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4)≤
        primaryFrozenZUniformFourthMassConstant ρ t l γ M N*
          Real.exp (-(J:ℝ)/16-(m:ℝ)^2/8) := by
  let P := primaryShiftedPowerMassConstant t (M+4) (N+4) 4
  let Q := primaryShiftedFourthMassConstant t M N 4
  let U := primaryMomentumUniformCoefficient ρ t l γ
  let H := U*(1+(J:ℝ))*(1+(m:ℝ))
  have hP : 0≤P := primaryShiftedPowerMassConstant_nonneg _ _ _ _
  have hQ : 0≤Q := primaryShiftedFourthMassConstant_nonneg _ _ _ _
  have ha := pow_le_pow_left₀ (primaryMomentumMatrixCoefficient_nonneg J m hρ t hl γ)
    (primaryMomentumMatrixCoefficient_uniform J m hρ t hl γ) 4
  have hb := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ)≤32)
    (primaryMomentumCorrectionCoefficient_nonneg hl γ))
      (primaryMomentumDirectionCoefficient_uniform J m hρ t hl γ) 4
  have hsum : primaryMomentumMatrixCoefficient J m ρ t l γ^4*P+
      (32*primaryMomentumCorrectionCoefficient l γ)^4*Q≤H^4*(P+Q) :=
    (add_le_add (mul_le_mul_of_nonneg_right ha hP)
      (mul_le_mul_of_nonneg_right hb hQ)).trans_eq (by ring)
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsum (show 0≤8*(4*Real.exp (8*((m:ℝ)+3)))^4 by positivity))
      (Real.exp_pos (-(J:ℝ)/8-(m:ℝ)^2/4)).le
  have hdec := mul_le_mul_of_nonneg_left (primaryMomentum_index_decay J m)
    (show 0≤8*U^4*(P+Q) by positivity)
  apply hh.trans
  convert hdec using 1 <;>
    dsimp only [primaryFrozenZMomentumFourthMassConstant,primaryFrozenZUniformFourthMassConstant,
      H,U,P,Q] <;> (try simp only [mul_pow]) <;> ring

set_option maxHeartbeats 1400000 in
theorem actual_primary_frozenZ_momentum_fourth_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ)
    (hscale : 32*(((M+4:ℕ):ℝ)+16/profileRatio t+1)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (band : PrimaryBandWindow m e he ρ σ)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    (hr : ‖(primarySupportFrame e he r).1.1‖^2≤1/(K:ℝ))
    (hrnorm : ‖(primarySupportFrame e he r).1.2‖≤1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) (hv : ‖v‖≤1) :
    let D := bandPrimaryProfileData (m := m) hK e he t
      (primaryMomentum_scale_of_fourth (primary_frozenZ_scale_eight hscale)) hρ hρ' hσ band
    let A := D.freezeY r hj
    let W := fun ξ : Ambient (n+((J+1)+K)) =>
      (1+(A.B ξ).val)^M*(1+|‖ξ+r‖^2-A.E|)^N
    Integrable (fun ξ => W ξ*‖A.correctedMomentumMatrix l γ z ξ v‖^4)
      (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,W ξ*‖A.correctedMomentumMatrix l γ z ξ v‖^4
      ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      radialWeylDensity (n+((J+1)+K))*
        primaryFrozenZMomentumFourthMassConstant J m ρ t l γ M N*
          Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4) := by
  dsimp only
  let D := bandPrimaryProfileData (m := m) hK e he t
    (primaryMomentum_scale_of_fourth (primary_frozenZ_scale_eight hscale)) hρ hρ' hσ band
  let A := D.freezeY r hj
  let Q := primarySupportFrame e he
  let W := fun ξ : Ambient (n+((J+1)+K)) => (1+(A.B ξ).val)^M*(1+|‖ξ+r‖^2-A.E|)^N
  let q := liftedTrialSymbol A.E A.t A.R A.e r
  let S := primaryBandBox J m σ 0
  let F := fun ξ => W ξ*‖A.correctedMomentumMatrix l γ z ξ v‖^4
  let H := fun ξ : Ambient (n+((J+1)+K)) =>
    if (Q ξ).1.2∈S then
      (1+(A.B ξ).val)^(M+4)*(1+|‖ξ+r‖^2-A.E|)^(N+4)*q ξ^4 else 0
  let Z := fun ξ : Ambient (n+((J+1)+K)) =>
    if (Q ξ).1.2∈S then W ξ*q ξ^4*⟪ξ+r,v⟫_ℝ^4 else 0
  let a := primaryMomentumMatrixCoefficient J m ρ t l γ
  let b := 32*primaryMomentumCorrectionCoefficient l γ
  let C := A.boundConstant
  let G := fun ξ => 8*C^4*(a^4*H ξ+b^4*Z ξ)
  let w := radialWeylDensity (n+((J+1)+K))
  let Δ := Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4)
  have hsupport (ξ : Ambient (n+((J+1)+K))) (hb : A.b ξ≠0) : (Q ξ).1.2∈S :=
    band.mem hb
  have hW0 (ξ : Ambient (n+((J+1)+K))) : 0≤W ξ := by
    dsimp only [W]
    positivity [(A.B ξ).property]
  have hq0 (ξ : Ambient (n+((J+1)+K))) : 0≤q ξ := (liftedTrialSymbol_pos _ _ _ _ _ _).le
  have hscaleH : 16*(((M+4:ℕ):ℝ)+4*(4:ℝ)/profileRatio t)≤K :=
    le_trans (by
      have hp : 0≤16/profileRatio t := by positivity [profileRatio_pos t]
      push_cast
      norm_num
      linarith only [hp,Nat.cast_nonneg (α := ℝ) M]) hscale
  have hscaleZ : 32*((M:ℝ)+4*(4:ℝ)/profileRatio t+1)≤K := by
    push_cast at hscale ⊢
    norm_num at ⊢
    linarith only [hscale]
  have hHmass := primary_frame_frozen_profile_power_mass (m := m) hn hK e he t (M+4) (N+4)
    (by norm_num : 1≤4) hscaleH hdim hretain hσ r hr hj
  have hZmass := primary_frame_frozen_profile_fourth_mass (m := m) hn hK e he t M N
    (by norm_num : 1≤4) hscaleZ hdim hretain hσ r hr hj hrnorm v hv
  have hHi : Integrable H (angularFrequencyMeasure (n+((J+1)+K))) := hHmass.1
  have hZi : Integrable Z (angularFrequencyMeasure (n+((J+1)+K))) := hZmass.1
  have hGi : Integrable G _ :=
    ((hHi.const_mul (a^4)).add (hZi.const_mul (b^4))).const_mul (8*C^4)
  have hFG (ξ : Ambient (n+((J+1)+K))) : F ξ≤G ξ := by
    by_cases hb : A.b ξ=0
    · dsimp only [F]
      rw [A.correctedMomentumMatrix_eq_zero hb l γ z v,norm_zero,zero_pow (by norm_num : 4≠0),mul_zero]
      dsimp only [G,H,Z,W]
      split <;> positivity [(A.B ξ).property,hq0 ξ]
    · have hs := hsupport ξ hb
      have hnrm := actual_primary_frozenZ_momentum_norm hK e he t
        (primaryMomentum_scale_of_fourth (primary_frozenZ_scale_eight hscale))
          hρ hρ' hσ band r hj hl γ hz ξ v hv
      dsimp only at hnrm
      change ‖A.correctedMomentumMatrix l γ z ξ v‖≤
        C*(a*(1+(A.B ξ).val)*(1+|‖ξ+r‖^2-A.E|)+b*|⟪ξ+r,v⟫_ℝ|)*q ξ at hnrm
      let X := a*(1+(A.B ξ).val)*(1+|‖ξ+r‖^2-A.E|)
      let Y := b*|⟪ξ+r,v⟫_ℝ|
      have hp := pow_le_pow_left₀ (norm_nonneg _) hnrm 4
      have hm := mul_le_mul_of_nonneg_left (real_add_fourth_le X Y)
        (show 0≤C^4*q ξ^4 by positivity)
      have hraw : ‖A.correctedMomentumMatrix l γ z ξ v‖^4≤
          8*C^4*(a^4*((1+(A.B ξ).val)^4*(1+|‖ξ+r‖^2-A.E|)^4*q ξ^4)+
            b^4*(q ξ^4*⟪ξ+r,v⟫_ℝ^4)) := by
        apply hp.trans
        have habs : |⟪ξ+r,v⟫_ℝ|^4=⟪ξ+r,v⟫_ℝ^4 := by
          rw [← abs_pow,abs_of_nonneg (by positivity : 0≤⟪ξ+r,v⟫_ℝ^4)]
        convert hm using 1 <;> dsimp only [X,Y] <;> simp only [mul_pow,habs] <;> ring
      have hh := mul_le_mul_of_nonneg_left hraw (hW0 ξ)
      dsimp only [F,G,H,Z]
      rw [ite_eq_left hs,ite_eq_left hs]
      convert hh using 1; dsimp only [W]; rw [pow_add,pow_add]; ring
  have hWc : Continuous W := ((continuous_const.add
    (continuous_gradientLiftWeight A.R A.e)).pow M).mul
      ((continuous_const.add (by fun_prop : Continuous
        (fun ξ : Ambient (n+((J+1)+K)) => |‖ξ+r‖^2-A.E|))).pow N)
  have hbc : Continuous A.b := band.continuous
  have hFm : Measurable F := hWc.measurable.mul
    ((A.measurable_correctedMomentumMatrix hbc l γ z v).norm.pow_const 4)
  have hFi : Integrable F _ := hGi.mono' hFm.aestronglyMeasurable (Eventually.of_forall fun ξ => by
    rw [Real.norm_of_nonneg (mul_nonneg (hW0 ξ) (by positivity))]
    exact hFG ξ)
  have hcmp := integral_mono hFi hGi hFG
  dsimp only [G] at hcmp
  rw [integral_const_mul,integral_add (hHi.const_mul (a^4)) (hZi.const_mul (b^4)),
    integral_const_mul,integral_const_mul] at hcmp
  have hfast : Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2)≤Δ := by
    apply Real.exp_le_exp.mpr
    nlinarith only [Nat.cast_nonneg (α := ℝ) J,sq_nonneg (m:ℝ)]
  have hHfin : (∫ ξ,H ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      w*primaryShiftedPowerMassConstant t (M+4) (N+4) 4*Δ := hHmass.2.trans
    (mul_le_mul_of_nonneg_left hfast (mul_nonneg (radialWeylDensity_pos (by omega)).le
      (primaryShiftedPowerMassConstant_nonneg _ _ _ _)))
  have hZfin : (∫ ξ,Z ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      w*primaryShiftedFourthMassConstant t M N 4*Δ := hZmass.2
  refine ⟨hFi,hcmp.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hHfin (by positivity : 0≤a^4))
    (mul_le_mul_of_nonneg_left hZfin (by positivity : 0≤b^4)))
      (by positivity : 0≤8*C^4)).trans_eq ?_)⟩
  dsimp only [w,Δ,a,b,C,A,D,primaryFrozenZMomentumFourthMassConstant,
    PrimaryProfileData.boundConstant,PrimaryProfileData.freezeY,bandPrimaryProfileData,actualPrimaryProfileData]
  ring

set_option maxHeartbeats 600000 in
theorem actual_primary_frozenZ_derivative_fourth_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ)
    (hscale : 32*(((M+4:ℕ):ℝ)+16/profileRatio t+1)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (band : PrimaryBandWindow m e he ρ σ)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    (hr : ‖(primarySupportFrame e he r).1.1‖^2≤1/(K:ℝ))
    (hrnorm : ‖(primarySupportFrame e he r).1.2‖≤1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) (hv : ‖v‖≤1) :
    let D := bandPrimaryProfileData (m := m) hK e he t
      (primaryMomentum_scale_of_fourth (primary_frozenZ_scale_eight hscale)) hρ hρ' hσ band
    let A := D.freezeY r hj
    let F := fun ξ : Ambient (n+((J+1)+K)) =>
      (1+(A.B ξ).val)^M*(1+|‖ξ+r‖^2-A.E|)^N*
        ‖deriv (fun τ : ℝ => A.correctedMatrix l γ z (ξ+τ • v)) 0‖^4
    Integrable F (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,F ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      radialWeylDensity (n+((J+1)+K))*
        primaryFrozenZMomentumFourthMassConstant J m ρ t l γ M N*
          Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4) := by
  dsimp only
  let D := bandPrimaryProfileData (m := m) hK e he t
    (primaryMomentum_scale_of_fourth (primary_frozenZ_scale_eight hscale)) hρ hρ' hσ band
  let A := D.freezeY r hj
  have hh := actual_primary_frozenZ_momentum_fourth_mass hn hK e he t M N hscale
    hdim hretain hρ hρ' hσ band r hj hr hrnorm hl γ hz v hv
  dsimp only at hh
  have heq : (fun ξ : Ambient (n+((J+1)+K)) =>
      (1+(A.B ξ).val)^M*(1+|‖ξ+r‖^2-A.E|)^N*
        ‖deriv (fun τ : ℝ => A.correctedMatrix l γ z (ξ+τ • v)) 0‖^4) =ᵐ[
          angularFrequencyMeasure (n+((J+1)+K))]
      (fun ξ => (1+(A.B ξ).val)^M*(1+|‖ξ+r‖^2-A.E|)^N*
        ‖A.correctedMomentumMatrix l γ z ξ v‖^4) := by
    filter_upwards [actual_primary_frozenZ_momentum_ae hK e he t
      (primaryMomentum_scale_of_fourth (primary_frozenZ_scale_eight hscale))
        hρ hρ' hσ band r hj hl γ hz v] with ξ hξ
    rw [hξ.2]
  exact ⟨hh.1.congr heq.symm,(integral_congr_ae heq).trans_le hh.2⟩

end HighDimPolya

end
end

/-! ## Frozen nonzero lift second derivative mass

The original cutoff and projector remain fixed. All profile integrals
are supplied by the shifted mass theorems, not by hypotheses.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Topology Real InnerProductSpace Matrix.Norms.Frobenius Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 250000

def primaryFrozenZMomentumSecondMassConstant (J m : ℕ) (ρ t l : ℝ) (γ : ℂ)
    (M N : ℕ) : ℝ :=
  2*(4*Real.exp (8*((m:ℝ)+3)))^2*
    (primaryMomentumMatrixCoefficient J m ρ t l γ^2*
      primaryShiftedPowerMassConstant t (M+2) (N+2) 2+
        (32*primaryMomentumCorrectionCoefficient l γ)^2*
          (primaryShiftedPowerMassConstant t M N 2+primaryShiftedFourthMassConstant t M N 2))

def primaryFrozenZUniformSecondMassConstant (ρ t l : ℝ) (γ : ℂ) (M N : ℕ) : ℝ :=
  2*primaryMomentumIndexConstant*primaryMomentumUniformCoefficient ρ t l γ^2*
    (primaryShiftedPowerMassConstant t (M+2) (N+2) 2+
      (primaryShiftedPowerMassConstant t M N 2+primaryShiftedFourthMassConstant t M N 2))

lemma primaryFrozenZUniformSecondMassConstant_nonneg (ρ t l : ℝ) (γ : ℂ) (M N : ℕ) :
    0≤primaryFrozenZUniformSecondMassConstant ρ t l γ M N := by
  unfold primaryFrozenZUniformSecondMassConstant
  positivity [primaryMomentumIndexConstant_nonneg,
    primaryShiftedPowerMassConstant_nonneg t (M+2) (N+2) 2,
    primaryShiftedPowerMassConstant_nonneg t M N 2,primaryShiftedFourthMassConstant_nonneg t M N 2]

lemma primaryFrozenZMomentumSecondMassConstant_decay (J m : ℕ) {ρ l : ℝ}
    (hρ : 0<ρ) (t : ℝ) (hl : 0<l) (γ : ℂ) (M N : ℕ) :
    primaryFrozenZMomentumSecondMassConstant J m ρ t l γ M N*
      Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4)≤
        primaryFrozenZUniformSecondMassConstant ρ t l γ M N*
          Real.exp (-(J:ℝ)/16-(m:ℝ)^2/8) := by
  let P := primaryShiftedPowerMassConstant t (M+2) (N+2) 2
  let Q := primaryShiftedPowerMassConstant t M N 2+primaryShiftedFourthMassConstant t M N 2
  let U := primaryMomentumUniformCoefficient ρ t l γ
  let H := U*(1+(J:ℝ))*(1+(m:ℝ))
  have hP : 0≤P := primaryShiftedPowerMassConstant_nonneg _ _ _ _
  have hQ : 0≤Q := add_nonneg (primaryShiftedPowerMassConstant_nonneg _ _ _ _)
    (primaryShiftedFourthMassConstant_nonneg _ _ _ _)
  have ha := pow_le_pow_left₀ (primaryMomentumMatrixCoefficient_nonneg J m hρ t hl γ)
    (primaryMomentumMatrixCoefficient_uniform J m hρ t hl γ) 2
  have hb := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ)≤32)
    (primaryMomentumCorrectionCoefficient_nonneg hl γ))
      (primaryMomentumDirectionCoefficient_uniform J m hρ t hl γ) 2
  have hsum : primaryMomentumMatrixCoefficient J m ρ t l γ^2*P+
      (32*primaryMomentumCorrectionCoefficient l γ)^2*Q≤H^2*(P+Q) :=
    (add_le_add (mul_le_mul_of_nonneg_right ha hP)
      (mul_le_mul_of_nonneg_right hb hQ)).trans_eq (by ring)
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsum (show 0≤2*(4*Real.exp (8*((m:ℝ)+3)))^2 by positivity))
      (Real.exp_pos (-(J:ℝ)/8-(m:ℝ)^2/4)).le
  have hdec := mul_le_mul_of_nonneg_left (primaryMomentum_index_second_decay J m)
    (show 0≤2*U^2*(P+Q) by positivity)
  apply hh.trans
  convert hdec using 1 <;>
    dsimp only [primaryFrozenZMomentumSecondMassConstant,primaryFrozenZUniformSecondMassConstant,
      H,U,P,Q] <;> (try simp only [mul_pow]) <;> ring

set_option maxHeartbeats 1600000 in
theorem actual_primary_frozenZ_momentum_second_mass {n J K m : ℕ}
    (hn : 0<n) (hK : 1≤K)
    (e : Fin ((J+1)+K) → Fin (n+((J+1)+K))) (he : Function.Injective e)
    (t : ℝ) (M N : ℕ)
    (hscale : 32*(((M+4:ℕ):ℝ)+16/profileRatio t+1)≤K)
    (hdim : 4*K*(K+3)≤n+((J+1)+K)) (hretain : 4*(J+K+3)≤n+((J+1)+K))
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (band : PrimaryBandWindow m e he ρ σ)
    (r : Ambient (n+((J+1)+K))) (hj : r (e (Fin.castAdd K (Fin.last J)))=0)
    (hr : ‖(primarySupportFrame e he r).1.1‖^2≤1/(K:ℝ))
    (hrnorm : ‖(primarySupportFrame e he r).1.2‖≤1)
    {l : ℝ} (hl : 0<l) (γ : ℂ) {z : ℂ} (hz : z∈primaryStrip m)
    (v : Ambient (n+((J+1)+K))) (hv : ‖v‖≤1) :
    let D := bandPrimaryProfileData (m := m) hK e he t
      (primaryMomentum_scale_of_fourth (primary_frozenZ_scale_eight hscale)) hρ hρ' hσ band
    let A := D.freezeY r hj
    let W := fun ξ : Ambient (n+((J+1)+K)) =>
      (1+(A.B ξ).val)^M*(1+|‖ξ+r‖^2-A.E|)^N
    Integrable (fun ξ => W ξ*‖A.correctedMomentumMatrix l γ z ξ v‖^2)
      (angularFrequencyMeasure (n+((J+1)+K))) ∧
    (∫ ξ,W ξ*‖A.correctedMomentumMatrix l γ z ξ v‖^2
      ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      radialWeylDensity (n+((J+1)+K))*
        primaryFrozenZMomentumSecondMassConstant J m ρ t l γ M N*
          Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4) := by
  dsimp only
  let D := bandPrimaryProfileData (m := m) hK e he t
    (primaryMomentum_scale_of_fourth (primary_frozenZ_scale_eight hscale)) hρ hρ' hσ band
  let A := D.freezeY r hj
  let Q := primarySupportFrame e he
  let W := fun ξ : Ambient (n+((J+1)+K)) => (1+(A.B ξ).val)^M*(1+|‖ξ+r‖^2-A.E|)^N
  let q := liftedTrialSymbol A.E A.t A.R A.e r
  let S := primaryBandBox J m σ 0
  let F := fun ξ => W ξ*‖A.correctedMomentumMatrix l γ z ξ v‖^2
  let H₁ := fun ξ : Ambient (n+((J+1)+K)) =>
    if (Q ξ).1.2∈S then (1+(A.B ξ).val)^(M+2)*(1+|‖ξ+r‖^2-A.E|)^(N+2)*q ξ^2 else 0
  let H₂ := fun ξ : Ambient (n+((J+1)+K)) =>
    if (Q ξ).1.2∈S then W ξ*q ξ^2 else 0
  let Z := fun ξ : Ambient (n+((J+1)+K)) =>
    if (Q ξ).1.2∈S then W ξ*q ξ^2*⟪ξ+r,v⟫_ℝ^4 else 0
  let a := primaryMomentumMatrixCoefficient J m ρ t l γ
  let b := 32*primaryMomentumCorrectionCoefficient l γ
  let C := A.boundConstant
  let G := fun ξ => 2*C^2*(a^2*H₁ ξ+b^2*(H₂ ξ+Z ξ))
  let w := radialWeylDensity (n+((J+1)+K))
  let Δ := Real.exp (-(J:ℝ)/8-(m:ℝ)^2/4)
  have hsupport (ξ : Ambient (n+((J+1)+K))) (hb : A.b ξ≠0) : (Q ξ).1.2∈S :=
    band.mem hb
  have hW0 (ξ : Ambient (n+((J+1)+K))) : 0≤W ξ := by
    dsimp only [W]
    positivity [(A.B ξ).property]
  have hq0 (ξ : Ambient (n+((J+1)+K))) : 0≤q ξ := (liftedTrialSymbol_pos _ _ _ _ _ _).le
  have hscale₁ : 16*(((M+2:ℕ):ℝ)+4*(2:ℝ)/profileRatio t)≤K := by
    have hp : 0≤(profileRatio t)⁻¹ := inv_nonneg.mpr (profileRatio_pos t).le
    push_cast at hscale ⊢
    norm_num at ⊢
    simp only [div_eq_mul_inv] at hscale ⊢
    nlinarith only [hscale,hp,Nat.cast_nonneg (α := ℝ) M]
  have hscale₂ : 16*((M:ℝ)+4*(2:ℝ)/profileRatio t)≤K := by
    push_cast at hscale₁
    linarith only [hscale₁]
  have hscaleZ : 32*((M:ℝ)+4*(2:ℝ)/profileRatio t+1)≤K := by
    have hp : 0≤(profileRatio t)⁻¹ := inv_nonneg.mpr (profileRatio_pos t).le
    push_cast at hscale ⊢
    norm_num at ⊢
    simp only [div_eq_mul_inv] at hscale ⊢
    nlinarith only [hscale,hp]
  have hH₁mass := primary_frame_frozen_profile_power_mass (m := m) hn hK e he t (M+2) (N+2)
    (by norm_num : 1≤2) hscale₁ hdim hretain hσ r hr hj
  have hH₂mass := primary_frame_frozen_profile_power_mass (m := m) hn hK e he t M N
    (by norm_num : 1≤2) hscale₂ hdim hretain hσ r hr hj
  have hZmass := primary_frame_frozen_profile_fourth_mass (m := m) hn hK e he t M N
    (by norm_num : 1≤2) hscaleZ hdim hretain hσ r hr hj hrnorm v hv
  have hH₁i : Integrable H₁ (angularFrequencyMeasure (n+((J+1)+K))) := hH₁mass.1
  have hH₂i : Integrable H₂ (angularFrequencyMeasure (n+((J+1)+K))) := hH₂mass.1
  have hZi : Integrable Z (angularFrequencyMeasure (n+((J+1)+K))) := hZmass.1
  have hGi : Integrable G _ :=
    ((hH₁i.const_mul (a^2)).add ((hH₂i.add hZi).const_mul (b^2))).const_mul (2*C^2)
  have hFG (ξ : Ambient (n+((J+1)+K))) : F ξ≤G ξ := by
    by_cases hb : A.b ξ=0
    · dsimp only [F]
      rw [A.correctedMomentumMatrix_eq_zero hb l γ z v,norm_zero,zero_pow (by norm_num : 2≠0),mul_zero]
      dsimp only [G,H₁,H₂,Z,W]
      split <;> positivity [(A.B ξ).property,hq0 ξ]
    · have hs := hsupport ξ hb
      have hnrm := actual_primary_frozenZ_momentum_norm hK e he t
        (primaryMomentum_scale_of_fourth (primary_frozenZ_scale_eight hscale))
          hρ hρ' hσ band r hj hl γ hz ξ v hv
      dsimp only at hnrm
      change ‖A.correctedMomentumMatrix l γ z ξ v‖≤
        C*(a*(1+(A.B ξ).val)*(1+|‖ξ+r‖^2-A.E|)+b*|⟪ξ+r,v⟫_ℝ|)*q ξ at hnrm
      let X := a*(1+(A.B ξ).val)*(1+|‖ξ+r‖^2-A.E|)
      let Y := b*|⟪ξ+r,v⟫_ℝ|
      have hp := pow_le_pow_left₀ (norm_nonneg _) hnrm 2
      have hsum : (X+Y)^2≤2*(X^2+Y^2) := by nlinarith only [sq_nonneg (X-Y)]
      have hm := mul_le_mul_of_nonneg_left hsum (show 0≤C^2*q ξ^2 by positivity)
      have hraw₀ : ‖A.correctedMomentumMatrix l γ z ξ v‖^2≤
          2*C^2*(a^2*((1+(A.B ξ).val)^2*(1+|‖ξ+r‖^2-A.E|)^2*q ξ^2)+
            b^2*(q ξ^2*⟪ξ+r,v⟫_ℝ^2)) := by
        apply hp.trans
        convert hm using 1 <;> dsimp only [X,Y] <;> simp only [mul_pow,sq_abs] <;> ring
      have hd : ⟪ξ+r,v⟫_ℝ^2≤1+⟪ξ+r,v⟫_ℝ^4 := by
        nlinarith only [sq_nonneg (⟪ξ+r,v⟫_ℝ^2-1)]
      have hraw : ‖A.correctedMomentumMatrix l γ z ξ v‖^2≤
          2*C^2*(a^2*((1+(A.B ξ).val)^2*(1+|‖ξ+r‖^2-A.E|)^2*q ξ^2)+
            b^2*(q ξ^2+q ξ^2*⟪ξ+r,v⟫_ℝ^4)) := by
        apply hraw₀.trans
        have hh := mul_le_mul_of_nonneg_left hd (show 0≤b^2*q ξ^2 by positivity)
        have hh' := mul_le_mul_of_nonneg_left (add_le_add
          (le_refl (a^2*((1+(A.B ξ).val)^2*(1+|‖ξ+r‖^2-A.E|)^2*q ξ^2))) hh)
            (show 0≤2*C^2 by positivity)
        convert hh' using 1 <;> ring
      have hh := mul_le_mul_of_nonneg_left hraw (hW0 ξ)
      dsimp only [F,G,H₁,H₂,Z]
      rw [ite_eq_left hs,ite_eq_left hs,ite_eq_left hs]
      convert hh using 1; dsimp only [W]; rw [pow_add,pow_add]; ring
  have hWc : Continuous W := ((continuous_const.add
    (continuous_gradientLiftWeight A.R A.e)).pow M).mul
      ((continuous_const.add (by fun_prop : Continuous
        (fun ξ : Ambient (n+((J+1)+K)) => |‖ξ+r‖^2-A.E|))).pow N)
  have hbc : Continuous A.b := band.continuous
  have hFm : Measurable F := hWc.measurable.mul
    ((A.measurable_correctedMomentumMatrix hbc l γ z v).norm.pow_const 2)
  have hFi : Integrable F _ := hGi.mono' hFm.aestronglyMeasurable (Eventually.of_forall fun ξ => by
    rw [Real.norm_of_nonneg (mul_nonneg (hW0 ξ) (by positivity))]
    exact hFG ξ)
  have hcmp := integral_mono hFi hGi hFG
  dsimp only [G] at hcmp
  have hsum₁ := integral_add (hH₁i.const_mul (a^2)) ((hH₂i.add hZi).const_mul (b^2))
  have hsum₂ := integral_add hH₂i hZi
  simp only [Pi.add_apply] at hsum₁ hsum₂
  rw [integral_const_mul,hsum₁,integral_const_mul,integral_const_mul,hsum₂] at hcmp
  have hfast : Real.exp (-(J:ℝ)/4-(m:ℝ)^2/2)≤Δ := by
    apply Real.exp_le_exp.mpr
    nlinarith only [Nat.cast_nonneg (α := ℝ) J,sq_nonneg (m:ℝ)]
  have hw : 0≤w := (radialWeylDensity_pos (by omega)).le
  have hH₁fin : (∫ ξ,H₁ ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      w*primaryShiftedPowerMassConstant t (M+2) (N+2) 2*Δ := hH₁mass.2.trans
    (mul_le_mul_of_nonneg_left hfast (mul_nonneg hw (primaryShiftedPowerMassConstant_nonneg _ _ _ _)))
  have hH₂fin : (∫ ξ,H₂ ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      w*primaryShiftedPowerMassConstant t M N 2*Δ := hH₂mass.2.trans
    (mul_le_mul_of_nonneg_left hfast (mul_nonneg hw (primaryShiftedPowerMassConstant_nonneg _ _ _ _)))
  have hZfin : (∫ ξ,Z ξ ∂angularFrequencyMeasure (n+((J+1)+K)))≤
      w*primaryShiftedFourthMassConstant t M N 2*Δ := hZmass.2
  refine ⟨hFi,hcmp.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hH₁fin (by positivity : 0≤a^2))
    (mul_le_mul_of_nonneg_left (add_le_add hH₂fin hZfin) (by positivity : 0≤b^2)))
      (by positivity : 0≤2*C^2)).trans_eq ?_)⟩
  dsimp only [w,Δ,a,b,C,A,D,primaryFrozenZMomentumSecondMassConstant,
    PrimaryProfileData.boundConstant,PrimaryProfileData.freezeY,bandPrimaryProfileData,actualPrimaryProfileData]
  ring

end HighDimPolya

end
end
