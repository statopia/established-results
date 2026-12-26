import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_1237641518_0ba6ccf2_f4ca24a6

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403
open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Statlib.Imported

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem positive_noisy_state_strict_null_risk_0972f6a6 : ∀ (delta a t : ℝ) (s : ℝ≥0) (μ : Measure ℝ)
    (hDelta : 0 < delta) (ha : 0 < a) (ht : 0 < t) (hs : 0 < s)
    (hProb : IsProbabilityMeasure μ)
    (hMoment : Integrable (fun b : ℝ => b ^ 2) μ)
    (hVariance : t ^ 2 = (s : ℝ) ^ 2 + delta⁻¹ *
      (∫ bw : ℝ × ℝ,
        (Statlib.HighDim.MatrixAnalysis.soft (bw.1 + t * bw.2) (a * t) - bw.1) ^ 2
          ∂(μ.prod (gaussianReal 0 1)))),
    (∫ w : ℝ, (max (|w| - a) 0) ^ 2 ∂(gaussianReal 0 1)) = lassoRisk 0 a ∧
    lassoRisk 0 a < delta ∧
    (∀ a0 : ℝ, (1 + a0 ^ 2) * lassoPhi (-a0) - a0 * lassoPhiDensity a0 = delta / 2 →
      max a0 0 < a) := by
  /- @proof-region region.target-node.session.f1f8573b14cd2dc6 begin -/
  intro delta a t s μ hDelta ha ht hs hProb hMoment hVariance
  letI : IsProbabilityMeasure μ := hProb
  let γ : Measure ℝ := gaussianReal 0 1
  let P : Measure (ℝ × ℝ) := μ.prod γ
  let N (w : ℝ) : ℝ := (max (|w| - a) 0) ^ 2
  let E (p : ℝ × ℝ) : ℝ :=
    (Statlib.HighDim.MatrixAnalysis.soft (p.1 + t * p.2) (a * t) - p.1) ^ 2
  have hm : Measure.map Prod.snd P = γ := by
    simp [P, Measure.map_snd_prod]
  have hsq : Integrable (fun x : ℝ => x ^ 2) γ :=
    IsGaussian.memLp_two_fun_id.integrable_sq
  have hbound (c : ℝ) : Integrable (fun x : ℝ => 2 * x ^ 2 + 2 * c ^ 2) γ := by
    exact (hsq.const_mul 2).add (integrable_const (2 * c ^ 2))
  have hN : Integrable N γ := by
    apply (hbound a).mono'
    · dsimp [N]; fun_prop
    · filter_upwards with w
      dsimp [N]
      rw [abs_of_nonneg (sq_nonneg _)]
      have hu : max (|w| - a) 0 ≤ |w| := max_le (by linarith) (abs_nonneg _)
      have hl : 0 ≤ max (|w| - a) 0 := le_max_right _ _
      have hp := mul_nonneg (sub_nonneg.mpr hu) (add_nonneg (abs_nonneg w) hl)
      nlinarith [sq_abs w, sq_nonneg w, sq_nonneg a]
  let F (y w : ℝ) : ℝ := (max (w - y) 0) ^ 2
  have hF (y : ℝ) : Integrable (F y) γ :=
    (standard_gaussian_pospart_sq_integral_0ba6ccf2 y).1
  have hJ (y : ℝ) : (∫ w, F y w ∂γ) =
      (1 + y ^ 2) * lassoPhi (-y) - y * lassoPhiDensity y :=
    (standard_gaussian_pospart_sq_integral_0ba6ccf2 y).2
  have hsymm : Measure.map (fun w : ℝ => -w) γ = γ := by
    simpa [γ] using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0)))
  have hFneg : Integrable (fun w => F a (-w)) γ :=
    (hsymm.symm ▸ hF a).comp_measurable (by fun_prop)
  have hreflect : (∫ w, F a (-w) ∂γ) = ∫ w, F a w ∂γ := by
    have hi : Integrable (F a) (Measure.map (fun w : ℝ => -w) γ) := hsymm.symm ▸ hF a
    have he := integral_map (μ := γ) (φ := fun w : ℝ => -w)
      (by fun_prop) hi.aestronglyMeasurable
    rw [hsymm] at he
    exact he.symm
  have hsplit (w : ℝ) : N w = F a w + F a (-w) := by
    dsimp [N, F]
    by_cases hw : 0 ≤ w
    · rw [abs_of_nonneg hw, max_eq_right (show -w - a ≤ 0 by linarith)]
      ring
    · rw [abs_of_neg (lt_of_not_ge hw), max_eq_right (show w - a ≤ 0 by linarith)]
      ring
  have hsum : (∫ w, N w ∂γ) = 2 * (∫ w, F a w ∂γ) := by
    simp_rw [hsplit]
    rw [integral_add (hF a) hFneg, hreflect]
    ring
  have hNE : (∫ w, N w ∂γ) = lassoRisk 0 a := by
    rw [hsum, hJ]
    unfold lassoRisk
    ring
  have hlt : (∫ w, N w ∂γ) < delta := by
    let c : ℝ := a * t
    have hc : 0 ≤ c := mul_nonneg ha.le ht.le
    let C (x : ℝ) : ℝ := max (-c) (min x c)
    have hC (x : ℝ) : |C x| ≤ c := by
      apply abs_le.mpr
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
    have hsoft (x : ℝ) : Statlib.HighDim.MatrixAnalysis.soft x c = x - C x := by
      unfold Statlib.HighDim.MatrixAnalysis.soft
      dsimp [C]
      by_cases hx : 0 < x
      · rw [Real.sign_of_pos hx, abs_of_pos hx, one_mul,
          max_eq_right (show -c ≤ min x c by exact le_min (by linarith) (by linarith))]
        by_cases hxc : x ≤ c
        · rw [min_eq_left hxc, max_eq_right (sub_nonpos.mpr hxc), sub_self]
        · rw [min_eq_right (le_of_not_ge hxc), max_eq_left (by linarith)]
      · by_cases hn : x < 0
        · rw [Real.sign_of_neg hn, abs_of_neg hn, min_eq_left (by linarith : x ≤ c)]
          by_cases hxc : x ≤ -c
          · rw [max_eq_left hxc, max_eq_left (show 0 ≤ -x - c by linarith)]
            ring
          · rw [max_eq_right (le_of_not_ge hxc), max_eq_right (show -x - c ≤ 0 by linarith)]
            ring
        · have he : x = 0 := by linarith
          subst x
          simp [min_eq_left hc, max_eq_right (show -c ≤ 0 by linarith)]
    let D (p : ℝ × ℝ) : ℝ := t * p.2 - C (p.1 + t * p.2)
    have hED (p : ℝ × ℝ) : E p = D p ^ 2 := by
      dsimp only [E, D]
      change (Statlib.HighDim.MatrixAnalysis.soft (p.1 + t * p.2) c - p.1) ^ 2 = _
      rw [hsoft]
      ring
    have hupper (p : ℝ × ℝ) : D p ^ 2 ≤ 2 * t ^ 2 * p.2 ^ 2 + 2 * c ^ 2 := by
      have hab : |D p| ≤ |t * p.2| + c :=
        (abs_sub _ _).trans (add_le_add_right (hC _) _)
      have hpow := (sq_le_sq₀ (abs_nonneg _) (add_nonneg (abs_nonneg _) hc)).2 hab
      rw [sq_abs] at hpow
      nlinarith [sq_abs (t * p.2), sq_nonneg (|t * p.2| - c)]
    have hlow (p : ℝ × ℝ) : t ^ 2 * N p.2 ≤ E p := by
      have hab : |t * p.2| - c ≤ |D p| :=
        (sub_le_sub_left (hC _) _).trans (abs_sub_abs_le_abs_sub _ _)
      rw [abs_mul, abs_of_pos ht] at hab
      change t * |p.2| - a * t ≤ |D p| at hab
      have hb : t * max (|p.2| - a) 0 ≤ |D p| := by
        rcases le_total (|p.2| - a) 0 with h | h
        · rw [max_eq_right h, mul_zero]
          exact abs_nonneg _
        · rw [max_eq_left h]
          linarith
      have hp := (sq_le_sq₀ (mul_nonneg ht.le (le_max_right _ _)) (abs_nonneg _)).2 hb
      rw [mul_pow, sq_abs] at hp
      exact hED p ▸ hp
    have hmajor : Integrable (fun w : ℝ => 2 * t ^ 2 * w ^ 2 + 2 * c ^ 2) γ :=
      (hsq.const_mul (2 * t ^ 2)).add (integrable_const _)
    have hmajorP : Integrable (fun p : ℝ × ℝ => 2 * t ^ 2 * p.2 ^ 2 + 2 * c ^ 2) P :=
      (hm.symm ▸ hmajor).comp_measurable measurable_snd
    have hE : Integrable E P := by
      apply hmajorP.mono'
      · have hfun : E = fun p => D p ^ 2 := funext hED
        rw [hfun]
        dsimp [D, C]
        fun_prop
      · filter_upwards with p
        rw [hED, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hupper p
    have hNP : Integrable (fun p : ℝ × ℝ => N p.2) P :=
      (hm.symm ▸ hN).comp_measurable measurable_snd
    have hcmp := integral_mono (hNP.const_mul (t ^ 2)) hE hlow
    have hmN : (∫ w, N w ∂γ) = ∫ p : ℝ × ℝ, N p.2 ∂P := by
      have h := integral_map (μ := P) measurable_snd.aemeasurable
        ((hm.symm ▸ hN).aestronglyMeasurable)
      rw [hm] at h
      exact h
    rw [integral_const_mul, ← hmN] at hcmp
    change t ^ 2 = (s : ℝ) ^ 2 + delta⁻¹ * (∫ p, E p ∂P) at hVariance
    have heq : (∫ p, E p ∂P) = delta * (t ^ 2 - (s : ℝ) ^ 2) := by
      have h := congrArg (fun x : ℝ => delta * x) hVariance
      calc
        (∫ p, E p ∂P) = (delta * delta⁻¹) * (∫ p, E p ∂P) := by
          rw [mul_comm delta delta⁻¹, inv_mul_cancel₀ hDelta.ne', one_mul]
        _ = delta * (t ^ 2 - (s : ℝ) ^ 2) := by
          dsimp at h
          linarith only [h]
    rw [heq] at hcmp
    have hsR : 0 < (s : ℝ) := NNReal.coe_pos.mpr hs
    have hgap : 0 < delta * (s : ℝ) ^ 2 := mul_pos hDelta (by positivity)
    by_contra! hbad
    have hx := mul_le_mul_of_nonneg_left hbad (sq_nonneg t)
    linarith only [hgap, hx, hcmp]
  refine ⟨hNE, hNE ▸ hlt, ?_⟩
  intro a0 h0
  refine max_lt_iff.mpr ⟨?_, ha⟩
  by_contra! hle
  have hmono : (∫ w, F a0 w ∂γ) ≤ ∫ w, F a w ∂γ := by
    apply integral_mono (hF a0) (hF a)
    intro w
    dsimp [F]
    apply (sq_le_sq₀ (le_max_right _ _) (le_max_right _ _)).2
    exact max_le_max (by linarith) le_rfl
  rw [hJ a0, h0] at hmono
  rw [hsum] at hlt
  linarith
  /- @proof-region region.target-node.session.f1f8573b14cd2dc6 end -/

end

end Statlib.Imported

