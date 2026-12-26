import Lean
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.Vocabulary
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.Base

namespace PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib
open scoped Interval

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib

set_option autoImplicit false in
theorem polydisc_cauchy_integral_formula_e91f8559 : ∀ (d : ℕ) (hd : 1 ≤ d)
    (G : (Fin d → ℂ) → ℂ) (hG : Differentiable ℂ G)
    (a : Fin d → ℂ) (r : Fin d → ℝ) (hr : ∀ j : Fin d, 0 < r j)
    (z : Fin d → ℂ) (hz : ∀ j : Fin d, ‖z j - a j‖ < r j),
    (((2 * (Real.pi : ℂ)) * Complex.I) ^ d)⁻¹ *
      (((List.finRange d).foldl
        (fun (F : (Fin d → ℂ) → ℂ) (j : Fin d) =>
          fun (w : Fin d → ℂ) =>
            ∫ t in (0 : ℝ)..(2 * Real.pi),
              F (Function.update w j
                    (a j + (r j : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) *
                (Complex.I * (r j : ℂ) *
                  Complex.exp (Complex.I * (t : ℂ))))
        (fun (ζ : Fin d → ℂ) => G ζ / ∏ j : Fin d, (ζ j - z j))) z)
      = G z := by
  /- @proof-region region.target-node.session.5535e6c9ea7b8218 begin -/
  classical
  have hparam : ∀ (f : ℂ → ℂ), Differentiable ℂ f →
      ∀ (c w : ℂ) (R : ℝ), 0 < R → ‖w - c‖ < R →
        (∫ t in (0 : ℝ)..(2 * Real.pi),
          f (c + (R : ℂ) * Complex.exp (Complex.I * (t : ℂ))) /
              ((c + (R : ℂ) * Complex.exp (Complex.I * (t : ℂ))) - w) *
            (Complex.I * (R : ℂ) * Complex.exp (Complex.I * (t : ℂ))))
          = (2 * (Real.pi : ℂ) * Complex.I) * f w := by
    intro f hf c w R hR hw
    have hci := Complex.circleIntegral_div_sub_of_differentiable_on_off_countable
      (R := R) (c := c) (w := w) (s := ∅) Set.countable_empty
      (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
      (hf.continuous.continuousOn)
      (fun x _ => hf x)
    rw [circleIntegral_def_Icc] at hci
    calc
      (∫ t in (0 : ℝ)..(2 * Real.pi),
          f (c + (R : ℂ) * Complex.exp (Complex.I * (t : ℂ))) /
              ((c + (R : ℂ) * Complex.exp (Complex.I * (t : ℂ))) - w) *
            (Complex.I * (R : ℂ) * Complex.exp (Complex.I * (t : ℂ))))
          = ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
              deriv (circleMap c R) t •
                (f (circleMap c R t) / (circleMap c R t - w)) := by
            rw [intervalIntegral.integral_of_le (by positivity)]
            apply MeasureTheory.integral_congr_ae
            filter_upwards with t
            simp only [circleMap, deriv_circleMap, smul_eq_mul]
            ring_nf
      _ = ∫ t in Set.Icc (0 : ℝ) (2 * Real.pi),
              deriv (circleMap c R) t •
                (f (circleMap c R t) / (circleMap c R t - w)) := by
            rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
      _ = (2 * (Real.pi : ℂ) * Complex.I) * f w := hci
  intro d hd G hG a r hr z hz
  let P : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  let F0 : (Fin d → ℂ) → ℂ :=
    fun ζ => G ζ / ∏ j : Fin d, (ζ j - z j)
  let step : ((Fin d → ℂ) → ℂ) → Fin d → (Fin d → ℂ) → ℂ :=
    fun F j w => ∫ t in (0 : ℝ)..(2 * Real.pi),
      F (Function.update w j
            (a j + (r j : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) *
        (Complex.I * (r j : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
  have hmain : ∀ (L : List (Fin d)), L.Nodup →
      ∀ w : Fin d → ℂ, (∀ j, j ∉ L → w j - z j ≠ 0) →
      (L.foldl step F0) w =
        P ^ L.length * G (fun j => if j ∈ L then z j else w j) /
          (∏ j : Fin d, if j ∈ L then (1 : ℂ) else (w j - z j)) := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
        intro _ w _
        simp [F0]
    | append_singleton L k ih =>
        intro hnod w hw
        have hparts := List.nodup_append.mp hnod
        have hLNod : L.Nodup := hparts.1
        have hdisj := hparts.2.2
        have hknot : k ∉ L := by
          intro hk
          exact hdisj k hk k (by simp) rfl
        let B : Fin d → ℂ := fun j => if j ∈ L then z j else w j
        let D : ℂ := ∏ j ∈ Finset.univ.erase k,
          if j ∈ L then (1 : ℂ) else (w j - z j)
        let f : ℂ → ℂ := fun ζ => G (Function.update B k ζ)
        have hf : Differentiable ℂ f := by
          have hupd : Differentiable ℂ (fun ζ : ℂ => Function.update B k ζ) := by
            rw [differentiable_pi]
            intro j
            by_cases hjk : j = k
            · subst j
              simpa using (differentiable_id : Differentiable ℂ (fun ζ : ℂ => ζ))
            · simpa [Function.update_of_ne hjk] using
                (differentiable_const (c := B j) : Differentiable ℂ (fun _ : ℂ => B j))
          exact hG.comp hupd
        have hcauchy := hparam f hf (a k) (z k) (r k) (hr k) (hz k)
        have hgamma_ne : ∀ t : ℝ,
            (a k + (r k : ℂ) * Complex.exp (Complex.I * (t : ℂ))) - z k ≠ 0 := by
          intro t hzero
          have hnorm : ‖(a k + (r k : ℂ) * Complex.exp (Complex.I * (t : ℂ))) - a k‖ = r k := by
            rw [show (a k + (r k : ℂ) * Complex.exp (Complex.I * (t : ℂ))) - a k
                = (r k : ℂ) * Complex.exp (Complex.I * (t : ℂ)) by ring]
            have hexpnorm : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
              rw [show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring]
              exact Complex.norm_exp_ofReal_mul_I t
            simp [Complex.norm_mul, Complex.norm_real, abs_of_pos (hr k), hexpnorm]
          have hγeq : a k + (r k : ℂ) * Complex.exp (Complex.I * (t : ℂ)) = z k :=
            sub_eq_zero.mp hzero
          have : ‖z k - a k‖ = r k := by
            rw [← hγeq]
            exact hnorm
          exact (ne_of_lt (hz k)) this
        have hD_ne : D ≠ 0 := by
          dsimp [D]
          apply Finset.prod_ne_zero_iff.mpr
          intro j hj
          rw [Finset.mem_erase] at hj
          by_cases hjl : j ∈ L
          · simp [hjl]
          · simp [hjl]
            exact hw j (by simp [hjl, hj.1])
        have hIH_apply : ∀ t : ℝ,
            (L.foldl step F0)
                (Function.update w k
                  (a k + (r k : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) =
              P ^ L.length *
                  f (a k + (r k : ℂ) * Complex.exp (Complex.I * (t : ℂ))) /
                (((a k + (r k : ℂ) * Complex.exp (Complex.I * (t : ℂ))) - z k) * D) := by
          intro t
          let γ : ℂ := a k + (r k : ℂ) * Complex.exp (Complex.I * (t : ℂ))
          have hcond : ∀ j, j ∉ L → (Function.update w k γ) j - z j ≠ 0 := by
            intro j hj
            by_cases hjk : j = k
            · subst j
              simpa [γ] using hgamma_ne t
            · rw [Function.update_of_ne hjk]
              exact hw j (by simp [hj, hjk])
          have hI := ih hLNod (Function.update w k γ) hcond
          have hfun : (fun j => if j ∈ L then z j else (Function.update w k γ) j)
              = Function.update B k γ := by
            funext j
            by_cases hjk : j = k
            · subst j
              simp [hknot]
            · simp [B, Function.update_of_ne hjk]
          have hprod :
              (∏ j : Fin d,
                  if j ∈ L then (1 : ℂ) else ((Function.update w k γ) j - z j))
                = (γ - z k) * D := by
            rw [← Finset.mul_prod_erase Finset.univ
              (fun j : Fin d =>
                if j ∈ L then (1 : ℂ) else ((Function.update w k γ) j - z j))
              (Finset.mem_univ k)]
            have hkfac :
                (if k ∈ L then (1 : ℂ) else ((Function.update w k γ) k - z k)) = γ - z k := by
              simp [hknot]
            rw [hkfac]
            dsimp [D]
            congr 1
            apply Finset.prod_congr rfl
            intro j hj
            rw [Finset.mem_erase] at hj
            rw [Function.update_of_ne hj.1]
          rw [hfun, hprod] at hI
          simpa [f, γ] using hI
        have hcongr : ∀ t : ℝ,
            (L.foldl step F0)
                (Function.update w k
                  (a k + (r k : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) *
              (Complex.I * (r k : ℂ) * Complex.exp (Complex.I * (t : ℂ))) =
            (P ^ L.length / D) *
              (f (a k + (r k : ℂ) * Complex.exp (Complex.I * (t : ℂ))) /
                ((a k + (r k : ℂ) * Complex.exp (Complex.I * (t : ℂ))) - z k) *
                (Complex.I * (r k : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) := by
          intro t
          rw [hIH_apply t]
          have hγne := hgamma_ne t
          field_simp [hγne, hD_ne]
        have hrewrite_foldl : (L ++ [k]).foldl step F0 = step (L.foldl step F0) k := by
          simp [List.foldl_append]
        rw [hrewrite_foldl]
        dsimp [step]
        have hfunint : (fun t : ℝ =>
            (L.foldl step F0)
                (Function.update w k
                  (a k + (r k : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) *
              (Complex.I * (r k : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) =
            fun t : ℝ => (P ^ L.length / D) *
              (f (a k + (r k : ℂ) * Complex.exp (Complex.I * (t : ℂ))) /
                ((a k + (r k : ℂ) * Complex.exp (Complex.I * (t : ℂ))) - z k) *
                (Complex.I * (r k : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) := by
          funext t
          exact hcongr t
        rw [hfunint, intervalIntegral.integral_const_mul, hcauchy]
        have hfzk : f (z k) = G (fun j => if j ∈ L ++ [k] then z j else w j) := by
          dsimp [f]
          congr 1
          funext j
          by_cases hjk : j = k
          · subst j
            simp [Function.update, hknot]
          · simp [B, Function.update_of_ne hjk, List.mem_append, hjk]
        have hDtarget :
            (∏ j : Fin d, if j ∈ L ++ [k] then (1 : ℂ) else (w j - z j)) = D := by
          rw [← Finset.mul_prod_erase Finset.univ
            (fun j : Fin d => if j ∈ L ++ [k] then (1 : ℂ) else (w j - z j))
            (Finset.mem_univ k)]
          have hk : k ∈ L ++ [k] := by simp
          simp only [hk, if_true, one_mul]
          dsimp [D]
          apply Finset.prod_congr rfl
          intro j hj
          rw [Finset.mem_erase] at hj
          simp [List.mem_append, hj.1]
        rw [hfzk, hDtarget]
        rw [show (2 * (Real.pi : ℂ) * Complex.I) = P from rfl]
        simp only [List.length_append, List.length_singleton]
        rw [pow_succ]
        field_simp [hD_ne] <;> ring
  have hnod : (List.finRange d).Nodup := List.nodup_finRange d
  have hfold := hmain (List.finRange d) hnod z (by
    intro j hj
    exfalso
    exact hj (by simp))
  have hfold' : ((List.finRange d).foldl step F0) z = P ^ d * G z := by
    simpa [P, hfold] using hfold
  change (P ^ d)⁻¹ * (((List.finRange d).foldl step F0) z) = G z
  have hP : P ≠ 0 := by
    dsimp [P]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  rw [hfold', ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero d hP), one_mul]
  /- @proof-region region.target-node.session.5535e6c9ea7b8218 end -/

end Statlib.Imported

