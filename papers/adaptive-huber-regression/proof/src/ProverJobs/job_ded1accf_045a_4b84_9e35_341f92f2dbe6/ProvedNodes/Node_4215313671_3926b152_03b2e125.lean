import Lean
import ProverJobs.job_ded1accf_045a_4b84_9e35_341f92f2dbe6.Vocabulary
import ProverJobs.job_ded1accf_045a_4b84_9e35_341f92f2dbe6.Base

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.Deriv.Comp

namespace PaperProofTasks.job_ded1accf_045a_4b84_9e35_341f92f2dbe6
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_ded1accf_045a_4b84_9e35_341f92f2dbe6.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u

set_option autoImplicit false in
theorem statopia_math_node_4215313671_3926b152 : ∀ (d : ℕ) [NeZero d] (loss : (Fin d → ℝ) → ℝ)
    (betaStar beta : Fin d → ℝ) (eta : ℝ)
    (hConvex : ConvexOn ℝ Set.univ loss)
    (hEtaPos : 0 < eta) (hEtaLe : eta ≤ 1)
    (hStar : DifferentiableAt ℝ loss betaStar)
    (hBeta : DifferentiableAt ℝ loss beta)
    (hBetaEta : DifferentiableAt ℝ loss (betaStar + eta • (beta - betaStar))),
    let betaEta : Fin d → ℝ := betaStar + eta • (beta - betaStar)
    
    let D (u v : Fin d → ℝ) : ℝ := loss u - loss v - (fderiv ℝ loss v) (u - v)
    let Dsym (u v : Fin d → ℝ) : ℝ := D u v + D v u
    Dsym betaEta betaStar ≤ eta * Dsym beta betaStar := by
  /- @proof-region region.external.4420241582463481385aac71c6b7514d begin -/
  intro d inst loss betaStar beta eta hConvex hEtaPos hEtaLe hStar hBeta hBetaEta
  let h := beta - betaStar
  let p : ℝ →ᵃ[ℝ] (Fin d → ℝ) :=
    AffineMap.const ℝ ℝ betaStar +ᵥ (LinearMap.id.smulRight h).toAffineMap
  have hp (t : ℝ) : p t = betaStar + t • h := rfl
  have hpEta : p eta = betaStar + eta • (beta - betaStar) := hp eta
  have hpOne : p 1 = beta := by
    rw [hp, one_smul]
    dsimp [h]
    abel
  have hc : ConvexOn ℝ Set.univ (loss ∘ p) := by
    simpa using ConvexOn.comp_affineMap p hConvex
  have hd (t : ℝ) (ht : DifferentiableAt ℝ loss (p t)) :
      HasDerivAt (loss ∘ p) ((fderiv ℝ loss (p t)) h) t := by
    have hpath : HasDerivAt p h t := by
      simpa only [one_smul] using (((hasDerivAt_id t).smul_const h).const_add betaStar)
    exact ht.hasFDerivAt.comp_hasDerivAt t hpath
  have hdEta := hd eta (by rw [hpEta]; exact hBetaEta)
  have hdOne := hd 1 (by rw [hpOne]; exact hBeta)
  have hm : (fderiv ℝ loss (p eta)) h ≤ (fderiv ℝ loss (p 1)) h := by
    rcases lt_or_eq_of_le hEtaLe with hlt | heq
    · rw [← hdEta.deriv, ← hdOne.deriv]
      exact (hc.deriv_le_slope (Set.mem_univ _) (Set.mem_univ _) hlt hdEta.differentiableAt).trans
        (hc.slope_le_deriv (Set.mem_univ _) (Set.mem_univ _) hlt hdOne.differentiableAt)
    · rw [heq]
  have hexpand (t : ℝ) :
      (loss (p t) - loss betaStar - (fderiv ℝ loss betaStar) (p t - betaStar)) +
      (loss betaStar - loss (p t) - (fderiv ℝ loss (p t)) (betaStar - p t)) =
      t * ((fderiv ℝ loss (p t)) h - (fderiv ℝ loss betaStar) h) := by
    have hsub : p t - betaStar = t • h := by rw [hp, add_sub_cancel_left]
    have hrev : betaStar - p t = -(t • h) := by rw [← neg_sub, hsub]
    rw [hsub, hrev, map_neg, map_smul, map_smul]
    change _ - t * _ + (_ - -(t * _)) = _
    ring
  dsimp only
  rw [← hpEta, ← hpOne, hexpand, hexpand, one_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hm _) hEtaPos.le
  /- @proof-region region.external.4420241582463481385aac71c6b7514d end -/

end Statlib.Imported

