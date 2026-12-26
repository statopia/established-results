import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_2199592628_2cf2236f_05748449
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_2381074905_3e816161_3288bc92
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_3242490913_e38292b1_8f461785

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem bayes_risk_lower_bound_bd1ecdca : ∀ (d : ℕ) (H Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hH_symm : H.transpose = H)
    (hH_psd : Matrix.PosSemidef H)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_pd : Matrix.PosDef Sigma)
    (c : ℝ) (hc : c < Matrix.trace (Sigma * H)),
    ∀ᶠ M : ℝ in atTop, c ≤ BayesRisk M Sigma H := by
  /- @proof-region region.target-node.session.2c2b035b7d828ea1 begin -/
  intro d H Sigma hH_symm hH_psd hSigma_symm hSigma_pd c hc
  let L : ℝ := Matrix.trace (Sigma * H)
  have hL0 : 0 ≤ L := by
    have hspd : Sigma.PosSemidef := hSigma_pd.posSemidef
    have hnonneg : 0 ≤ Sigma := (Matrix.nonneg_iff_posSemidef).mpr hspd
    obtain ⟨B, hBself, hBB⟩ :=
      (CStarAlgebra.nonneg_iff_exists_isSelfAdjoint_and_eq_mul_self.mp hnonneg)
    have hBsymm : B.conjTranspose = B := by
      simpa [IsSelfAdjoint] using hBself
    have hcong : (B.conjTranspose * H * B).PosSemidef :=
      Matrix.PosSemidef.conjTranspose_mul_mul_same hH_psd B
    have htrace : (B.conjTranspose * H * B).trace = (Sigma * H).trace := by
      rw [hBsymm, Matrix.trace_mul_cycle, ← hBB]
    calc
      0 ≤ (B.conjTranspose * H * B).trace := hcong.trace_nonneg
      _ = (Sigma * H).trace := htrace
      _ = L := rfl
  have hLcpos : 0 < L - c := by
    linarith
  let t : ℝ := max 1 ((L + c) / (L - c))
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htge : (L + c) / (L - c) ≤ t := le_max_right _ _
  have hmul : L + c ≤ t * (L - c) := by
    have h := mul_le_mul_of_nonneg_right htge (le_of_lt hLcpos)
    rw [div_mul_cancel₀ _ (ne_of_gt hLcpos)] at h
    exact h
  have htwo : L + c ≤ 2 * (t / (1 + t) * L) := by
    have hden : 0 < 1 + t := by linarith
    field_simp [ne_of_gt hden]
    nlinarith
  let tau : ℝ := Real.sqrt t
  have htau : 0 < tau := Real.sqrt_pos.mpr htpos
  have htau_sq : tau ^ 2 = t := by
    dsimp [tau]
    rw [Real.sq_sqrt (le_of_lt htpos)]
  have hqL : (L + c) / 2 ≤ (tau ^ 2 / (1 + tau ^ 2)) * L := by
    rw [htau_sq]
    linarith
  let eps : ℝ := (L - c) / 2
  have heps : 0 < eps := by
    dsimp [eps]
    linarith
  have hbound := fixed_tau_bayes_risk_lower_bound_3e816161
    d H Sigma hH_symm hH_psd hSigma_symm hSigma_pd tau eps htau heps
  refine hbound.mono ?_
  intro M hM
  dsimp [eps] at hM
  dsimp [L]
  linarith
  /- @proof-region region.target-node.session.2c2b035b7d828ea1 end -/

end Statlib.Imported

