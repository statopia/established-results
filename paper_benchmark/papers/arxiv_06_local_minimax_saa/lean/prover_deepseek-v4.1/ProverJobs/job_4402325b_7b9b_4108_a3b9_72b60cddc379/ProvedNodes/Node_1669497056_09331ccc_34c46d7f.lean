import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_1249832299_2c5a6f7c_2ba3184e
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_977547901_8f351c6b_cc0496c1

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
theorem gaussian_residual_independent_of_sum_09331ccc : ∀ (d : ℕ) (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_posDef : Matrix.PosDef Sigma)
    (tau : ℝ) (htau : 0 < tau),
    let alpha : ℝ := tau ^ 2 / (1 + tau ^ 2)
    let mu : Measure (Vec d × Vec d) :=
      jointMeasure Sigma
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) ((tau ^ 2) • Sigma))
    let S : Vec d × Vec d → Vec d := fun p => p.1 + p.2
    let R : Vec d × Vec d → Vec d := fun p => p.1 - alpha • (p.1 + p.2)
    Integrable R mu ∧ (∫ p, R p ∂mu = 0) ∧ IndepFun R S mu := by
  /- @proof-region region.target-node.session.7abfab7d4f2df711 begin -/
  intro d Sigma hSigma_symm hSigma_posDef tau htau
  dsimp only
  have hIE := gaussian_residual_integrable_zero_mean_8f351c6b
    d Sigma hSigma_symm hSigma_posDef tau htau
  dsimp only at hIE
  have hInd := gaussian_residual_independent_of_sum_2c5a6f7c
    d Sigma hSigma_symm hSigma_posDef tau htau
  dsimp only at hInd
  refine ⟨?_, ?_, ?_⟩
  · exact hIE.1
  · exact hIE.2
  · simpa [jointMeasure] using hInd
  /- @proof-region region.target-node.session.7abfab7d4f2df711 end -/

end Statlib.Imported

