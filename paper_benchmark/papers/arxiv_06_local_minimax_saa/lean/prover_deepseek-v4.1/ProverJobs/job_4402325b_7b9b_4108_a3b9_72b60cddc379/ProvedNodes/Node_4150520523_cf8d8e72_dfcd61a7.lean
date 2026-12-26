import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_2234784410_2ad70e0a_e40d12fa
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_2976794866_a78b0648_64e32a22
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_3184835802_d680e0e9_3f58cdb0
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_4102786802_edbdfa3c_440507a8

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
theorem local_minimax_singular_psd_fiber_case_cf8d8e72 : ∀ (d : ℕ) (Omega : Set (Vec d))
    (hOmega_compact : IsCompact Omega)
    (hOmega_convex : Convex ℝ Omega)
    (hOmega_zero : (0 : Vec d) ∈ Omega)
    (mu : Vec d)
    (n : ℕ) (hn : 1 ≤ n)
    (M : ℝ) (hM : 0 < M)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_sym : Sigma.transpose = Sigma)
    (hSigma_psd : Sigma.PosSemidef)
    (hSigma_sing : ¬ Matrix.PosDef Sigma),
    R n M Sigma mu Omega ≤
      sSup { r : ℝ | ∃ tau : Measure (Vec d), Prior M tau ∧
        r = sInf { s : ℝ | ∃ pi : Policy d n Omega,
          s = ∫ t : Vec d,
            (∫ x : Fin n → Vec d,
              (supportFunction Omega (localMean n mu t) -
                eucDot (pi.1 x).1 (localMean n mu t))
              ∂(sampleMeasure n (localMean n mu t) Sigma)) ∂tau } } := by
  /- @proof-region region.target-node.session.67b25c3513eadf6d begin -/
  intro d Omega hOmega_compact hOmega_convex hOmega_zero mu n hn M hM Sigma
    hSigma_sym hSigma_psd hSigma_sing
  exact le_trans
    (singular_psd_global_policy_pasting_2ad70e0a d Omega hOmega_compact
      hOmega_convex hOmega_zero mu n hn M hM Sigma hSigma_sym hSigma_psd)
    (singular_psd_fiber_prior_extension_a78b0648 d Omega hOmega_compact
      hOmega_convex hOmega_zero mu n hn M hM Sigma hSigma_sym hSigma_psd)
  /- @proof-region region.target-node.session.67b25c3513eadf6d end -/

end Statlib.Imported

