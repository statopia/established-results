import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_1281232987_2ba9987e_ae62994e
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_1666502863_e0c1be67_10ce06c6
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_4150520523_cf8d8e72_dfcd61a7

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
theorem local_minimax_convex_duality_77119014 : ∀ (d : ℕ) (Omega : Set (Vec d))
    (hOmega_compact : IsCompact Omega)
    (hOmega_convex : Convex ℝ Omega)
    (hOmega_zero : (0 : Vec d) ∈ Omega)
    (mu : Vec d)
    (n : ℕ) (hn : 1 ≤ n)
    (M : ℝ) (hM : 0 < M)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma : Sigma.transpose = Sigma),
    R n M Sigma mu Omega ≤
      sSup { r : ℝ | ∃ tau : Measure (Vec d), Prior M tau ∧
        r = sInf { s : ℝ | ∃ pi : Policy d n Omega,
          s = ∫ t : Vec d,
            (∫ x : Fin n → Vec d,
              (supportFunction Omega (localMean n mu t) -
                eucDot (pi.1 x).1 (localMean n mu t))
                ∂(sampleMeasure n (localMean n mu t) Sigma))
            ∂tau } } := by
  /- @proof-region region.target-node.session.405051fa38930c81 begin -/
  intro d Omega hOmega_compact hOmega_convex hOmega_zero mu n hn M hM Sigma hSigma
  by_cases hpd : Matrix.PosDef Sigma
  · exact local_minimax_posdef_case_e0c1be67 d Omega hOmega_compact hOmega_convex
      hOmega_zero mu n hn M hM Sigma hSigma hpd
  · by_cases hpsd : Sigma.PosSemidef
    · exact local_minimax_singular_psd_fiber_case_cf8d8e72 d Omega hOmega_compact
        hOmega_convex hOmega_zero mu n hn M hM Sigma hSigma hpsd hpd
    · exact (local_minimax_non_psd_zero_measure_case_2ba9987e d Omega hOmega_zero mu n hn
        M hM Sigma hSigma hpsd).2.1
  /- @proof-region region.target-node.session.405051fa38930c81 end -/

end Statlib.Imported

