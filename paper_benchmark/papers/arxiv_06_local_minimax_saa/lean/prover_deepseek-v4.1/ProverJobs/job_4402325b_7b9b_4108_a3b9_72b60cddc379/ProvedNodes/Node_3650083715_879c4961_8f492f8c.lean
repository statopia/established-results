import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_2238313644_12439ba2_ffffd7b5
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_2362287601_e45af45b_7a104dfd
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_4203581840_8b25a7ee_8472bbb5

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
theorem local_minimax_duality_879c4961 : ∀ (d : ℕ) (Omega : Set (Vec d))
    (hOmega_compact : IsCompact Omega)
    (hOmega_convex : Convex ℝ Omega)
    (hOmega_zero : (0 : Vec d) ∈ Omega)
    (wstar : Vec d → Vec d)
    (hwstar_meas : Measurable wstar)
    (hwstar_argmax : ∀ z : Vec d, wstar z ∈ Omega ∧
      ∀ w ∈ Omega, eucDot w z ≤ eucDot (wstar z) z)
    (mu : Vec d)
    (n : ℕ) (hn : 1 ≤ n)
    (M : ℝ) (hM : 0 < M)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma),
    R n M Sigma mu Omega =
      sSup { r : ℝ | ∃ τ : Measure (Vec d), Prior M τ ∧
        r = ∫ p : Vec d × Vec d,
          ((supportFunction Omega (localMean n mu p.1) - supportFunction Omega mu -
              eucDot (wstar mu) ((Real.sqrt (n : ℝ))⁻¹ • p.1)) -
            (supportFunction Omega
                (localMean n mu
                  ((condExp (posteriorSigma d) (jointMeasure Sigma τ)
                    (fun q : Vec d × Vec d => q.1)) p)) -
              supportFunction Omega mu -
              eucDot (wstar mu)
                ((Real.sqrt (n : ℝ))⁻¹ •
                  (condExp (posteriorSigma d) (jointMeasure Sigma τ)
                    (fun q : Vec d × Vec d => q.1)) p))) ∂(jointMeasure Sigma τ) } := by
  /- @proof-region region.target-node.session.bea50f499292a40d begin -/
  intro d Omega hOmega_compact hOmega_convex hOmega_zero wstar hwstar_meas hwstar_argmax
    mu n hn M hM Sigma hSigma_symm
  have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
  have hlm : ∀ t : Vec d, localMean n mu t - mu = (Real.sqrt (n : ℝ))⁻¹ • t := by
    intro t
    simp [localMean]
  have hrev := local_minimax_reverse_duality_12439ba2 d Omega hOmega_compact hOmega_convex
    hOmega_zero wstar hwstar_meas hwstar_argmax mu n hn M hM Sigma hSigma_symm
  have hweakW := local_minimax_weak_duality_8b25a7ee d Omega hOmega_compact hOmega_convex
    hOmega_zero wstar hwstar_meas hwstar_argmax mu n hnpos M hM Sigma hSigma_symm
  refine le_antisymm hrev ?_
  simpa only [hlm] using hweakW
  /- @proof-region region.target-node.session.bea50f499292a40d end -/

end Statlib.Imported

