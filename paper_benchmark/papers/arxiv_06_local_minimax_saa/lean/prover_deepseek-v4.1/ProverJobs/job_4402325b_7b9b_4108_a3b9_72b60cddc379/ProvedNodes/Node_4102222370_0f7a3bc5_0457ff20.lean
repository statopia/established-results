import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_164650850_b1eb1a90_3e8f5d71
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_3718592992_67568419_82529959
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_4102786802_edbdfa3c_440507a8
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_697465288_e0b9fb61_c277f31b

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
theorem countable_kernel_fiber_near_min_policies_0f7a3bc5 : ∀ (d : ℕ) (Omega : Set (Vec d))
    (hOmega_compact : IsCompact Omega)
    (hOmega_convex : Convex ℝ Omega)
    (hOmega_zero : (0 : Vec d) ∈ Omega)
    (mu : Vec d)
    (n : ℕ) (hn : 1 ≤ n)
    (M : ℝ) (hM : 0 < M)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_psd : Sigma.PosSemidef),
    ∃ (pis : ℕ → Policy d n Omega),
      (∀ i : ℕ,
        Measurable (fun s : Vec d =>
          ∫ x : Fin n → Vec d,
            (supportFunction Omega (localMean n mu s) -
              eucDot ((pis i).1 x).1 (localMean n mu s))
            ∂(sampleMeasure n (localMean n mu s) Sigma))) ∧
      (∀ t : Vec d, t ∈ localBall M → ∀ eps : ℝ, 0 < eps →
        ∃ i : ℕ, ∀ s : Vec d, s ∈ localBall M →
          (∀ w : Vec d, Sigma.mulVec w = 0 →
            eucDot w (localMean n mu t) = eucDot w (localMean n mu s)) →
          (∫ x : Fin n → Vec d,
            (supportFunction Omega (localMean n mu s) -
              eucDot ((pis i).1 x).1 (localMean n mu s))
            ∂(sampleMeasure n (localMean n mu s) Sigma)) ≤
          sInf { r : ℝ | ∃ pi : Policy d n Omega,
            r = sSup { u : ℝ | ∃ s' : Vec d,
              s' ∈ localBall M ∧
              (∀ w : Vec d, Sigma.mulVec w = 0 →
                eucDot w (localMean n mu t) = eucDot w (localMean n mu s')) ∧
              u = ∫ x : Fin n → Vec d,
                (supportFunction Omega (localMean n mu s') -
                  eucDot (pi.1 x).1 (localMean n mu s'))
                ∂(sampleMeasure n (localMean n mu s') Sigma) } } + eps) := by
  /- @proof-region region.target-node.session.edf1904a5beb8a16 begin -/
  intro d Omega hOmega_compact hOmega_convex hOmega_zero mu n hn M hM Sigma hSigma_symm hSigma_psd
  rcases countable_measurable_policy_l1_approx_67568419 d n Omega hOmega_compact hOmega_zero with
    ⟨pis, hP_one, hP_many⟩
  refine ⟨pis, ?_, ?_⟩
  · intro i
    exact risk_profile_borel_measurable_e0b9fb61 d n hn Omega hOmega_compact hOmega_zero
      mu Sigma hSigma_symm hSigma_psd (pis i)
  · exact fiber_uniform_approximation_from_l1_sequence_b1eb1a90 d Omega hOmega_compact
      hOmega_convex hOmega_zero mu n hn M hM Sigma hSigma_symm hSigma_psd pis hP_one
  /- @proof-region region.target-node.session.edf1904a5beb8a16 end -/

end Statlib.Imported

