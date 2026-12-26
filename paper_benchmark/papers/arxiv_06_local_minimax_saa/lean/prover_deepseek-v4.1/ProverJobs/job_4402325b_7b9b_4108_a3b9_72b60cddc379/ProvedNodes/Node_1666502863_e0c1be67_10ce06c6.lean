import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_113049219_0bc54489_a0cbc3d0
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_1361377419_422301cf_7f5e4866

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
theorem local_minimax_posdef_case_e0c1be67 : ∀ (d : ℕ) (Omega : Set (Vec d))
    (hOmega_compact : IsCompact Omega)
    (hOmega_convex : Convex ℝ Omega)
    (hOmega_zero : (0 : Vec d) ∈ Omega)
    (mu : Vec d) (n : ℕ) (hn : 1 ≤ n)
    (M : ℝ) (hM : 0 < M)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_pd : Matrix.PosDef Sigma),
    R n M Sigma mu Omega ≤
      sSup { r : ℝ | ∃ tau : Measure (Vec d), Prior M tau ∧
        r = sInf { v : ℝ | ∃ pol : Policy d n Omega,
          v = ∫ t : Vec d,
            (∫ x : Fin n → Vec d,
              (supportFunction Omega (localMean n mu t) -
                eucDot (pol.1 x).1 (localMean n mu t))
              ∂(sampleMeasure n (localMean n mu t) Sigma))
            ∂tau } } := by
  /- @proof-region region.target-node.session.d28487d94a9155b1 begin -/
  intro d Omega hOmega_compact hOmega_convex hOmega_zero mu n hn M hM Sigma hSigma_symm hSigma_pd
  let q : Policy d n Omega → Vec d → ℝ := fun pi t =>
    ∫ x : Fin n → Vec d,
      (supportFunction Omega (localMean n mu t) -
        eucDot (pi.1 x).1 (localMean n mu t))
      ∂(sampleMeasure n (localMean n mu t) Sigma)
  let B : Measure (Vec d) → ℝ := fun tau =>
    sInf { r : ℝ | ∃ pi : Policy d n Omega, r = ∫ t : Vec d, q pi t ∂tau }
  let S : ℝ := sSup { r : ℝ | ∃ tau : Measure (Vec d), Prior M tau ∧ r = B tau }
  have hS : R n M Sigma mu Omega ≤ S := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hnet := local_minimax_finite_net_bound_0bc54489 d Omega hOmega_compact hOmega_convex
      hOmega_zero mu n hn M hM Sigma hSigma_symm hSigma_pd ε hε
    rcases hnet with ⟨F, hF, hF_sub, hR⟩
    have hfin := local_minimax_finite_support_bound_422301cf d Omega hOmega_compact hOmega_convex
      hOmega_zero mu n hn M hM Sigma hSigma_symm hSigma_pd F hF hF_sub
    have hA : sInf { r : ℝ | ∃ pi : Policy d n Omega,
        r = F.sup' hF (fun t => q pi t) } ≤ S := by
      simpa [S, B, q] using hfin
    have hR' : R n M Sigma mu Omega ≤
        sInf { r : ℝ | ∃ pi : Policy d n Omega,
          r = F.sup' hF (fun t => q pi t) } + ε := by
      simpa [q] using hR
    linarith
  simpa [S, B, q] using hS
  /- @proof-region region.target-node.session.d28487d94a9155b1 end -/

end Statlib.Imported

