import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OuterAssemblyManual.FiniteDepthCoefficient
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_c23e38b59a9142ed90d0

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

theorem source_product_depth_uniform (d : ℕ) : ∃A : ℕ,1 ≤ A ∧
    ∀r ≤ d,∀J M,
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r)*
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd (d+r) (M+d*J+10*d+10)
        ≤ A*(M+d*J+10*d+11) := by
  obtain ⟨A,hA,hbound⟩ := source_finite_depth_coefficient d
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md
    (fun k=>(Int.ceil (Real.logb 2 (90*((2.1:ℝ)^PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k-1)))).toNat)
  refine ⟨A,hA,?_⟩
  intro r hr J M
  simpa only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd,
    show M+d*J+10*d+10+1=M+d*J+10*d+11 by omega] using
    hbound (d+r) (by omega) (M+d*J+10*d+10)
#print axioms source_product_depth_uniform
end
end Statlib.Imported

