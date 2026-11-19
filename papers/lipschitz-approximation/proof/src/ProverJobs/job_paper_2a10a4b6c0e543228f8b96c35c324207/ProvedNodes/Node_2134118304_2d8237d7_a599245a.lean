import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_92df20b4f917458da66b
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_973268f8a33841f6bb4e

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207



open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_2134118304_2d8237d7 : ∀ (l : ℕ) (c : Fin (2^l) → ℝ) (x : ℝ),
    let ell : Fin 2 → ℕ := ![l,0]
    (∑ a : ((k : Fin 2) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),
      (((2:ℝ)^2 / ∏ k, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k) * c (a 0)) *
        ∏ k : Fin 2, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell k (a k) (![x,1/2] k)) =
    ∑ a : Fin (2^l), ((2:ℝ) / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell 0) * c a * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell 0 a x := by
  /- @proof-region region.target-node.session.0e83ed73b84b4447 begin -/
  have zero_phantom_tensor_identity : ∀ (l : ℕ) (c : Fin (2^l) → ℝ) (x : ℝ),
    let ell : Fin 2 → ℕ := ![l,0]
    (∑ a : ((k : Fin 2) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),
      (((2:ℝ)^2 / ∏ k, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k) * c (a 0)) *
        ∏ k : Fin 2, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell k (a k) (![x,1/2] k)) =
    ∑ a : Fin (2^l), ((2:ℝ) / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell 0) * c a * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell 0 a x := by
    intro l c x
    classical
    dsimp only
    let ell : Fin 2 → ℕ := ![l,0]
    let e := piFinTwoEquiv (fun k : Fin 2 => Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k))
    have hsum :
        (∑ a : ((k : Fin 2) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),
          (((2:ℝ)^2 / ∏ k, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k) * c (a 0)) *
            ∏ k : Fin 2, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell k (a k) (![x,1/2] k)) =
        ∑ p : Fin (2^l) × Fin 1,
          (((2:ℝ)^2 / ∏ k, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k) * c ((e.symm p) 0)) *
            ∏ k : Fin 2, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell k ((e.symm p) k) (![x,1/2] k) := by
      exact (e.symm.sum_comp _).symm
    rw [hsum]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a ha
    simp only [Fin.sum_univ_one, Fin.prod_univ_two]
    have hreal : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell 1 = 1 := by norm_num [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK,ell]
    have htent : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell 1 ((e.symm (a,(0:Fin 1))) 1) (1/2) = 1/2 := by
      norm_num [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK,ell,e,piFinTwoEquiv]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
    change ((2:ℝ)^2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell 1) * c a) *
        (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell 0 a x * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell 1 ((e.symm (a,(0:Fin 1))) 1) (1/2)) = _
    rw [hreal,htent]
    ring
  exact zero_phantom_tensor_identity
  /- @proof-region region.target-node.session.0e83ed73b84b4447 end -/

end

end Statlib.Imported

