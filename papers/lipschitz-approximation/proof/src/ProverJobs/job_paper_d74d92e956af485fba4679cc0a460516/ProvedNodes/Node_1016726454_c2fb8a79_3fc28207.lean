import Lean
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.Vocabulary
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.Base
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.ProvedNodes.Node_3435964499_eec568ee_550055dc

namespace PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ReLUNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ReLUNet))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet
open ReLUNet

open scoped BigOperators
namespace Statlib
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
namespace Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ReLUNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ReLUNet))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet

set_option autoImplicit false in
theorem statopia_math_node_1016726454_c2fb8a79 : ∀ (c d1 d0 : ℕ)
    (A : Matrix (Fin d1) (Fin d0) ℝ) (M0 : ℝ) (hM0 : 0 ≤ M0)
    (I : Finset (Fin (c * d1))) (J : Finset (Fin (c * d0)))
    (Ip : Fin c → Finset (Fin d1)) (Jp : Fin c → Finset (Fin d0))
    (hIp : ∀ p : Fin c,
      Ip p = Finset.univ.filter (fun k : Fin d1 => finProdFinEquiv (p, k) ∈ I))
    (hJp : ∀ p : Fin c,
      Jp p = Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (p, k) ∈ J))
    (hblk : ∀ p : Fin c,
      matOpNorm (A.submatrix
        (fun i : {i // i ∈ Ip p} => i.1)
        (fun j : {j // j ∈ Jp p} => j.1)) ≤ M0),
    matOpNorm (Matrix.submatrix
      (fun (i : Fin (c * d1)) (j : Fin (c * d0)) =>
        if ((finProdFinEquiv (m := c) (n := d1)).symm i).1
            = ((finProdFinEquiv (m := c) (n := d0)).symm j).1
        then A ((finProdFinEquiv (m := c) (n := d1)).symm i).2
               ((finProdFinEquiv (m := c) (n := d0)).symm j).2
        else 0)
      (fun i : {i // i ∈ I} => i.1) (fun j : {j // j ∈ J} => j.1)) ≤ M0 := by
  /- @proof-region region.target-node.session.84ba583cfef668b4 begin -/
  intro c d1 d0 A M0 hM0 I J Ip Jp hIp hJp hblk
  refine statopia_math_node_3435964499_eec568ee c d1 d0 A M0 hM0 I J ?_
  intro p
  rw [← hIp p, ← hJp p]
  have hJJ : (Finset.Subtype.fintype (Jp p) : Fintype {j // j ∈ Jp p})
      = (Subtype.fintype (fun j => j ∈ Jp p) : Fintype {j // j ∈ Jp p}) :=
    Subsingleton.elim _ _
  rw [← hJJ]
  exact hblk p
  /- @proof-region region.target-node.session.84ba583cfef668b4 end -/

end Imported
end Statlib

