import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base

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
theorem statopia_math_node_2157481281_dc710255 : ∀ (d J : ℕ),
    (∑v : Fin d → Option (Fin J),∏k : Fin d,(v k).elim (1:ℝ) (fun l=>(2:ℝ)^(l:ℕ)))=((2:ℝ)^J)^d := by
  /- @proof-region region.target-node.session.4177dcf94de4f8c2 begin -/
  classical
  have zero_profile_dyadic_sum : ∀ (J : ℕ),
    1+∑l : Fin J,(2:ℝ)^(l:ℕ)=(2:ℝ)^J := by
    intro J
    induction J with
    | zero=>simp
    | succ J ih=>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last]
      rw [pow_succ]
      linarith
  intro d J
  rw [←Fintype.prod_sum (fun (_k : Fin d) (o : Option (Fin J))=>o.elim (1:ℝ) (fun l=>(2:ℝ)^(l:ℕ)))]
  simp only [Fintype.sum_option,Option.elim_none,Option.elim_some]
  have he := zero_profile_dyadic_sum J
  simpa only [add_comm,he,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using congrArg (fun x : ℝ=>∏_k : Fin d,x) he
  /- @proof-region region.target-node.session.4177dcf94de4f8c2 end -/

end

end Statlib.Imported

