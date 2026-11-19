import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_c23e38b59a9142ed90d0

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported (Dscan levK coordTail)

theorem scanner_depth_product_bound (n:ℕ) (ell:Fin n→ℕ) :
    Dscan n ell ≤ (2*n+6)*∏i:Fin n,levK ell i := by
  classical
  have hk:∀i:Fin n,1 ≤ levK ell i:=by intro i;unfold levK;exact Nat.one_le_pow _ _ (by norm_num)
  have hi:∀i:Fin n,levK ell i ≤ ∏j:Fin n,levK ell j:=by
    intro i
    exact Finset.single_le_prod' (fun j _=>hk j) (Finset.mem_univ i)
  have hc:(coordTail n).card ≤ n:=by
    have hh:=Finset.card_le_card (Finset.subset_univ (coordTail n))
    simpa only[Finset.card_univ,Fintype.card_fin] using hh
  have hs:∑i∈coordTail n,levK ell i ≤ n*∏j:Fin n,levK ell j:=by
    calc
      _ ≤ ∑i∈coordTail n,∏j:Fin n,levK ell j:=Finset.sum_le_sum (fun i _=>hi i)
      _ = (coordTail n).card*(∏j:Fin n,levK ell j):=by simp
      _ ≤ _:=Nat.mul_le_mul_right _ hc
  have hp:(∏i∈coordTail n,levK ell i) ≤ ∏j:Fin n,levK ell j:=
    Finset.prod_le_prod_of_subset_of_one_le' (Finset.subset_univ _) (fun i _ _=>hk i)
  unfold Dscan
  have hsub:(∏i∈coordTail n,levK ell i)-(∏i∈coordTail n,min 2 (levK ell i)) ≤
      ∏i∈coordTail n,levK ell i:=Nat.sub_le _ _
  nlinarith
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.scanner_depth_product_bound

