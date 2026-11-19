import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_c23e38b59a9142ed90d0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.InputCrossPort.Node_154337137_0d6ae6e6_db7eaefe
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.InputCrossPort.Node_3599193743_cde832a2_92aa4ca6

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
local notation "CrossNet" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
local notation "crossRho" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
local notation "crossFactor" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
local notation "crossSubNorm" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm

theorem cross_zero_embedding_allreal (m W:ℕ) (hm:m  ≤  W) (E:Fin W≃Fin m⊕Fin (W-m)) :
    ∃ (P:CrossNet) (hdep:P.depth=0) (hin:P.dim 0=m) (hout:P.dim (P.depth+1)=W),
      (∀j,j ≤ P.depth+1→P.dim j ≤ W) ∧ crossRho P ≤ 1 ∧
      ∀(x:Fin m→ℝ),∀j:Fin W,
        P.eval (fun k=>x (Fin.cast hin k)) (Fin.cast hout.symm j)=
          match E j with | Sum.inl i=>x i | Sum.inr _=>0 := by
  classical
  let M:Matrix (Fin W) (Fin m) ℝ:=fun j i=>if E j=Sum.inl i then 1 else 0
  let P:CrossNet:=
    {depth:=0
     dim:=fun j=>match j with | 0=>m | _=>W
     weight:=fun j=>match j with | 0=>M | _=>0
     bias:=fun _=>0}
  refine ⟨P,rfl,rfl,rfl,?_,?_,?_⟩
  · intro j hj
    cases j with
    | zero=>exact hm
    | succ j=>exact le_rfl
  · have h01:∀i j,M i j=0 ∨ M i j=1:=by intro i j;by_cases h:E i=Sum.inl j <;> simp[M,h]
    have hr:∀i,∀j j',M i j≠0→M i j'≠0→j=j' := by
      intro i j j' hj hj'
      have h1:E i=Sum.inl j:=by by_contra h;exact hj (by simp[M,h])
      have h2:E i=Sum.inl j':=by by_contra h;exact hj' (by simp[M,h])
      exact Sum.inl.inj (h1.symm.trans h2)
    have hc:∀j,∀i i',M i j≠0→M i' j≠0→i=i' := by
      intro j i i' hi hi'
      apply E.injective
      have h1:E i=Sum.inl j:=by by_contra h;exact hi (by simp[M,h])
      have h2:E i'=Sum.inl j:=by by_contra h;exact hi' (by simp[M,h])
      exact h1.trans h2.symm
    have hb:∀I J,crossSubNorm M I J ≤ 1:=fun I J=>
      Statlib.Imported.input_cross_statopia_math_node_154337137_0d6ae6e6 W m M h01 hr hc I J
    have hprod:crossRho P=crossFactor P 0:=by
      simp[PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct,P]
    rw[hprod]
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
    apply Real.sSup_le _ (by norm_num)
    rintro r ⟨I,J,hI,hJ,rfl⟩
    exact hb I J
  · intro x j
    simp only[PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.eval,
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux,P,M]
    simp
    cases h:E j with
    | inl i=>simp[h]
    | inr t=>simp[h]

end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.cross_zero_embedding_allreal

