import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.CrossZeroEmbedding
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.InputCrossPort.Node_3599193743_cde832a2_92aa4ca6

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
local notation "CrossNet" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
local notation "crossRho" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct

theorem cross_output_zero_pad (S B:ℕ) (hSB:S ≤ B) (T0:CrossNet)
    (hout0:T0.dim (T0.depth+1)=S) (hw0:∀j,j ≤ T0.depth+1→T0.dim j ≤ B)
    (E:Fin B≃Fin S⊕Fin (B-S)) :
    ∃(T:CrossNet) (hin:T.dim 0=T0.dim 0) (hout:T.dim (T.depth+1)=B),
      T.depth=T0.depth ∧ (∀j,j ≤ T.depth+1→T.dim j ≤ B) ∧
      crossRho T ≤ crossRho T0 ∧
      ∀(x:Fin (T0.dim 0)→ℝ),∀j:Fin B,
        T.eval (fun k=>x (Fin.cast hin k)) (Fin.cast hout.symm j)=
          match E j with
          | Sum.inl i=>T0.eval x (Fin.cast hout0.symm i)
          | Sum.inr _=>0 := by
  classical
  obtain ⟨P,hPd,hPin,hPout,hPw,hPrho,hPeval⟩:=cross_zero_embedding_allreal S B hSB E
  have h12:T0.dim (T0.depth+1)=P.dim 0:=hout0.trans hPin.symm
  obtain ⟨T,hTd,hin,hmid,hout,hTlow,hThigh,hTw,hTrho,hTeval⟩:=
    Statlib.Imported.input_cross_statopia_math_node_3599193743_cde832a2 T0 P h12
  have hr0:0 ≤ crossRho T0:=by
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
    apply Finset.prod_nonneg
    intro j hj
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
    apply Real.sSup_nonneg
    rintro r ⟨I,J,hI,hJ,rfl⟩
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  refine ⟨T,hin,hout.trans hPout,by omega,?_,?_,?_⟩
  · intro j hj
    apply (hTw j hj).trans
    apply max_le
    · exact Finset.sup_le (fun k hk=>hw0 k (by have :=Finset.mem_range.mp hk;omega))
    · exact Finset.sup_le (fun k hk=>hPw k (by have :=Finset.mem_range.mp hk;omega))
  · exact hTrho.trans (by simpa using mul_le_mul_of_nonneg_left hPrho hr0)
  · intro x j
    have he:=hTeval x (Fin.cast hPout.symm j)
    have hp:=hPeval (fun i:Fin S=>T0.eval x (Fin.cast hout0.symm i)) j
    have harg : (fun q:Fin (P.dim 0)=>T0.eval x (Fin.cast h12.symm q))=
        fun q:Fin (P.dim 0)=>T0.eval x (Fin.cast hout0.symm (Fin.cast hPin q)) := by
      funext q
      congr 1
    rw[harg] at he
    simpa only[Fin.cast_cast] using he.trans hp
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.cross_output_zero_pad

