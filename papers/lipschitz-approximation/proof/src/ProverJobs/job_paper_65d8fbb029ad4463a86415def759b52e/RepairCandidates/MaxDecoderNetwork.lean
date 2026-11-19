import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.MaxPreprocessingNative
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.InputCrossPort.Node_3599193743_cde832a2_92aa4ca6

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
local notation "CrossNet" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
local notation "crossRho" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
set_option maxHeartbeats 1000000

theorem max_decoder_network (W q B:ℕ) (p:Fin q→Fin W) (a:Fin q→ℝ)
    (S:CrossNet) (houtS:S.dim (S.depth+1)=W) (hwS:∀j,j ≤ S.depth+1→S.dim j ≤ B) :
    ∃(T:CrossNet) (hin:T.dim 0=S.dim 0) (hout:T.dim (T.depth+1)=W+2*q)
      (E:Fin (W+2*q)≃Fin W⊕(Fin q⊕Fin q)),
      T.depth=S.depth+1 ∧ (∀j,j ≤ T.depth+1→T.dim j ≤ max B (W+2*q)) ∧
      crossRho T ≤ crossRho S*((W+2*q:ℕ):ℝ)^2 ∧
      ∀x:Fin (S.dim 0)→ℝ,
        (∀j:Fin W,0 ≤ S.eval x (Fin.cast houtS.symm j))→∀i:Fin (W+2*q),
          T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm i)=
            match E i with
            | Sum.inl j=>S.eval x (Fin.cast houtS.symm j)
            | Sum.inr (Sum.inl k)=>a k-S.eval x (Fin.cast houtS.symm (p k))
            | Sum.inr (Sum.inr k)=>max (a k-S.eval x (Fin.cast houtS.symm (p k))) (S.eval x (Fin.cast houtS.symm (p k))) := by
  classical
  obtain ⟨R,hRd,hRin,hRout,E,hRw,hRr,hRe⟩:=native_max_preprocessing W q p a
  have hSR:S.dim (S.depth+1)=R.dim 0:=houtS.trans hRin.symm
  obtain ⟨T,hTd,hTin,hTmid,hTout,hTlo,hThi,hTw,hTr,hTe⟩:=
    Statlib.Imported.input_cross_statopia_math_node_3599193743_cde832a2 S R hSR
  have hSr:0 ≤ crossRho S:=by
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
    apply Finset.prod_nonneg
    intro j hj
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
    apply Real.sSup_nonneg
    rintro a ⟨I,J,hI,hJ,rfl⟩
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  refine ⟨T,hTin,hTout.trans hRout,E,by omega,?_,hTr.trans (mul_le_mul_of_nonneg_left hRr hSr),?_⟩
  · intro j hj
    apply (hTw j hj).trans
    exact max_le_max
      (Finset.sup_le (fun t ht=>hwS t (by have :=Finset.mem_range.mp ht;omega)))
      (Finset.sup_le (fun t ht=>hRw t (by have :=Finset.mem_range.mp ht;omega)))
  · intro x hx i
    have he:=hTe x (Fin.cast hRout.symm i)
    have hr:=hRe (fun t:Fin W=>S.eval x (Fin.cast houtS.symm t)) hx i
    have harg:(fun t:Fin (R.dim 0)=>S.eval x (Fin.cast hSR.symm t))=
        fun t:Fin (R.dim 0)=>S.eval x (Fin.cast houtS.symm (Fin.cast hRin t)):=by funext t;congr 1
    rw[harg] at he
    simpa only[Fin.cast_cast] using he.trans hr
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.max_decoder_network

