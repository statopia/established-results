import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.PairSumNorm
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SafeScannerPort.CrossBundles.CrossBundle0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SafeScannerPort.CrossBundles.CrossBundle2

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
local notation "CrossNet" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
local notation "crossRho" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
local notation "crossNorm" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm
set_option maxHeartbeats 1000000

theorem pair_sum_network (A I J:Type) [Fintype A] [Fintype I] [Fintype J]
    [DecidableEq A] [DecidableEq I] [DecidableEq J]
    (W Q B:ℕ) (hQ:Q ≤ B) (S:CrossNet) (houtS:S.dim (S.depth+1)=W)
    (hwS:∀j,j ≤ S.depth+1→S.dim j ≤ B)
    (Ein:Fin W≃A⊕((I×Fin 2)⊕J)) (Eout:Fin Q≃A⊕I) :
    ∃(T:CrossNet) (hin:T.dim 0=S.dim 0) (hout:T.dim (T.depth+1)=Q),
      T.depth=S.depth ∧ (∀j,j ≤ T.depth+1→T.dim j ≤ B) ∧
      crossRho T ≤ crossRho S*Real.sqrt 2 ∧
      ∀(x:Fin (S.dim 0)→ℝ),∀q:Fin Q,
        T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm q)=
          match Eout q with
          | Sum.inl a=>S.eval x (Fin.cast houtS.symm (Ein.symm (Sum.inl a)))
          | Sum.inr i=>S.eval x (Fin.cast houtS.symm (Ein.symm (Sum.inr (Sum.inl (i,0)))))+
            S.eval x (Fin.cast houtS.symm (Ein.symm (Sum.inr (Sum.inl (i,1))))) := by
  classical
  let Ei:(A⊕((I×Fin 2)⊕J))≃Fin (S.dim (S.depth+1)):=Ein.symm.trans (finCongr houtS.symm)
  let M:Matrix (Fin Q) (Fin (S.dim (S.depth+1))) ℝ:=
    fun r c=>pairSumMatrix (Eout r) (Ei.symm c)
  have hM:crossNorm M ≤ Real.sqrt 2:=by
    have he:=Statlib.Imported.native_cross_bundle_0.1 _ _ _ _ Eout.symm Ei (pairSumMatrix (A:=A) (I:=I) (J:=J))
    have hn:crossNorm (pairSumMatrix (A:=A) (I:=I) (J:=J)) ≤ Real.sqrt 2:=pairSumMatrix_norm
    exact (le_of_eq he).trans hn
  obtain ⟨T,hTd,hin,hmid,hout,hlast,hTe,hTr⟩:=Statlib.Imported.native_cross_bundle_2.2.2.2.2.2.2.1 S Q M 0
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
  refine ⟨T,hin,hout,hTd,?_,hTr.trans (mul_le_mul_of_nonneg_left hM hSr),?_⟩
  · intro j hj
    by_cases hj0:j=0
    · subst j;rw[hin];exact hwS 0 (by omega)
    by_cases hjD:j=T.depth+1
    · rw[hjD,hout];exact hQ
    · rw[hmid j (by omega) (by omega)];exact hwS j (by omega)
  · intro x q
    rw[hTe]
    simp only[Pi.zero_apply,add_zero]
    have he:(∑c:Fin (S.dim (S.depth+1)),M q c*S.eval x c)=
        (pairSumMatrix (A:=A) (I:=I) (J:=J)).mulVec (fun t=>S.eval x (Ei t)) (Eout q):=by
      rw[←Ei.sum_comp]
      simp only[M,Equiv.symm_apply_apply]
      rfl
    rw[he,pairSumMatrix_apply]
    cases hq:Eout q <;> rfl
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.pair_sum_network

