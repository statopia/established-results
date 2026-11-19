import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_c23e38b59a9142ed90d0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SafeScannerPort.Generic.GenericReadoutApproximation
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SelectorNormBound
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.ReadoutNormBound

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
local notation "CrossNet" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
local notation "crossRho" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
local notation "crossMatNorm" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm
local notation "md" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md
local notation "Dd" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd
set_option maxHeartbeats 1000000

theorem state_factor_network
    (d k q B M:ℕ) (hk:2 ≤ k) (hM:1 ≤ M)
    (Sig:Type) [Fintype Sig] [DecidableEq Sig] (hSig:1 ≤ Fintype.card Sig)
    (S:CrossNet) (hinS:S.dim 0=d) (hwS:∀j,j ≤ S.depth+1→S.dim j ≤ B)
    (Omega:Set ((Fin d→ℝ))) (A C:ℝ) (hA:0 < A) (hC:0 ≤ C)
    (F:Sig→Fin k→(Fin d→ℝ)→ℝ) (w:Sig→ℝ)
    (hw:∀i,|w i| ≤ A*(1/2:ℝ)^q)
    (hRep:∀i j,∃(col:Fin (S.dim (S.depth+1))) (a b:ℝ),
      |a| ≤ 2*C/A ∧ ∀x∈Omega,F i j x=a*S.eval (fun t=>x (Fin.cast hinS t)) col+b)
    (hRange:∀i j,∀x∈Omega,F i j x∈Set.Icc (0:ℝ) 1) :
    ∃(T:CrossNet) (hin:T.dim 0=d) (hout:T.dim (T.depth+1)=1),
      T.depth=S.depth+md k*Dd k M ∧
      (∀j,j ≤ T.depth+1→T.dim j ≤ max B ((Fintype.card Sig)*(10*k))) ∧
      crossRho T ≤ crossRho S*
        (Real.sqrt ((Fintype.card Sig)*k:ℕ)*(2*C/A))*
        (6*Real.sqrt (2*Real.exp 1))^(md k)*
        (Real.sqrt (Fintype.card Sig)*(A*(1/2:ℝ)^q)) ∧
      ∀x∈Omega,
        |T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm 0)-
          ∑i:Sig,w i*∏j:Fin k,F i j x| ≤
          ((Fintype.card Sig:ℝ)*(A*(1/2:ℝ)^q))*
            (9*((2.1:ℝ)^(md k)-1)*(2:ℝ)^(-(2*(M:ℤ)))) := by
  classical
  have hPowerOne : (1:ℝ) ≤ (2.1:ℝ)^(md k) := one_le_pow₀ (by norm_num)
  choose col a b hab heval using hRep
  let E:Sig≃Fin (Fintype.card Sig):=Fintype.equivFin Sig
  let row:Fin ((Fintype.card Sig)*k)→Sig×Fin k:=
    fun t=>(E.symm (finProdFinEquiv.symm t).1,(finProdFinEquiv.symm t).2)
  let Nmat:Matrix (Fin ((Fintype.card Sig)*k)) (Fin (S.dim (S.depth+1))) ℝ:=
    fun t c=>if c=col (row t).1 (row t).2 then a (row t).1 (row t).2 else 0
  let bias:Fin ((Fintype.card Sig)*k)→ℝ:=fun t=>b (row t).1 (row t).2
  let ar:Fin (Fintype.card Sig)→ℝ:=fun t=>w (E.symm t)
  have hCN:0 ≤ 2*C/A:=by positivity
  have hN:crossMatNorm Nmat ≤ Real.sqrt ((Fintype.card Sig)*k:ℕ)*(2*C/A):=by
    simpa only[Fintype.card_fin] using selector_matrix_norm (fun t=>col (row t).1 (row t).2)
      (fun t=>a (row t).1 (row t).2) (2*C/A) hCN (fun t=>hab _ _)
  have hR:crossMatNorm (fun (_:Fin 1) t=>ar t) ≤ Real.sqrt (Fintype.card Sig)*(A*(1/2:ℝ)^q):=by
    simpa only[Fintype.card_fin] using readout_matrix_norm ar _ (by positivity) (fun t=>hw _)
  obtain ⟨T,hin,hout,hdepth,hwidth,hrho,herr⟩:=Statlib.Imported.zero_generic_product_readout
    d k (Fintype.card Sig) B M hk hSig hM S hinS hwS Nmat bias ar
  have hRhoS:0 ≤ crossRho S:=by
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
  refine ⟨T,hin,hout,hdepth,hwidth,?_,?_⟩
  · exact hrho.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hRhoS) (by positivity)) hR
      (norm_nonneg _) (by positivity))
  · intro x hx
    let z:Fin ((Fintype.card Sig)*k)→ℝ:=fun t=>
      (∑c,Nmat t c*S.eval (fun j=>x (Fin.cast hinS j)) c)+bias t
    have hz:∀t,z t=F (row t).1 (row t).2 x:=by
      intro t
      dsimp[z,Nmat,bias]
      simp only[ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      exact (heval _ _ x hx).symm
    have hzc:∀t,z t∈Set.Icc (0:ℝ) 1:=by intro t;rw[hz];exact hRange _ _ x hx
    have he:=herr x hzc
    have hsum:(∑cop:Fin (Fintype.card Sig),ar cop*∏j:Fin k,z (finProdFinEquiv (cop,j)))=
        ∑i:Sig,w i*∏j:Fin k,F i j x := by
      rw[←E.sum_comp (fun cop=>ar cop*∏j:Fin k,z (finProdFinEquiv (cop,j)))]
      apply Finset.sum_congr rfl
      intro i hi
      dsimp[ar]
      simp only[Equiv.symm_apply_apply]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      rw[hz]
      simp[row]
    rw[hsum] at he
    apply he.trans
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hPowerOne)) (by positivity))
    calc
      (∑cop:Fin (Fintype.card Sig),|ar cop|) ≤ ∑_cop:Fin (Fintype.card Sig),A*(1/2:ℝ)^q:=
        Finset.sum_le_sum (fun cop _=>hw _)
      _=_:=by simp
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.state_factor_network

