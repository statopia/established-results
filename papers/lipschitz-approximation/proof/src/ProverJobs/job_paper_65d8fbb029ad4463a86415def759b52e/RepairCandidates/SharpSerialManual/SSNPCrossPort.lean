import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_9ca1bdff0467425a8ba0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.InputCrossPort.Node_3274047771_a3b24dd4_d6574bc6

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
namespace Statlib.Imported.SharpSerialManual
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SharpSerialManual then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SharpSerialManual))
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem sharp_cross_ssnp_transport (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) :
    ∃ Theta : SSNP.Representation T.depth T.dim,
      (∀ x : Fin (T.dim 0) → ℝ, SSNP.netFun Theta x = T.eval x) ∧
      SSNP.rho Theta = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ∧
      (∀ B : ℕ, (∀ j, j≤T.depth+1 → T.dim j≤B) → SSNP.width T.depth T.dim≤B) ∧
      (∀j,Theta.W j=T.weight j.val) ∧ (∀j,Theta.b j=T.bias j.val) := by
  let toRepr : (N : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) → SSNP.Representation N.depth N.dim :=
    fun N => ⟨fun j => N.weight j.val,fun j => N.bias j.val⟩
  have hEval : ∀ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (x : Fin (T.dim 0) → ℝ) ,
    SSNP.netFun (toRepr T) x = T.eval x := by
    intro T x
    have aux : ∀ i : Fin (T.depth+2),
        SSNP.netFunAux T.depth T.dim (toRepr T) i x = T.evalAux i.val x := by
      intro i
      refine Fin.induction ?_ ?_ i
      · rfl
      · intro j ih
        funext k
        change ((if j.val+1=T.depth+1 then
          SSNP.affineMap (T.weight j.val) (T.bias j.val)
            (SSNP.netFunAux T.depth T.dim (toRepr T) j.castSucc x)
          else SSNP.reluVec (SSNP.affineMap (T.weight j.val) (T.bias j.val)
            (SSNP.netFunAux T.depth T.dim (toRepr T) j.castSucc x))) k) = _
        rw [ih]
        by_cases hj : j.val = T.depth
        · have hh : j.val+1=T.depth+1 := by omega
          simp [SSNP.affineMap,SSNP.reluVec,SSNP.relu,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux,hh,hj,
            show ¬j.val<T.depth by omega,Matrix.mulVec,dotProduct]
        · have hh : j.val+1≠T.depth+1 := by omega
          have hlt : j.val<T.depth := by have := j.isLt;omega
          simp [SSNP.affineMap,SSNP.reluVec,SSNP.relu,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux,hh,hj,hlt,Matrix.mulVec,dotProduct]
    exact aux (Fin.last (T.depth+1))
  have hRows : ∀ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (j : Fin (T.depth+1))
    (I : Finset (Fin (T.dim (j.val+1)))) ,
    I∈SSNP.Ifam (toRepr T) j.succ ↔ I∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet T (j.val+1) := by
    intro T j I
    classical
    by_cases hj:j.val=T.depth
    · simp [SSNP.Ifam,SSNP.IfamAux,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet,hj]
    · simp [SSNP.Ifam,SSNP.IfamAux,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet,hj,SSNP.Iadmiss,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair,toRepr]
  have hCols : ∀ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (j : Fin (T.depth+1))
    (J : Finset (Fin (T.dim j.val))) ,
    J∈SSNP.Ifam (toRepr T) j.castSucc ↔ J∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet T j.val := by
    intro T j J
    classical
    rcases j with ⟨j,hj⟩
    cases j with
    | zero => simp [SSNP.Ifam,SSNP.IfamAux,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
    | succ j =>
      have hne:j≠T.depth := by omega
      simp [SSNP.Ifam,SSNP.IfamAux,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet,hne,SSNP.Iadmiss,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair,toRepr]
  have hSubnorm : ∀ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (j : Fin (T.depth+1))
    (I : Finset (Fin (T.dim (j.val+1)))) (J : Finset (Fin (T.dim j.val))) ,
    Statlib.HighDim.MatrixAnalysis.opNorm ((T.weight j.val).submatrix
      (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (T.weight j.val) I J := by
    intro T j I J
    classical
    let AA : Matrix I J ℝ := fun i k => T.weight j.val i k
    have h := Statlib.Imported.input_cross_statopia_math_node_3274047771_a3b24dd4 (↥I) (↥J)
      (Fin I.card) (Fin J.card) (I.orderIsoOfFin rfl).toEquiv.symm
      (J.orderIsoOfFin rfl).toEquiv.symm AA
    have hn : Statlib.HighDim.MatrixAnalysis.opNorm ((T.weight j.val).submatrix
        (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm AA := by
      simpa only [AA,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm,Statlib.HighDim.MatrixAnalysis.opNorm,
        Matrix.submatrix_apply,Finset.coe_orderIsoOfFin_apply] using h
    rw [hn,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm]
    split_ifs with hIJ
    · rfl
    · unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm
      rcases not_and_or.mp hIJ with hI|hJ
      · have hz : LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin AA)=0 := by
          ext x i
          exact (hI ⟨i.val,i.property⟩).elim
        rw [hz]
        exact norm_zero
      · have hz : LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin AA)=0 := by
          ext x i
          have hx : x=0 := by
            ext q
            exact (hJ ⟨q.val,q.property⟩).elim
          rw [hx]
          simp
        rw [hz]
        exact norm_zero
  have hLayer : ∀ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (j : Fin (T.depth+1)) ,
    SSNP.ssnp (toRepr T) j = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor T j.val := by
    intro T j
    classical
    unfold SSNP.ssnp PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
    congr 1
    ext v
    constructor
    · rintro ⟨I,hI,J,hJ,hv⟩
      exact ⟨I,J,(hRows T j I).mp hI,(hCols T j J).mp hJ,
        hv.trans (hSubnorm T j I J)⟩
    · rintro ⟨I,J,hI,hJ,hv⟩
      exact ⟨I,(hRows T j I).mpr hI,J,(hCols T j J).mpr hJ,
        hv.trans (hSubnorm T j I J).symm⟩
  have hRho : ∀ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) ,
    SSNP.rho (toRepr T) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T := by
    intro T
    unfold SSNP.rho PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
    simp_rw [hLayer]
    exact Fin.prod_univ_eq_prod_range _ _
  have hWidth : ∀ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (B : ℕ)
    (hB : ∀ j,j≤T.depth+1 → T.dim j≤B) , SSNP.width T.depth T.dim ≤ B := by
    intro T B hB
    unfold SSNP.width
    apply Finset.sup_le
    intro j hj
    exact hB j (by have := Finset.mem_range.mp hj; omega)
  exact ⟨toRepr T,hEval T,hRho T,hWidth T,fun _=>rfl,fun _=>rfl⟩

theorem sharp_ssnp_cross_transport {D : ℕ} {p : ℕ→ℕ} (T : SSNP.Representation D p) :
    ∃ (N : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
      (hd : N.depth=D) (hin : N.dim 0=p 0) (hout : N.dim (N.depth+1)=p (D+1)),
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct N=SSNP.rho T ∧
      (∀B : ℕ,SSNP.width D p≤B → ∀j,j≤N.depth+1 → N.dim j≤B) ∧
      ∀(x : Fin (p 0)→ℝ)(k : Fin (p (D+1))),
        N.eval (fun j=>x (Fin.cast hin j)) (Fin.cast hout.symm k)=SSNP.netFun T x k := by
  classical
  let N : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN :=
    {depth:=D,dim:=p,weight:=fun j=>if hj:j<D+1 then T.W ⟨j,hj⟩ else 0,
      bias:=fun j=>if hj:j<D+1 then T.b ⟨j,hj⟩ else 0}
  obtain ⟨U,hEval,hRho,hWidth,hW,hb⟩ := sharp_cross_ssnp_transport N
  have hUw : U.W=T.W := by
    funext j i k
    have he := congrFun (congrFun (hW j) i) k
    simpa only [N,dif_pos j.isLt] using he
  have hUb : U.b=T.b := by
    funext j i
    have he := congrFun (hb j) i
    simpa only [N,dif_pos j.isLt] using he
  have hU : U=T := by
    cases U
    cases T
    congr 1

  refine ⟨N,rfl,rfl,rfl,?_,?_,?_⟩
  · simpa only [hU] using hRho.symm
  · intro B hB j hj
    exact (Finset.le_sup (f:=p) (Finset.mem_range.mpr (by change j<D+2;change j≤D+1 at hj;omega))).trans hB
  · intro x k
    have he := congrFun (hEval x) k
    simpa only [hU] using he.symm
end
end Statlib.Imported.SharpSerialManual

