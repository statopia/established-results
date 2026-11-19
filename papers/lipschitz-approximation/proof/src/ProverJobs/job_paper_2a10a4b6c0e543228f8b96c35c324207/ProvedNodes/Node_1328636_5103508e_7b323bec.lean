import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_918316665_a0e3b392_8753903d
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_92df20b4f917458da66b
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_973268f8a33841f6bb4e

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207




open scoped BigOperators
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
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
theorem statopia_math_node_1328636_5103508e : ∀ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN),
    ∃ Theta : SSNP.Representation T.depth T.dim,
      (∀ x : Fin (T.dim 0) → ℝ, SSNP.netFun Theta x = T.eval x) ∧
      SSNP.rho Theta = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ∧
      ∀ B : ℕ, (∀ j, j≤T.depth+1 → T.dim j≤B) → SSNP.width T.depth T.dim≤B := by
  /- @proof-region region.target-node.session.5161418693594d71 begin -/
  have native_cross_statopia_math_node_3274047771_a3b24dd4 : ∀ (m n m' n' : Type) [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype m'] [Fintype n'] [DecidableEq n']
    (e : m ≃ m') (e' : n ≃ n') (A : Matrix m n ℝ),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : m') (j : n') => A (e.symm i) (e'.symm j)) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A := by
    exact statopia_math_node_918316665_a0e3b392.1
  have zero_cross_ssnp_transport : ∀ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN),
    ∃ Theta : SSNP.Representation T.depth T.dim,
      (∀ x : Fin (T.dim 0) → ℝ, SSNP.netFun Theta x = T.eval x) ∧
      SSNP.rho Theta = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ∧
      ∀ B : ℕ, (∀ j, j≤T.depth+1 → T.dim j≤B) → SSNP.width T.depth T.dim≤B := by
    intro T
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
      have h := native_cross_statopia_math_node_3274047771_a3b24dd4 (↥I) (↥J)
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
    exact ⟨toRepr T,hEval T,hRho T,hWidth T⟩
  exact zero_cross_ssnp_transport
  /- @proof-region region.target-node.session.5161418693594d71 end -/

end

end Statlib.Imported

