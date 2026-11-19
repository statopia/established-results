import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_9ca1bdff0467425a8ba0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_c23e38b59a9142ed90d0

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option autoImplicit false in
theorem inter_one_one_ssnp_cross_transport : ∀ {D : ℕ} {p : ℕ→ℕ} (T : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation D p),
    ∃ (N : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
      (hd : N.depth=D) (hin : N.dim 0=p 0) (hout : N.dim (N.depth+1)=p (D+1)),
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct N=PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho T ∧
      (∀B : ℕ,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.width D p≤B → ∀j,j≤N.depth+1 → N.dim j≤B) ∧
      ∀(x : Fin (p 0)→ℝ)(k : Fin (p (D+1))),
        N.eval (fun j=>x (Fin.cast hin j)) (Fin.cast hout.symm k)=PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun T x k := by
  /- @proof-region region.native.InterOne.ReverseBridge begin -/
  classical
  have input_cross_statopia_math_node_3274047771_a3b24dd4 : ∀ (m n m' n' : Type) [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype m'] [Fintype n'] [DecidableEq n']
    (e : m ≃ m') (e' : n ≃ n') (A : Matrix m n ℝ),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : m') (j : n') => A (e.symm i) (e'.symm j)) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A := by
    intro m n m' n' _ _ _ _ _ _ e e' A
    set fA : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A) with hfA
    set fB : EuclideanSpace ℝ n' →L[ℝ] EuclideanSpace ℝ m' :=
      LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin fun (i : m') (j : n') => A (e.symm i) (e'.symm j)) with hfB
    change ‖fB‖ = ‖fA‖
    set τm : EuclideanSpace ℝ m ≃ₗᵢ[ℝ] EuclideanSpace ℝ m' :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e with hτm
    set τn : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n' :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e' with hτn
    have key : fB = τm.toLinearIsometry.toContinuousLinearMap.comp
        (fA.comp τn.symm.toLinearIsometry.toContinuousLinearMap) := by
      refine ContinuousLinearMap.ext (fun y => ?_)
      refine WithLp.ofLp_injective 2 ?_
      have hy : (τn.symm y).ofLp = fun (j : n) => y.ofLp (e' j) := by
        rw [hτn, LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply]
        rfl
      have hL : (fB y).ofLp
          = fun (i' : m') => ∑ j' : n', A (e.symm i') (e'.symm j') * y.ofLp j' := by
        show ((Matrix.toEuclideanLin fun (i : m') (j : n') => A (e.symm i) (e'.symm j)) y).ofLp = _
        rw [Matrix.ofLp_toEuclideanLin_apply]
        funext i'
        rfl
      have hR : ((τm.toLinearIsometry.toContinuousLinearMap.comp
          (fA.comp τn.symm.toLinearIsometry.toContinuousLinearMap)) y).ofLp
          = fun (i' : m') => ∑ j' : n', A (e.symm i') (e'.symm j') * y.ofLp j' := by
        have h1 : (τm.toLinearIsometry.toContinuousLinearMap.comp
            (fA.comp τn.symm.toLinearIsometry.toContinuousLinearMap)) y
            = τm (fA (τn.symm y)) := by
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
          rfl
        rw [h1]
        have h2 : (τm (fA (τn.symm y))).ofLp
            = fun (i' : m') => (fA (τn.symm y)).ofLp (e.symm i') := by
          rw [hτm, LinearIsometryEquiv.piLpCongrLeft_apply]
          rfl
        rw [h2]
        have h3 : (fA (τn.symm y)).ofLp = A.mulVec (fun (j : n) => y.ofLp (e' j)) := by
          show ((Matrix.toEuclideanLin A) (τn.symm y)).ofLp = _
          rw [Matrix.ofLp_toEuclideanLin_apply, hy]
        rw [h3]
        funext i'
        have hmv : (A.mulVec (fun (j : n) => y.ofLp (e' j))) (e.symm i')
            = ∑ j : n, A (e.symm i') j * y.ofLp (e' j) := by
          rfl
        rw [hmv, ← Equiv.sum_comp e'.symm (fun j : n => A (e.symm i') j * y.ofLp (e' j))]
        simp
      rw [hL, hR]
    rw [key]
    have hstat : ∀ g : EuclideanSpace ℝ n' →L[ℝ] EuclideanSpace ℝ m,
        ‖τm.toLinearIsometry.toContinuousLinearMap.comp g‖ = ‖g‖ := by
      intro g
      refine ContinuousLinearMap.opNorm_ext
        (f := τm.toLinearIsometry.toContinuousLinearMap.comp g) (g := g) (fun y => ?_)
      have h1 : τm.toLinearIsometry.toContinuousLinearMap (g y) = τm (g y) := rfl
      rw [ContinuousLinearMap.comp_apply, h1]
      exact LinearIsometryEquiv.norm_map τm (g y)
    rw [hstat]
    exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv fA τn.symm
  have one_cross_ssnp_transport : ∀ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN),
    ∃ Theta : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation T.depth T.dim,
      (∀ x : Fin (T.dim 0) → ℝ, PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun Theta x = T.eval x) ∧
      PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho Theta = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ∧
      (∀ B : ℕ, (∀ j, j≤T.depth+1 → T.dim j≤B) → PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.width T.depth T.dim≤B) ∧
      (∀j,Theta.W j=T.weight j.val) ∧ (∀j,Theta.b j=T.bias j.val) := by
    intro T
    let toRepr : (N : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) → PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation N.depth N.dim :=
      fun N => ⟨fun j => N.weight j.val,fun j => N.bias j.val⟩
    have hEval : ∀ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (x : Fin (T.dim 0) → ℝ) ,
      PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun (toRepr T) x = T.eval x := by
      intro T x
      have aux : ∀ i : Fin (T.depth+2),
          PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux T.depth T.dim (toRepr T) i x = T.evalAux i.val x := by
        intro i
        refine Fin.induction ?_ ?_ i
        · rfl
        · intro j ih
          funext k
          change ((if j.val+1=T.depth+1 then
            PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.affineMap (T.weight j.val) (T.bias j.val)
              (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux T.depth T.dim (toRepr T) j.castSucc x)
            else PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.reluVec (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.affineMap (T.weight j.val) (T.bias j.val)
              (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux T.depth T.dim (toRepr T) j.castSucc x))) k) = _
          rw [ih]
          by_cases h_mem_j : j.val = T.depth
          · have hh : j.val+1=T.depth+1 := by omega
            simp [PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.affineMap,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.reluVec,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.relu,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux,hh,h_mem_j,
              show ¬j.val<T.depth by omega,Matrix.mulVec,dotProduct]
          · have hh : j.val+1≠T.depth+1 := by omega
            have hlt : j.val<T.depth := by have := j.isLt;omega
            simp [PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.affineMap,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.reluVec,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.relu,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux,hh,h_mem_j,hlt,Matrix.mulVec,dotProduct]
      exact aux (Fin.last (T.depth+1))
    have hRows : ∀ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (j : Fin (T.depth+1))
      (I : Finset (Fin (T.dim (j.val+1)))) ,
      I∈PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Ifam (toRepr T) j.succ ↔ I∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet T (j.val+1) := by
      intro T j I
      classical
      by_cases h_mem_j:j.val=T.depth
      · simp [PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Ifam,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.IfamAux,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet,h_mem_j]
      · simp [PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Ifam,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.IfamAux,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet,h_mem_j,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Iadmiss,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair,toRepr]
    have hCols : ∀ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (j : Fin (T.depth+1))
      (J : Finset (Fin (T.dim j.val))) ,
      J∈PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Ifam (toRepr T) j.castSucc ↔ J∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet T j.val := by
      intro T j J
      classical
      rcases j with ⟨j,h_mem_j⟩
      cases j with
      | zero => simp [PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Ifam,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.IfamAux,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
      | succ j =>
        have hne:j≠T.depth := by omega
        simp [PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Ifam,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.IfamAux,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet,hne,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Iadmiss,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair,toRepr]
    have hSubnorm : ∀ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (j : Fin (T.depth+1))
      (I : Finset (Fin (T.dim (j.val+1)))) (J : Finset (Fin (T.dim j.val))) ,
      Statlib.HighDim.MatrixAnalysis.opNorm ((T.weight j.val).submatrix
        (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (T.weight j.val) I J := by
      intro T j I J
      classical
      let AA : Matrix I J ℝ := fun i k => T.weight j.val i k
      have h := input_cross_statopia_math_node_3274047771_a3b24dd4 (↥I) (↥J)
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
      PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp (toRepr T) j = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor T j.val := by
      intro T j
      classical
      unfold PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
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
      PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho (toRepr T) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T := by
      intro T
      unfold PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
      simp_rw [hLayer]
      exact Fin.prod_univ_eq_prod_range _ _
    have hWidth : ∀ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (B : ℕ)
      (hB : ∀ j,j≤T.depth+1 → T.dim j≤B) , PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.width T.depth T.dim ≤ B := by
      intro T B hB
      unfold PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.width
      apply Finset.sup_le
      intro j h_mem_j
      exact hB j (by have := Finset.mem_range.mp h_mem_j; omega)
    exact ⟨toRepr T,hEval T,hRho T,hWidth T,fun _=>rfl,fun _=>rfl⟩
  intro D p T
  classical
  let N : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN :=
    {depth:=D,dim:=p,weight:=fun j=>if h_mem_j:j<D+1 then T.W ⟨j,h_mem_j⟩ else 0,
      bias:=fun j=>if h_mem_j:j<D+1 then T.b ⟨j,h_mem_j⟩ else 0}
  obtain ⟨U,hEval,hRho,hWidth,hW,hb⟩ := one_cross_ssnp_transport N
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
  · intro B hB j h_mem_j
    exact (Finset.le_sup (f:=p) (Finset.mem_range.mpr (by change j<D+2;change j≤D+1 at h_mem_j;omega))).trans hB
  · intro x k
    have he := congrFun (hEval x) k
    simpa only [hU] using he.symm
  /- @proof-region region.native.InterOne.ReverseBridge end -/
end
end Statlib.Imported

