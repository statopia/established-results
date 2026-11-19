import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_9ca1bdff0467425a8ba0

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
theorem inter_one_ssnp_zero_constant : ∀ {D : ℕ} {p : ℕ→ℕ} (T : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation D p)
    (hz : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho T=0),
    ∀ x y : Fin (p 0)→ℝ,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun T x=PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun T y := by
  /- @proof-region region.native.InterOne.ZeroConstant begin -/
  classical
  intro D p T hz
  classical
  have hcover : ∀i : Fin (D+2),∀k : Fin (p i.val),∃I∈PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Ifam T i,k∈I := by
    rintro ⟨i,hi⟩ k
    cases i with
    | zero => exact ⟨Finset.univ,by simp [PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Ifam,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.IfamAux],Finset.mem_univ k⟩
    | succ i =>
      by_cases he:i=D
      · exact ⟨Finset.univ,by simp [PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Ifam,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.IfamAux,he],Finset.mem_univ k⟩
      · refine ⟨{k},?_,by simp⟩
        simp [PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Ifam,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.IfamAux,he,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Iadmiss]

  have hW : ∀j : Fin (D+1),PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp T j=0 → T.W j=0 := by
    intro j hzero
    ext i k
    obtain ⟨I,hI,hi⟩ := hcover j.succ i
    obtain ⟨J,hJ,hk⟩ := hcover j.castSucc k
    let A := (T.W j).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)
    have hfin : {v : ℝ | ∃I∈PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Ifam T j.succ,∃J∈PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Ifam T j.castSucc,
      v=Statlib.HighDim.MatrixAnalysis.opNorm ((T.W j).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))}.Finite := by
      apply (Set.finite_range (fun ij : Finset (Fin (p (j.val+1))) × Finset (Fin (p j.val)) =>
        Statlib.HighDim.MatrixAnalysis.opNorm ((T.W j).submatrix (ij.1.orderEmbOfFin rfl) (ij.2.orderEmbOfFin rfl)))).subset
      rintro v ⟨I,hI,J,hJ,rfl⟩
      exact ⟨(I,J),rfl⟩
    have hle : Statlib.HighDim.MatrixAnalysis.opNorm A≤PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp T j :=
      le_csSup hfin.bddAbove ⟨I,hI,J,hJ,rfl⟩
    rw [hzero] at hle
    have hCL : LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)=0 :=
      norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    have hLM : Matrix.toEuclideanLin A=0 := by
      apply LinearMap.ext
      intro x
      exact congrArg (fun F=>F x) hCL
    have hA : A=0 := Matrix.toEuclideanLin.injective (by simpa using hLM)
    obtain ⟨ii,hii⟩ : ∃ii : Fin I.card,I.orderEmbOfFin rfl ii=i := by
      have h : i∈Set.range (I.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin];exact hi
      exact h
    obtain ⟨kk,hkk⟩ : ∃kk : Fin J.card,J.orderEmbOfFin rfl kk=k := by
      have h : k∈Set.range (J.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin];exact hk
      exact h
    have hv := congrFun (congrFun hA ii) kk
    change T.W j (I.orderEmbOfFin rfl ii) (J.orderEmbOfFin rfl kk)=0 at hv
    simpa only [hii,hkk] using hv
  obtain ⟨j,Statlib.Imported.OneDimIntermediateManual.hj,hjzero⟩ := Finset.prod_eq_zero_iff.mp hz
  have hzero := hW j hjzero
  intro x y
  have haux : ∀i : Fin (D+2),j.val < i.val → PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux D p T i x=PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux D p T i y := by
    refine Fin.induction ?_ ?_
    · intro h
      change j.val < 0 at h
      exact (by omega : False).elim
    · intro i ih h
      change j.val < i.val+1 at h
      by_cases hi : i.val=j.val
      · have hij : i=j := Fin.ext hi
        subst i
        change (if j.val+1=D+1 then PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.affineMap (T.W j) (T.b j) (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux D p T j.castSucc x) else PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.reluVec (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.affineMap (T.W j) (T.b j) (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux D p T j.castSucc x))) =
          (if j.val+1=D+1 then PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.affineMap (T.W j) (T.b j) (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux D p T j.castSucc y) else PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.reluVec (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.affineMap (T.W j) (T.b j) (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux D p T j.castSucc y)))
        rw [hzero]
        have haff : ∀z : Fin (p j.val)→ℝ,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.affineMap (0 : Matrix (Fin (p (j.val+1))) (Fin (p j.val)) ℝ) (T.b j) z=T.b j := by
          intro z
          funext k
          change (∑q : Fin (p j.val),(0:ℝ)*z q)+T.b j k=T.b j k
          simp
        simp only [haff]
      · have hlt : j.val < i.val := by omega
        have he := ih hlt
        change (if i.val+1=D+1 then PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.affineMap (T.W i) (T.b i) (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux D p T i.castSucc x) else PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.reluVec (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.affineMap (T.W i) (T.b i) (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux D p T i.castSucc x))) =
          (if i.val+1=D+1 then PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.affineMap (T.W i) (T.b i) (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux D p T i.castSucc y) else PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.reluVec (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.affineMap (T.W i) (T.b i) (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux D p T i.castSucc y)))
        rw [he]

  exact haux (Fin.last (D+1)) (by change j.val < D+1;exact j.isLt)
  /- @proof-region region.native.InterOne.ZeroConstant end -/
end
end Statlib.Imported

