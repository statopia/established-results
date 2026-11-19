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
theorem inter_one_univariate_affine_ssnp : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : ℝ) (hc : 0≤c)
    (hA : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖≤c),
    ∃ (p : ℕ→ℕ) (Theta : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation 0 p) (hin : p 0=n) (hout : p 1=m),
      PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.width 0 p ≤ max m n ∧ PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho Theta ≤ c ∧
      ∀ x : Fin n→ℝ,
        (fun i : Fin m=>PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun Theta (fun j=>x (Fin.cast hin j)) (Fin.cast hout.symm i)) =
          A.mulVec x+b := by
  /- @proof-region region.native.InterOne.Affine begin -/
  classical
  have univariate_matrix_reindex_le : ∀ {α β α' β' : Type}
    [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β']
    (er : α' ≃ α) (ec : β' ≃ β) (A : Matrix α β ℝ),
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A.submatrix er ec))‖ ≤
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ := by
    intro α β α' β' _ _ _ _ _ _ _ _ er ec A
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    let y : EuclideanSpace ℝ β := WithLp.toLp 2 (fun j => x.ofLp (ec.symm j))
    have hy : ‖y‖ = ‖x‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      change (∑ j : β, ‖x.ofLp (ec.symm j)‖ ^ 2) = ∑ j : β', ‖x.ofLp j‖ ^ 2
      exact ec.symm.sum_comp (fun j : β' => ‖x.ofLp j‖ ^ 2)
    have hout : ‖(Matrix.toEuclideanLin (A.submatrix er ec)) x‖ =
        ‖(Matrix.toEuclideanLin A) y‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      simp only [Matrix.ofLp_toEuclideanLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      change (∑ i : α', ‖∑ j : β', A (er i) (ec j) * x.ofLp j‖ ^ 2) =
        ∑ i : α, ‖∑ j : β, A i j * x.ofLp (ec.symm j)‖ ^ 2
      calc
        _ = ∑ i : α', ‖∑ j : β, A (er i) j * x.ofLp (ec.symm j)‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          congr 2
          simpa only [Equiv.symm_apply_apply] using
            (ec.sum_comp (fun j : β => A (er i) j * x.ofLp (ec.symm j)))
        _ = _ := er.sum_comp (fun i : α => ‖∑ j : β, A i j * x.ofLp (ec.symm j)‖ ^ 2)
    change ‖(Matrix.toEuclideanLin (A.submatrix er ec)) x‖ ≤ _
    rw [hout, ← hy]
    exact ContinuousLinearMap.le_opNorm (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) y
  have ssnp_affine_rho_le : ∀ {p : ℕ → ℕ} (Theta : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation 0 p)
    (c : ℝ) (hc : 0≤c)
    (hA : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Theta.W 0))‖≤c),
    PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho Theta ≤ c := by
    intro p Theta c hc hA
    classical
    change (∏ j : Fin 1, PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp Theta j) ≤ c
    rw [Fin.prod_univ_one]
    unfold PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp
    apply Real.sSup_le _ hc
    rintro v ⟨I,hI,J,hJ,rfl⟩
    change I ∈ ({Finset.univ} : Finset (Finset (Fin (p 1)))) at hI
    change J ∈ ({Finset.univ} : Finset (Finset (Fin (p 0)))) at hJ
    simp only [Finset.mem_singleton] at hI hJ
    subst I; subst J
    let er := (Finset.univ.orderIsoOfFin (rfl : (Finset.univ : Finset (Fin (p 1))).card = _)).toEquiv
    let ec := (Finset.univ.orderIsoOfFin (rfl : (Finset.univ : Finset (Fin (p 0))).card = _)).toEquiv
    let er' : Fin (Finset.univ : Finset (Fin (p 1))).card ≃ Fin (p 1) :=
      er.trans ⟨Subtype.val,fun i=>⟨i,Finset.mem_univ i⟩,by intro i; rfl,by intro i; rfl⟩
    let ec' : Fin (Finset.univ : Finset (Fin (p 0))).card ≃ Fin (p 0) :=
      ec.trans ⟨Subtype.val,fun i=>⟨i,Finset.mem_univ i⟩,by intro i; rfl,by intro i; rfl⟩
    have h := univariate_matrix_reindex_le er' ec' (Theta.W 0)
    exact le_trans (by simpa [Statlib.HighDim.MatrixAnalysis.opNorm,er',ec',er,ec,
      Matrix.submatrix_apply,Finset.coe_orderIsoOfFin_apply] using h) hA
  intro m n A b c hc hA
  let p : ℕ→ℕ := fun i=>if i=0 then n else m
  let Theta : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation 0 p :=
    {W:=Fin.cases A (fun i=>Fin.elim0 i),b:=Fin.cases b (fun i=>Fin.elim0 i)}
  refine ⟨p,Theta,rfl,rfl,?_,ssnp_affine_rho_le Theta c hc hA,?_⟩
  · apply Finset.sup_le
    intro k hk
    dsimp only [p]
    split_ifs
    · exact le_max_right _ _
    · exact le_max_left _ _
  · intro x
    funext i
    change PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun Theta x i = _
    simp [PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux,Fin.induction,Fin.induction.go,Theta,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.affineMap]
  /- @proof-region region.native.InterOne.Affine end -/
end
end Statlib.Imported

