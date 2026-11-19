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
theorem statopia_math_node_683387567_1fe00c5a : ∀ (m n : ℕ) (A : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ),
    ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0 = m) (hout : T.dim (T.depth+1) = n),
      T.depth = 0 ∧
      (∀ j, j ≤ T.depth+1 → T.dim j ≤ max m n) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A ∧
      ∀ (x : Fin m → ℝ) (i : Fin n),
        T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm i) =
          (∑ j, A i j*x j)+b i := by
  /- @proof-region region.target-node.session.4d7d4192e812adaa begin -/
  have native_cross_statopia_math_node_3274047771_a3b24dd4 : ∀ (m n m' n' : Type) [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype m'] [Fintype n'] [DecidableEq n']
    (e : m ≃ m') (e' : n ≃ n') (A : Matrix m n ℝ),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : m') (j : n') => A (e.symm i) (e'.symm j)) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A := by
    exact statopia_math_node_918316665_a0e3b392.1
  have zero_affine_ssnn : ∀ (m n : ℕ) (A : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ),
    ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0 = m) (hout : T.dim (T.depth+1) = n),
      T.depth = 0 ∧
      (∀ j, j ≤ T.depth+1 → T.dim j ≤ max m n) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A ∧
      ∀ (x : Fin m → ℝ) (i : Fin n),
        T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm i) =
          (∑ j, A i j*x j)+b i := by
    intro m n A b
    classical
    let T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN :=
      {depth := 0
       dim := fun j => if j=0 then m else n
       weight := fun j => if hj : j=0 then
         (A.submatrix (Fin.cast (by simp [hj])) (Fin.cast (by simp [hj]))) else 0
       bias := fun j => if hj : j=0 then fun i => b (Fin.cast (by simp [hj]) i) else 0}
    refine ⟨T,by simp [T],by simp [T],rfl,?_,?_,?_⟩
    · intro j hj
      rcases (show j=0 ∨ j=1 from by change j≤1 at hj; omega) with rfl|rfl <;>
        simp only [T,ite_true,ite_false,show (1:ℕ)≠0 by omega]
      · exact le_max_left ..
      · exact le_max_right ..
    · have hfac : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor T 0 := by simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct,T]
      rw [hfac,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor]
      apply Real.sSup_le _ (norm_nonneg _)
      rintro y ⟨I,J,hI,hJ,rfl⟩
      have hI' : I = Finset.univ := by simpa [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet,T] using hI
      have hJ' : J = Finset.univ := by simpa [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet,T] using hJ
      subst I
      subst J
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      split_ifs
      · let er : (↥(Finset.univ : Finset (Fin n))) ≃ Fin n :=
          {toFun := fun i => i.val
           invFun := fun i => ⟨i,Finset.mem_univ i⟩
           left_inv := fun i => Subtype.ext rfl
           right_inv := fun i => rfl}
        let ec : (↥(Finset.univ : Finset (Fin m))) ≃ Fin m :=
          {toFun := fun i => i.val
           invFun := fun i => ⟨i,Finset.mem_univ i⟩
           left_inv := fun i => Subtype.ext rfl
           right_inv := fun i => rfl}
        have hh := native_cross_statopia_math_node_3274047771_a3b24dd4 (Fin n) (Fin m)
          (↥(Finset.univ : Finset (Fin n))) (↥(Finset.univ : Finset (Fin m))) er.symm ec.symm A
        exact hh.le
      · exact norm_nonneg _
    · intro x i
      simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.eval,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux,T]
  exact zero_affine_ssnn
  /- @proof-region region.target-node.session.4d7d4192e812adaa end -/

end

end Statlib.Imported

