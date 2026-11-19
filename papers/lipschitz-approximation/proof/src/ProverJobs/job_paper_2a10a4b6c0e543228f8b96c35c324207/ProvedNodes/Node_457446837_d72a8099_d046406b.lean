import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_892742872_b900c550_bab1ad2e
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
theorem statopia_math_node_457446837_d72a8099 : ∀ (m n : ℕ) (A : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin n → ℝ) (C : ℝ) (hC : 0 ≤ C) (hA : ∀ i j, |A i j| ≤ C),
    ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0 = m) (hout : T.dim (T.depth+1) = n),
      T.depth = 1 ∧
      (∀ j, j ≤ T.depth+1 → T.dim j ≤ max m n) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤
        (Real.sqrt ((n:ℝ)*(m:ℝ))*C)*Real.sqrt ((n:ℝ)*(n:ℝ)) ∧
      ∀ (x : Fin m → ℝ) (i : Fin n),
        T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm i) =
          max ((∑ j, A i j*x j)+b i) 0 := by
  /- @proof-region region.target-node.session.af3842ef30265c50 begin -/
  have zero_submatrixNorm_entries : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hA : ∀ i j, |A i j| ≤ C)
    (I : Finset (Fin m)) (J : Finset (Fin n)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm A I J ≤ Real.sqrt ((m:ℝ)*(n:ℝ))*C := statopia_math_node_892742872_b900c550.2.2.2
  have zero_relu_affine_ssnn : ∀ (m n : ℕ) (A : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin n → ℝ) (C : ℝ) (hC : 0 ≤ C) (hA : ∀ i j, |A i j| ≤ C),
    ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0 = m) (hout : T.dim (T.depth+1) = n),
      T.depth = 1 ∧
      (∀ j, j ≤ T.depth+1 → T.dim j ≤ max m n) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤
        (Real.sqrt ((n:ℝ)*(m:ℝ))*C)*Real.sqrt ((n:ℝ)*(n:ℝ)) ∧
      ∀ (x : Fin m → ℝ) (i : Fin n),
        T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm i) =
          max ((∑ j, A i j*x j)+b i) 0 := by
    intro m n A b C hC hA
    classical
    let T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN :=
      {depth := 1
       dim := fun j => if j=0 then m else n
       weight := fun j => if hj : j=0 then
         (A.submatrix (Fin.cast (by simp [hj])) (Fin.cast (by simp [hj])))
         else if hj1 : j=1 then fun i k =>
           if (Fin.cast (show (if j+1=0 then m else n)=n by simp [hj1]) i : Fin n) =
              Fin.cast (show (if j=0 then m else n)=n by simp [hj1]) k then 1 else 0
         else 0
       bias := fun j => if hj : j=0 then fun i => b (Fin.cast (by simp [hj]) i) else 0}
    have hnn : ∀ j, 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor T j := by
      intro j
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
      apply Real.sSup_nonneg
      rintro y ⟨I,J,hI,hJ,rfl⟩
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      split_ifs
      · exact norm_nonneg _
      · exact le_rfl
    have hfac0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor T 0 ≤ Real.sqrt ((n:ℝ)*(m:ℝ))*C := by
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
      apply Real.sSup_le _ (mul_nonneg (Real.sqrt_nonneg _) hC)
      rintro y ⟨I,J,hI,hJ,rfl⟩
      exact zero_submatrixNorm_entries n m A C hC hA I J
    have hfac1 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor T 1 ≤ Real.sqrt ((n:ℝ)*(n:ℝ)) := by
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
      apply Real.sSup_le _ (Real.sqrt_nonneg _)
      rintro y ⟨I,J,hI,hJ,rfl⟩
      have hh := zero_submatrixNorm_entries n n (fun i j : Fin n => if i=j then 1 else 0)
        1 (by norm_num) (fun i j => by dsimp only; split_ifs <;> norm_num) I J
      simpa only [mul_one] using hh
    refine ⟨T,by simp [T],by simp [T],rfl,?_,?_,?_⟩
    · intro j hj
      change (if j=0 then m else n) ≤ _
      split_ifs
      · exact le_max_left ..
      · exact le_max_right ..
    · have hprod : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor T 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor T 1 := by
        simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct,T,Finset.prod_range_succ]
      rw [hprod]
      exact mul_le_mul hfac0 hfac1 (hnn 1) (mul_nonneg (Real.sqrt_nonneg _) hC)
    · intro x i
      simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.eval,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux,T]
  exact zero_relu_affine_ssnn
  /- @proof-region region.target-node.session.af3842ef30265c50 end -/

end

end Statlib.Imported

