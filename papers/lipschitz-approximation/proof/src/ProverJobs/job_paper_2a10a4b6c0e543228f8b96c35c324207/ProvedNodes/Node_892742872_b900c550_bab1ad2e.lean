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
theorem statopia_math_node_892742872_b900c550 : (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hA : (∑ i, ∑ j, (A i j)^2) ≤ B^2),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A ≤ B) ∧
(∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hA : ∀ i j, |A i j| ≤ C),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A ≤ Real.sqrt ((m:ℝ)*(n:ℝ))*C) ∧
(∀ (u v m : ℕ)
    (N : Matrix (Fin u) (Fin v) ℝ) (a : Fin m → ℝ)
    (A C : ℝ) (hA : 0 < A) (hC : 0 ≤ C)
    (hN : ∀ i j, |A*N i j| ≤ C) (ha : ∀ j, |a j| ≤ A),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm N * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (_:Fin 1) (j:Fin m) => a j) ≤
      Real.sqrt ((u:ℝ)*(v:ℝ))*C*Real.sqrt (m:ℝ)) ∧
(∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hA : ∀ i j, |A i j| ≤ C)
    (I : Finset (Fin m)) (J : Finset (Fin n)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm A I J ≤ Real.sqrt ((m:ℝ)*(n:ℝ))*C) := by
  /- @proof-region region.target-node.session.0ebaafa703635a51 begin -/
  have native_cross_statopia_math_node_3274047771_a3b24dd4 : ∀ (m n m' n' : Type) [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype m'] [Fintype n'] [DecidableEq n']
    (e : m ≃ m') (e' : n ≃ n') (A : Matrix m n ℝ),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : m') (j : n') => A (e.symm i) (e'.symm j)) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A := by
    exact statopia_math_node_918316665_a0e3b392.1
  have zero_matOpNorm_frobenius : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hA : (∑ i, ∑ j, (A i j)^2) ≤ B^2),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A ≤ B := by
    intro m n A B hB hA
    apply ContinuousLinearMap.opNorm_le_bound _ hB
    intro x
    have hx : (∑ j : Fin n, x.ofLp j ^ 2) = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
    have hmv : ∀ i : Fin m, (A.mulVec x.ofLp i)^2 ≤
        (∑ j : Fin n, (A i j)^2)*‖x‖^2 := by
      intro i
      simpa only [Matrix.mulVec,dotProduct,hx] using
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
          (fun j => A i j) (fun j => x.ofLp j)
    have hsq : ‖(Matrix.toEuclideanLin A) x‖^2 ≤ (B*‖x‖)^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        (∑ i : Fin m, ‖((Matrix.toEuclideanLin A) x).ofLp i‖^2) ≤
            ∑ i : Fin m,(∑ j : Fin n,(A i j)^2)*‖x‖^2 := by
          apply Finset.sum_le_sum
          intro i _
          rw [Real.norm_eq_abs,sq_abs,Matrix.ofLp_toEuclideanLin_apply]
          exact hmv i
        _ = (∑ i : Fin m,∑ j : Fin n,(A i j)^2)*‖x‖^2 := by rw [Finset.sum_mul]
        _ ≤ B^2*‖x‖^2 := mul_le_mul_of_nonneg_right hA (sq_nonneg _)
        _ = (B*‖x‖)^2 := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mp hsq
  have zero_matOpNorm_entries : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hA : ∀ i j, |A i j| ≤ C),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A ≤ Real.sqrt ((m:ℝ)*(n:ℝ))*C := by
    intro m n A C hC hA
    apply zero_matOpNorm_frobenius m n A _ (mul_nonneg (Real.sqrt_nonneg _) hC)
    have hsum : (∑ i : Fin m,∑ j : Fin n,(A i j)^2) ≤ (m:ℝ)*(n:ℝ)*C^2 := by
      calc
        (∑ i : Fin m,∑ j : Fin n,(A i j)^2) ≤ ∑ i : Fin m,∑ j : Fin n,C^2 := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hC).2 (hA i j)
        _ = _ := by simp; ring
    have hsq : (Real.sqrt ((m:ℝ)*(n:ℝ))*C)^2 = (m:ℝ)*(n:ℝ)*C^2 := by
      rw [mul_pow,Real.sq_sqrt (by positivity)]
    rwa [hsq]
  have zero_scaled_normalizer_readout : ∀ (u v m : ℕ)
    (N : Matrix (Fin u) (Fin v) ℝ) (a : Fin m → ℝ)
    (A C : ℝ) (hA : 0 < A) (hC : 0 ≤ C)
    (hN : ∀ i j, |A*N i j| ≤ C) (ha : ∀ j, |a j| ≤ A),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm N * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (_:Fin 1) (j:Fin m) => a j) ≤
      Real.sqrt ((u:ℝ)*(v:ℝ))*C*Real.sqrt (m:ℝ) := by
    intro u v m N a A C hA hC hN ha
    have hnEntry : ∀ i j, |N i j| ≤ C/A := by
      intro i j
      apply (le_div_iff₀ hA).2
      have h := hN i j
      rw [abs_mul,abs_of_pos hA] at h
      nlinarith
    have hn := zero_matOpNorm_entries u v N (C/A) (div_nonneg hC hA.le) hnEntry
    have hr := zero_matOpNorm_entries 1 m (fun (_:Fin 1) (j:Fin m) => a j) A hA.le (fun _ j => ha j)
    simp only [Nat.cast_one,one_mul] at hr
    calc
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm N * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (_:Fin 1) (j:Fin m) => a j) ≤
          (Real.sqrt ((u:ℝ)*(v:ℝ))*(C/A))*(Real.sqrt (m:ℝ)*A) :=
        mul_le_mul hn hr (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hC hA.le))
      _ = _ := by field_simp <;> ring
  have zero_submatrixNorm_entries : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hA : ∀ i j, |A i j| ≤ C)
    (I : Finset (Fin m)) (J : Finset (Fin n)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm A I J ≤ Real.sqrt ((m:ℝ)*(n:ℝ))*C := by
    intro m n A C hC hA I J
    classical
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
    split_ifs
    · let ei := Fintype.equivFinOfCardEq (Fintype.card_coe I)
      let ej := Fintype.equivFinOfCardEq (Fintype.card_coe J)
      let AA : Matrix (Fin I.card) (Fin J.card) ℝ :=
        fun i j => A (ei.symm i) (ej.symm j)
      have hh := zero_matOpNorm_entries I.card J.card AA C hC (fun i j => hA _ _)
      have hcast := native_cross_statopia_math_node_3274047771_a3b24dd4 (Fin I.card) (Fin J.card)
        (↥I) (↥J) ei.symm ej.symm AA
      rw [show PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i:↥I) (j:↥J) => A i j) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm AA from by simpa only [AA,Equiv.symm_symm,Equiv.symm_apply_apply] using hcast] 
      apply hh.trans
      apply mul_le_mul_of_nonneg_right _ hC
      apply Real.sqrt_le_sqrt
      have hi : (I.card:ℝ) ≤ m := by exact_mod_cast (show I.card ≤ m from by simpa using I.card_le_univ)
      have hj : (J.card:ℝ) ≤ n := by exact_mod_cast (show J.card ≤ n from by simpa using J.card_le_univ)
      exact mul_le_mul hi hj (by positivity) (by positivity)
    · exact mul_nonneg (Real.sqrt_nonneg _) hC
  exact ⟨zero_matOpNorm_frobenius,zero_matOpNorm_entries,zero_scaled_normalizer_readout,zero_submatrixNorm_entries⟩
  /- @proof-region region.target-node.session.0ebaafa703635a51 end -/

end

end Statlib.Imported

