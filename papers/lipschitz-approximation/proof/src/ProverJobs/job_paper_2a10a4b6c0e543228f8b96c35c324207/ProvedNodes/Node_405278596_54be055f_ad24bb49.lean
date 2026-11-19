import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported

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
theorem statopia_math_node_405278596_54be055f : ∀ (e : Fin 2),
    ∃ (D : ℕ) (p : ℕ → ℕ)
      (Theta : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation D p),
      ∃ (h0 : p 0 = 1) (hout : p (D + 1) = 1),
        D = 1 ∧
        (∀ m : ℕ, m ≤ D + 1 → p m ≤ 3) ∧
        PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.width D p ≤ 3 ∧
        (∀ j : Fin (D + 1),
          PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp Theta j ≤ 1) ∧
        PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho Theta ≤ 1 ∧
        (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun Theta
            (fun _ : Fin (p 0) => t) (Fin.cast hout.symm 0) = rhoEndpoint e t) := by
  /- @proof-region region.target-node.session.764a7f0b17867997 begin -/
  classical
  intro e
  have op_bound : ∀ (m n : ℕ) (E : Matrix (Fin m) (Fin n) ℝ),
      (∑ i : Fin m, ∑ j : Fin n, (E i j)^2) ≤ 1 →
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin E)‖ ≤ 1 := by
    intro m n E hsub
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun x => ?_)
    have hx : (∑ j : Fin n, x.ofLp j ^ 2) = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
    have hmv : ∀ i : Fin m, (E.mulVec x.ofLp i) ^ 2 ≤
        (∑ j : Fin n, (E i j) ^ 2) * ‖x‖ ^ 2 := by
      intro i
      simpa only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, hx] using
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
          (fun j => E i j) (fun j => x.ofLp j)
    have hsq : ‖(Matrix.toEuclideanLin E) x‖ ^ 2 ≤ (1 * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc (∑ i : Fin m, ‖((Matrix.toEuclideanLin E) x).ofLp i‖ ^ 2)
          ≤ ∑ i : Fin m, (∑ j : Fin n, (E i j) ^ 2) * ‖x‖ ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            rw [Real.norm_eq_abs, sq_abs, Matrix.ofLp_toEuclideanLin_apply]
            exact hmv i
        _ = (∑ i : Fin m, ∑ j : Fin n, (E i j) ^ 2) * ‖x‖ ^ 2 := by
            rw [Finset.sum_mul]
        _ ≤ 1 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hsub (sq_nonneg _)
        _ = (1 * ‖x‖) ^ 2 := by ring
    have h := abs_le_of_sq_le_sq hsq (by positivity : (0 : ℝ) ≤ 1 * ‖x‖)
    simpa only [abs_of_nonneg (norm_nonneg _)] using h
  let Theta : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation 1 (fun _ => 1) :=
    ⟨fun j => fun _ _ => if (j:ℕ)=0 then (if (e:ℕ)=0 then -1 else 1) else 1,
     fun j _ => if (j:ℕ)=0 then (if (e:ℕ)=0 then 1 else 0) else 0⟩
  have hssnp : ∀ j : Fin (1+1), PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp Theta j ≤ 1 := by
    intro j
    apply Real.sSup_le
    · rintro v ⟨I, hI, J, hJ, rfl⟩
      change Statlib.HighDim.MatrixAnalysis.opNorm ((Theta.W j).submatrix
        (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)) ≤ 1
      apply op_bound
      have hIle : I.card ≤ 1 := by simpa using Finset.card_le_card (Finset.subset_univ I)
      have hJle : J.card ≤ 1 := by simpa using Finset.card_le_card (Finset.subset_univ J)
      have hentry : ∀ i k, ((Theta.W j).submatrix
          (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl) i k)^2 = 1 := by
        intro i k
        dsimp only [Theta, Matrix.submatrix]
        split_ifs <;> norm_num
      simp_rw [hentry]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hi : (I.card:ℝ) ≤ 1 := by exact_mod_cast hIle
      have hj : (J.card:ℝ) ≤ 1 := by exact_mod_cast hJle
      nlinarith [Nat.cast_nonneg (α:=ℝ) I.card, Nat.cast_nonneg (α:=ℝ) J.card]
    · norm_num
  refine ⟨1, fun _ => 1, Theta, rfl, rfl, rfl, ?_, ?_, hssnp, ?_, ?_⟩
  · intro m _; norm_num
  · simp [PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.width]
  · unfold PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho
    apply Finset.prod_le_one
    · intro j _
      unfold PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp
      exact Real.sSup_nonneg (by rintro v ⟨I,_,J,_,rfl⟩; exact norm_nonneg _)
    · intro j _; exact hssnp j
  · intro t ht0 ht1
    have h3 : 0 ≤ -t+1 := by linarith
    by_cases he : (e:ℕ)=0
    · simp [Theta, PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun, PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux, PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.affineMap, PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.reluVec,
        PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.relu, Fin.induction.go, Fin.induction, rhoEndpoint, he, h3, Matrix.mulVec, dotProduct] <;> ring
    · simp [Theta, PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun, PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux, PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.affineMap, PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.reluVec,
        PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.relu, Fin.induction.go, Fin.induction, rhoEndpoint, he, ht0, Matrix.mulVec, dotProduct] <;> ring
  /- @proof-region region.target-node.session.764a7f0b17867997 end -/

end

end Statlib.Imported

