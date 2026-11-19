import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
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
theorem inter_one_selected_normalizer : ∀ (n : ℕ) (iP iN iY : Fin n) (A : ℝ) (hA : 0<A),
    ∃ (C : Matrix (Fin (2*2)) (Fin n) ℝ) (b : Fin (2*2)→ℝ) (a : Fin 2→ℝ),
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm C≤2/A ∧ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (_ : Fin 1) (j : Fin 2)=>a j)≤Real.sqrt 2*A ∧
      (∑j : Fin 2,|a j|)=2*A ∧
      ∀v : Fin n→ℝ,
        (fun t : Fin (2*2)=>(∑j,C t j*v j)+b t)=
          ![v iP/A,1-v iY/(2*A),v iN/A,1-v iY/(2*A)] ∧
        (∑cop : Fin 2,a cop*∏j : Fin 2,((∑q,C (finProdFinEquiv (cop,j)) q*v q)+b (finProdFinEquiv (cop,j))))=
          (v iP-v iN)*(1-v iY/(2*A)) := by
  /- @proof-region region.native.InterOne.SelectedNormalizer begin -/
  classical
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
  intro n iP iN iY A hA
  classical
  let C : Matrix (Fin (2*2)) (Fin n) ℝ :=
    ![(fun j=>if j=iP then 1/A else 0),(fun j=>if j=iY then -(1/(2*A)) else 0),
      (fun j=>if j=iN then 1/A else 0),(fun j=>if j=iY then -(1/(2*A)) else 0)]
  let b : Fin (2*2)→ℝ := ![0,1,0,1]
  let a : Fin 2→ℝ := ![A,-A]
  have hC : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm C≤2/A := by
    apply zero_matOpNorm_frobenius (2*2) n C (2/A) (by positivity)
    have hinv : (1/(2*A))^2=(1/A)^2/4 := by field_simp;ring
    have hsum : (∑i : Fin (2*2),∑j : Fin n,(C i j)^2)=2*(1/A)^2+2*(1/(2*A))^2 := by
      simp [C,Fin.sum_univ_succ]
      <;> ring
    rw [hsum,hinv]
    have he : (2/A)^2=4*(1/A)^2 := by ring
    rw [he]
    nlinarith [sq_nonneg (1/A)]
  have ha : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (_ : Fin 1) (j : Fin 2)=>a j)≤Real.sqrt 2*A := by
    apply zero_matOpNorm_frobenius 1 2 _ (Real.sqrt 2*A) (by positivity)
    norm_num [a,Fin.sum_univ_succ,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    <;> ring_nf
    <;> rfl
  have hz : ∀v : Fin n→ℝ,(fun t : Fin (2*2)=>(∑j,C t j*v j)+b t)=
      ![v iP/A,1-v iY/(2*A),v iN/A,1-v iY/(2*A)] := by
    intro v
    funext t
    fin_cases t <;> simp [C,b,ite_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',div_eq_mul_inv]
      <;> ring
  refine ⟨C,b,a,hC,ha,?_,?_⟩
  · simp [a,Fin.sum_univ_succ,abs_of_pos hA,abs_of_neg (neg_neg_of_pos hA)]
    <;> ring
  · intro v
    refine ⟨hz v,?_⟩
    have hv := hz v
    have hval : ∀t : Fin (2*2),(∑j,C t j*v j)+b t=
      (![v iP/A,1-v iY/(2*A),v iN/A,1-v iY/(2*A)] : Fin (2*2)→ℝ) t := fun t=>congrFun hv t
    simp_rw [hval]
    norm_num [a,Fin.sum_univ_succ,Fin.prod_univ_succ,finProdFinEquiv]
    field_simp
    <;> ring
  /- @proof-region region.native.InterOne.SelectedNormalizer end -/
end
end Statlib.Imported

