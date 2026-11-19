import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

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
theorem statopia_math_node_3737643317_d6e359a6 : ∀ (c : ℝ) (hc : 0 ≤ c) (I : Finset (Fin 4))
    (hI : ¬ ((2 : Fin 4) ∈ I ∧ (3 : Fin 4) ∈ I)),
    submatrixNorm (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) I Finset.univ ≤
      Real.sqrt (1 + c ^ 2) := by
  /- @proof-region region.target-node.session.760b8867f7bb3068 begin -/
  intro c hc I hI
  rw [submatrixNorm]
  by_cases hne : I.Nonempty ∧ (Finset.univ : Finset (Fin 2)).Nonempty
  · rw [if_pos hne]
    let A : Matrix ↥I ↥(Finset.univ : Finset (Fin 2)) ℝ :=
      fun (i : ↥I) (j : ↥(Finset.univ : Finset (Fin 2))) =>
        (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) ↑i ↑j
    change matOpNorm A ≤ Real.sqrt (1 + c ^ 2)
    rw [matOpNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) ?_
    intro x
    rw [LinearMap.coe_toContinuousLinearMap']
    have hkey : ‖(Matrix.toEuclideanLin A) x‖ ^ 2 ≤ (1 + c ^ 2) * ‖x‖ ^ 2 := by
      have hsum2 : ∀ g : ↥(Finset.univ : Finset (Fin 2)) → ℝ,
          (∑ j : ↥(Finset.univ : Finset (Fin 2)), g j)
            = g ⟨(0 : Fin 2), Finset.mem_univ _⟩ + g ⟨(1 : Fin 2), Finset.mem_univ _⟩ := by
        intro g
        have step1 : (∑ j : ↥(Finset.univ : Finset (Fin 2)), g j)
            = ∑ k : Fin 2, g ⟨k, Finset.mem_univ k⟩ := by
          rw [← Finset.sum_coe_sort (Finset.univ : Finset (Fin 2))
            (fun k : Fin 2 => g ⟨k, Finset.mem_univ k⟩)]
        rw [step1, Fin.sum_univ_two]
      have hL : ‖(Matrix.toEuclideanLin A) x‖ ^ 2
          = ∑ i : ↥I, ((A.mulVec x.ofLp) i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        apply Finset.sum_congr rfl
        intro i _
        rw [Matrix.ofLp_toEuclideanLin_apply, Real.norm_eq_abs, sq_abs]
      have hxnorm : ‖x‖ ^ 2
          = (x.ofLp ⟨(0 : Fin 2), Finset.mem_univ _⟩) ^ 2
            + (x.ofLp ⟨(1 : Fin 2), Finset.mem_univ _⟩) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, hsum2 (fun j => ‖x.ofLp j‖ ^ 2)]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      have hbound : (∑ i : ↥I, ((A.mulVec x.ofLp) i) ^ 2)
          ≤ (1 + c ^ 2) * ((x.ofLp ⟨(0 : Fin 2), Finset.mem_univ _⟩) ^ 2
              + (x.ofLp ⟨(1 : Fin 2), Finset.mem_univ _⟩) ^ 2) := by
        set u : ℝ := x.ofLp ⟨(0 : Fin 2), Finset.mem_univ _⟩ with hu
        set v : ℝ := x.ofLp ⟨(1 : Fin 2), Finset.mem_univ _⟩ with hv
        have hrow : ∀ i : ↥I,
            (A.mulVec x.ofLp) i
              = (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) ↑i 0 * u
                + (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) ↑i 1 * v := by
          intro i
          simp only [Matrix.mulVec, dotProduct]
          rw [hsum2 (fun j => A i j * x.ofLp j)]
        have htrans : (∑ i : ↥I, ((A.mulVec x.ofLp) i) ^ 2)
            = ∑ i : ↥I,
                (((!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) ↑i 0 * u
                  + (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) ↑i 1 * v) ^ 2) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hrow i]
        rw [htrans]
        rw [Finset.sum_coe_sort I (fun k => (((!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) k 0 * u
                  + (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) k 1 * v) ^ 2))]
        have hW00 : (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) 0 0 = 1 := by simp
        have hW01 : (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) 0 1 = 0 := by simp
        have hW10 : (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) 1 0 = 0 := by simp
        have hW11 : (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) 1 1 = 1 := by simp
        have hW20 : (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) 2 0 = 0 := by simp
        have hW21 : (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) 2 1 = c := by simp
        have hW30 : (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) 3 0 = 0 := by simp
        have hW31 : (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) 3 1 = -c := by simp
        by_cases h2 : (2 : Fin 4) ∈ I
        · have hsub : I ⊆ ({0,1,2} : Finset (Fin 4)) := by
            intro k hk
            fin_cases k
            · simp
            · simp
            · simp
            · exact absurd ⟨h2, hk⟩ hI
          have e012 : (∑ k ∈ ({0,1,2} : Finset (Fin 4)),
              (((!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) k 0 * u
                + (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) k 1 * v) ^ 2))
              = u ^ 2 + v ^ 2 + c ^ 2 * v ^ 2 := by
            have h0 : (0 : Fin 4) ∉ ({1,2} : Finset (Fin 4)) := by decide
            have h1 : (1 : Fin 4) ∉ ({2} : Finset (Fin 4)) := by decide
            rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_singleton]
            simp only [hW00, hW01, hW10, hW11, hW20, hW21]
            ring
          calc (∑ k ∈ I, (((!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) k 0 * u
                  + (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) k 1 * v) ^ 2))
              ≤ ∑ k ∈ ({0,1,2} : Finset (Fin 4)),
                  (((!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) k 0 * u
                    + (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) k 1 * v) ^ 2) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
            _ = u ^ 2 + v ^ 2 + c ^ 2 * v ^ 2 := e012
            _ ≤ (1 + c ^ 2) * (u ^ 2 + v ^ 2) := by
                nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg u), sq_nonneg c, sq_nonneg u, sq_nonneg v]
        · have hsub : I ⊆ ({0,1,3} : Finset (Fin 4)) := by
            intro k hk
            fin_cases k
            · simp
            · simp
            · exact absurd hk h2
            · simp
          have e013 : (∑ k ∈ ({0,1,3} : Finset (Fin 4)),
              (((!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) k 0 * u
                + (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) k 1 * v) ^ 2))
              = u ^ 2 + v ^ 2 + c ^ 2 * v ^ 2 := by
            have h0 : (0 : Fin 4) ∉ ({1,3} : Finset (Fin 4)) := by decide
            have h1 : (1 : Fin 4) ∉ ({3} : Finset (Fin 4)) := by decide
            rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_singleton]
            simp only [hW00, hW01, hW10, hW11, hW30, hW31]
            ring
          calc (∑ k ∈ I, (((!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) k 0 * u
                  + (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) k 1 * v) ^ 2))
              ≤ ∑ k ∈ ({0,1,3} : Finset (Fin 4)),
                  (((!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) k 0 * u
                    + (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) k 1 * v) ^ 2) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
            _ = u ^ 2 + v ^ 2 + c ^ 2 * v ^ 2 := e013
            _ ≤ (1 + c ^ 2) * (u ^ 2 + v ^ 2) := by
                nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg u), sq_nonneg c, sq_nonneg u, sq_nonneg v]
      rw [hL, hxnorm]
      exact hbound
    calc ‖(Matrix.toEuclideanLin A) x‖
        = Real.sqrt (‖(Matrix.toEuclideanLin A) x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((Real.sqrt (1 + c ^ 2) * ‖x‖) ^ 2) := by
            apply Real.sqrt_le_sqrt
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            exact hkey
      _ = Real.sqrt (1 + c ^ 2) * ‖x‖ := Real.sqrt_sq (by positivity)
  · rw [if_neg hne]
    exact Real.sqrt_nonneg _
  /- @proof-region region.target-node.session.760b8867f7bb3068 end -/

end
end Statlib.Imported

