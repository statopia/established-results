import Lean
import ProverJobs.job_paper_f960fd04eb7242c796c2f83f798bf670.Vocabulary
import ProverJobs.job_paper_f960fd04eb7242c796c2f83f798bf670.ProvedNodes
import ProverJobs.job_paper_f960fd04eb7242c796c2f83f798bf670.Base

namespace PaperProofTasks.job_paper_f960fd04eb7242c796c2f83f798bf670

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.Statlib.HighDim.MatrixAnalysis (frobeniusNorm)

theorem paper_f960fd04eb7242c796c2f83f798bf670 {m n p q : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin q) ℝ) :
    (U.transpose * U = 1 → W.transpose * W = 1 →
      frobeniusNorm (U.transpose * A * W) ≤ frobeniusNorm A) ∧
    (U * U.transpose = 1 → W * W.transpose = 1 →
      frobeniusNorm (U.transpose * A * W) = frobeniusNorm A)
:= by
  /- @proof-region region.root.1b034091cbdf begin -/
  classical
  have htrace {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℝ) :
      Matrix.trace (X * X.transpose) = ∑ i, ∑ j, (X i j) ^ 2 := by
    unfold Matrix.trace
    apply Finset.sum_congr rfl
    intro i _
    change (X * X.transpose) i i = _
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.transpose_apply]
    ring
  have hisom {a b : ℕ} (P : Matrix (Fin m) (Fin a) ℝ)
      (R : Matrix (Fin n) (Fin b) ℝ) (hP : P * P.transpose = 1)
      (hR : R * R.transpose = 1) :
      frobeniusNorm (P.transpose * A * R) = frobeniusNorm A := by
    have ht : Matrix.trace ((P.transpose * A * R) * (P.transpose * A * R).transpose) =
        Matrix.trace (A * A.transpose) := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
      calc
        _ = Matrix.trace (P.transpose * ((A * (R * R.transpose) * A.transpose) * P)) := by
          simp only [Matrix.mul_assoc]
        _ = Matrix.trace (P.transpose * ((A * A.transpose) * P)) := by
          rw [hR, Matrix.mul_one]
        _ = Matrix.trace (((A * A.transpose) * P) * P.transpose) :=
          Matrix.trace_mul_comm _ _
        _ = Matrix.trace (A * A.transpose) := by
          rw [Matrix.mul_assoc (A * A.transpose) P P.transpose, hP, Matrix.mul_one]
    rw [htrace, htrace] at ht
    unfold frobeniusNorm
    exact congrArg Real.sqrt ht
  have hsum {a b : ℕ} (e : Fin a ↪ Fin b) (f : Fin b → ℝ)
      (hf : ∀ j, 0 ≤ f j) : (∑ i, f (e i)) ≤ ∑ j, f j := by
    rw [← Finset.sum_map Finset.univ e f]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hf j)
  constructor
  · intro hU hW
    obtain ⟨P, e, hP, he⟩ := orthogonal_column_completion_ae88c62c U hU
    obtain ⟨R, f, hR, hf⟩ := orthogonal_column_completion_ae88c62c W hW
    rw [← hisom P R hP hR]
    have hrow (i : Fin p) (j : Fin q) :
        (U.transpose * A * W) i j = (P.transpose * A * W) (e i) j := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
      simp only [Matrix.transpose_apply, he]
    have hcol (i : Fin m) (j : Fin q) :
        (P.transpose * A * W) i j = (P.transpose * A * R) i (f j) := by
      simp only [Matrix.mul_apply, hf]
    unfold frobeniusNorm
    apply Real.sqrt_le_sqrt
    calc
      _ = ∑ i : Fin p, ∑ j : Fin q, ((P.transpose * A * W) (e i) j) ^ 2 := by
        simp only [hrow]
      _ ≤ ∑ i : Fin m, ∑ j : Fin q, ((P.transpose * A * W) i j) ^ 2 :=
        hsum e (fun i => ∑ j : Fin q, ((P.transpose * A * W) i j) ^ 2)
          (fun i => Finset.sum_nonneg (fun j _ => by positivity))
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        simp only [hcol]
        exact hsum f (fun j => ((P.transpose * A * R) i j) ^ 2)
          (fun j => by positivity)
  · exact hisom U W
  /- @proof-region region.root.1b034091cbdf end -/

end Statlib.Imported

