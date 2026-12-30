import Lean
import ProverJobs.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea.Vocabulary
import ProverJobs.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea.Base

namespace PaperProofTasks.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Statlib.HighDim.MatrixAnalysis (frobeniusNorm singularValues)

set_option autoImplicit false in
theorem principal_angle_alignment_318c8343 : ∀ {p d : ℕ}
    (V Vhat : Matrix (Fin p) (Fin d) ℝ)
    (hV : V.transpose * V = 1) (hVhat : Vhat.transpose * Vhat = 1),
    let M : Matrix (Fin d) (Fin d) ℝ := Vhat.transpose * V
    let S : Matrix (Fin d) (Fin d) ℝ := (davisKahanAngles Vhat V).map Real.sin
    ∃ O : Matrix (Fin d) (Fin d) ℝ,
      O.transpose * O = 1 ∧
      frobeniusNorm (Vhat * O - V) ≤ Real.sqrt 2 * frobeniusNorm S ∧
      frobeniusNorm S = Real.sqrt ((d : ℝ) - (frobeniusNorm M) ^ (2 : ℕ)) := by
  /- @proof-region region.target-node.session.c1cdcff5baf0e011 begin -/
  classical
  intro p d V Vhat hV hVhat
  let M : Matrix (Fin d) (Fin d) ℝ := Vhat.transpose * V
  let S : Matrix (Fin d) (Fin d) ℝ := (davisKahanAngles Vhat V).map Real.sin
  change ∃ O : Matrix (Fin d) (Fin d) ℝ, O.transpose * O = 1 ∧
    frobeniusNorm (Vhat * O - V) ≤ Real.sqrt 2 * frobeniusNorm S ∧
    frobeniusNorm S = Real.sqrt ((d : ℝ) - frobeniusNorm M ^ (2 : ℕ))
  obtain ⟨s, hs⟩ := Statlib.HighDim.MatrixAnalysis.svd_sorted_exists M
  let c : Fin d → ℝ := fun j => singularValues M (Fin.cast (Nat.min_self d).symm j)
  have hcdiag (j : Fin d) : s.sigma j j = c j := by
    simpa [c] using hs (Fin.cast (Nat.min_self d).symm j)
  have hF {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
      frobeniusNorm X ^ (2 : ℕ) = (X.transpose * X).trace := by
    rw [(Statlib.HighDim.MatrixAnalysis.frobenius_norm_svd_relation X).2.2]
    unfold frobeniusNorm
    apply Real.sq_sqrt
    positivity
  have hS : S = Matrix.diagonal (fun j => Real.sin (Real.arccos (c j))) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [S, davisKahanAngles, c, M]
    · simp [S, davisKahanAngles, hij]
  have hdiagT (f : Fin d → ℝ) : (Matrix.diagonal f).transpose = Matrix.diagonal f := by
    ext i j
    by_cases hij : i = j
    · subst j
      rfl
    · change Matrix.diagonal f j i = Matrix.diagonal f i j
      rw [Matrix.diagonal_apply_ne f (Ne.symm hij), Matrix.diagonal_apply_ne f hij]
  have hFdiag (f : Fin d → ℝ) : frobeniusNorm (Matrix.diagonal f) ^ (2 : ℕ) =
      ∑ j, f j ^ (2 : ℕ) := by
    rw [hF, hdiagT, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    simp only [pow_two]
  rcases s with ⟨U, W, D, hU, hW, hDoff, hDpos, hM⟩
  have hD : D = Matrix.diagonal c := by
    ext i j
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq]
      exact hcdiag i
    · rw [Matrix.diagonal_apply_ne c hij]
      apply hDoff
      intro he
      exact hij (Fin.ext he)
  have hDT : D.transpose = D := by rw [hD, hdiagT]
  have hc0 (j : Fin d) : 0 ≤ c j := by
    rw [← hcdiag j]
    exact hDpos j j
  have hWW : W * W.transpose = 1 :=
    Statlib.HighDim.MatrixAnalysis.orth_square_mul_transpose W hW
  let A := Vhat * U
  let B := V * W
  have hA : A.transpose * A = 1 := by
    dsimp only [A]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vhat.transpose Vhat U,
      hVhat, one_mul, hU]
  have hB : B.transpose * B = 1 := by
    dsimp only [B]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V.transpose V W,
      hV, one_mul, hW]
  have hAB : A.transpose * B = D := by
    calc
      A.transpose * B = (U.transpose * M) * W := by
        simp only [A, B, M, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = D := by
        rw [hM]
        simp [← Matrix.mul_assoc, hU, Matrix.mul_assoc D W.transpose W, hW]
  have hBA : B.transpose * A = D := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hDT] using
      congrArg Matrix.transpose hAB
  have hAD : (A * D).transpose * (A * D) = D * D := by
    rw [Matrix.transpose_mul, hDT, Matrix.mul_assoc D A.transpose (A * D),
      ← Matrix.mul_assoc A.transpose A D, hA, one_mul]
  have hADB : (A * D).transpose * B = D * D := by
    rw [Matrix.transpose_mul, hDT, Matrix.mul_assoc, hAB]
  have hBAD : B.transpose * (A * D) = D * D := by
    rw [← Matrix.mul_assoc, hBA]
  have hres : (B - A * D).transpose * (B - A * D) = 1 - D * D := by
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, hB, hADB, hBAD, hAD,
      sub_self, sub_zero]
  have hc1 (j : Fin d) : c j ≤ 1 := by
    have hj : 0 ≤ ((B - A * D).transpose * (B - A * D)) j j := by
      rw [Matrix.mul_apply]
      change 0 ≤ ∑ k, (B - A * D) k j * (B - A * D) k j
      exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
    rw [hres, hD, Matrix.diagonal_mul_diagonal] at hj
    change 0 ≤ (1 : Matrix (Fin d) (Fin d) ℝ) j j -
      Matrix.diagonal (fun i => c i * c i) j j at hj
    rw [Matrix.one_apply_eq, Matrix.diagonal_apply_eq] at hj
    nlinarith [hc0 j, sq_nonneg (c j - 1)]
  have hright {m : ℕ} (X : Matrix (Fin m) (Fin d) ℝ) :
      frobeniusNorm (X * W.transpose) ^ (2 : ℕ) = frobeniusNorm X ^ (2 : ℕ) := by
    rw [hF, hF, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc W X.transpose (X * W.transpose),
      ← Matrix.mul_assoc X.transpose X W.transpose, Matrix.trace_mul_comm W,
      Matrix.mul_assoc, hW, mul_one]
  have hleft : (U * D).transpose * (U * D) = D.transpose * D := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc D.transpose U.transpose (U * D),
      ← Matrix.mul_assoc U.transpose U D, hU, one_mul]
  have hMsq : frobeniusNorm M ^ (2 : ℕ) = ∑ j, c j ^ (2 : ℕ) := by
    calc
      _ = frobeniusNorm (U * D) ^ (2 : ℕ) := by rw [hM, hright]
      _ = frobeniusNorm D ^ (2 : ℕ) := by rw [hF, hF, hleft]
      _ = _ := by rw [hD, hFdiag]
  have hsin (j : Fin d) : Real.sin (Real.arccos (c j)) ^ (2 : ℕ) = 1 - c j ^ (2 : ℕ) := by
    have ht := Real.sin_sq_add_cos_sq (Real.arccos (c j))
    rw [Real.cos_arccos (by linarith [hc0 j]) (hc1 j)] at ht
    linarith
  have hSsq : frobeniusNorm S ^ (2 : ℕ) = (d : ℝ) - frobeniusNorm M ^ (2 : ℕ) := by
    rw [hS, hFdiag, hMsq]
    simp [hsin, Finset.sum_sub_distrib]
  have hnonneg {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ frobeniusNorm X := by
    unfold frobeniusNorm
    exact Real.sqrt_nonneg _
  let O := U * W.transpose
  have hO : O.transpose * O = 1 := by
    dsimp only [O]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U.transpose U W.transpose, hU, one_mul, hWW]
  have hdiff : Vhat * O - V = (A - B) * W.transpose := by
    simp only [A, B, O, Matrix.sub_mul, Matrix.mul_assoc, hWW, Matrix.mul_one]
  have hdiffSq : frobeniusNorm (Vhat * O - V) ^ (2 : ℕ) =
      (d : ℝ) - (∑ j, c j) - ((∑ j, c j) - (d : ℝ)) := by
    rw [hdiff, hright, hF]
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, hA, hB, hAB, hBA,
      Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, hD, Matrix.trace_diagonal]
  have hsum : (∑ j, c j ^ (2 : ℕ)) ≤ ∑ j, c j := by
    apply Finset.sum_le_sum
    intro j _
    nlinarith only [mul_nonneg (hc0 j) (sub_nonneg.mpr (hc1 j))]
  refine ⟨O, hO, ?_, ?_⟩
  · apply (sq_le_sq₀ (hnonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hnonneg S))).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hdiffSq, hSsq, hMsq]
    linarith only [hsum]
  · rw [← hSsq, Real.sqrt_sq (hnonneg S)]
  /- @proof-region region.target-node.session.c1cdcff5baf0e011 end -/

end Statlib.Imported

