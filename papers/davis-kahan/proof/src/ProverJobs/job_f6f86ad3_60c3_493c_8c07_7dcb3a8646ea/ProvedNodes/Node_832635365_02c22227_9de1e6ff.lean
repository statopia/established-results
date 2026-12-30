import Lean
import ProverJobs.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea.Vocabulary
import ProverJobs.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea.Base
import ProverJobs.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea.ProvedNodes.Node_2674409393_63ee6e12_dd528f34
import ProverJobs.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea.ExternalNodes.Node_2c101ce75cbe40dab092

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
theorem projected_residual_lower_02c22227 : ∀ {p r s : ℕ}
    (Sigma : Matrix (Fin p) (Fin p) ℝ) (hSigma : Sigma.IsHermitian)
    (hr : 1 ≤ r) (hrs : r ≤ s) (hs : s ≤ p)
    (hgap : 0 < davisKahanGap (davisKahanEigenvalues hSigma) r s hr hrs hs)
    (hgapFinite : davisKahanGap (davisKahanEigenvalues hSigma) r s hr hrs hs < ⊤)
    (V Vhat : Matrix (Fin p) (Fin (s - r + 1)) ℝ)
    (hV : V.transpose * V = 1) (hVhat : Vhat.transpose * Vhat = 1)
    (hEig : ∀ j : Fin (s - r + 1),
      Sigma.mulVec (V.col j) =
        davisKahanEigenvalues hSigma (davisKahanBlockIndex hr hrs hs j) • V.col j),
    let d : ℕ := s - r + 1
    let delta : ℝ := (davisKahanGap (davisKahanEigenvalues hSigma) r s hr hrs hs).toReal
    let Lambda : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun j : Fin d =>
      davisKahanEigenvalues hSigma (davisKahanBlockIndex hr hrs hs j))
    delta * Real.sqrt ((d : ℝ) -
        (Statlib.HighDim.MatrixAnalysis.frobeniusNorm (Vhat.transpose * V)) ^ (2 : ℕ)) ≤
      Statlib.HighDim.MatrixAnalysis.frobeniusNorm (Vhat * Lambda - Sigma * Vhat) := by
  /- @proof-region region.target-node.session.d4b4d4059e35afe1 begin -/
  classical
  intro p r s Sigma hSigma hr hrs hs hgap hgapFinite V Vhat hV hVhat hEig d delta Lambda
  let J := {i : Fin p // i.val < r - 1 ∨ s ≤ i.val}
  obtain ⟨W, _, hproj, hSW, hsep⟩ :=
    population_complement_63ee6e12 Sigma hSigma hr hrs hs hgap hgapFinite V hV hEig
  let D : Matrix J J ℝ := Matrix.diagonal (fun i : J => davisKahanEigenvalues hSigma i.val)
  let R : Matrix (Fin p) (Fin d) ℝ := Vhat * Lambda - Sigma * Vhat
  let X : Matrix J (Fin d) ℝ := W.transpose * Vhat
  have hdelta : 0 ≤ delta := EReal.toReal_nonneg (le_of_lt hgap)
  have hsym : Sigma.transpose = Sigma := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hSigma.eq
  have hWS : W.transpose * Sigma = D * W.transpose := by
    change Sigma * W = W * D at hSW
    simpa only [Matrix.transpose_mul, hsym, D, Matrix.diagonal_transpose] using
      congrArg Matrix.transpose hSW
  have hR : W.transpose * R = X * Lambda - D * X := by
    unfold R X
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hWS]
    simp only [Matrix.mul_assoc]
  have hgram : ∀ A : Matrix (Fin p) (Fin d) ℝ,
      (V.transpose * A).transpose * (V.transpose * A) +
        (W.transpose * A).transpose * (W.transpose * A) = A.transpose * A := by
    intro A
    calc
      _ = A.transpose * ((V * V.transpose + W * W.transpose) * A) := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.add_mul,
          Matrix.mul_add, Matrix.mul_assoc]
      _ = _ := by rw [hproj, Matrix.one_mul]
  have htrace : ∀ {ι : Type} [Fintype ι] (A : Matrix ι (Fin d) ℝ),
      (A.transpose * A).trace = ∑ j, ∑ i, A i j ^ 2 := by
    intro ι _ A
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, pow_two]
  have htrace_nonneg : ∀ {ι : Type} [Fintype ι] (A : Matrix ι (Fin d) ℝ),
      0 ≤ (A.transpose * A).trace := by
    intro ι _ A
    rw [htrace]
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hfrob : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ),
      frobeniusNorm A ^ 2 = (A.transpose * A).trace := by
    intro m n A
    rw [(Statlib.HighDim.MatrixAnalysis.frobenius_norm_svd_relation A).2.2]
    unfold frobeniusNorm
    apply Real.sq_sqrt
    positivity
  have hmass : (X.transpose * X).trace = (d : ℝ) - frobeniusNorm (Vhat.transpose * V) ^ 2 := by
    have h := congrArg Matrix.trace (hgram Vhat)
    rw [Matrix.trace_add, hVhat, Matrix.trace_one, Fintype.card_fin] at h
    have hv : ((V.transpose * Vhat).transpose * (V.transpose * Vhat)).trace =
        frobeniusNorm (Vhat.transpose * V) ^ 2 := by
      rw [hfrob, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.trace_mul_comm]
    rw [hv] at h
    change (X.transpose * X).trace = _
    change _ + (X.transpose * X).trace = _ at h
    linarith
  have hcontract : ((W.transpose * R).transpose * (W.transpose * R)).trace ≤
      frobeniusNorm R ^ 2 := by
    have h := congrArg Matrix.trace (hgram R)
    rw [Matrix.trace_add] at h
    rw [hfrob]
    linarith [htrace_nonneg (V.transpose * R)]
  have hentry (i : J) (j : Fin d) : (W.transpose * R) i j =
      (davisKahanEigenvalues hSigma (davisKahanBlockIndex hr hrs hs j) -
        davisKahanEigenvalues hSigma i.val) * X i j := by
    rw [hR]
    simp only [Matrix.sub_apply, Lambda, D, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  have hlower : delta ^ 2 * (X.transpose * X).trace ≤
      ((W.transpose * R).transpose * (W.transpose * R)).trace := by
    rw [htrace, htrace, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [hentry, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq.mpr (by simpa only [abs_of_nonneg hdelta] using hsep i j)) (sq_nonneg _)
  have hmass_nonneg : 0 ≤ (d : ℝ) - frobeniusNorm (Vhat.transpose * V) ^ 2 :=
    hmass ▸ htrace_nonneg X
  change delta * Real.sqrt ((d : ℝ) - frobeniusNorm (Vhat.transpose * V) ^ 2) ≤ frobeniusNorm R
  apply le_trans (le_abs_self _)
  apply abs_le_of_sq_le_sq _ (by unfold frobeniusNorm; positivity)
  rw [mul_pow, Real.sq_sqrt hmass_nonneg, ← hmass]
  exact hlower.trans hcontract
  /- @proof-region region.target-node.session.d4b4d4059e35afe1 end -/

end Statlib.Imported

