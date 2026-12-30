import Lean
import ProverJobs.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea.Vocabulary
import ProverJobs.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea.Base
import ProverJobs.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea.ProvedNodes.Node_1825984943_3d85b6da_794551c0
import ProverJobs.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea.ProvedNodes.Node_2574872043_5f47cf95_7bb91b1d
import ProverJobs.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea.ProvedNodes.Node_3741808677_4f73b988_6ac9c664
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
theorem population_residual_upper_f6c62f25 : ∀ {p r s : ℕ}
    (Sigma Sigmahat : Matrix (Fin p) (Fin p) ℝ)
    (hSigma : Sigma.IsHermitian) (hSigmahat : Sigmahat.IsHermitian)
    (hr : 1 ≤ r) (hrs : r ≤ s) (hs : s ≤ p)
    (Vhat : Matrix (Fin p) (Fin (s - r + 1)) ℝ)
    (hVhat : Vhat.transpose * Vhat = 1)
    (hEigHat : ∀ j : Fin (s - r + 1),
      Sigmahat.mulVec (Vhat.col j) =
        davisKahanEigenvalues hSigmahat (davisKahanBlockIndex hr hrs hs j) • Vhat.col j),
    let d : ℕ := s - r + 1
    let E : Matrix (Fin p) (Fin p) ℝ := Sigmahat - Sigma
    let Lambda : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.diagonal fun j : Fin d =>
        davisKahanEigenvalues hSigma (davisKahanBlockIndex hr hrs hs j)
    Statlib.HighDim.MatrixAnalysis.frobeniusNorm (Vhat * Lambda - Sigma * Vhat) ≤
      2 * min (Real.sqrt (d : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) E‖)
        (Statlib.HighDim.MatrixAnalysis.frobeniusNorm E) := by
  /- @proof-region region.target-node.session.5c80ba9d23d4a191 begin -/
  intro p r s Sigma Sigmahat hSigma hSigmahat hr hrs hs Vhat hVhat hEigHat d E Λ
  have hp : 1 ≤ p := hr.trans (hrs.trans hs)
  let b : Fin d → Fin p := davisKahanBlockIndex hr hrs hs
  let Λhat : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.diagonal fun j => davisKahanEigenvalues hSigmahat (b j)
  have heig : Sigmahat * Vhat = Vhat * Λhat := by
    ext i j
    rw [show (Vhat * Λhat) i j = _ from Matrix.mul_diagonal _ _ _ _]
    have h := congrFun (hEigHat j) i
    change (Sigmahat * Vhat) i j = _ at h
    exact h.trans (mul_comm _ _)
  have hres : Vhat * Λ - Sigma * Vhat = E * Vhat - Vhat * (Λhat - Λ) := by
    change _ = (Sigmahat - Sigma) * Vhat - _
    rw [Matrix.sub_mul, Matrix.mul_sub, heig]
    abel
  have hEV : frobeniusNorm (E * Vhat) ≤ frobeniusNorm E := by
    have h := (PaperProofTasks.job_paper_f960fd04eb7242c796c2f83f798bf670.Statlib.Imported.paper_f960fd04eb7242c796c2f83f798bf670
      E (1 : Matrix (Fin p) (Fin p) ℝ) Vhat).1 (by simp) hVhat
    simpa only [Matrix.transpose_one, Matrix.one_mul] using h
  have hVD : frobeniusNorm (Vhat * (Λhat - Λ)) = frobeniusNorm (Λhat - Λ) := by
    have h := (PaperProofTasks.job_paper_f960fd04eb7242c796c2f83f798bf670.Statlib.Imported.paper_f960fd04eb7242c796c2f83f798bf670
      (Λhat - Λ) Vhat.transpose (1 : Matrix (Fin d) (Fin d) ℝ)).2
      (by simpa only [Matrix.transpose_transpose] using hVhat) (by simp)
    simpa only [Matrix.transpose_transpose, Matrix.mul_one] using h
  have hf : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ),
      frobeniusNorm A = Real.sqrt (∑ i, ∑ j, (A i j)^2) := by
    intro m n A
    rfl
  let δ : Fin p → ℝ := fun i => davisKahanEigenvalues hSigmahat i - davisKahanEigenvalues hSigma i
  have hδ : Λhat - Λ = Matrix.diagonal (δ ∘ b) := by
    exact Matrix.diagonal_sub _ _
  have hdiag : frobeniusNorm (Λhat - Λ) = Real.sqrt (∑ j, (δ (b j))^2) := by
    rw [hδ, hf]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp [Matrix.diagonal_apply, apply_ite (fun x : ℝ => x^2)]
  have hb : Function.Injective b := by
    intro i j hij
    have hv := congrArg Fin.val hij
    change r - 1 + i.val = r - 1 + j.val at hv
    exact Fin.ext (by omega)
  have hDF : frobeniusNorm (Λhat - Λ) ≤ frobeniusNorm E := by
    rw [hdiag, ← Real.sqrt_sq (by rw [hf]; exact Real.sqrt_nonneg _ : 0 ≤ frobeniusNorm E)]
    apply Real.sqrt_le_sqrt
    calc
      ∑ j, (δ (b j))^2 = ∑ i ∈ Finset.univ.image b, (δ i)^2 :=
        (Finset.sum_image (s := Finset.univ) (f := fun i => (δ i)^2) hb.injOn).symm
      _ ≤ ∑ i, (δ i)^2 := Finset.sum_le_sum_of_subset_of_nonneg (by simp)
        (fun i _ _ => sq_nonneg _)
      _ ≤ (frobeniusNorm E)^2 := statopia_math_node_1825984943_3d85b6da hp Sigmahat Sigma hSigmahat hSigma
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) E
  have hsum : ∀ (f : Fin d → ℝ), (∀ j, f j ≤ ‖T‖^2) →
      Real.sqrt (∑ j, f j) ≤ Real.sqrt (d : ℝ) * ‖T‖ := by
    intro f hf'
    calc
      Real.sqrt (∑ j, f j) ≤ Real.sqrt ((d : ℝ) * ‖T‖^2) := by
        apply Real.sqrt_le_sqrt
        calc
          ∑ j, f j ≤ ∑ _j : Fin d, ‖T‖^2 := Finset.sum_le_sum (fun j _ => hf' j)
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  have hDO : frobeniusNorm (Λhat - Λ) ≤ Real.sqrt (d : ℝ) * ‖T‖ := by
    rw [hdiag]
    apply hsum
    intro j
    have h : |δ (b j)| ≤ ‖T‖ :=
      real_hermitian_weyl_from_complex_5f47cf95 p hp Sigmahat Sigma hSigmahat hSigma (b j)
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 h
  have hEO : frobeniusNorm (E * Vhat) ≤ Real.sqrt (d : ℝ) * ‖T‖ := by
    rw [hf, Finset.sum_comm]
    apply hsum
    intro j
    let x : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (Vhat.col j)
    have hx : ‖x‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp only [x, Real.norm_eq_abs, sq_abs]
      have h := congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A j j) hVhat
      change (Vhat.transpose * Vhat) j j = (1 : Matrix (Fin d) (Fin d) ℝ) j j at h
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
      have hsx : (∑ i, (Vhat.col j i)^2) = 1 := by
        simpa only [Matrix.transpose_apply, pow_two] using h
      rw [hsx]
      norm_num
    have hTx := T.le_opNorm x
    rw [hx, mul_one] at hTx
    have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hTx
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa only [T, Matrix.ofLp_toEuclideanCLM, x, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs] using hsq
  have htri : frobeniusNorm (E * Vhat - Vhat * (Λhat - Λ)) ≤
      frobeniusNorm (E * Vhat) + frobeniusNorm (Vhat * (Λhat - Λ)) := by
    letI := Matrix.frobeniusNormedAddCommGroup (m := Fin p) (n := Fin d) (α := ℝ)
    have hnorm (A : Matrix (Fin p) (Fin d) ℝ) : ‖A‖ = frobeniusNorm A := by
      rw [Matrix.frobenius_norm_def, hf, Real.sqrt_eq_rpow]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
    simpa only [hnorm] using norm_sub_le (E * Vhat) (Vhat * (Λhat - Λ))
  rw [hres]
  rw [hVD] at htri
  change _ ≤ 2 * min (Real.sqrt (d : ℝ) * ‖T‖) (frobeniusNorm E)
  rw [min_def]
  split <;> linarith only [htri, hEV, hDF, hEO, hDO]
  /- @proof-region region.target-node.session.5c80ba9d23d4a191 end -/

end Statlib.Imported

