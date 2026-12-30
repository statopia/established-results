import Lean
import ProverJobs.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea.Vocabulary
import ProverJobs.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea.ProvedNodes
import ProverJobs.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea.Base

namespace PaperProofTasks.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Statlib.HighDim.MatrixAnalysis (frobeniusNorm singularValues)

theorem Theorem_2 {p r s : ℕ}
    (Sigma Sigmahat : Matrix (Fin p) (Fin p) ℝ)
    (hSigma : Sigma.IsHermitian) (hSigmahat : Sigmahat.IsHermitian)
    (hr : 1 ≤ r) (hrs : r ≤ s) (hs : s ≤ p)
    (hgap : 0 < davisKahanGap (davisKahanEigenvalues hSigma) r s hr hrs hs)
    (V Vhat : Matrix (Fin p) (Fin (s - r + 1)) ℝ)
    (hV : V.transpose * V = 1) (hVhat : Vhat.transpose * Vhat = 1)
    (hEig : ∀ j : Fin (s - r + 1),
      Sigma.mulVec (V.col j) =
        davisKahanEigenvalues hSigma (davisKahanBlockIndex hr hrs hs j) • V.col j)
    (hEigHat : ∀ j : Fin (s - r + 1),
      Sigmahat.mulVec (Vhat.col j) =
        davisKahanEigenvalues hSigmahat (davisKahanBlockIndex hr hrs hs j) • Vhat.col j) :
    let d : ℕ := s - r + 1
    let gap : EReal := davisKahanGap (davisKahanEigenvalues hSigma) r s hr hrs hs
    let E : Matrix (Fin p) (Fin p) ℝ := Sigmahat - Sigma
    let perturbation : ℝ := min (Real.sqrt (d : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) E‖)
      (frobeniusNorm E)
    frobeniusNorm ((davisKahanAngles Vhat V).map Real.sin) ≤
        davisKahanDivideByGap (2 * perturbation) gap ∧
      ∃ O : Matrix (Fin d) (Fin d) ℝ, O.transpose * O = 1 ∧
        frobeniusNorm (Vhat * O - V) ≤
          davisKahanDivideByGap (Real.rpow (2 : ℝ) ((3 : ℝ) / 2) * perturbation) gap
:= by
  /- @proof-region region.root.e83ebf8b83ba begin -/
  classical
  intro d gap E perturbation
  let S := (davisKahanAngles Vhat V).map Real.sin
  obtain ⟨O, hO, halign, hmass⟩ := principal_angle_alignment_318c8343 V Vhat hV hVhat
  change frobeniusNorm (Vhat * O - V) ≤ Real.sqrt 2 * frobeniusNorm S at halign
  change frobeniusNorm S = Real.sqrt ((d : ℝ) - frobeniusNorm (Vhat.transpose * V) ^ 2) at hmass
  change frobeniusNorm S ≤ davisKahanDivideByGap (2 * perturbation) gap ∧
    ∃ O : Matrix (Fin d) (Fin d) ℝ, O.transpose * O = 1 ∧
      frobeniusNorm (Vhat * O - V) ≤ davisKahanDivideByGap (Real.rpow 2 (3 / 2) * perturbation) gap
  by_cases hg : gap = ⊤
  · have hl : ¬ 1 < r := by
      intro h
      have hf : gap < ⊤ := by
        dsimp only [gap, davisKahanGap]
        rw [dif_pos h]
        exact (min_le_left _ _).trans_lt (EReal.coe_lt_top _)
      exact (ne_of_lt hf) hg
    have hu : ¬ s < p := by
      intro h
      have hf : gap < ⊤ := by
        dsimp only [gap, davisKahanGap]
        rw [dif_pos h]
        exact (min_le_right _ _).trans_lt (EReal.coe_lt_top _)
      exact (ne_of_lt hf) hg
    have hd : p = d := by dsimp [d]; omega
    have hrow {a b : ℕ} (h : a = b) (W : Matrix (Fin a) (Fin b) ℝ)
        (hW : W.transpose * W = 1) : W * W.transpose = 1 := by
      subst b
      exact Statlib.HighDim.MatrixAnalysis.orth_square_mul_transpose W hW
    have hGram : (Vhat.transpose * V).transpose * (Vhat.transpose * V) = 1 := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Vhat Vhat.transpose V, hrow hd Vhat hVhat, Matrix.one_mul, hV]
    have htrace : frobeniusNorm (Vhat.transpose * V) ^ (2 : ℕ) = (d : ℝ) := by
      let M := Vhat.transpose * V
      change frobeniusNorm M ^ (2 : ℕ) = (d : ℝ)
      calc
        _ = (M.transpose * M).trace := by
          rw [(Statlib.HighDim.MatrixAnalysis.frobenius_norm_svd_relation M).2.2]
          unfold frobeniusNorm
          apply Real.sq_sqrt
          positivity
        _ = _ := by rw [show M.transpose * M = 1 from hGram, Matrix.trace_one, Fintype.card_fin]
    rw [htrace, sub_self, Real.sqrt_zero] at hmass
    simp only [davisKahanDivideByGap, if_pos hg]
    exact ⟨hmass.le, O, hO, by simpa only [hmass, mul_zero] using halign⟩
  · have hfinite : gap < ⊤ := lt_top_iff_ne_top.mpr hg
    have hδ : 0 < gap.toReal := EReal.toReal_pos hgap hg
    let Λ : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun j =>
      davisKahanEigenvalues hSigma (davisKahanBlockIndex hr hrs hs j)
    let R := Vhat * Λ - Sigma * Vhat
    have hlo : gap.toReal * frobeniusNorm S ≤ frobeniusNorm R := by
      rw [hmass]
      exact projected_residual_lower_02c22227 Sigma hSigma hr hrs hs hgap hfinite V Vhat hV hVhat hEig
    have hup : frobeniusNorm R ≤ 2 * perturbation :=
      population_residual_upper_f6c62f25 Sigma Sigmahat hSigma hSigmahat hr hrs hs Vhat hVhat hEigHat
    have hsine : frobeniusNorm S ≤ (2 * perturbation) / gap.toReal := by
      apply (le_div_iff₀ hδ).mpr
      rw [mul_comm (frobeniusNorm S)]
      exact hlo.trans hup
    have hpow : Real.rpow 2 (3 / 2) = Real.sqrt 2 * 2 := by
      change (2 : ℝ) ^ ((3 : ℝ) / 2) = Real.sqrt 2 * 2
      rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.sqrt_eq_rpow, Real.rpow_one]
    simp only [davisKahanDivideByGap, if_neg hg]
    refine ⟨hsine, O, hO, halign.trans ?_⟩
    calc
      Real.sqrt 2 * frobeniusNorm S ≤ Real.sqrt 2 * ((2 * perturbation) / gap.toReal) :=
        mul_le_mul_of_nonneg_left hsine (Real.sqrt_nonneg _)
      _ = _ := by rw [← mul_div_assoc, ← mul_assoc, ← hpow]
  /- @proof-region region.root.e83ebf8b83ba end -/

end Statlib.Imported

