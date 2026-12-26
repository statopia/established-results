import Lean
import ProverJobs.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4.Vocabulary
import ProverJobs.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4.Base

namespace PaperProofTasks.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4

open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem finite_sample_risk_minimizer_fdff5bf9 : ∀ (d : ℕ) (hd : 0 < d)
    (alphaSq : ℝ) (h_alphaSq : 0 < alphaSq)
    (gammaP : ℝ) (h_gammaP : 0 < gammaP)
    (S Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosSemidef) (hSigma : Sigma.PosSemidef),
    let T : ℝ → Matrix (Fin d) (Fin d) ℝ :=
      fun lam => (S + lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹
    let A : ℝ → ℝ := fun lam =>
      ((d : ℝ)⁻¹) * Matrix.trace (Sigma * T lam)
    let B : ℝ → ℝ := fun lam =>
      ((d : ℝ)⁻¹) * Matrix.trace (Sigma * (T lam * T lam))
    let f : ℝ → ℝ := fun lam =>
      1 + gammaP * A lam + lam * (lam * alphaSq - gammaP) * B lam
    ∀ lam : ℝ, 0 < lam → f (gammaP / alphaSq) ≤ f lam := by
  /- @proof-region region.target-node.session.3c607f613d12f5f5 begin -/
  intro d hd alphaSq h_alphaSq gammaP h_gammaP S Sigma hS hSigma
  dsimp only
  intro lam hlam
  let beta : ℝ := gammaP / alphaSq
  let Tf : ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun l => (S + l • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹
  have hMpos : ∀ l : ℝ, 0 < l →
      (S + l • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
    intro l hl
    have hI : (l • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
      Matrix.PosDef.smul Matrix.PosDef.one hl
    simpa only [add_comm] using hI.add_posSemidef hS
  have hTpos : ∀ l : ℝ, 0 < l → (Tf l).PosDef :=
    fun l hl => (hMpos l hl).inv
  have hTpsd : ∀ l : ℝ, 0 < l → (Tf l).PosSemidef :=
    fun l hl => (hTpos l hl).posSemidef
  have hdet : ∀ l : ℝ, 0 < l →
      IsUnit (S + l • (1 : Matrix (Fin d) (Fin d) ℝ)).det := by
    intro l hl
    exact (Matrix.isUnit_iff_isUnit_det _).mp (hMpos l hl).isUnit
  have hMmulT : ∀ l : ℝ, 0 < l →
      (S + l • (1 : Matrix (Fin d) (Fin d) ℝ)) * Tf l = 1 := by
    intro l hl
    simpa only [Tf] using
      Matrix.mul_nonsing_inv (S + l • (1 : Matrix (Fin d) (Fin d) ℝ)) (hdet l hl)
  have hTmulM : ∀ l : ℝ, 0 < l →
      Tf l * (S + l • (1 : Matrix (Fin d) (Fin d) ℝ)) = 1 := by
    intro l hl
    simpa only [Tf] using
      Matrix.nonsing_inv_mul (S + l • (1 : Matrix (Fin d) (Fin d) ℝ)) (hdet l hl)
  have hStcomm : ∀ l : ℝ, 0 < l → S * Tf l = Tf l * S := by
    intro l hl
    have hleft : S * Tf l + l • Tf l = 1 := by
      have h := hMmulT l hl
      rw [Matrix.add_mul] at h
      simpa only [Matrix.smul_mul, Matrix.one_mul] using h
    have hright : Tf l * S + l • Tf l = 1 := by
      have h := hTmulM l hl
      rw [Matrix.mul_add] at h
      simpa only [Matrix.mul_smul, Matrix.mul_one] using h
    have hlS : S * Tf l = 1 - l • Tf l := eq_sub_iff_add_eq.mpr hleft
    have hrS : Tf l * S = 1 - l • Tf l := eq_sub_iff_add_eq.mpr hright
    exact hlS.trans hrS.symm
  have hTsub : ∀ l b : ℝ, 0 < l → 0 < b →
      Tf l - Tf b = (b - l) • (Tf l * Tf b) := by
    intro l b hl hb
    have hMb := hMmulT b hb
    have hTlMl := hTmulM l hl
    have hMdiff : (S + b • (1 : Matrix (Fin d) (Fin d) ℝ))
        - (S + l • (1 : Matrix (Fin d) (Fin d) ℝ))
        = (b - l) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [add_sub_add_left_eq_sub, ← sub_smul]
    calc
      Tf l - Tf b
          = Tf l * 1 - 1 * Tf b := by rw [Matrix.mul_one, Matrix.one_mul]
      _ = Tf l * ((S + b • 1) * Tf b)
            - (Tf l * (S + l • 1)) * Tf b := by rw [hMb, hTlMl]
      _ = (Tf l * (S + b • 1) - Tf l * (S + l • 1)) * Tf b := by
            rw [← Matrix.mul_assoc, ← Matrix.sub_mul]
      _ = (Tf l * ((S + b • 1) - (S + l • 1))) * Tf b := by
            rw [Matrix.mul_sub]
      _ = (Tf l * ((b - l) • (1 : Matrix (Fin d) (Fin d) ℝ))) * Tf b := by
            rw [hMdiff]
      _ = ((b - l) • Tf l) * Tf b := by
            simp only [Matrix.mul_smul, Matrix.mul_one]
      _ = (b - l) • (Tf l * Tf b) := by
            rw [Matrix.smul_mul]
  have hTTcomm : ∀ l b : ℝ, 0 < l → 0 < b →
      Tf l * Tf b = Tf b * Tf l := by
    intro l b hl hb
    by_cases hlb : l = b
    · subst b
      rfl
    · have h1 := hTsub l b hl hb
      have h2 := hTsub b l hb hl
      have h3 : Tf l - Tf b = (b - l) • (Tf b * Tf l) := by
        calc
          Tf l - Tf b = -(Tf b - Tf l) := by abel
          _ = -((l - b) • (Tf b * Tf l)) := by rw [h2]
          _ = (b - l) • (Tf b * Tf l) := by
                rw [← neg_smul]
                have hneg : -(l - b) = b - l := by ring
                rw [hneg]
      have hscalar : (b - l) • (Tf l * Tf b) = (b - l) • (Tf b * Tf l) := by
        rw [← h1, h3]
      have hne : b - l ≠ 0 := sub_ne_zero.mpr (Ne.symm hlb)
      have hcancel := congrArg (fun X : Matrix (Fin d) (Fin d) ℝ => (b - l)⁻¹ • X) hscalar
      simpa [smul_smul, hne] using hcancel
  have trace_mul_nonneg : ∀ {M N : Matrix (Fin d) (Fin d) ℝ},
      M.PosSemidef → N.PosSemidef → 0 ≤ Matrix.trace (M * N) := by
    intro M N hM hN
    obtain ⟨B, rfl⟩ := (Matrix.posSemidef_iff_eq_conjTranspose_mul_self).mp hN
    have hcyc : Matrix.trace (M * (B.conjTranspose * B))
        = Matrix.trace (B * M * B.conjTranspose) := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    have hPSD : (B * M * B.conjTranspose).PosSemidef := by
      simpa using hM.conjTranspose_mul_mul_same B.conjTranspose
    rw [hcyc]
    exact hPSD.trace_nonneg
  have hKpsd : ∀ l b : ℝ, 0 < l → 0 < b →
      (Tf l * Tf l * S * Tf b).PosSemidef := by
    intro l b hl hb
    have hTl2 : (Tf l * Tf l).PosSemidef :=
      (Matrix.PosSemidef.commute_iff (hTpsd l hl) (hTpsd l hl)).mp (Commute.refl _)
    have hcomm1 : (Tf l * Tf l) * S = S * (Tf l * Tf l) := by
      calc
        (Tf l * Tf l) * S = Tf l * (S * Tf l) := by
          rw [Matrix.mul_assoc, ← hStcomm l hl, ← Matrix.mul_assoc]
        _ = (S * Tf l) * Tf l := by rw [← Matrix.mul_assoc, ← hStcomm l hl]
        _ = S * (Tf l * Tf l) := by rw [Matrix.mul_assoc]
    have hTS : ((Tf l * Tf l) * S).PosSemidef :=
      (Matrix.PosSemidef.commute_iff hTl2 hS).mp hcomm1
    have hcomm2 : (Tf l * Tf l * S) * Tf b = Tf b * (Tf l * Tf l * S) := by
      calc
        Tf l * Tf l * S * Tf b
            = Tf l * Tf l * (S * Tf b) := by rw [Matrix.mul_assoc]
        _ = Tf l * Tf l * (Tf b * S) := by rw [hStcomm b hb]
        _ = (Tf l * Tf l * Tf b) * S := by
              rw [← Matrix.mul_assoc]
        _ = (Tf b * (Tf l * Tf l)) * S := by
              have h': (Tf l * Tf l) * Tf b = Tf b * (Tf l * Tf l) := by
                calc
                  (Tf l * Tf l) * Tf b = Tf l * (Tf l * Tf b) := by rw [Matrix.mul_assoc]
                  _ = Tf l * (Tf b * Tf l) := by rw [hTTcomm l b hl hb]
                  _ = (Tf l * Tf b) * Tf l := by rw [← Matrix.mul_assoc]
                  _ = (Tf b * Tf l) * Tf l := by rw [hTTcomm l b hl hb]
                  _ = Tf b * (Tf l * Tf l) := by rw [Matrix.mul_assoc]
              rw [h']
        _ = Tf b * (Tf l * Tf l * S) := by rw [Matrix.mul_assoc]
    exact (Matrix.PosSemidef.commute_iff hTS (hTpsd b hb)).mp hcomm2
  let Q : ℝ → Matrix (Fin d) (Fin d) ℝ := fun l =>
    gammaP • Tf l + (l * (l * alphaSq - gammaP)) • (Tf l * Tf l)
  have hbeta_pos : 0 < beta := by
    dsimp [beta]
    exact div_pos h_gammaP h_alphaSq
  have hgamma_beta : gammaP = alphaSq * beta := by
    dsimp [beta]
    field_simp [ne_of_gt h_alphaSq]
  have hQbeta : Q beta = gammaP • Tf beta := by
    have hzero : beta * (beta * alphaSq - gammaP) = 0 := by
      rw [hgamma_beta]
      ring
    simp only [Q, hzero, zero_smul, add_zero]
  have hQdiff : ∀ l : ℝ, 0 < l →
      Q l - Q beta = (alphaSq * (l - beta) ^ 2) •
        (Tf l * Tf l * S * Tf beta) := by
    intro l hl
    have hQform : Q l - Q beta = gammaP • (Tf l - Tf beta)
        + (l * (l * alphaSq - gammaP)) • (Tf l * Tf l) := by
      rw [hQbeta]
      dsimp only [Q]
      rw [smul_sub]
      abel
    have hcoef : l * (l * alphaSq - gammaP)
        = alphaSq * l * (l - beta) := by
      rw [hgamma_beta]
      ring
    have hstep2 : Q l - Q beta =
        (alphaSq * beta) • (Tf l - Tf beta)
          + (alphaSq * l * (l - beta)) • (Tf l * Tf l) := by
      rw [hQform, hcoef, hgamma_beta]
    have hstep3 : Q l - Q beta =
        (alphaSq * beta) • ((beta - l) • (Tf l * Tf beta))
          + (alphaSq * l * (l - beta)) • (Tf l * Tf l) := by
      rw [hstep2, hTsub l beta hl hbeta_pos]
    have hscalar1 : alphaSq * beta * (beta - l)
        = (alphaSq * (l - beta)) * (-beta) := by ring
    have hscalar2 : alphaSq * l * (l - beta)
        = (alphaSq * (l - beta)) * l := by ring
    have hstep4 : Q l - Q beta =
        (alphaSq * (l - beta)) •
          ((-beta) • (Tf l * Tf beta) + l • (Tf l * Tf l)) := by
      rw [hstep3]
      rw [smul_smul, hscalar1, hscalar2]
      simp only [smul_add, smul_smul]
    have hstep5 : Q l - Q beta =
        (alphaSq * (l - beta)) •
          (Tf l * ((-beta) • Tf beta + l • Tf l)) := by
      rw [hstep4]
      congr 1
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
    have hT_lS_add : Tf l * S + l • Tf l = 1 := by
      have h := hTmulM l hl
      rw [Matrix.mul_add] at h
      simpa only [Matrix.mul_smul, Matrix.mul_one] using h
    have hT_lS : Tf l * S = 1 - l • Tf l := eq_sub_iff_add_eq.mpr hT_lS_add
    have hsplit : (-beta) • Tf beta + l • Tf l
        = l • (Tf l - Tf beta) + (l - beta) • Tf beta := by
      rw [smul_sub, sub_smul, neg_smul]
      abel
    have hinner2 : (-l) • (Tf l * Tf beta) + Tf beta
        = (1 - l • Tf l) * Tf beta := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, neg_smul]
      abel
    have hinner : (-beta) • Tf beta + l • Tf l
        = (l - beta) • (Tf l * S * Tf beta) := by
      calc
        (-beta) • Tf beta + l • Tf l
            = l • (Tf l - Tf beta) + (l - beta) • Tf beta := hsplit
        _ = l • ((beta - l) • (Tf l * Tf beta))
              + (l - beta) • Tf beta := by
                rw [hTsub l beta hl hbeta_pos]
        _ = (l * (beta - l)) • (Tf l * Tf beta)
              + (l - beta) • Tf beta := by rw [smul_smul]
        _ = (l - beta) •
              (((-l) • (Tf l * Tf beta)) + Tf beta) := by
                rw [smul_add, smul_smul]
                have hcoef3 : l * (beta - l) = (l - beta) * (-l) := by ring
                rw [hcoef3]
        _ = (l - beta) • ((1 - l • Tf l) * Tf beta) := by rw [hinner2]
        _ = (l - beta) • ((Tf l * S) * Tf beta) := by rw [← hT_lS]
    have hstep6 : Q l - Q beta =
        (alphaSq * (l - beta)) •
          (Tf l * ((l - beta) • (Tf l * S * Tf beta))) := by
      rw [hstep5, hinner]
    calc
      Q l - Q beta
          = (alphaSq * (l - beta)) •
              (Tf l * ((l - beta) • (Tf l * S * Tf beta))) := hstep6
      _ = ((alphaSq * (l - beta)) * (l - beta)) •
              (Tf l * (Tf l * S * Tf beta)) := by
            rw [Matrix.mul_smul, smul_smul]
      _ = (alphaSq * (l - beta) ^ 2) •
              (Tf l * Tf l * S * Tf beta) := by
            have hsc : (alphaSq * (l - beta)) * (l - beta)
                = alphaSq * (l - beta) ^ 2 := by ring
            rw [hsc]
            congr 1
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have hfQ : ∀ l : ℝ,
      1 + gammaP * ((d : ℝ)⁻¹ * Matrix.trace (Sigma * Tf l))
        + l * (l * alphaSq - gammaP) *
            ((d : ℝ)⁻¹ * Matrix.trace (Sigma * (Tf l * Tf l)))
      = 1 + (d : ℝ)⁻¹ * Matrix.trace (Sigma * Q l) := by
    intro l
    dsimp only [Q]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul]
    ring
  have htr_sub : Matrix.trace (Sigma * Q lam) - Matrix.trace (Sigma * Q beta)
      = Matrix.trace (Sigma * (Q lam - Q beta)) := by
    rw [← Matrix.trace_sub, ← Matrix.mul_sub]
  have hf_diff :
      (1 + gammaP * ((d : ℝ)⁻¹ * Matrix.trace (Sigma * Tf lam))
        + lam * (lam * alphaSq - gammaP) *
            ((d : ℝ)⁻¹ * Matrix.trace (Sigma * (Tf lam * Tf lam))))
      - (1 + gammaP * ((d : ℝ)⁻¹ * Matrix.trace (Sigma * Tf beta))
        + beta * (beta * alphaSq - gammaP) *
            ((d : ℝ)⁻¹ * Matrix.trace (Sigma * (Tf beta * Tf beta))))
      = (d : ℝ)⁻¹ * Matrix.trace (Sigma * (Q lam - Q beta)) := by
    rw [hfQ lam, hfQ beta]
    rw [add_sub_add_left_eq_sub, ← mul_sub, htr_sub]
  have hDpsd : (Q lam - Q beta).PosSemidef := by
    rw [hQdiff lam hlam]
    exact Matrix.PosSemidef.smul (hKpsd lam beta hlam hbeta_pos)
      (mul_nonneg h_alphaSq.le (sq_nonneg (lam - beta)))
  have htrD : 0 ≤ Matrix.trace (Sigma * (Q lam - Q beta)) :=
    trace_mul_nonneg hSigma hDpsd
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdinv : 0 ≤ (d : ℝ)⁻¹ := le_of_lt (inv_pos.mpr hdpos)
  change (1 + gammaP * ((d : ℝ)⁻¹ * Matrix.trace (Sigma * Tf beta))
      + beta * (beta * alphaSq - gammaP) *
          ((d : ℝ)⁻¹ * Matrix.trace (Sigma * (Tf beta * Tf beta))))
    ≤ (1 + gammaP * ((d : ℝ)⁻¹ * Matrix.trace (Sigma * Tf lam))
      + lam * (lam * alphaSq - gammaP) *
          ((d : ℝ)⁻¹ * Matrix.trace (Sigma * (Tf lam * Tf lam))))
  rw [← sub_nonneg, hf_diff]
  exact mul_nonneg hdinv htrD
  /- @proof-region region.target-node.session.3c607f613d12f5f5 end -/

end Statlib.Imported

