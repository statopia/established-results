import Lean
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Vocabulary
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Base

namespace PaperProofTasks.job_0c592e56_9f9e_42f9_a629_b90a2424207b

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem ridge_psd_weighted_resolvent_spectral_318a21c5 : ∀ (d : ℕ) (C : ℝ) (S Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosSemidef) (hSigma : Sigma.PosSemidef)
    (hUpper : (C • (1 : Matrix (Fin d) (Fin d) ℝ) - Sigma).PosSemidef),
    ∃ t w : Fin d → ℝ,
      (∀ i : Fin d, 0 ≤ t i ∧ 0 ≤ w i ∧ w i ≤ C) ∧
      (∀ x : ℝ, 0 < x →
        let Q : Matrix (Fin d) (Fin d) ℝ := (S + x • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹
        Matrix.trace (Sigma * Q) = (∑ i : Fin d, w i / (t i + x)) ∧
          Matrix.trace (Sigma * Q ^ (2 : ℕ)) =
            (∑ i : Fin d, w i / (t i + x) ^ (2 : ℕ))) := by
  /- @proof-region region.target-node.session.86df03d29428fbdc begin -/
  intro d C S Sigma hS hSigma hUpper
  let U : Matrix (Fin d) (Fin d) ℝ := ↑hS.isHermitian.eigenvectorUnitary
  let V : Matrix (Fin d) (Fin d) ℝ := U.conjTranspose
  have hUV : U * V = 1 := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hS.isHermitian.eigenvectorUnitary
  have hVU : V * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hS.isHermitian.eigenvectorUnitary
  let t := hS.isHermitian.eigenvalues
  have ht (i : Fin d) : 0 ≤ t i := hS.eigenvalues_nonneg i
  let B := V * Sigma * U
  let w (i : Fin d) := B i i
  have hB : B.PosSemidef := hSigma.conjTranspose_mul_mul_same U
  have hBc : (C • (1 : Matrix (Fin d) (Fin d) ℝ) - B).PosSemidef := by
    have h := hUpper.conjTranspose_mul_mul_same U
    change (V * (C • (1 : Matrix (Fin d) (Fin d) ℝ) - Sigma) * U).PosSemidef at h
    simpa only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hVU, B] using h
  refine ⟨t, w, ?_, ?_⟩
  · intro i
    refine ⟨ht i, hB.diag_nonneg, ?_⟩
    have hi : 0 ≤ (C • (1 : Matrix (Fin d) (Fin d) ℝ) - B) i i := hBc.diag_nonneg
    have hi' : 0 ≤ C - w i := by simpa [w] using hi
    linarith
  · intro x hx
    dsimp only
    let F (M : Matrix (Fin d) (Fin d) ℝ) := U * M * V
    have hFone : F 1 = 1 := by simp [F, hUV]
    have hFmul (A D : Matrix (Fin d) (Fin d) ℝ) : F A * F D = F (A * D) := by
      change (U * A * V) * (U * D * V) = U * (A * D) * V
      calc
        _ = U * A * (V * U) * D * V := by simp only [mul_assoc]
        _ = _ := by simp [hVU, mul_assoc]
    have hSdiag : S = F (Matrix.diagonal t) := by
      simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
        Matrix.star_eq_conjTranspose] using hS.isHermitian.spectral_theorem
    have hscalar (y : ℝ) : Matrix.diagonal (fun _ : Fin d => y) =
        y • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp
      · simp [hij]
    let a (i : Fin d) := t i + x
    have ha (i : Fin d) : a i ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (ht i) hx)
    have hshift : S + x • (1 : Matrix (Fin d) (Fin d) ℝ) = F (Matrix.diagonal a) := by
      calc
        _ = F (Matrix.diagonal t) + x • F 1 := by rw [← hSdiag, hFone]
        _ = F (Matrix.diagonal t + x • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
          simp only [F, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
        _ = _ := by rw [← hscalar x, Matrix.diagonal_add]
    let D := Matrix.diagonal (fun i => (a i)⁻¹)
    have hQ : (S + x • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = F D := by
      apply Matrix.inv_eq_right_inv
      rw [hshift, hFmul]
      have hdiag : Matrix.diagonal a * D = 1 := by
        dsimp only [D]
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1
        funext i
        simp [ha i]
      rw [hdiag, hFone]
    have htrace (b : Fin d → ℝ) :
        Matrix.trace (Sigma * F (Matrix.diagonal b)) = ∑ i : Fin d, w i * b i := by
      calc
        _ = Matrix.trace (((Sigma * U) * Matrix.diagonal b) * V) := by
          simp only [F, mul_assoc]
        _ = Matrix.trace (V * ((Sigma * U) * Matrix.diagonal b)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (B * Matrix.diagonal b) := by simp only [B, mul_assoc]
        _ = _ := by simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, w]
    rw [hQ]
    constructor
    · simpa only [div_eq_mul_inv] using htrace (fun i => (a i)⁻¹)
    · rw [pow_two, hFmul]
      have hDsq : D * D = Matrix.diagonal (fun i => ((a i) ^ (2 : ℕ))⁻¹) := by
        dsimp only [D]
        rw [Matrix.diagonal_mul_diagonal]
        congr 1
        funext i
        calc
          (a i)⁻¹ * (a i)⁻¹ = ((a i)⁻¹) ^ (2 : ℕ) := (pow_two _).symm
          _ = ((a i) ^ (2 : ℕ))⁻¹ := by rw [inv_pow]
      rw [hDsq]
      simpa only [div_eq_mul_inv] using htrace (fun i => ((a i) ^ (2 : ℕ))⁻¹)
  /- @proof-region region.target-node.session.86df03d29428fbdc end -/

end Statlib.Imported

