import Statlib.HighDim.Concentration.GaussianQuadraticForm
import Lean
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Vocabulary
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Base

namespace PaperProofTasks.job_paper_890e1abc5f6f44b08ad0235c42a1ccae

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem hermitian_shift_inverse_4afeb4b3 : ∀ (n : ℕ) (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (z : ℂ) (b : ℝ) (hb : 0 < b)
    (hgap : ∀ j : Fin n, b ≤ ‖(hA.eigenvalues j : ℂ) - z‖),
    let U : Matrix (Fin n) (Fin n) ℂ := ↑hA.eigenvectorUnitary
    let shifted : Matrix (Fin n) (Fin n) ℂ := A - z • 1
    let R : Matrix (Fin n) (Fin n) ℂ := shifted⁻¹
    shifted.det ≠ 0 ∧
      R = U * Matrix.diagonal (fun j : Fin n => ((hA.eigenvalues j : ℂ) - z)⁻¹) *
        U.conjTranspose ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) R‖ ≤ b⁻¹ := by
  /- @proof-region region.target-node.session.64856751105bd0ad begin -/
  intro n hn A hA z b hb hgap U shifted R
  let d : Fin n → ℂ := fun j => (hA.eigenvalues j : ℂ) - z
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal d
  let E : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun j => (d j)⁻¹)
  let F : Matrix (Fin n) (Fin n) ℂ := U * E * U.conjTranspose
  have hd (j : Fin n) : d j ≠ 0 := by
    intro hj
    have h := hgap j
    change b ≤ ‖d j‖ at h
    rw [hj, norm_zero] at h
    exact (not_lt_of_ge h) hb
  have hUstarU : U.conjTranspose * U = 1 := by
    exact Matrix.UnitaryGroup.star_mul_self hA.eigenvectorUnitary
  have hUUstar : U * U.conjTranspose = 1 := by
    have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    rw [Unitary.coe_star] at h
    exact h
  have hzdiag : Matrix.diagonal (fun _ : Fin n => z) = z • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    have hs : (z • (fun _ : Fin n => (1 : ℂ))) = fun _ : Fin n => z := by
      funext j
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    rw [← hs, Matrix.diagonal_smul, Matrix.diagonal_one]
  have hD : D = Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) - z • 1 := by
    rw [← hzdiag, Matrix.diagonal_sub]
    rfl
  have hshift : shifted = U * D * U.conjTranspose := by
    let e := Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) hA.eigenvectorUnitary
    have he : e D = shifted := by
      change e D = A - z • 1
      rw [hD, map_sub, map_smul, map_one]
      rw [← hA.spectral_theorem]
    simpa only [e, Unitary.conjStarAlgAut_apply] using he.symm
  have hDE : D * E = 1 := by
    change Matrix.diagonal d * Matrix.diagonal (fun j => (d j)⁻¹) = 1
    rw [Matrix.diagonal_mul_diagonal]
    simp [hd, Matrix.diagonal_one]
  have hprod : shifted * F = 1 := by
    rw [hshift]
    change U * D * U.conjTranspose * (U * E * U.conjTranspose) = 1
    calc
      _ = U * D * (U.conjTranspose * U) * E * U.conjTranspose := by simp only [mul_assoc]
      _ = 1 := by rw [hUstarU, mul_one, mul_assoc U D E, hDE, mul_one, hUUstar]
  have hdet : shifted.det ≠ 0 := by
    have h := congrArg Matrix.det hprod
    rw [Matrix.det_mul, Matrix.det_one] at h
    intro hz
    simp [hz] at h
  have hR : R = F := by
    have hi := Matrix.nonsing_inv_mul shifted (isUnit_iff_ne_zero.mpr hdet)
    change R * shifted = 1 at hi
    calc
      R = R * (shifted * F) := by rw [hprod, mul_one]
      _ = F := by rw [← mul_assoc, hi, one_mul]
  refine ⟨hdet, hR, ?_⟩
  exact open scoped Matrix.Norms.L2Operator in by
    have hOne : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      intro j
      simp
    have hUnorm : ‖U‖ ≤ 1 := by
      rw [← hUstarU, Matrix.l2_opNorm_conjTranspose_mul_self] at hOne
      nlinarith [sq_nonneg (‖U‖ - 1)]
    have hUstarNorm : ‖U.conjTranspose‖ ≤ 1 := by
      rwa [Matrix.l2_opNorm_conjTranspose]
    have hE : ‖E‖ ≤ b⁻¹ := by
      change ‖Matrix.diagonal (fun j => (d j)⁻¹)‖ ≤ b⁻¹
      rw [Matrix.l2_opNorm_diagonal]
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro j
      rw [norm_inv]
      exact (inv_le_inv₀ (lt_of_lt_of_le hb (hgap j)) hb).mpr (hgap j)
    rw [hR, Matrix.l2_opNorm_toEuclideanCLM]
    change ‖U * E * U.conjTranspose‖ ≤ b⁻¹
    calc
      _ ≤ (‖U‖ * ‖E‖) * ‖U.conjTranspose‖ :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (1 * b⁻¹) * 1 := by gcongr
      _ = b⁻¹ := by simp
  /- @proof-region region.target-node.session.64856751105bd0ad end -/

end Statlib.Imported

