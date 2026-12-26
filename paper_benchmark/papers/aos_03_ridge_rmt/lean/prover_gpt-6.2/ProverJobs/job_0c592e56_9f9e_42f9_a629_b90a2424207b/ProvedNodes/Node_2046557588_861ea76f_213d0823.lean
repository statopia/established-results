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
theorem ridge_companion_stieltjes_eq_normalized_inverse_861ea76f : ∀ (r d : ℕ) (hr : 0 < r) (X : Matrix (Fin r) (Fin d) ℝ)
    (lam : ℝ) (hlam : 0 < lam),
    (ridgeStieltjes (ridgeCompanionSpectral X) (-(lam : ℂ))).re =
      (r : ℝ)⁻¹ * Matrix.trace
        ((ridgeCompanionCov X + lam • (1 : Matrix (Fin r) (Fin r) ℝ))⁻¹) := by
  /- @proof-region region.target-node.session.6b789a05b3404bd4 begin -/
  classical
  intro r d hr X lam hlam
  let K := ridgeCompanionCov X
  have hp : K.PosSemidef :=
    (Matrix.posSemidef_self_mul_conjTranspose X).smul
      (inv_nonneg.mpr (Nat.cast_nonneg r : (0 : ℝ) ≤ (r : ℝ)))
  let e := hp.isHermitian.eigenvalues
  have he (i : Fin r) : 0 ≤ e i := hp.eigenvalues_nonneg i
  let μ : Fin r → Measure ℝ := fun i => Measure.dirac (e i)
  have hm : (ridgeCompanionSpectral X).restrict (Set.Ici (0 : ℝ)) =
      (r : ENNReal)⁻¹ • Measure.sum μ := by
    change (((r : ENNReal)⁻¹ • ∑ i, μ i) : Measure ℝ).restrict _ = _
    rw [← Measure.sum_fintype, Measure.restrict_smul, Measure.restrict_sum μ measurableSet_Ici]
    congr 1
    congr 1
    funext i
    change (Measure.dirac (e i)).restrict _ = Measure.dirac (e i)
    rw [restrict_dirac, if_pos (show e i ∈ Set.Ici (0 : ℝ) from he i)]
  let f : ℝ → ℂ := fun t => ((t : ℂ) - -(lam : ℂ))⁻¹
  have hint (i : Fin r) : Integrable f (μ i) := by
    apply integrable_dirac
    simp
  have hst : (ridgeStieltjes (ridgeCompanionSpectral X) (-(lam : ℂ))).re =
      (r : ℝ)⁻¹ * ∑ i, (e i + lam)⁻¹ := by
    change (∫ t, f t ∂(ridgeCompanionSpectral X).restrict (Set.Ici (0 : ℝ))).re = _
    rw [hm, integral_smul_measure]
    have hi : Integrable f (Measure.sum μ) := by
      rw [Measure.sum_fintype]
      exact integrable_finset_sum_measure.mpr (fun i _ => hint i)
    have hf (i : Fin r) : (∫ t, f t ∂μ i) = (((e i + lam)⁻¹ : ℝ) : ℂ) := by
      change (∫ t, f t ∂Measure.dirac (e i)) = _
      rw [integral_dirac, Complex.ofReal_inv, Complex.ofReal_add]
      simp [f]
    rw [integral_sum_measure hi, tsum_fintype, Complex.smul_re,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    simp only [hf, ← Complex.ofReal_sum, Complex.ofReal_re]
    rfl
  have htr : Matrix.trace ((K + lam • (1 : Matrix (Fin r) (Fin r) ℝ))⁻¹) =
      ∑ i, (e i + lam)⁻¹ := by
    let u := hp.isHermitian.eigenvectorUnitary
    let F := Unitary.conjStarAlgAut ℝ (Matrix (Fin r) (Fin r) ℝ) u
    let a : Fin r → ℝ := fun i => e i + lam
    let b : Fin r → ℝ := fun i => (a i)⁻¹
    have hk : K = F (Matrix.diagonal e) := hp.isHermitian.spectral_theorem
    have hd : Matrix.diagonal a = Matrix.diagonal e +
        lam • (1 : Matrix (Fin r) (Fin r) ℝ) := by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add]
      congr 1
      funext i
      change e i + lam = e i + lam * 1
      rw [mul_one]
    have hs : K + lam • (1 : Matrix (Fin r) (Fin r) ℝ) = F (Matrix.diagonal a) := by
      rw [hd, map_add, map_smul, map_one, ← hk]
    have hab : Matrix.diagonal a * Matrix.diagonal b = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      change a i * (a i)⁻¹ = 1
      have hz : a i ≠ 0 := (add_pos_of_nonneg_of_pos (he i) hlam).ne'
      field_simp
    have hinv : (K + lam • (1 : Matrix (Fin r) (Fin r) ℝ))⁻¹ =
        F (Matrix.diagonal b) := by
      apply Matrix.inv_eq_right_inv
      rw [hs, ← map_mul, hab, map_one]
    rw [hinv]
    change Matrix.trace ((Unitary.conjStarAlgAut ℝ _ u) (Matrix.diagonal b)) = _
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← mul_assoc,
      Matrix.UnitaryGroup.star_mul_self, one_mul, Matrix.trace_diagonal]
  change _ = (r : ℝ)⁻¹ * Matrix.trace ((K + lam • (1 : Matrix (Fin r) (Fin r) ℝ))⁻¹)
  rw [htr, hst]
  /- @proof-region region.target-node.session.6b789a05b3404bd4 end -/

end Statlib.Imported

