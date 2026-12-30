import Lean
import ProverJobs.job_b7cf22d8_e7c6_40b9_a113_996d3ff76c04.Vocabulary
import ProverJobs.job_b7cf22d8_e7c6_40b9_a113_996d3ff76c04.Base

namespace PaperProofTasks.job_b7cf22d8_e7c6_40b9_a113_996d3ff76c04

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_b7cf22d8_e7c6_40b9_a113_996d3ff76c04.Statlib.Imported
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DualRepresentations then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DualRepresentations))
open _root_.PaperProofTasks.job_b7cf22d8_e7c6_40b9_a113_996d3ff76c04.Statlib.Imported.DualRepresentations
open DualRepresentations

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DualRepresentations then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DualRepresentations))
open _root_.PaperProofTasks.job_b7cf22d8_e7c6_40b9_a113_996d3ff76c04.Statlib.Imported.DualRepresentations

set_option autoImplicit false in
theorem density_matrices_compact_116eb3a9 : ∀ (d : ℕ),
    IsCompact (densityMatrices d) := by
  /- @proof-region region.target-node.session.c4c1ce4570569c59 begin -/
  intro d
  have hclosed : IsClosed (densityMatrices d) := by
    let q (u : Fin d → ℂ) (A : SquareMatrix d) : ℂ := star u ⬝ᵥ A.mulVec u
    have hq (u : Fin d → ℂ) : Continuous (q u) := by
      unfold q Matrix.mulVec dotProduct
      fun_prop
    have hh : IsClosed {A : SquareMatrix d | A.IsHermitian} := by
      change IsClosed {A : SquareMatrix d | A.conjTranspose = A}
      apply isClosed_eq _ continuous_id
      change Continuous (fun A : SquareMatrix d => A.conjTranspose)
      unfold Matrix.conjTranspose
      fun_prop
    have hforms : IsClosed {A : SquareMatrix d | ∀ u, 0 ≤ q u A} := by
      have heq : {A : SquareMatrix d | ∀ u, 0 ≤ q u A} =
          ⋂ u : Fin d → ℂ, ({A : SquareMatrix d | 0 ≤ (q u A).re} ∩
            {A : SquareMatrix d | (0 : ℝ) = (q u A).im}) := by
        ext A
        simp [Complex.nonneg_iff]
      rw [heq]
      exact isClosed_iInter fun u =>
        (isClosed_le continuous_const (Complex.continuous_re.comp (hq u))).inter
          (isClosed_eq continuous_const (by fun_prop))
    have ht : IsClosed {A : SquareMatrix d | Matrix.trace A = (1 : ℂ)} := by
      apply isClosed_eq _ continuous_const
      unfold Matrix.trace
      fun_prop
    have heq : densityMatrices d =
        ({A : SquareMatrix d | A.IsHermitian} ∩ {A : SquareMatrix d | ∀ u, 0 ≤ q u A}) ∩
          {A : SquareMatrix d | Matrix.trace A = (1 : ℂ)} := by
      ext A
      simp [densityMatrices, Matrix.posSemidef_iff_dotProduct_mulVec, q]
    rw [heq]
    exact (hh.inter hforms).inter ht
  let disks : Set (SquareMatrix d) := Set.univ.pi fun _ : Fin d =>
    Set.univ.pi fun _ : Fin d => Metric.closedBall (0 : ℂ) (d : ℝ)
  have hdisks : IsCompact disks := by
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      ProperSpace.isCompact_closedBall (0 : ℂ) (d : ℝ)
  apply hdisks.of_isClosed_subset hclosed
  intro A hA
  change A.PosSemidef ∧ Matrix.trace A = (1 : ℂ) at hA
  obtain ⟨B, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hA.1
  have htr := hA.2
  change (∑ j : Fin d, (B.conjTranspose * B) j j) = (1 : ℂ) at htr
  have hdiag (j : Fin d) : ((B.conjTranspose * B) j j).re = ∑ k : Fin d, ‖B k j‖ ^ 2 := by
    rw [Matrix.mul_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.conjTranspose_apply, mul_comm]
    change (B k j * (starRingEnd ℂ) (B k j)).re = _
    rw [Complex.mul_conj, Complex.sq_norm]
    simp
  have hsum : (∑ j : Fin d, ∑ k : Fin d, ‖B k j‖ ^ 2) = (1 : ℝ) := by
    have h := congrArg Complex.re htr
    simpa only [Complex.re_sum, hdiag, Complex.one_re] using h
  have hB (k j : Fin d) : ‖B k j‖ ≤ 1 := by
    have hk : ‖B k j‖ ^ 2 ≤ ∑ l : Fin d, ‖B l j‖ ^ 2 :=
      Finset.single_le_sum (fun l _ => sq_nonneg ‖B l j‖) (Finset.mem_univ k)
    have hj : (∑ l : Fin d, ‖B l j‖ ^ 2) ≤ ∑ i : Fin d, ∑ l : Fin d, ‖B l i‖ ^ 2 :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun l _ => sq_nonneg ‖B l i‖)
        (Finset.mem_univ j)
    rw [hsum] at hj
    nlinarith [hk.trans hj, sq_nonneg (‖B k j‖ - 1)]
  change (B.conjTranspose * B) ∈ Set.univ.pi _
  rw [Set.mem_univ_pi]
  intro i
  rw [Set.mem_univ_pi]
  intro j
  rw [Metric.mem_closedBall, dist_zero_right, Matrix.mul_apply]
  calc
    ‖∑ k : Fin d, B.conjTranspose i k * B k j‖ ≤
        ∑ k : Fin d, ‖B.conjTranspose i k * B k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin d, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      have hmul : ‖B k i‖ * ‖B k j‖ ≤ (1 : ℝ) := by
        calc
          ‖B k i‖ * ‖B k j‖ ≤ 1 * 1 := by gcongr <;> apply hB
          _ = 1 := by norm_num
      simpa [Matrix.conjTranspose_apply, Complex.norm_conj] using hmul
    _ = (d : ℝ) := by simp
  /- @proof-region region.target-node.session.c4c1ce4570569c59 end -/

end Statlib.Imported

