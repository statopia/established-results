import Lean
import ProverJobs.job_paper_422a0935dab441029212cab68102f3ff.Vocabulary
import ProverJobs.job_paper_422a0935dab441029212cab68102f3ff.Base

namespace PaperProofTasks.job_paper_422a0935dab441029212cab68102f3ff

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_422a0935dab441029212cab68102f3ff.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

set_option autoImplicit false in
theorem sisvive_rank_one_residual_split_66c20dc9 : ∀ {n : ℕ}
    (d r : Fin n → ℝ) (b : ℝ) (hS : 0 < sisVIVESqNorm d),
    let S : ℝ := sisVIVESqNorm d
    let Q : Matrix (Fin n) (Fin n) ℝ := 1 - sisVIVEVecProj d
    let c : ℝ := (∑ i : Fin n, d i * r i) / S
    sisVIVESqNorm (r - b • d) = sisVIVESqNorm (Q.mulVec r) + S * (b - c) ^ 2 := by
  /- @proof-region region.target-node.session.8998bc1aa8ce8b4e begin -/
  classical
  intro n d r b hS S Q c
  have hSn : S ≠ 0 := ne_of_gt hS
  have hc : c * S = ∑ i : Fin n, d i * r i := by
    change ((∑ i : Fin n, d i * r i) / S) * S = _
    field_simp [hSn]
  have hproj (i : Fin n) : (sisVIVEVecProj d).mulVec r i = c * d i := by
    change (∑ j : Fin n, (d i * d j / S) * r j) = c * d i
    calc
      (∑ j : Fin n, (d i * d j / S) * r j) =
          ∑ j : Fin n, (d i / S) * (d j * r j) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = (d i / S) * (∑ j : Fin n, d j * r j) := by rw [Finset.mul_sum]
      _ = c * d i := by
        change _ = ((∑ j : Fin n, d j * r j) / S) * d i
        ring
  have hq (i : Fin n) : Q.mulVec r i = r i - c * d i := by
    change ((1 - sisVIVEVecProj d).mulVec r) i = _
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    change r i - (sisVIVEVecProj d).mulVec r i = _
    rw [hproj]
  have horth : (∑ i : Fin n, d i * Q.mulVec r i) = 0 := by
    calc
      (∑ i : Fin n, d i * Q.mulVec r i) =
          ∑ i : Fin n, (d i * r i - c * (d i)^2) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hq]
        ring
      _ = (∑ i : Fin n, d i * r i) - c * S := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rfl
      _ = 0 := by rw [hc]; ring
  unfold sisVIVESqNorm
  calc
    (∑ i : Fin n, ((r - b • d) i)^2) =
        ∑ i : Fin n, ((Q.mulVec r i)^2 +
          (2 * (c - b)) * (d i * Q.mulVec r i) + (b - c)^2 * (d i)^2) := by
      apply Finset.sum_congr rfl
      intro i hi
      change (r i - b * d i)^2 = _
      rw [hq]
      ring
    _ = (∑ i : Fin n, (Q.mulVec r i)^2) + S * (b - c)^2 := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, horth]
      change (∑ i : Fin n, (Q.mulVec r i)^2) + 2 * (c - b) * 0 +
        (b - c)^2 * S = _
      ring
  /- @proof-region region.target-node.session.8998bc1aa8ce8b4e end -/

end Statlib.Imported

