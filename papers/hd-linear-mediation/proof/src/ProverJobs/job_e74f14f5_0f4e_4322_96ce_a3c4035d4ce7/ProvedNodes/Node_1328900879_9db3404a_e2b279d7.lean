import Lean
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Vocabulary
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Base

namespace PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Mediation31 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Mediation31))
open _root_.PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported.Mediation31
open Mediation31

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Mediation31 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Mediation31))
open _root_.PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported.Mediation31

set_option autoImplicit false in
theorem symmetric_idempotent_orthonormal_factor_9db3404a : ∀ (n r : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hSymm : Qᵀ = Q) (hIdem : Q * Q = Q) (hRank : Q.rank = r),
    ∃ U : Matrix (Fin n) (Fin r) ℝ,
      Uᵀ * U = (1 : Matrix (Fin r) (Fin r) ℝ) ∧ U * Uᵀ = Q := by
  /- @proof-region region.target-node.session.35c02169b4635ffb begin -/
  intro n r Q hSymm hIdem hRank
  classical
  have hH : Q.IsHermitian := by
    change Q.conjTranspose = Q
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial]
  let d : Fin n → ℝ := hH.eigenvalues
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
  let V : Matrix (Fin n) (Fin n) ℝ := ↑hH.eigenvectorUnitary
  let E := Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hH.eigenvectorUnitary
  have hSpec : Q = E D := by
    simpa [E, D, d, Function.comp_def] using hH.spectral_theorem
  have hQ : Q = V * D * Vᵀ := by
    rw [hSpec]
    simp only [E, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, V]
  have hOrth : Vᵀ * V = 1 := by
    simpa only [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Matrix.UnitaryGroup.star_mul_self hH.eigenvectorUnitary
  have hD : D * D = D := by
    apply E.injective
    change E (D * D) = E D
    calc
      E (D * D) = E D * E D := map_mul E D D
      _ = E D := by rw [← hSpec, hIdem]
  have hd : ∀ i, d i = 0 ∨ d i = 1 := by
    intro i
    have hi := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i i) hD
    change (Matrix.diagonal d * Matrix.diagonal d) i i = Matrix.diagonal d i i at hi
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at hi
    have hz : d i * (d i - 1) = 0 := by nlinarith only [hi]
    rcases mul_eq_zero.mp hz with hz | hz
    · exact Or.inl hz
    · exact Or.inr (sub_eq_zero.mp hz)
  have hBack : Vᵀ * Q * V = D := by
    rw [hQ, ← Matrix.mul_assoc Vᵀ (V * D) Vᵀ, ← Matrix.mul_assoc Vᵀ V D,
      hOrth, one_mul, Matrix.mul_assoc D Vᵀ V, hOrth, mul_one]
  have hrD : D.rank = Q.rank := by
    apply le_antisymm
    · calc
        D.rank = (Vᵀ * Q * V).rank := congrArg Matrix.rank hBack.symm
        _ ≤ (Vᵀ * Q).rank := Matrix.rank_mul_le_left _ _
        _ ≤ Q.rank := Matrix.rank_mul_le_right _ _
    · calc
        Q.rank = (V * D * Vᵀ).rank := congrArg Matrix.rank hQ
        _ ≤ (V * D).rank := Matrix.rank_mul_le_left _ _
        _ ≤ D.rank := Matrix.rank_mul_le_right _ _
  let S := { i : Fin n // d i ≠ 0 }
  have hS : Fintype.card S = r := (Matrix.rank_diagonal d).symm.trans (hrD.trans hRank)
  let e : Fin r ≃ S := (Fintype.equivFinOfCardEq hS).symm
  let U : Matrix (Fin n) (Fin r) ℝ := fun i j => V i (e j).1
  refine ⟨U, ?_, ?_⟩
  · ext a b
    have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A (e a).1 (e b).1) hOrth
    have he : (e a).1 = (e b).1 ↔ a = b :=
      ⟨fun h => e.injective (Subtype.ext h), fun h => congrArg (fun j => (e j).1) h⟩
    simpa [Matrix.mul_apply, Matrix.one_apply, U, he] using h
  · rw [hQ]
    ext a b
    let f : Fin n → ℝ := fun j => V a j * V b j
    change (∑ j : Fin r, f (e j).1) = ((V * D) * Vᵀ) a b
    calc
      (∑ j : Fin r, f (e j).1) = ∑ j : S, f j.1 :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ j ∈ Finset.univ.filter (fun j => d j ≠ 0), f j := by
        symm
        exact Finset.sum_subtype _ (fun j => by simp) f
      _ = ((V * D) * Vᵀ) a b := by
        rw [Finset.sum_filter, Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro j hj
        rw [show (V * D) a j = V a j * d j from Matrix.mul_diagonal d V a j]
        rcases hd j with h | h <;> simp [h, f]
  /- @proof-region region.target-node.session.35c02169b4635ffb end -/

end Statlib.Imported

