import Lean
import ProverJobs.job_bbdf8dd9_002d_4924_b193_a0f8b33ecdf0.Vocabulary
import ProverJobs.job_bbdf8dd9_002d_4924_b193_a0f8b33ecdf0.ProvedNodes
import ProverJobs.job_bbdf8dd9_002d_4924_b193_a0f8b33ecdf0.Base

namespace PaperProofTasks.job_bbdf8dd9_002d_4924_b193_a0f8b33ecdf0

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem CHSH_bound_under_simultaneous_potential_outcomes_and_locality
    {Treatment : Type*} [Fintype Treatment] (s : Treatment)
    {n : ℕ} (hn : 0 < n)
    (A B : Fin n → Treatment → Fin 2 → ℝ)
    (hA : ∀ (i : Fin n) (x : Fin 2), A i s x = -1 ∨ A i s x = 1)
    (hB : ∀ (i : Fin n) (z : Fin 2), B i s z = -1 ∨ B i s z = 1) :
    |chshClassicalStatistic A B s| ≤ 2
:= by
  /- @proof-region region.root.c6c62a120ec2 begin -/
  let T : Fin n → ℝ := fun i =>
    A i s 0 * B i s 0 + A i s 0 * B i s 1 + A i s 1 * B i s 0 - A i s 1 * B i s 1
  have hT (i : Fin n) : |T i| = 2 := by
    rcases hA i 0 with ha₀ | ha₀ <;>
      rcases hA i 1 with ha₁ | ha₁ <;>
      rcases hB i 0 with hb₀ | hb₀ <;>
      rcases hB i 1 with hb₁ | hb₁ <;>
      norm_num [T, ha₀, ha₁, hb₀, hb₁]
  have hstat : chshClassicalStatistic A B s = (1 / (n : ℝ)) * ∑ i, T i := by
    simp only [chshClassicalStatistic, chshClassicalCorrelation, T,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hfactor : 0 ≤ (1 / (n : ℝ)) := by positivity
  calc
    |chshClassicalStatistic A B s| = (1 / (n : ℝ)) * |∑ i, T i| := by
      rw [hstat, abs_mul, abs_of_nonneg hfactor]
    _ ≤ (1 / (n : ℝ)) * ∑ i, |T i| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs T Finset.univ) hfactor
    _ = (1 / (n : ℝ)) * ((n : ℝ) * 2) := by
      simp only [hT, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = 2 := by field_simp [ne_of_gt hnR]
  /- @proof-region region.root.c6c62a120ec2 end -/

end Statlib.Imported

