import Lean
import ProverJobs.job_paper_79948d677d28410bbdf90d4dc851e7df.Vocabulary
import ProverJobs.job_paper_79948d677d28410bbdf90d4dc851e7df.Base
import ProverJobs.job_paper_79948d677d28410bbdf90d4dc851e7df.ProvedNodes.Node_740498112_a465d264_f2c82133

namespace PaperProofTasks.job_paper_79948d677d28410bbdf90d4dc851e7df
open scoped BigOperators
open MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_79948d677d28410bbdf90d4dc851e7df.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FNN))
open _root_.PaperProofTasks.job_paper_79948d677d28410bbdf90d4dc851e7df.Statlib.Imported.FNN

open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_992605754_84d99a29 : ∀ (d : ℕ) (hd : 2 ≤ d),
    ({ p := (fun _ => d), W := (fun _ => (1 : Matrix (Fin d) (Fin d) ℝ)),
        b := (fun _ => fun _ => (0 : ℝ)) } : FNN 2).rho ≤ 1 := by
  /- @proof-region region.target-node.session.af3b74499dded92c begin -/
  intro d hd
  let N : FNN 2 := { p := fun _ => d, W := fun _ => (1 : Matrix (Fin d) (Fin d) ℝ), b := fun _ => fun _ => (0 : ℝ) }
  change N.rho ≤ 1
  have hspect : ∀ (I J : Finset (Fin d)),
      spectralNorm ((1 : Matrix (Fin d) (Fin d) ℝ).submatrix (fun i : I => (i : Fin d)) (fun j : J => (j : Fin d))) ≤ 1 := by
    exact fun I J => statopia_math_node_740498112_a465d264 d I J
  have hcore : ∀ (I J : Finset (Fin d)),
      0 ≤ subOpNorm (1 : Matrix (Fin d) (Fin d) ℝ) I J ∧ subOpNorm (1 : Matrix (Fin d) (Fin d) ℝ) I J ≤ 1 := by
    intro I J
    unfold subOpNorm
    split_ifs with h
    · constructor
      · unfold spectralNorm
        exact norm_nonneg _
      · exact hspect I J
    · exact ⟨le_refl 0, zero_le_one⟩
  have hkey : ∀ k : Fin 3, 0 ≤ N.splitFactor k ∧ N.splitFactor k ≤ 1 := by
    intro k
    unfold splitFactor
    constructor
    · apply Real.sSup_nonneg
      rintro x ⟨I, -, J, -, rfl⟩
      simpa using (hcore I J).1
    · apply Real.sSup_le _ (by norm_num)
      rintro x ⟨I, -, J, -, rfl⟩
      simpa using (hcore I J).2
  simp only [rho]
  calc ∏ k : Fin 3, N.splitFactor k ≤ ∏ _k : Fin 3, (1 : ℝ) := by
        apply Finset.prod_le_prod
        · intro k _; exact (hkey k).1
        · intro k _; exact (hkey k).2
    _ = 1 := by simp
  /- @proof-region region.target-node.session.af3b74499dded92c end -/

end

end Statlib.Imported

