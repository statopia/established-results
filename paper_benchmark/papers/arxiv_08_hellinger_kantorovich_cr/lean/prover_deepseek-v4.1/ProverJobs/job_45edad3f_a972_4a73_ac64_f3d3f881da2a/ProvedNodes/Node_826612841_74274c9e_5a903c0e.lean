import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2833156357_da5a626c_dd5cd9f4
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_4288596293_70f59c7b_f851b87e

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem uniform_bernstein_c1_on_unit_interval_74274c9e : ∀ {X : Type*} [MetricSpace X]
    [CompactSpace X] [Nonempty X]
    (g : X × ℝ → ℝ)
    (hcont : ContinuousOn g ((Set.univ : Set X) ×ˢ Set.Icc (0 : ℝ) 1))
    (hdiff : ∀ x : X, ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
      DifferentiableAt ℝ (fun s : ℝ => g (x, s)) t)
    (hderivcont : ContinuousOn
      (fun p : X × ℝ => deriv (fun s : ℝ => g (p.1, s)) p.2)
      ((Set.univ : Set X) ×ˢ Set.Icc (0 : ℝ) 1))
    (ε : ℝ) (hε : 0 < ε),
    ∃ m : ℕ, 1 ≤ m ∧ ∀ x : X, ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
      |(∑ k ∈ Finset.range (m + 1),
          g (x, (k : ℝ) / (m : ℝ)) * (Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k))
        - g (x, t)| ≤ ε ∧
      |deriv (fun s : ℝ => ∑ k ∈ Finset.range (m + 1),
          g (x, (k : ℝ) / (m : ℝ)) * (Nat.choose m k : ℝ) * s ^ k * (1 - s) ^ (m - k)) t
        - deriv (fun s : ℝ => g (x, s)) t| ≤ ε := by
  /- @proof-region region.target-node.session.aeb74c8d1927daa2 begin -/
  intro X _ _ _ g hcont hdiff hderivcont ε hε
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨Mv, hMv1, hMv⟩ :=
    uniform_bernstein_value_error_universe_poly_da5a626c g hcont (ε / 2) hε2
  obtain ⟨Md, hMd1, hMd⟩ :=
    uniform_bernstein_derivative_error_70f59c7b g hdiff hderivcont (ε / 2) hε2
  refine ⟨max Mv Md, ?_, ?_⟩
  · exact le_trans hMv1 (le_max_left Mv Md)
  intro x t ht
  have hvm := hMv (max Mv Md) (le_max_left Mv Md) x t ht
  have hdm := hMd (max Mv Md) (le_max_right Mv Md) x t ht
  exact ⟨le_trans hvm (by linarith), le_trans hdm (by linarith)⟩
  /- @proof-region region.target-node.session.aeb74c8d1927daa2 end -/

end Statlib.Imported

