import Lean
import ProverJobs.job_paper_e358b3d817bb450bbb3be7e54a9337d8.Vocabulary
import ProverJobs.job_paper_e358b3d817bb450bbb3be7e54a9337d8.Base
import ProverJobs.job_paper_e358b3d817bb450bbb3be7e54a9337d8.ProvedNodes.Node_4008866754_4246c4f2_3ed28d45
import ProverJobs.job_paper_e358b3d817bb450bbb3be7e54a9337d8.ExternalNodes.Node_d47f9308135b36cf49e7
import ProverJobs.job_paper_e358b3d817bb450bbb3be7e54a9337d8.ExternalNodes.Node_db4d645b77957b8d955d

namespace PaperProofTasks.job_paper_e358b3d817bb450bbb3be7e54a9337d8



run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_e358b3d817bb450bbb3be7e54a9337d8.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option autoImplicit false in
theorem hypergeom_exp_binom_bound_a1df48c0 : ∀ (k m : ℕ) (μ : ℝ) (hk : 2 ≤ k) (hkm : k ≤ m),
    (∑ h ∈ Finset.Icc (max 0 (2 * k - m)) k,
      ((Nat.choose k h * Nat.choose (m - k) (k - h) : ℕ) : ℝ) /
        ((Nat.choose m k : ℕ) : ℝ) *
        Real.exp (μ ^ 2 * ((h : ℝ) * ((h : ℝ) - 1) / 2)))
      ≤ Real.exp ((k : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2) *
        (Real.exp ((k : ℝ) * μ ^ 2) - 1)) := by
  /- @proof-region region.target-node.session.95b38899e29c12f6 begin -/
  intro k m μ hk hkm
  have hcompare :
      (∑ h ∈ Finset.Icc (max 0 (2 * k - m)) k,
          ((Nat.choose k h * Nat.choose (m - k) (k - h) : ℕ) : ℝ) /
            ((Nat.choose m k : ℕ) : ℝ) *
            Real.exp (μ ^ 2 * ((h : ℝ) * ((h : ℝ) - 1) / 2))) ≤
        ∑ b ∈ Finset.range (k + 1),
          ((Nat.choose k b : ℕ) : ℝ) * ((k : ℝ) / (m : ℝ)) ^ b *
            (1 - (k : ℝ) / (m : ℝ)) ^ (k - b) *
            Real.exp (μ ^ 2 * ((b : ℝ) * ((b : ℝ) - 1) / 2)) :=
    (ExternalRevision_c0008b0ccad45f8669fe5fcfa44f29752a657f204294921684996c2d927f7309.citation).2
      m k (by omega) hkm μ
  have hbin :
      (∑ b ∈ Finset.range (k + 1),
          ((Nat.choose k b : ℕ) : ℝ) * ((k : ℝ) / (m : ℝ)) ^ b *
            (1 - (k : ℝ) / (m : ℝ)) ^ (k - b) *
            Real.exp (μ ^ 2 * ((b : ℝ) * ((b : ℝ) - 1) / 2))) ≤
        Real.exp ((k : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2) *
          (Real.exp ((k : ℝ) * μ ^ 2) - 1)) :=
    binomial_exp_pair_bound_4246c4f2 k m μ hk hkm
  exact le_trans hcompare hbin
  /- @proof-region region.target-node.session.95b38899e29c12f6 end -/

end Statlib.Imported

