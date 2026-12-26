import Lean
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Vocabulary
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Base

import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb
open Filter MeasureTheory ProbabilityTheory Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_718705025_325bbd61 : ∀ (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A)
    (P : Matrix (Fin n) (Fin k) ℂ) (Q : Matrix (Fin k) (Fin n) ℂ),
    (A + P * Q).det = A.det * ((1 : Matrix (Fin k) (Fin k) ℂ) + Q * A⁻¹ * P).det := by
  /- @proof-region region.external.74cc3a1106e42ed5060138956f43e079 begin -/
  intro n k hn hk A hA P Q
  exact Matrix.det_add_mul P Q ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  /- @proof-region region.external.74cc3a1106e42ed5060138956f43e079 end -/

end Statlib.Imported

