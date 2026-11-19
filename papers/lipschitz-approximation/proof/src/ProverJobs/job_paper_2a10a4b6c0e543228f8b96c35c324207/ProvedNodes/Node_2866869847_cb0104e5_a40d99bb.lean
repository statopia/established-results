import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1647996769_6b77acde_e7f7367e
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2597582816_98e2edeb_adc5ffc0

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207


open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroUnivariate then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroUnivariate))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroUnivariate
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_2866869847_cb0104e5 : ∀ (b slope : ℝ) (a : ℕ→ℕ→ℝ) (delta : ℕ→ℝ)
    (J : ℕ) (hJ : 1≤J) (L : ℕ) (hDL : 2*2^J-2≤L),
∃ R : LNN.FNNRep 1 L, R.width≤10 ∧
      R.rho≤Real.sqrt (1+slope^2)*Real.exp
        ((∑j∈Finset.range J,∑k∈Finset.range (Kj j),(a j k)^2)/2+
          ∑j∈Finset.range J,(delta j)^2) ∧
      ∀x∈unitCube 1,R.toFun x=b+slope*x 0+∑j∈Finset.range J,dyadicLevelValue a delta j (x 0) := by
  /- @proof-region region.target-node.session.c79125e2c97ff462 begin -/
  intro b slope a delta J hJ L hDL
  obtain ⟨R,hw,hr,hf⟩ := statopia_math_node_2597582816_98e2edeb b slope a delta J hJ L hDL
  refine ⟨R,hw,hr.trans ?_,hf⟩
  exact mul_le_mul_of_nonneg_left (statopia_math_node_1647996769_6b77acde.2.2.2.1 a delta J) (Real.sqrt_nonneg _)
  /- @proof-region region.target-node.session.c79125e2c97ff462 end -/

end

end Statlib.Imported

