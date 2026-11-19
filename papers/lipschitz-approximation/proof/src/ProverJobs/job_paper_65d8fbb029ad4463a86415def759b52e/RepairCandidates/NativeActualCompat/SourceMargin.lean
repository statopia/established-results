import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.LipschitzIntermediateRepair
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option autoImplicit false in
theorem intermediate_source_theta_margin : ∀ (d p q : ℕ) (hd : 1 ≤ d) (hpq : p+q ≤ d) (s : ℝ) (hs : (d:ℝ)/2+1<s),
    let κ := min (1/8 : ℝ) ((s-(d:ℝ)/2-1)/(4*(d:ℝ)))
    let θ := 1/2+2*κ
    0<κ ∧ 1/2<θ ∧ θ ≤ 3/4 ∧ (p:ℝ)*θ+(q:ℝ)/2+1<s := by
  /- @proof-region region.native.SourceMargin begin -/
  intro d p q hd hpq s hs

  dsimp only
  have hdR : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  let gap := s-(d:ℝ)/2-1
  let κ := min (1/8 : ℝ) (gap/(4*(d:ℝ)))
  have hg : 0<gap := by dsimp [gap]; linarith
  have hk : 0<κ := lt_min (by norm_num) (div_pos hg (by positivity))
  have hk1 : κ ≤ 1/8 := min_le_left _ _
  have hk2 : κ*(4*(d:ℝ)) ≤ gap := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hpqR : (p:ℝ)+(q:ℝ) ≤ d := by exact_mod_cast hpq
  have hpR : (p:ℝ) ≤ d := by exact_mod_cast (show p ≤ d by omega)
  have hkp : κ*(p:ℝ) ≤ κ*(d:ℝ) := mul_le_mul_of_nonneg_left hpR hk.le
  change 0<κ ∧ 1/2<1/2+2*κ ∧ 1/2+2*κ ≤ 3/4 ∧ (p:ℝ)*(1/2+2*κ)+(q:ℝ)/2+1<s
  refine ⟨hk,by linarith,by linarith,?_⟩
  dsimp [gap] at hk2
  nlinarith
  /- @proof-region region.native.SourceMargin end -/
end
end Statlib.Imported
#print axioms Statlib.Imported.intermediate_source_theta_margin

