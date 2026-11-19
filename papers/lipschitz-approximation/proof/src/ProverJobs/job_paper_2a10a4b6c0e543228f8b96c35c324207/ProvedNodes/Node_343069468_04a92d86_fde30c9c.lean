import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2740623781_60559a81_bcffed6c
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_376297136_5b5861d9_19ca2178

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported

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
theorem statopia_math_node_343069468_04a92d86 : ∀ (d : ℕ) (hd : 2 ≤ d),
    ∃ G : ℝ, ∃ Ce : ℝ, ∃ Cdep : ℝ,
      (1 ≤ G) ∧ (0 < Ce) ∧ (0 < Cdep) ∧
      ∀ (M : ℕ), 1 ≤ M →
        ∃ D : ℕ, ∃ b : ℕ → ℝ,
          (D : ℝ) ≤ Cdep * ((M : ℝ) + 1) ∧
          (∀ l ∈ Finset.range (D + 1), 0 ≤ b l) ∧
          (∏ l ∈ Finset.range (D + 1), b l ≤ G) ∧
          ∀ ε : Fin d → Fin 2,
            ∃ T : LNN.FNNRep d D,
              T.width ≤ 11 * d ∧
              (∀ l ∈ Finset.range (D + 1), T.ssnpLayer l ≤ b l) ∧
              LNN.supNormOn (LNN.cube d)
                (fun x => T.toFun x - ∏ j : Fin d, max 0 (1 - |x j - epsVal ε j|))
                ≤ Ce * Real.rpow 2 (-(2 * (M : ℝ))) := by
  /- @proof-region region.target-node.session.fe70ea8ce8ae6407 begin -/
  classical
  intro d hd
  obtain ⟨G,Ce,Cdep,hG,hCe,hCdep,hprod⟩ := statopia_math_node_2740623781_60559a81 d hd
  refine ⟨G,Ce,Cdep+1,hG,hCe,by linarith,?_⟩
  intro M hM
  obtain ⟨D,b,hD,hb,hbprod,T,hw,hper,herr⟩ := hprod M hM
  obtain ⟨bnew,hbn,hbnp,htent⟩ := statopia_math_node_376297136_5b5861d9 d hd D b T G hw hb hper hbprod
  refine ⟨D+1,bnew,?_,hbn,hbnp,?_⟩
  · push_cast
    have hMn : (0:ℝ) ≤ M := Nat.cast_nonneg M
    nlinarith
  · intro eps
    obtain ⟨R,hwidth,hbound,herror⟩ := htent eps
    exact ⟨R,hwidth,hbound,le_trans herror herr⟩

  /- @proof-region region.target-node.session.fe70ea8ce8ae6407 end -/

end

end Statlib.Imported

