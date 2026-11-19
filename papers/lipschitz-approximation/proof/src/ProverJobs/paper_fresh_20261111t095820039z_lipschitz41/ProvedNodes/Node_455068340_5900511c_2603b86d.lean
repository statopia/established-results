import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base

namespace PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_455068340_5900511c : ∀ (d L : ℕ) (hd : 1 ≤ d) (hL : 1 ≤ L)
    (N : LNN.FNNRep d L),
    Continuous N.toFun ∧
    (∀ g : (Fin d → ℝ) → ℝ, Continuous g →
      BddAbove ((fun x => |g x - N.toFun x|) '' LNN.cube d) ∧
      BddAbove ((fun x => |g x|) '' LNN.cube d)) ∧
    BddAbove ((fun x => |N.toFun x|) '' LNN.cube d) ∧
    (∀ M : LNN.FNNRep d L,
      BddAbove ((fun x => |M.toFun x - N.toFun x|) '' LNN.cube d)) := by
  /- @proof-region region.target-node.session.0897d5b96a32fd8b begin -/
  intro d L hd hL N
  have cont_evalAux : ∀ (d : ℕ) (N : LNN.FNNRep d L) (k : ℕ),
      Continuous (fun x : Fin d → ℝ => N.evalAux (fun i => x (Fin.cast N.hp_zero i)) k) := by
    intro d N k
    induction k with
    | zero =>
        show Continuous (fun x : Fin d → ℝ => fun i : Fin (N.p 0) => x (Fin.cast N.hp_zero i))
        refine continuous_pi (fun i => ?_)
        exact continuous_apply (Fin.cast N.hp_zero i)
    | succ k ih =>
        show Continuous (fun x : Fin d → ℝ => fun i : Fin (N.p (k + 1)) =>
          (N.W k).mulVec (fun j => max (N.evalAux (fun y => x (Fin.cast N.hp_zero y)) k j) 0) i
            + N.b k i)
        refine continuous_pi (fun i => ?_)
        have hmv : Continuous (fun x : Fin d → ℝ =>
            (N.W k).mulVec (fun j => max (N.evalAux (fun y => x (Fin.cast N.hp_zero y)) k j) 0) i) := by
          simp only [Matrix.mulVec]
          exact continuous_finset_sum Finset.univ
            (fun j _ => continuous_const.mul (((continuous_apply j).comp ih).max continuous_const))
        exact hmv.add continuous_const
  have cont_toFun : ∀ (d : ℕ) (N : LNN.FNNRep d L), Continuous N.toFun := by
    intro d N
    have h2 : Continuous (fun x : Fin d → ℝ =>
        (N.evalAux (fun i => x (Fin.cast N.hp_zero i)) (L + 1))
          (Fin.cast N.hp_last.symm (0 : Fin 1))) := by
      simpa only [Function.comp_apply] using
        (continuous_apply (Fin.cast N.hp_last.symm (0 : Fin 1))).comp
          (cont_evalAux d N (L + 1))
    simpa only [LNN.FNNRep.toFun, Function.comp_apply] using h2
  have hcube : IsCompact (LNN.cube d) := by
    simpa [LNN.cube] using
      (isCompact_univ_pi (fun _ : Fin d => ConditionallyCompleteLinearOrder.isCompact_Icc (0 : ℝ) 1))
  refine ⟨cont_toFun d N, ?_, ?_, ?_⟩
  · intro g hg
    exact ⟨hcube.bddAbove_image ((hg.sub (cont_toFun d N)).abs.continuousOn),
      hcube.bddAbove_image (hg.abs.continuousOn)⟩
  · exact hcube.bddAbove_image (cont_toFun d N).abs.continuousOn
  · intro M
    exact hcube.bddAbove_image ((cont_toFun d M).sub (cont_toFun d N)).abs.continuousOn
  /- @proof-region region.target-node.session.0897d5b96a32fd8b end -/

end Statlib.Imported

