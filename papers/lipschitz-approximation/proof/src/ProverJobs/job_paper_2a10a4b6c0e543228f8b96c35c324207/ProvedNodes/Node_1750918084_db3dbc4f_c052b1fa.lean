import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base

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
theorem statopia_math_node_1750918084_db3dbc4f : ∀ (d Dp : ℕ) (Tp : LNN.FNNRep d Dp),
    BddAbove ((fun z : Fin d → ℝ => |Tp.toFun z - ∏ j : Fin d, z j|) '' LNN.cube d) := by
  /- @proof-region region.target-node.session.74f9a0e2524e0984 begin -/
  intro d Dp Tp
  have heval : ∀ k : ℕ, Continuous (Tp.evalAux k) := by
    intro k
    induction k with
    | zero => exact continuous_id
    | succ k ih =>
      show Continuous (fun x : Fin (Tp.p 0) → ℝ => fun i : Fin (Tp.p (Nat.succ k)) =>
        max ((Matrix.mulVec (Tp.W k) (Tp.evalAux k x)) i + Tp.b k i) 0)
      refine continuous_pi (fun i => ?_)
      have h1 : Continuous (fun x : Fin (Tp.p 0) → ℝ =>
          (Matrix.mulVec (Tp.W k) (Tp.evalAux k x)) i) :=
        (continuous_apply i).comp
          ((LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin (Tp.W k))).comp ih)
      exact (h1.add continuous_const).max continuous_const
  have htoFun : Continuous Tp.toFun := by
    have hfun : Tp.toFun = fun z : Fin d → ℝ =>
        Matrix.mulVec (Tp.W Dp)
            (Tp.evalAux Dp (fun j : Fin (Tp.p 0) => z (Fin.cast Tp.hp_zero j)))
          ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Tp.hp_pos (Dp + 1) le_rfl)⟩ +
        Tp.b Dp ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Tp.hp_pos (Dp + 1) le_rfl)⟩ := rfl
    rw [hfun]
    have hre : Continuous (fun z : Fin d → ℝ => fun j : Fin (Tp.p 0) =>
        z (Fin.cast Tp.hp_zero j)) :=
      continuous_pi (fun j => continuous_apply (Fin.cast Tp.hp_zero j))
    have hev : Continuous (fun z : Fin d → ℝ =>
        Tp.evalAux Dp (fun j : Fin (Tp.p 0) => z (Fin.cast Tp.hp_zero j))) :=
      (heval Dp).comp hre
    have hlin : Continuous (fun z : Fin d → ℝ =>
        Matrix.mulVec (Tp.W Dp)
          (Tp.evalAux Dp (fun j : Fin (Tp.p 0) => z (Fin.cast Tp.hp_zero j)))) :=
      (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin (Tp.W Dp))).comp hev
    have hlift : Continuous (fun w : Fin (Tp.p (Dp + 1)) → ℝ =>
        w ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Tp.hp_pos (Dp + 1) le_rfl)⟩) :=
      continuous_apply _
    exact (hlift.comp hlin).add continuous_const
  have hprod : Continuous (fun z : Fin d → ℝ => ∏ j : Fin d, z j) :=
    continuous_finset_prod _ (fun j _ => continuous_apply j)
  have hcont : Continuous (fun z : Fin d → ℝ => |Tp.toFun z - ∏ j : Fin d, z j|) :=
    (htoFun.sub hprod).abs
  have hcube : IsCompact (LNN.cube d) := by
    show IsCompact (Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1))
    exact isCompact_univ_pi (fun _ => isCompact_Icc)
  exact hcube.bddAbove_image hcont.continuousOn
  /- @proof-region region.target-node.session.74f9a0e2524e0984 end -/

end

end Statlib.Imported

