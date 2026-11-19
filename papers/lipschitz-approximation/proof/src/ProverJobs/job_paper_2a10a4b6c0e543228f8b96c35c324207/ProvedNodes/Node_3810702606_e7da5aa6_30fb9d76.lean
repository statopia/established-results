import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1045906645_043be394_9b14119d
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_169257841_b02de7b6_6d5e8479
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207



open scoped BigOperators Matrix.Norms.L2Operator
open Matrix
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroAccumulator.ReluNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroAccumulator.ReluNet))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroAccumulator then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroAccumulator))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroAccumulator _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroAccumulator.ReluNet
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
theorem statopia_math_node_3810702606_e7da5aa6 : ∀ (d D W : ℕ) (hd : 1≤d) (hW : 1≤W) (p : ℕ→ℕ) (Theta : SSNP.Representation D p) (hp0 : p 0=d) (hlast : p (D+1)=1) (hw : SSNP.width D p≤W),
    ∃ R : LNN.FNNRep d D, R.width≤W ∧ R.rho≤SSNP.rho Theta ∧
      ∀x, R.toFun x=SSNP.netFun Theta (fun i=>x (Fin.cast hp0 i)) (Fin.cast hlast.symm 0) := by
  /- @proof-region region.target-node.session.ba24004da444a107 begin -/
  intro d D W hd hW p Theta hp0 hlast hw
  classical
  let q : ℕ → ℕ := fun n => max (p n) 1
  have hq0 : q 0 = d := by simp [q, hp0, max_eq_left (show 1 ≤ d by omega)]
  have hql : q (D+1) = 1 := by simp [q, hlast]
  have hqpos : ∀ n, n ≤ D+1 → 0 < q n := fun n _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hqle : ∀ n, n ≤ D+1 → q n ≤ W := by
    intro n hn
    have hp : p n ≤ W := le_trans (Finset.le_sup (f:=p) (Finset.mem_range.mpr (by omega))) hw
    exact max_le hp hW
  have hpq : ∀ n, n ≤ D+1 → p n ≤ q n := fun n _ => le_max_left _ _
  let R : LNN.FNNRep d D :=
    { p := q
      hp_pos := fun n hn => Nat.succ_le_of_lt (hqpos n hn)
      hp_zero := hq0
      hp_last := hql
      W := fun n i j =>
        if hn : n < D + 1 then
          if hi : (i : ℕ) < p (n + 1) then
            if hj : (j : ℕ) < p n then
              Theta.W ⟨n, hn⟩ ⟨(i : ℕ), hi⟩ ⟨(j : ℕ), hj⟩ else 0
          else 0
        else 0
      b := fun n i =>
        if hn : n < D + 1 then
          if hi : (i : ℕ) < p (n + 1) then Theta.b ⟨n, hn⟩ ⟨(i : ℕ), hi⟩ else 0
        else 0 }
  have hval : ∀ x, R.toFun x = PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun Theta (fun i => x (Fin.cast hp0 i)) (Fin.cast hlast.symm 0) := by
    intro x
    exact statopia_math_node_169257841_b02de7b6 d (W) D p q hp0 hlast hq0 hql hqpos hqle hpq Theta x
  refine ⟨R,?_,?_,hval⟩
  · exact Finset.sup_le (fun n hn=>hqle n (by have h:=Finset.mem_range.mp hn; omega))
  · unfold LNN.FNNRep.rho SSNP.rho
    rw [←Fin.prod_univ_eq_prod_range]
    apply Finset.prod_le_prod
    · intro l hl
      unfold LNN.FNNRep.ssnpLayer
      apply Real.sSup_nonneg
      rintro v ⟨I,_,J,_,rfl⟩
      unfold LNN.subOpNorm
      apply Real.sSup_nonneg
      rintro v ⟨x,_,rfl⟩
      exact Real.sqrt_nonneg _
    · intro l hl
      exact statopia_math_node_1045906645_043be394 d D q p hq0 hql hqpos hp0 hlast hpq Theta l.val (by omega)
  /- @proof-region region.target-node.session.ba24004da444a107 end -/

end

end Statlib.Imported

