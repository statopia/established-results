import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1576025645_805a1376_10c1dbe6
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_169257841_b02de7b6_6d5e8479
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207



open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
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
theorem statopia_math_node_2783213895_a8f65f8c : ∀ (d : ℕ) (hd : 1 ≤ d),
    ∃ beta : ℝ, 1 ≤ beta ∧
      ∀ (w D : ℕ) (p : ℕ → ℕ) (Theta : SSNP.Representation D p) (G : ℝ)
        (hp0 : p 0 = d) (hlast : p (D + 1) = 1)
        (hw : SSNP.width D p ≤ w) (hG0 : 0 ≤ G)
        (hG : SSNP.rho Theta ≤ G),
        ∃ (D' : ℕ) (R : LNN.FNNRep d D'),
          R.width ≤ w + 2 ^ d + d ∧
            (D' : ℝ) ≤ beta * (1 + (D : ℝ)) ∧
              R.rho ≤ beta * max 1 G ∧
                ∀ x ∈ unitCube d,
                  R.toFun x =
                    (SSNP.netFun Theta (fun i : Fin (p 0) => x (Fin.cast hp0 i)))
                      (Fin.cast hlast.symm (0 : Fin 1)) := by
  /- @proof-region region.target-node.session.dfe2874de88398ab begin -/
  classical
  classical
  intro d hd
  obtain ⟨beta, hbeta, hnorm⟩ := statopia_math_node_1576025645_805a1376 d hd
  refine ⟨beta, hbeta, ?_⟩
  intro w D p Theta G hp0 hlast hw hG0 hG
  let M := w + 2 ^ d + d
  let q : ℕ → ℕ := fun n => max (p n) 1
  have hq0 : q 0 = d := by simp [q, hp0, max_eq_left hd]
  have hql : q (D + 1) = 1 := by simp [q, hlast]
  have hqpos : ∀ n, n ≤ D + 1 → 0 < q n := fun n _ =>
    lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hqle : ∀ n, n ≤ D + 1 → q n ≤ M := by
    intro n hn
    have hp : p n ≤ w := le_trans
      (Finset.le_sup (f := p) (Finset.mem_range.mpr (by omega))) hw
    have hbase : w ≤ M := by
      exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have hpower : 1 ≤ 2 ^ d := Nat.succ_le_of_lt (pow_pos (by norm_num) d)
    have hM : 1 ≤ M := le_trans hpower
      (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
    exact max_le (le_trans hp hbase) hM
  have hpq : ∀ n, n ≤ D + 1 → p n ≤ q n := fun n _ => le_max_left _ _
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
  refine ⟨D, R, ?_, ?_, ?_, ?_⟩
  · exact Finset.sup_le (fun n hn => hqle n (by
      have h := Finset.mem_range.mp hn
      omega))
  · have h := mul_le_mul_of_nonneg_right hbeta (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
    nlinarith
  · exact le_trans (hnorm M D q hq0 hql hqpos hqle p hp0 hlast hpq Theta)
      (mul_le_mul_of_nonneg_left (le_trans hG (le_max_right _ _)) (by linarith))
  · intro x hx
    exact statopia_math_node_169257841_b02de7b6 d M D p q hp0 hlast hq0 hql hqpos hqle hpq Theta x
  /- @proof-region region.target-node.session.dfe2874de88398ab end -/

end

end Statlib.Imported

