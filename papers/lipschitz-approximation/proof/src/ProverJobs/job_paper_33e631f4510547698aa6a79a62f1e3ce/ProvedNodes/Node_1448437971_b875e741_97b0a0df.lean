import Lean
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Vocabulary
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Base
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_1163903559_9ad559f4_57ee4a86
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_1229202243_aa4b4c63_bc17cabc
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_1686142488_06135b24_5df2c846
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_2107152695_e125b1dd_5d101689
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_2948540727_8eae7054_f81b0d0d
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_3364872639_5b58c2f3_b60ac0ea
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_97128302_b476d2fe_cb7ece69

namespace PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce






open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNP then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNP))
open _root_.PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_1448437971_b875e741 : ∀ (D m : ℕ) (hm : 1 ≤ m)
    (p : Fin m → ℕ → ℕ) (w : Fin m → ℕ)
    (Theta : (j : Fin m) → Representation D (p j))
    (hw : ∀ j : Fin m, width D (p j) ≤ w j),
    ∃ (p' : ℕ → ℕ) (Theta' : Representation D p')
        (hin : p' 0 = ∑ j : Fin m, p j 0)
        (hout : p' (D + 1) = ∑ j : Fin m, p j (D + 1)),
      width D p' ≤ ∑ j : Fin m, w j ∧
      (∀ (x : (j : Fin m) → Fin (p j 0) → ℝ) (k : Fin (p' (D + 1))),
        netFun Theta' (fun i => flatten x (Fin.cast hin i)) k =
          flatten (fun j => netFun (Theta j) (x j)) (Fin.cast hout k)) ∧
      (∀ jj : Fin (D + 1),
        ssnp Theta' jj ≤ sSup {v : ℝ | ∃ j : Fin m, v = ssnp (Theta j) jj}) := by
  /- @proof-region region.target-node.session.04b8f6a297ffbe06 begin -/
  intro D m hm p w Theta hw
  classical
  let p' : ℕ → ℕ := fun k => ∑ j : Fin m, p j k
  let Theta' : Representation D p' :=
    { W := fun ℓ =>
        Matrix.submatrix
          (Matrix.of (fun (pp : Σ j : Fin m, Fin (p j (ℓ.val + 1)))
                          (qq : Σ j : Fin m, Fin (p j ℓ.val)) =>
            if h : pp.1 = qq.1 then
              (Theta pp.1).W ℓ pp.2
                (Fin.cast (congrArg (fun j => p j ℓ.val) h).symm qq.2)
            else 0))
          (fun k => (finSigmaFinEquiv (n := fun j : Fin m => p j (ℓ.val + 1))).symm k)
          (fun l => (finSigmaFinEquiv (n := fun j : Fin m => p j ℓ.val)).symm l)
      b := fun ℓ k =>
        (Theta ((finSigmaFinEquiv (n := fun j : Fin m => p j (ℓ.val + 1))).symm k).1).b ℓ
          ((finSigmaFinEquiv (n := fun j : Fin m => p j (ℓ.val + 1))).symm k).2 }
  refine ⟨p', Theta', rfl, rfl, ?_, ?_, ?_⟩
  · unfold width
    apply Finset.sup_le
    intro k hk
    rw [Finset.mem_range] at hk
    show (∑ j : Fin m, p j k) ≤ ∑ j : Fin m, w j
    apply Finset.sum_le_sum
    intro j _
    calc p j k ≤ width D (p j) := by
            unfold width
            apply Finset.le_sup (f := p j)
            rw [Finset.mem_range]; omega
      _ ≤ w j := hw j
  · exact statopia_math_node_1229202243_aa4b4c63 D m hm p Theta rfl rfl
  · exact statopia_math_node_2948540727_8eae7054 D m hm p Theta
  /- @proof-region region.target-node.session.04b8f6a297ffbe06 end -/

end Statlib.Imported

