import Lean
import Mathlib

namespace PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516

-- Shared append-only definitions for the root theorem and every Math node.
-- Node Formalize may add def/abbrev/structure/class/inductive declarations here.

namespace Statlib
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
namespace Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
namespace ReLUNet
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ReLUNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ReLUNet))

/-- The padded initial vector `z^{(0)}` of the dyadic product recursion: the `k` given
coordinates `x_0, …, x_{k-1}` followed by `1`s (i.e. `z^{(0)}_j = x_j` for `j < k` and
`z^{(0)}_j = 1` for `k ≤ j`), extended to a total sequence on `ℕ`. -/
def dyadicPad (k : ℕ) (x : Fin k → ℝ) : ℕ → ℝ :=
  fun j => if h : j < k then x ⟨j, h⟩ else 1

/-- The dyadic stage recursion `z^{(r+1)}_j = ψ (z^{(r)}_{2j}) (z^{(r)}_{2j+1})`, acting on the
consecutive-position pair `(2j, 2j+1)` of the previous stage, started from the padded vector
`z^{(0)} = dyadicPad k x`. -/
def dyadicZ (psi : ℝ → ℝ → ℝ) (k : ℕ) : ℕ → (Fin k → ℝ) → (ℕ → ℝ)
  | 0, x => dyadicPad k x
  | r + 1, x => fun j => psi (dyadicZ psi k r x (2 * j)) (dyadicZ psi k r x (2 * j + 1))

/-- `φ = z^{(m)}_0`: the first coordinate of the `m`-th dyadic stage of `ψ`, i.e. the value of
the dyadic product recursion built from `ψ` after `m` stages. -/
def dyadicPhi (psi : ℝ → ℝ → ℝ) (k m : ℕ) (x : Fin k → ℝ) : ℝ :=
  dyadicZ psi k m x 0

end ReLUNet
end Imported
end Statlib

