import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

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
theorem statopia_math_node_3090516480_f4fc43d3 : ∀ (d : ℕ) (t : Set (Fin d → ℝ))
    (F : (Fin d → ℝ) → ((Fin d → ℝ) →L[ℝ] ℝ)) (y : Fin d → ℝ)
    (h : ∀ i : Fin d, DifferentiableWithinAt ℝ (fun z => F z (Pi.single i (1 : ℝ))) t y),
    DifferentiableWithinAt ℝ F t y := by
  /- @proof-region region.target-node.session.e553c0b59bd436c5 begin -/
  intro d t F y h
  classical
  set ψ : Fin d → ((Fin d → ℝ) →L[ℝ] ℝ) := fun i => ContinuousLinearMap.proj i with hψ
  have hψ_apply : ∀ (i : Fin d) (v : Fin d → ℝ), ψ i v = v i := by
    intro i v
    simp [hψ, ContinuousLinearMap.proj_apply]
  have hvec : ∀ v : Fin d → ℝ, (∑ i, (v i) • (Pi.single i (1 : ℝ) : Fin d → ℝ)) = v := by
    intro v
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hexp : ∀ z : Fin d → ℝ, F z = ∑ i, (F z (Pi.single i (1 : ℝ))) • ψ i := by
    intro z
    ext v
    have key : (∑ i, ((F z (Pi.single i (1 : ℝ))) • ψ i) v) = F z v := by
      simp only [ContinuousLinearMap.smul_apply, hψ_apply, smul_eq_mul]
      conv_rhs => rw [← hvec v]
      rw [map_sum]
      simp [mul_comm]
    rw [ContinuousLinearMap.sum_apply, key]
  have hterm : ∀ i : Fin d,
      DifferentiableWithinAt ℝ (fun z => (F z (Pi.single i (1 : ℝ))) • ψ i) t y :=
    fun i => (h i).smul_const (ψ i)
  have hsumAux : ∀ s : Finset (Fin d),
      DifferentiableWithinAt ℝ (fun z => ∑ i ∈ s, (F z (Pi.single i (1 : ℝ))) • ψ i) t y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        have hgoal :
            (fun z : Fin d → ℝ => ∑ i ∈ (∅ : Finset (Fin d)), (F z (Pi.single i (1 : ℝ))) • ψ i)
              = fun _ => (0 : (Fin d → ℝ) →L[ℝ] ℝ) := by
          funext z
          simp
        rw [hgoal]
        fun_prop
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hterm a).add ih
  have hsum :
      DifferentiableWithinAt ℝ (fun z => ∑ i, (F z (Pi.single i (1 : ℝ))) • ψ i) t y :=
    hsumAux Finset.univ
  exact hsum.congr (fun x _ => hexp x) (hexp y)
  /- @proof-region region.target-node.session.e553c0b59bd436c5 end -/

end
end Statlib.Imported

