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
theorem statopia_math_node_2339846715_bf78034c : ∀ (f : (Fin 1 → ℝ) → ℝ)
    (hf : ContDiffOn ℝ 2 f (LNN.cube 1)),
    DifferentiableOn ℝ
      (fun y : Fin 1 → ℝ => fderivWithin ℝ f (LNN.cube 1) y (fun _ : Fin 1 => (1 : ℝ)))
      (LNN.cube 1) := by
  /- @proof-region region.target-node.session.07e9ffe9fa96bf06 begin -/
  intro f hf
  have hU : UniqueDiffOn ℝ (LNN.cube 1) := by
    show UniqueDiffOn ℝ (Set.univ.pi fun _ : Fin 1 => Set.Icc (0 : ℝ) 1)
    exact UniqueDiffOn.univ_pi fun _ => uniqueDiffOn_Icc_zero_one
  intro y hy
  have hins : insert y (LNN.cube 1) = LNN.cube 1 := Set.insert_eq_of_mem hy
  have h2 : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ 1 f (LNN.cube 1)) (LNN.cube 1) y :=
    (hf.contDiffWithinAt hy).differentiableWithinAt_iteratedFDerivWithin (by norm_num)
      (by simpa [hins] using hU)
  have hval : ∀ x ∈ LNN.cube 1,
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => (Fin 1 → ℝ)) ℝ
        (fun _ : Fin 1 => (fun _ : Fin 1 => (1 : ℝ))))
        (iteratedFDerivWithin ℝ 1 f (LNN.cube 1) x)
        = fderivWithin ℝ f (LNN.cube 1) x (fun _ : Fin 1 => (1 : ℝ)) := by
    intro x hx
    show (iteratedFDerivWithin ℝ 1 f (LNN.cube 1) x)
        (fun _ : Fin 1 => (fun _ : Fin 1 => (1 : ℝ)))
        = fderivWithin ℝ f (LNN.cube 1) x (fun _ : Fin 1 => (1 : ℝ))
    rw [iteratedFDerivWithin_one_apply (𝕜 := ℝ) (s := LNN.cube 1) (f := f) (x := x)
      (hU.uniqueDiffWithinAt hx) (fun _ : Fin 1 => (fun _ : Fin 1 => (1 : ℝ)))]
  have hT : DifferentiableWithinAt ℝ
      (fun _ : Fin 1 → ℝ => (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => (Fin 1 → ℝ)) ℝ
        (fun _ : Fin 1 => (fun _ : Fin 1 => (1 : ℝ))))) (LNN.cube 1) y :=
    differentiableWithinAt_const (𝕜 := ℝ) (E := Fin 1 → ℝ)
      (F := ContinuousMultilinearMap ℝ (fun _ : Fin 1 => (Fin 1 → ℝ)) ℝ →L[ℝ] ℝ)
      (s := LNN.cube 1) (x := y)
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => (Fin 1 → ℝ)) ℝ
        (fun _ : Fin 1 => (fun _ : Fin 1 => (1 : ℝ))))
  have h3 : DifferentiableWithinAt ℝ
      (fun x => (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => (Fin 1 → ℝ)) ℝ
        (fun _ : Fin 1 => (fun _ : Fin 1 => (1 : ℝ))))
        (iteratedFDerivWithin ℝ 1 f (LNN.cube 1) x)) (LNN.cube 1) y :=
    hT.clm_apply h2
  exact h3.congr (fun x hx => (hval x hx).symm) (hval y hy).symm
  /- @proof-region region.target-node.session.07e9ffe9fa96bf06 end -/

end

end Statlib.Imported

