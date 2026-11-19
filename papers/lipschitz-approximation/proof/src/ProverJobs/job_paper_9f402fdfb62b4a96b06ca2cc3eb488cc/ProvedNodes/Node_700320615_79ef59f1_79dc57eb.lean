import Lean
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Vocabulary
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Base
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.ProvedNodes.Node_1805955932_80f22bee_6ecfbba2
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.ProvedNodes.Node_2250758566_39695b6c_d91aaa61

namespace PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Net then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Net))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.Net
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNNRep))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.SSNNRep

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_700320615_79ef59f1 : let Afun : ℕ → ℕ → ℝ := fun i j =>
      if j = 0 then (if i = 2 then 0 else 1 / 2) else (if i = 1 then 0 else 1 / 2)
    let A : Matrix (Fin 3) (Fin 2) ℝ := fun i j => Afun i.val j.val
    let Bfun : ℕ → ℝ := fun j => if j = 0 then 2 else -2
    let b : Matrix (Fin 1) (Fin 3) ℝ := fun _ j => Bfun j.val
    let ThetaA : Net 0 :=
      ⟨fun l => if l = 0 then 2 else 3,
       fun l i j => if l = 0 then Afun i.val j.val else 0,
       fun _ _ => 0⟩
    let ThetaB : Net 0 :=
      ⟨fun l => if l = 0 then 3 else 1,
       fun l i j => if l = 0 then Bfun j.val else 0,
       fun _ _ => 0⟩
    ((∀ v : Fin 2 → ℝ, ThetaA.eval v = fun k : Fin 3 =>
        if (k : ℕ) = 0 then (1 / 2) * (v 0 + v 1)
        else if (k : ℕ) = 1 then (1 / 2) * v 0
        else (1 / 2) * v 1) ∧
      (∀ u : Fin 3 → ℝ,
        ThetaB.eval u = fun _ : Fin 1 => 2 * u 0 - 2 * u 1 - 2 * u 2)) ∧
    (matOpNorm A = Real.sqrt 3 / 2) ∧
    (matOpNorm b = 2 * Real.sqrt 3) ∧
    (Real.sqrt (∑ j : Fin 3, (b 0 j) ^ 2) = 2 * Real.sqrt 3) ∧
    (layerNorm ThetaA 0 = Real.sqrt 3 / 2) ∧
    (layerNorm ThetaB 0 = 2 * Real.sqrt 3) ∧
    (rho ThetaA = Real.sqrt 3 / 2) ∧
    (rho ThetaB = 2 * Real.sqrt 3) := by
  /- @proof-region region.target-node.session.bfab5a5449cb6300 begin -/
  let Afun : ℕ → ℕ → ℝ := fun i j =>
      if j = 0 then (if i = 2 then 0 else 1 / 2) else (if i = 1 then 0 else 1 / 2)
  let A : Matrix (Fin 3) (Fin 2) ℝ := fun i j => Afun i.val j.val
  let Bfun : ℕ → ℝ := fun j => if j = 0 then 2 else -2
  let b : Matrix (Fin 1) (Fin 3) ℝ := fun _ j => Bfun j.val
  let ThetaA : Net 0 :=
    ⟨fun l => if l = 0 then 2 else 3,
     fun l i j => if l = 0 then Afun i.val j.val else 0,
     fun _ _ => 0⟩
  let ThetaB : Net 0 :=
    ⟨fun l => if l = 0 then 3 else 1,
     fun l i j => if l = 0 then Bfun j.val else 0,
     fun _ _ => 0⟩
  change ((∀ v : Fin 2 → ℝ, ThetaA.eval v = fun k : Fin 3 =>
      if (k : ℕ) = 0 then (1 / 2) * (v 0 + v 1)
      else if (k : ℕ) = 1 then (1 / 2) * v 0
      else (1 / 2) * v 1) ∧
    (∀ u : Fin 3 → ℝ,
      ThetaB.eval u = fun _ : Fin 1 => 2 * u 0 - 2 * u 1 - 2 * u 2)) ∧
  (matOpNorm A = Real.sqrt 3 / 2) ∧
  (matOpNorm b = 2 * Real.sqrt 3) ∧
  (Real.sqrt (∑ j : Fin 3, (b 0 j) ^ 2) = 2 * Real.sqrt 3) ∧
  (layerNorm ThetaA 0 = Real.sqrt 3 / 2) ∧
  (layerNorm ThetaB 0 = 2 * Real.sqrt 3) ∧
  (rho ThetaA = Real.sqrt 3 / 2) ∧
  (rho ThetaB = 2 * Real.sqrt 3)
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    funext k
    fin_cases k <;>
      simp [Net.eval, Net.evalAux, Net.affine, ThetaA, Afun, Matrix.mulVec] <;>
      ring
  · intro u
    funext k
    fin_cases k <;>
      simp [Net.eval, Net.evalAux, Net.affine, ThetaB, Bfun, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] <;>
      ring
  · exact statopia_math_node_1805955932_80f22bee.1
  · exact statopia_math_node_1805955932_80f22bee.2
  · have hsum : (∑ j : Fin 3, (b 0 j) ^ 2) = 12 := by
      simp [b, Bfun, Fin.sum_univ_three]
      norm_num
    have h12 : Real.sqrt (12 : ℝ) = 2 * Real.sqrt 3 := by
      have h : (2 * Real.sqrt 3) ^ 2 = (12 : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      rw [← h, Real.sqrt_sq (by positivity)]
    rw [hsum]
    exact h12
  · exact statopia_math_node_2250758566_39695b6c.1
  · exact statopia_math_node_2250758566_39695b6c.2
  · rw [show rho ThetaA = layerNorm ThetaA 0 by simp [rho]]
    exact statopia_math_node_2250758566_39695b6c.1
  · rw [show rho ThetaB = layerNorm ThetaB 0 by simp [rho]]
    exact statopia_math_node_2250758566_39695b6c.2
  /- @proof-region region.target-node.session.bfab5a5449cb6300 end -/

end Statlib.Imported

