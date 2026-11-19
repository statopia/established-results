import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_1317973078_b51fff63_8f74ddaf

namespace PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36

set_option autoImplicit false in
theorem statopia_math_node_2603956917_bcfef6f4 : ∀ (ns d : ℕ) (W : Matrix (Fin 1) (Fin d) ℝ)
    (b : Fin 1 → ℝ) (I0 : Finset (Finset (Fin (ns + d))))
    (I0' : Finset (Finset (Fin d)))
    (hH2 : ∀ J ∈ I0,
      (J.filter (fun c : Fin (ns + d) => ns ≤ (c : ℕ))).attach.image
        (fun c => (⟨(c.1 : ℕ) - ns, by
          have hc : (c.1 : ℕ) < ns + d := c.1.isLt
          have h1 : ns ≤ (c.1 : ℕ) := (Finset.mem_filter.mp c.2).2
          omega⟩ : Fin d)) ∈ I0'),
    let Mp : Matrix (Fin ns) (Fin (ns + d)) ℝ :=
      Matrix.of (fun (r : Fin ns) (c : Fin (ns + d)) =>
        if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
        else if (r : ℕ) = 0 then
          W 0 ⟨(c : ℕ) - ns, by
            have hc : (c : ℕ) < ns + d := c.isLt
            omega⟩
        else 0)
    let bp : Fin ns → ℝ := fun (r : Fin ns) => if (r : ℕ) = 0 then b 0 else 0
    ssnpNorm (admissibleIdx Mp bp) I0 Mp ≤
      Real.sqrt (1 + (ssnpNorm (admissibleIdx W b) I0' W) ^ 2) := by
  /- @proof-region region.target-node.session.2f97079c0ce71eb3 begin -/
  intro ns d W b I0 I0' hH2
  set s : ℝ := ssnpNorm (admissibleIdx W b) I0' W with hs
  unfold ssnpNorm
  refine Real.sSup_le ?_ (Real.sqrt_nonneg (1 + s ^ 2))
  intro c hc
  obtain ⟨I, hI, J, hJ, rfl⟩ := hc
  unfold opNormSpectral
  refine Real.sSup_le ?_ (Real.sqrt_nonneg (1 + s ^ 2))
  rintro c ⟨x, hxnorm, rfl⟩
  apply Real.sqrt_le_sqrt
  have hc := statopia_math_node_1317973078_b51fff63 ns d W b I0 I0' hH2 I J hJ x
  have hs' : ssnpNorm (admissibleIdx W b) I0' W = s := by rw [hs]
  simp only [Matrix.submatrix_apply, Matrix.of_apply, hs', hxnorm, mul_one] at hc ⊢
  exact hc
  /- @proof-region region.target-node.session.2f97079c0ce71eb3 end -/

end Statlib.Imported

