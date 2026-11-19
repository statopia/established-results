import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_4104449012_de375fd5_315d36ba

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
theorem statopia_math_node_2846251202_0ad4045f : ∀ (d D : ℕ) (N : Net d D) (q : ℕ)
    (hlower : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, -(3 / 8 : ℝ) ≤ N.eval x),
    ∃ N' : Net d (D + q),
      N'.width ≤ N.width ∧ N'.rho ≤ N.rho ∧
        (∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, N'.eval x = N.eval x) := by
  /- @proof-region region.target-node.session.d474f4f4e78890df begin -/
  intro d D N q hlower
  have h_opnn : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
      0 ≤ opNormSpectral A := by
    intro ι κ _ _ A
    exact Real.sSup_nonneg (fun c hc => by
      obtain ⟨x, -, rfl⟩ := hc
      exact Real.sqrt_nonneg _)
  have h_ssnpnn : ∀ {nc nr : ℕ} (Ir : Finset (Finset (Fin nr)))
      (Jc : Finset (Finset (Fin nc))) (W : Matrix (Fin nr) (Fin nc) ℝ),
      0 ≤ ssnpNorm Ir Jc W := by
    intro nc nr Ir Jc W
    exact Real.sSup_nonneg (fun c hc => by
      obtain ⟨I, -, J, -, rfl⟩ := hc
      exact h_opnn _)
  have one_step : ∀ {d D : ℕ} (N : Net d D),
      ∃ N' : Net d (D + 1),
        N'.width ≤ N.width ∧
        (∀ I0, Net.rhoAux N' I0 ≤ Net.rhoAux N I0) ∧
        (∀ x, N'.eval x = max (N.eval x + 3 / 8) 0 - 3 / 8) := by
    intro d D N
    induction N with
    | base d W b =>
      refine ⟨Net.step 1 W (fun _ => b 0 + 3 / 8)
        (Net.base 1 (fun _ _ => (1 : ℝ)) (fun _ => -(3 / 8))), ?_, ?_, ?_⟩
      · simp [Net.width]
      · intro I0
        exact statopia_math_node_4104449012_de375fd5 W b I0
      · intro x
        simp only [Net.eval, Fin.sum_univ_one, one_mul, sub_eq_add_neg]
        simp only [add_assoc]
    | step m W b rest ih =>
      obtain ⟨rest', hw, hr, he⟩ := ih
      refine ⟨Net.step m W b rest', ?_, ?_, ?_⟩
      · simp only [Net.width]
        exact max_le_max le_rfl hw
      · intro I0
        exact mul_le_mul_of_nonneg_left (hr (admissibleIdx W b)) (h_ssnpnn (admissibleIdx W b) I0 W)
      · intro x
        exact he _
  have iter : ∀ (q : ℕ) {d D : ℕ} (N : Net d D),
      (∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, -(3 / 8 : ℝ) ≤ N.eval x) →
      ∃ N' : Net d (D + q),
        N'.width ≤ N.width ∧ N'.rho ≤ N.rho ∧
          (∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, N'.eval x = N.eval x) := by
    intro q
    induction q with
    | zero =>
      intro d D N h
      exact ⟨N, le_refl _, le_refl _, fun x _ => rfl⟩
    | succ q ih =>
      intro d D N h
      obtain ⟨Nq, hwq, hrq, heq⟩ := ih N h
      have hNqlb : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, -(3 / 8 : ℝ) ≤ Nq.eval x := by
        intro x hx
        rw [heq x hx]
        exact h x hx
      obtain ⟨M, hwM, hrM, heM⟩ := one_step Nq
      refine ⟨M, ?_, ?_, ?_⟩
      · exact hwM.trans hwq
      · exact (hrM {(Finset.univ : Finset (Fin d))}).trans hrq
      · intro x hx
        rw [heM x, heq x hx]
        have hmax : max (N.eval x + 3 / 8) 0 = N.eval x + 3 / 8 := by
          apply le_antisymm
          · exact max_le le_rfl (by linarith [h x hx])
          · exact le_max_left _ _
        rw [hmax]; ring
  exact iter q N hlower
  /- @proof-region region.target-node.session.d474f4f4e78890df end -/

end Statlib.Imported

