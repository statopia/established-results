import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ExternalNodes.Node_a560fb48608b4fa9877f

namespace PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_1508758388_f1884a96 : ∀ (iota kappa iota2 kappa2 : Type)
    [Fintype iota] [Fintype kappa] [DecidableEq kappa]
    [Fintype iota2] [Fintype kappa2] [DecidableEq kappa2]
    (eiota : iota ≃ iota2) (ekappa : kappa ≃ kappa2)
    (A : Matrix iota kappa ℝ),
    PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.opNormSpectral
        (A.submatrix (⇑eiota.symm) (⇑ekappa.symm)) =
      PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.opNormSpectral A := by
  /- @proof-region region.target-node.session.df9a68ca95ef49b3 begin -/
  classical
  intro iota kappa iota2 kappa2 i1 i2 i3 i4 i5 i6 eiota ekappa A
  set B : Matrix iota2 kappa2 ℝ := A.submatrix (⇑eiota.symm) (⇑ekappa.symm) with hB
  have key : ∀ c : ℝ,
      (∃ x : kappa2 → ℝ, (∑ j, x j ^ 2) = 1 ∧ c = Real.sqrt (∑ i : iota2, (∑ j : kappa2, B i j * x j) ^ 2))
        ↔ (∃ x : kappa → ℝ, (∑ j, x j ^ 2) = 1 ∧ c = Real.sqrt (∑ i : iota, (∑ j : kappa, A i j * x j) ^ 2)) := by
    intro c
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨fun j => x (ekappa j), ?_, ?_⟩
      · have h1 : (∑ j : kappa, x (ekappa j) ^ 2) = ∑ j : kappa2, x j ^ 2 :=
          Fintype.sum_equiv ekappa (fun j : kappa => x (ekappa j) ^ 2) (fun j : kappa2 => x j ^ 2) (fun j => rfl)
        rw [h1, hx]
      · have hinner : ∀ i : iota, (∑ j : kappa2, B (eiota i) j * x j) = ∑ k : kappa, A i k * x (ekappa k) := by
          intro i
          have h1 : (∑ j : kappa2, B (eiota i) j * x j) = ∑ j : kappa2, A i (ekappa.symm j) * x j := by
            refine Finset.sum_congr rfl ?_
            intro j _
            simp only [hB, Matrix.submatrix_apply, Equiv.symm_apply_apply]
          rw [h1]
          exact (Fintype.sum_equiv ekappa (fun k : kappa => A i k * x (ekappa k)) (fun j : kappa2 => A i (ekappa.symm j) * x j) (fun k => by simp)).symm
        have houter : (∑ i : iota2, (∑ j : kappa2, B i j * x j) ^ 2) = ∑ i : iota, (∑ k : kappa, A i k * x (ekappa k)) ^ 2 := by
          rw [← Fintype.sum_equiv eiota (fun i : iota => (∑ j : kappa2, B (eiota i) j * x j) ^ 2) (fun i : iota2 => (∑ j : kappa2, B i j * x j) ^ 2) (fun i => rfl)]
          exact Finset.sum_congr rfl (fun i _ => by rw [hinner i])
        exact congrArg Real.sqrt houter
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun k => y (ekappa.symm k), ?_, ?_⟩
      · have h1 : (∑ k : kappa2, y (ekappa.symm k) ^ 2) = ∑ j : kappa, y j ^ 2 :=
          Fintype.sum_equiv ekappa.symm (fun k : kappa2 => y (ekappa.symm k) ^ 2) (fun j : kappa => y j ^ 2) (fun k => rfl)
        rw [h1, hy]
      · have hinner : ∀ i : iota, (∑ k : kappa2, B (eiota i) k * y (ekappa.symm k)) = ∑ j : kappa, A i j * y j := by
          intro i
          have h1 : (∑ k : kappa2, B (eiota i) k * y (ekappa.symm k)) = ∑ k : kappa2, A i (ekappa.symm k) * y (ekappa.symm k) := by
            refine Finset.sum_congr rfl ?_
            intro k _
            simp only [hB, Matrix.submatrix_apply, Equiv.symm_apply_apply]
          rw [h1]
          exact Fintype.sum_equiv ekappa.symm (fun k : kappa2 => A i (ekappa.symm k) * y (ekappa.symm k)) (fun j : kappa => A i j * y j) (fun k => rfl)
        have houter : (∑ i : iota2, (∑ k : kappa2, B i k * y (ekappa.symm k)) ^ 2) = ∑ i : iota, (∑ j : kappa, A i j * y j) ^ 2 := by
          rw [← Fintype.sum_equiv eiota (fun i : iota => (∑ k : kappa2, B (eiota i) k * y (ekappa.symm k)) ^ 2) (fun i : iota2 => (∑ k : kappa2, B i k * y (ekappa.symm k)) ^ 2) (fun i => rfl)]
          exact Finset.sum_congr rfl (fun i _ => by rw [hinner i])
        exact (congrArg Real.sqrt houter).symm
  have hset : {c : ℝ | ∃ x : kappa2 → ℝ, (∑ j, x j ^ 2) = 1 ∧ c = Real.sqrt (∑ i : iota2, (∑ j : kappa2, B i j * x j) ^ 2)}
      = {c : ℝ | ∃ x : kappa → ℝ, (∑ j, x j ^ 2) = 1 ∧ c = Real.sqrt (∑ i : iota, (∑ j : kappa, A i j * x j) ^ 2)} := by
    ext c
    exact key c
  unfold PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.opNormSpectral
  rw [hset]
  /- @proof-region region.target-node.session.df9a68ca95ef49b3 end -/

end Statlib.Imported

