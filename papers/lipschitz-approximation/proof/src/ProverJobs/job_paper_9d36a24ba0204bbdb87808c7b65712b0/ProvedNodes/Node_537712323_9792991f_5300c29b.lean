import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_1450023507_06e5eaf5_b5139530
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_2625266332_7984f57a_cf7e15f7
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ExternalNodes.Node_36a9184c347446de8caf
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ExternalNodes.Node_3897af8a9bb44618b9dd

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
theorem statopia_math_node_537712323_9792991f : ∀ (k B : ℕ) (hk : 2 ≤ k) (hB : 1 ≤ B),
    ∃ phi : (Fin k → ℝ) → ℝ,
      phi ∈ Paper9d36.SSNN k (Nat.ceil (Real.logb 2 (k : ℝ)) * B) (10 * k)
          ((3 * Real.sqrt (2 * Real.exp 1)) ^ (Nat.ceil (Real.logb 2 (k : ℝ)))) ∧
        (∀ z ∈ Set.Icc (0 : Fin k → ℝ) 1, 0 ≤ phi z ∧ phi z ≤ 1) ∧
        (∀ z ∈ Set.Icc (0 : Fin k → ℝ) 1, (∃ i : Fin k, z i = 0) → phi z = 0) ∧
        (∀ z ∈ Set.Icc (0 : Fin k → ℝ) 1,
          |phi z - ∏ i : Fin k, z i| ≤
            6 * ((2 : ℝ) ^ (Nat.ceil (Real.logb 2 (k : ℝ))) - 1) *
              (2 : ℝ) ^ (-(2 * (B : ℤ)))) := by
  /- @proof-region region.target-node.session.1a4a1c3274d1b58a begin -/
  intro k B hk hB
  classical
  obtain ⟨-, hforall⟩ :=
    PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.paper_d74d92e956af485fba4679cc0a460516
      k B hk hB
  obtain ⟨phiExt, hSSNNext, hrange, hzeroExt, herrExt⟩ := hforall B hB
  have hmem : phiExt ∈ SSNN k (Nat.ceil (Real.logb 2 (k : ℝ)) * B) (10 * k)
      ((3 * Real.sqrt (2 * Real.exp 1)) ^ (Nat.ceil (Real.logb 2 (k : ℝ)))) :=
    statopia_math_node_2625266332_7984f57a k B hk hB phiExt hSSNNext
  have hzero : ∀ z ∈ Set.Icc (0 : Fin k → ℝ) 1, (∃ i : Fin k, z i = 0) → phiExt z = 0 := by
    intro z hz hzi
    obtain ⟨i, hi⟩ := hzi
    exact hzeroExt z hz (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  have herr : ∀ z ∈ Set.Icc (0 : Fin k → ℝ) 1,
      |phiExt z - (∏ i : Fin k, z i)| ≤
        6 * ((2 : ℝ) ^ (Nat.ceil (Real.logb 2 (k : ℝ))) - 1) *
          (2 : ℝ) ^ (-(2 * (B : ℤ))) := by
    intro z hz
    have hbox : ∀ x ∈ Set.Icc (0 : Fin k → ℝ) 1,
        |phiExt x - (∏ i : Fin k, x i)| ≤ 1 := by
      intro x hx
      have hx0 : ∀ i : Fin k, 0 ≤ x i := fun i => hx.1 i
      have hx1 : ∀ i : Fin k, x i ≤ 1 := fun i => hx.2 i
      have hp0 : 0 ≤ ∏ i : Fin k, x i := Finset.prod_nonneg (fun i _ => hx0 i)
      have hp1 : (∏ i : Fin k, x i) ≤ 1 := by
        have h := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin k)))
          (f := fun i : Fin k => x i) (g := fun _ : Fin k => (1 : ℝ))
          (fun i _ => hx0 i) (fun i _ => hx1 i)
        simpa using h
      have hr := hrange x hx
      rw [abs_le]
      constructor <;> linarith [hr.1, hr.2, hp0, hp1]
    have hbdd : BddAbove
        ((fun x => |phiExt x - (∏ i : Fin k, x i)|) '' Set.Icc (0 : Fin k → ℝ) 1) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact hbox x hx
    have hmem : |phiExt z - (∏ i : Fin k, z i)| ∈
        (fun x => |phiExt x - (∏ i : Fin k, x i)|) '' Set.Icc (0 : Fin k → ℝ) 1 :=
      ⟨z, hz, rfl⟩
    have hle := le_csSup hbdd hmem
    have hsup : sSup
        ((fun x => |phiExt x - (∏ i : Fin k, x i)|) '' Set.Icc (0 : Fin k → ℝ) 1) ≤
        6 * ((2 : ℝ) ^
          PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.mOf
            k - 1) * ((2 : ℝ) ^ (2 * B))⁻¹ := by
      have h := herrExt
      unfold PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.cubeSup
        at h
      unfold PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.twoPowNeg
        at h
      exact h
    have h2 := le_trans hle hsup
    have hmOf : PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.mOf
        k = Nat.ceil (Real.logb 2 (k : ℝ)) := rfl
    have htwo : ((2 : ℝ) ^ (2 * B))⁻¹ = (2 : ℝ) ^ (-(2 * (B : ℤ))) := by
      rw [zpow_neg]
      congr 1
    rw [hmOf, htwo] at h2
    exact h2
  exact ⟨phiExt, hmem, hrange, hzero, herr⟩
  /- @proof-region region.target-node.session.1a4a1c3274d1b58a end -/

end Statlib.Imported

