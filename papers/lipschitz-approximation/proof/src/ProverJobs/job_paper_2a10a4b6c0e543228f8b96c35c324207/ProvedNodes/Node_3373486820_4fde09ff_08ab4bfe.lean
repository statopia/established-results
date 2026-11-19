import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1802581420_3263255f_b91cc3e8
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3757703136_0b2a04e5_efd6b040
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207



open scoped BigOperators Matrix.Norms.L2Operator
open Matrix
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroAccumulator.ReluNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroAccumulator.ReluNet))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroAccumulator then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroAccumulator))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroAccumulator _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroAccumulator.ReluNet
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
theorem statopia_math_node_3373486820_4fde09ff : ∀ (d D : ℕ) (w : ℕ → ℕ) (Θ : ReluNet d D w)
    (hD : 1≤D) (hwout : w (D+1)=1)
    (hnc : ∃v v' : Fin (w 0) → ℝ, Θ.eval hwout v ≠ Θ.eval hwout v')
    (Γ : ℝ) (hΓ : 0<Γ) (hrho : Θ.rho≤Γ),
    ∃ Θ' : ReluNet d D w,
      (∀v : Fin (w 0) → ℝ,Θ'.eval hwout v=Θ.eval hwout v) ∧ Θ'.Balanced Γ := by
  /- @proof-region region.target-node.session.c932af698848461b begin -/
  intro d D w Θ hD hwout hnc Γ hΓ hrho
  have hρpos : 0 < Θ.rho :=
    statopia_math_node_3757703136_0b2a04e5 d D w Θ hD hwout hnc
  obtain ⟨Θ', heval, hBal⟩ :
      ∃ Θ' : ReluNet d D w,
        (∀ v : Fin (w 0) → ℝ, Θ'.eval hwout v = Θ.eval hwout v) ∧ Θ'.Balanced Γ := by
    have hΘ := statopia_math_node_1802581420_3263255f D w d ⟨Θ.W, Θ.b⟩ hD hwout
    have hrhoSSNP :
        PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho
            ⟨Θ.W, Θ.b⟩ = Θ.rho := by
      show (∏ k : Fin (D + 1),
            PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp
              ⟨Θ.W, Θ.b⟩ k) = ∏ k : Fin (D + 1), Θ.ssnpFactor k
      exact Finset.prod_congr rfl (fun k _ => (hΘ.2 k).symm)
    have hρR :
        0 < PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho
            ⟨Θ.W, Θ.b⟩ := by
      rw [hrhoSSNP]
      exact hρpos
    obtain ⟨ΘR, hnet, hssnp⟩ :=
      (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.paper_33e631f4510547698aa6a79a62f1e3ce).1
        D w
        (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.width D w)
        ⟨Θ.W, Θ.b⟩ hD (le_refl _) hρR (Real.sqrt Γ) (Real.sqrt_pos_of_pos hΓ)
    have hR := statopia_math_node_1802581420_3263255f D w d ΘR hD hwout
    refine ⟨⟨ΘR.W, ΘR.b⟩, ?_, ?_⟩
    · intro v
      exact (hR.1 v).trans ((congrFun (congrFun hnet v)
        ⟨0, by rw [hwout]; exact Nat.one_pos⟩).trans (hΘ.1 v).symm)
    · refine ⟨?_, ?_, ?_⟩
      · rw [hR.2 ⟨0, Nat.succ_pos D⟩, hssnp ⟨0, Nat.succ_pos D⟩,
          if_pos (show ((⟨0, Nat.succ_pos D⟩ : Fin (D + 1)) : ℕ) = 0 from rfl)]
      · rw [hR.2 ⟨D, Nat.lt_succ_self D⟩, hssnp ⟨D, Nat.lt_succ_self D⟩]
        have hDne : ¬ ((⟨D, Nat.lt_succ_self D⟩ : Fin (D + 1)) : ℕ) = 0 := by
          have hval : ((⟨D, Nat.lt_succ_self D⟩ : Fin (D + 1)) : ℕ) = D := rfl
          rw [hval]
          omega
        rw [if_neg hDne,
          if_pos (show ((⟨D, Nat.lt_succ_self D⟩ : Fin (D + 1)) : ℕ) = D from rfl),
          hrhoSSNP]
        rw [div_le_iff₀ (Real.sqrt_pos_of_pos hΓ)]
        calc Θ.rho ≤ Γ := hrho
          _ = Real.sqrt Γ * Real.sqrt Γ := (Real.mul_self_sqrt (le_of_lt hΓ)).symm
      · intro k hk1 hk2
        have hk0 : ¬ ((k : ℕ) = 0) := by omega
        have hkD : ¬ ((k : ℕ) = D) := by omega
        rw [hR.2 k, hssnp k, if_neg hk0, if_neg hkD]
  exact ⟨Θ',heval,hBal⟩
  /- @proof-region region.target-node.session.c932af698848461b end -/

end

end Statlib.Imported

