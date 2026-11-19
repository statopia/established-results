import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OuterAssemblyManual.PrecisionBudgets
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SourceLambdaNative.Counts

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
set_option maxHeartbeats 1000000

theorem source_lambda_card (m J : ℕ) : Fintype.card (passiveLambda m J)=(J+2)^m := by
  simp [passiveLambda,Fintype.card_fun,Fintype.card_sum,Nat.add_comm]

theorem source_lambda_error_sum (d q J M r : ℕ) (hqd : q ≤ d)
    (err : passiveLambda (d-q) J→ℝ)
    (he : ∀lam,err lam ≤ (((2:ℝ)^J)^r)⁻¹*(4:ℝ)^d*
      (9*((2.1:ℝ)^(Nat.clog 2 (d+r))-1))*
        (2:ℝ)^(-(2*((M+(d*J+10*d+10):ℕ):ℤ)))) (hr : r ≤ d) :
    (∑lam,err lam) ≤ (((2:ℝ)^J)^r)⁻¹*(2:ℝ)^(-(2*(M:ℤ))) := by
  classical
  calc
    _ ≤ ∑lam:passiveLambda (d-q) J,(((2:ℝ)^J)^r)⁻¹*(4:ℝ)^d*
        (9*((2.1:ℝ)^(Nat.clog 2 (d+r))-1))*
          (2:ℝ)^(-(2*((M+(d*J+10*d+10):ℕ):ℤ))) := Finset.sum_le_sum (fun lam _=>he lam)
    _ = (((2:ℝ)^J)^r)⁻¹*(((J:ℝ)+2)^(d-q)*(4:ℝ)^d*
        (9*((2.1:ℝ)^(Nat.clog 2 (d+r))-1))*
          (2:ℝ)^(-(2*((M+(d*J+10*d+10):ℕ):ℤ)))) := by
      simp only [Finset.sum_const,Finset.card_univ,source_lambda_card,nsmul_eq_mul]
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (precision_total_error_zpow d (d-q) J M (d+r) (by omega) (by omega)) (by positivity)

theorem source_Qds_one_le (d : ℕ) (s : ℝ) (hk : 0<kappa d s) : 1 ≤ Qds d s := by
  have hp : (2:ℝ)^(-kappa d s)<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  unfold Qds
  have : 0 ≤ (1-(2:ℝ)^(-kappa d s))⁻¹ := inv_nonneg.mpr (by linarith)
  linarith

theorem source_lambda_norm_sum (d q J : ℕ) (hq : 1 ≤ q) (hqd : q ≤ d)
    (s : ℝ) (hk : 0<kappa d s) :
    (∑lam : passiveLambda (d-q) J,∏i : passiveDetailSet (d-q) J lam,
      (Sum.elim (fun _:Fin 2=>(1:ℝ)) (fun l:Fin J=>((2:ℝ)^(l:ℕ))⁻¹) (lam i))^(kappa d s))
      ≤ (Qds d s)^(d-1) := by
  apply (native_source_lambda_scale_sum (d-q) J (kappa d s) hk).trans
  change (Qds d s)^(d-q) ≤ (Qds d s)^(d-1)
  exact pow_le_pow_right₀ (source_Qds_one_le d s hk) (by omega)

#print axioms source_lambda_error_sum
#print axioms source_lambda_norm_sum
end
end Statlib.Imported

