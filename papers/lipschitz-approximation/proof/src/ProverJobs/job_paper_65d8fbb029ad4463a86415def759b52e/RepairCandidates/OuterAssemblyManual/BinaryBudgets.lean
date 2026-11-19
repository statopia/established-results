import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base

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

theorem source_binary_sum_bound (d q : ℕ) (hqd : q ≤ d)
    (L : Type) [Fintype L] (g : (Fin q→Fin 2)→L→ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hg : ∀eta,(∑lam,g eta lam) ≤ R) :
    (∑v:(Fin q→Fin 2)×L,g v.1 v.2) ≤ (2:ℝ)^d*R := by
  classical
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑eta:(Fin q→Fin 2),R := Finset.sum_le_sum (fun eta _=>hg eta)
    _ = (2:ℝ)^q*R := by simp
    _ ≤ (2:ℝ)^d*R := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hqd) hR

theorem source_binary_error_budget (d q J r M : ℕ) (hqd : q ≤ d)
    (L : Type) [Fintype L] (err : (Fin q→Fin 2)→L→ℝ)
    (he : ∀eta,(∑lam,err eta lam) ≤ (((2:ℝ)^J)^r)⁻¹*(2:ℝ)^(-(2*(M:ℤ)))) :
    (∑v:(Fin q→Fin 2)×L,err v.1 v.2) ≤
      (2:ℝ)^(3*d)*(((2:ℝ)^J)^r)⁻¹*(2:ℝ)^(-(2*(M:ℤ))) := by
  apply (source_binary_sum_bound d q hqd L err _ (by positivity) he).trans
  have hh : (2:ℝ)^d ≤ (2:ℝ)^(3*d) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hm := mul_le_mul_of_nonneg_right hh
    (show 0 ≤ (((2:ℝ)^J)^r)⁻¹*(2:ℝ)^(-(2*(M:ℤ))) by positivity)
  nlinarith
#print axioms source_binary_sum_bound
#print axioms source_binary_error_budget
end
end Statlib.Imported

