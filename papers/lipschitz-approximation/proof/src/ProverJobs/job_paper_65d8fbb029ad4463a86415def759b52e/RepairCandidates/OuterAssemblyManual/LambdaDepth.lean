import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OuterAssemblyManual.LambdaBudgets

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

theorem source_lambda_cell_budget (d q J : ℕ) (hqd : q ≤ d) :
    (∑lam : passiveLambda (d-q) J,2^(J*q)*Fintype.card (passiveCells (d-q) J lam))
      ≤ 2^d*(2^J)^d := by
  rw [native_source_lambda_intermediate_cell_count_total]
  have hK : 1 ≤ 2^J := Nat.one_le_pow _ _ (by norm_num)
  have hp : (2^J+1)^(d-q) ≤ (2*2^J)^(d-q) := Nat.pow_le_pow_left (by omega) _
  calc
    _ ≤ 2^(J*q)*(2*2^J)^(d-q) := Nat.mul_le_mul_left _ hp
    _ = 2^(d-q)*((2^J)^q*(2^J)^(d-q)) := by rw [pow_mul,mul_pow];ring
    _ = 2^(d-q)*(2^J)^d := by rw [←pow_add,show q+(d-q)=d by omega]
    _ ≤ 2^d*(2^J)^d := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem source_lambda_depth_budget (d q J M A : ℕ) (hq : 1 ≤ q) (hqd : q ≤ d)
    (D : passiveLambda (d-q) J→ℕ)
    (hD : ∀lam,D lam ≤ (2*d+6)*(2^(J*q)*Fintype.card (passiveCells (d-q) J lam))+
      d*2^J+2*d+1+A*(M+d*J+10*d+11)) :
    (∑lam,(D lam+1)) ≤
      ((2*d+6)*2^d+(3*d+2)*3^d+A*((11*d+10)*3^d)+A+1)*(2^J)^d+
      ((2*d+6)*2^d+(3*d+2)*3^d+A*((11*d+10)*3^d)+A+1)*(J+2)^(d-1)*(M+1) := by
  classical
  let C := (J+2)^(d-q)
  let X := (2^J)^d
  let Y := (J+2)^(d-1)*(M+1)
  have hC : C ≤ 3^d*X := (lambda_count_nat_bound d (d-q) J (by omega)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) (by omega)))
  have hCK : C*2^J ≤ 3^d*X := by
    calc
      _ ≤ (3^d*(2^J)^(d-q))*2^J := Nat.mul_le_mul_right _ (lambda_count_nat_bound d (d-q) J (by omega))
      _ = 3^d*(2^J)^(d-q+1) := by rw [pow_succ];ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) (by omega))
  have hT : C*(M+d*J+10*d+11) ≤ ((11*d+10)*3^d)*X+Y :=
    shifted_precision_depth_budget_nat d (d-q) J M (by omega)
  have hsum : (∑lam:passiveLambda (d-q) J,(D lam+1)) ≤
      (2*d+6)*(2^d*X)+C*(d*2^J+2*d+2)+A*(C*(M+d*J+10*d+11)) := by
    calc
      _ ≤ ∑lam:passiveLambda (d-q) J,
          ((2*d+6)*(2^(J*q)*Fintype.card (passiveCells (d-q) J lam))+
            (d*2^J+2*d+2)+A*(M+d*J+10*d+11)) :=
        Finset.sum_le_sum (fun lam _=>by have := hD lam;omega)
      _ = (2*d+6)*(∑lam:passiveLambda (d-q) J,2^(J*q)*Fintype.card (passiveCells (d-q) J lam))+
          C*(d*2^J+2*d+2)+A*(C*(M+d*J+10*d+11)) := by
        simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,source_lambda_card,smul_eq_mul]
        dsimp [C];ring
      _ ≤ _ := by gcongr;exact source_lambda_cell_budget d q J hqd
  have hCT : C*(d*2^J+2*d+2) ≤ (3*d+2)*3^d*X := by
    have h1:=Nat.mul_le_mul_left d hCK
    have h2:=Nat.mul_le_mul_left (2*d+2) hC
    nlinarith
  have hAT := Nat.mul_le_mul_left A hT
  have hh : (∑lam:passiveLambda (d-q) J,(D lam+1)) ≤
      ((2*d+6)*2^d+(3*d+2)*3^d+A*((11*d+10)*3^d))*X+A*Y := by
    nlinarith
  apply hh.trans
  let B0 := (2*d+6)*2^d+(3*d+2)*3^d+A*((11*d+10)*3^d)
  have hx : B0*X ≤ (B0+A+1)*X := Nat.mul_le_mul_right X (by omega)
  have hy : A*Y ≤ (B0+A+1)*Y := Nat.mul_le_mul_right Y (by omega)
  simpa only [B0,X,Y,mul_assoc] using Nat.add_le_add hx hy
#print axioms source_lambda_cell_budget
#print axioms source_lambda_depth_budget
end
end Statlib.Imported

