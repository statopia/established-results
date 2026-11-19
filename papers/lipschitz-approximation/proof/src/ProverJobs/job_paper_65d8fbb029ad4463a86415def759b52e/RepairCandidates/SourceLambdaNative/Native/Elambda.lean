import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SourceLambdaNative.Native.Partition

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
set_option maxRecDepth 10000
set_option autoImplicit false in
theorem native_source_lambda_decomposition : (∀ (d q J r : ℕ) (hqd : q≤ d)
    (α : Fin d→ℕ) (f : (Fin d→ℝ)→ℝ) (Theta : (Fin q→ℕ)→(Fin q→ℝ)→ℝ)
    (E : Finset (Fin q→ℕ)) (x : Fin d→ℝ),
    let a := fun (η : Fin q→ℕ) (k : Fin q→Fin (2^J)) (z : Fin (d-q)→ℝ)=>
      coefA q (((2:ℝ)^J)⁻¹) (fun w=>partialDeriv f α w/(midxFact α:ℝ))
        (fun i=>α ⟨i,lt_of_lt_of_le i.isLt hqd⟩) η (fun i=>(k i:ℕ)) z
    let U := fun (η : Fin q→ℕ) (lam : passiveLambda (d-q) J) (y : Fin d→ℝ)=>
      Theta η (actPart q y)*(((2:ℝ)^J)⁻¹)^(r-q)*
        ∑k:Fin q→Fin (2^J),(∏i,vTent (((2:ℝ)^J)⁻¹) (k i:ℕ) (actPart q y i))*
          passiveLambdaComponent (d-q) J (a η k) lam (pasPart q y)
    (((2:ℝ)^J)⁻¹)^(r-q)*∑η∈E,Theta η (actPart q x)*
      ∑k:Fin q→Fin (2^J),(∏i,vTent (((2:ℝ)^J)⁻¹) (k i:ℕ) (actPart q x i))*
        (∑b:Fin (d-q)→Fin (2^J+1),
          (∏j,psi (((2:ℝ)^J)*max 0 (min 1 (pasPart q x j))-(b j:ℕ)))*
            a η k (fun j=>(b j:ℕ)/((2:ℝ)^J))) =
      ∑η∈E,∑lam:passiveLambda (d-q) J,U η lam x) := by
  /- @proof-region region.native.SourceLambda.Elambda begin -/
  classical
  intro d q J r hqd α f Theta E x
  classical
  dsimp only
  simp_rw [native_source_lambda_partition.2]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro η hη
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro lam hlam
  apply Finset.sum_congr rfl
  intro k hk
  ring
  /- @proof-region region.native.SourceLambda.Elambda end -/
end
end Statlib.Imported

