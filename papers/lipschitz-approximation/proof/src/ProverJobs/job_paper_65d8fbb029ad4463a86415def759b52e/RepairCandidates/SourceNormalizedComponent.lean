import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NormalizedStateComponent
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SourceComponentRhoBudget
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SourceComponentWidthBudget

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
local notation "CrossNet" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
local notation "crossRho" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
local notation "md" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md
local notation "Dd" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd
set_option maxHeartbeats 1000000

theorem source_normalized_component
    (d n q r B M:ℕ) (hn:1 ≤ n) (hnd:n ≤ d) (hqd:q ≤ d) (hr:1 ≤ r) (hrd:r ≤ d) (hM:1 ≤ M)
    (al:Fin q→ℕ) (hal:∀i,1 ≤ al i) (hsum:∑i,al i=r) (eta:Fin q→Fin 2)
    (S:CrossNet) (hinS:S.dim 0=d) (hwS:∀j,j ≤ S.depth+1→S.dim j ≤ B)
    (Omega:Set (Fin d→ℝ)) (A C:ℝ) (hA:0 < A) (hC:1 ≤ C) (hAC:A ≤ C)
    (bf:Fin (n-1)→ℝ) (bc:Fin q→ℝ) (hbf:∀i,0 < bf i) (hbc:∀i,0 < bc i)
    (hcapf:∀i,A/bf i ≤ 2*C) (hcapc:∀i,A/bc i ≤ 2*C)
    (ix:(Fin (n-1)→Fin 2)→Fin 2→Fin (S.dim (S.depth+1)))
    (iy:Fin (n-1)→Fin 2→Fin (S.dim (S.depth+1)))
    (ir:Fin q→Fin (S.dim (S.depth+1))) (ih:Fin q→Fin 2→Fin (S.dim (S.depth+1)))
    (ie:Fin (d-n)→Fin (S.dim (S.depth+1))) (nu:Fin (d-n)→Fin 2)
    (hxr:∀i b,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (ix i b)∈Set.Icc 0 A)
    (hyr:∀i b,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (iy i b)∈Set.Icc 0 (bf i))
    (hrr:∀i,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (ir i)∈Set.Icc 0 (bc i))
    (hhr:∀i b,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (ih i b)∈Set.Icc 0 (bc i))
    (her:∀i,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (ie i)∈Set.Icc (0:ℝ) 1)
    (hd2:2 ≤ d) (hSize:B ≤ 2^d+7*d) (hRead:C ≤ (2:ℝ)^(d-r)) (hCap:C ≤ (2:ℝ)^(d-2))
    (N:ℝ) (hN:0 ≤ N) (hNB:N ≤ (2:ℝ)^d+7*d)
    (hRho:crossRho S ≤ Real.exp (((n:ℝ)-1)/2+((n:ℝ)+1)*C^2)*Real.exp ((d:ℝ)/2)*Real.sqrt 2*N^2) :
    let sv:(Fin d→ℝ)→Fin (S.dim (S.depth+1))→ℝ:=fun x j=>S.eval (fun t=>x (Fin.cast hinS t)) j
    let X:=fun i b x=>sv x (ix i b)/A
    let Y:=fun i b x=>sv x (iy i b)/bf i
    let R:=fun i x=>sv x (ir i)/bc i
    let H:=fun i b x=>sv x (ih i b)/bc i
    let E:=fun i x=>if (nu i:ℕ)=0 then 1-sv x (ie i) else sv x (ie i)
    ∃(T:CrossNet) (hin:T.dim 0=d) (hout:T.dim (T.depth+1)=1),
      T.depth=S.depth+md (d+r)*Dd (d+r) M ∧
      (∀j,j ≤ T.depth+1→T.dim j ≤ 20*d*4^d) ∧
      crossRho T ≤ Statlib.Imported.Gd d ∧
      ∀x∈Omega,
        |T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm 0)-
          A*(∑xi:Fin (n-1)→Fin 2,(X xi 0 x-X xi 1 x)*∏v,Y v (xi v) x)*
          (∏i,R i x*((H i 1 x)^(al i-1)+(-1:ℝ)^(al i+(eta i:ℕ))*(H i 0 x)^(al i-1))/2)*
          (∏j,E j x)| ≤
            ((2:ℝ)^n*A)*(9*((2.1:ℝ)^(md (d+r))-1)*(2:ℝ)^(-(2*(M:ℤ)))) := by
  classical
  dsimp only
  obtain ⟨T,hin,hout,hTd,hTw,hTr,hTe⟩:=normalized_state_component d n q r B M hn hnd hqd hr hrd hM al hal hsum eta
    S hinS hwS Omega A C hA hC hAC bf bc hbf hbc hcapf hcapc ix iy ir ih ie nu hxr hyr hrr hhr her
  have hSr:0 ≤ crossRho S:=by
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
    apply Finset.prod_nonneg
    intro j hj
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
    apply Real.sSup_nonneg
    rintro a ⟨I,J,hI,hJ,rfl⟩
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  have hNorm:=normalizer_readout_collapsed_budget d n q r (by omega) hr hrd hnd A C hA (by linarith) hRead
  have hBound:crossRho T ≤ Statlib.Imported.Gd d:=by
    calc
      _ ≤ crossRho S*(Real.sqrt (2^(n+q)*(d+r):ℕ)*(2*C/A)) *
          (6*Real.sqrt (2*Real.exp 1))^(md (d+r))*(Real.sqrt (2^(n+q):ℕ)*(A*(1/2:ℝ)^q)):=hTr
      _ = crossRho S*((Real.sqrt (2^(n+q)*(d+r):ℕ)*(2*C/A)) *
          (Real.sqrt (2^(n+q):ℕ)*(A*(1/2:ℝ)^q)))*(6*Real.sqrt (2*Real.exp 1))^(md (d+r)):=by ring
      _ ≤ crossRho S*((4:ℝ)^d*Real.sqrt (2*d:ℕ))*(6*Real.sqrt (2*Real.exp 1))^(md (d+r)):=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNorm hSr) (by positivity)
      _ ≤ (Real.exp (((n:ℝ)-1)/2+((n:ℝ)+1)*C^2)*Real.exp ((d:ℝ)/2)*Real.sqrt 2*N^2)*
          ((4:ℝ)^d*Real.sqrt (2*d:ℕ))*(6*Real.sqrt (2*Real.exp 1))^(md (d+r)):=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRho (by positivity)) (by positivity)
      _ ≤ _:=source_component_rho_budget d n r hd2 hnd hrd C N (by linarith) hCap hN hNB
  exact ⟨T,hin,hout,hTd,fun j hj=>(hTw j hj).trans (source_component_width_budget d n q r B (by omega) hnd hqd hrd hSize),hBound,hTe⟩
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.source_normalized_component

