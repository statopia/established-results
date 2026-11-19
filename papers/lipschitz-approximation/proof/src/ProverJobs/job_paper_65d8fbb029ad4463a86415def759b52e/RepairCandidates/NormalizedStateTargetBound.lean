import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NormalizedStateComponent
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.StateProductTargetBound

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

theorem normalized_state_target_bound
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
    (her:∀i,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (ie i)∈Set.Icc (0:ℝ) 1) :
    let sv:(Fin d→ℝ)→Fin (S.dim (S.depth+1))→ℝ:=fun x j=>S.eval (fun t=>x (Fin.cast hinS t)) j
    let X:=fun i b x=>sv x (ix i b)/A
    let Y:=fun i b x=>sv x (iy i b)/bf i
    let R:=fun i x=>sv x (ir i)/bc i
    let H:=fun i b x=>sv x (ih i b)/bc i
    let E:=fun i x=>if (nu i:ℕ)=0 then 1-sv x (ie i) else sv x (ie i)
    ∀x∈Omega,|A*(∑xi:Fin (n-1)→Fin 2,(X xi 0 x-X xi 1 x)*∏v,Y v (xi v) x)*
          (∏i,R i x*((H i 1 x)^(al i-1)+(-1:ℝ)^(al i+(eta i:ℕ))*(H i 0 x)^(al i-1))/2)*
          (∏j,E j x)| ≤ (2:ℝ)^n*A := by
  classical
  dsimp only
  intro x hx
  have hnorm (j:Fin (S.dim (S.depth+1))) (b:ℝ) (hb:0 < b)
      (hv:S.eval (fun t=>x (Fin.cast hinS t)) j∈Set.Icc 0 b) :
      S.eval (fun t=>x (Fin.cast hinS t)) j/b∈Set.Icc (0:ℝ) 1:=
    ⟨div_nonneg hv.1 hb.le,(div_le_one hb).2 hv.2⟩
  apply state_product_target_bound d n q r hn hnd hqd hrd al hal hsum eta A hA.le
    (fun i b=>S.eval (fun t=>x (Fin.cast hinS t)) (ix i b)/A)
    (fun i b=>S.eval (fun t=>x (Fin.cast hinS t)) (iy i b)/bf i)
    (fun i=>S.eval (fun t=>x (Fin.cast hinS t)) (ir i)/bc i)
    (fun i b=>S.eval (fun t=>x (Fin.cast hinS t)) (ih i b)/bc i)
    (fun i=>if (nu i:ℕ)=0 then 1-S.eval (fun t=>x (Fin.cast hinS t)) (ie i) else S.eval (fun t=>x (Fin.cast hinS t)) (ie i))
  · intro i b;exact hnorm _ A hA (hxr i b x hx)
  · intro i b;exact hnorm _ _ (hbf i) (hyr i b x hx)
  · intro i;exact hnorm _ _ (hbc i) (hrr i x hx)
  · intro i b;exact hnorm _ _ (hbc i) (hhr i b x hx)
  · intro i
    by_cases hi:(nu i:ℕ)=0
    · simp only[if_pos hi]
      have he:=her i x hx
      constructor <;> linarith[he.1,he.2]
    · simp only[if_neg hi]
      exact her i x hx
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.normalized_state_target_bound

