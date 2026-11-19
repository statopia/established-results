import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.StateProductReadout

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

theorem normalized_state_component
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
    ∃(T:CrossNet) (hin:T.dim 0=d) (hout:T.dim (T.depth+1)=1),
      T.depth=S.depth+md (d+r)*Dd (d+r) M ∧
      (∀j,j ≤ T.depth+1→T.dim j ≤ max B (2^(n+q)*(10*(d+r)))) ∧
      crossRho T ≤ crossRho S*
        (Real.sqrt (2^(n+q)*(d+r):ℕ)*(2*C/A)) *
        (6*Real.sqrt (2*Real.exp 1))^(md (d+r))*
        (Real.sqrt (2^(n+q):ℕ)*(A*(1/2:ℝ)^q)) ∧
      ∀x∈Omega,
        |T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm 0)-
          A*(∑xi:Fin (n-1)→Fin 2,(X xi 0 x-X xi 1 x)*∏v,Y v (xi v) x)*
          (∏i,R i x*((H i 1 x)^(al i-1)+(-1:ℝ)^(al i+(eta i:ℕ))*(H i 0 x)^(al i-1))/2)*
          (∏j,E j x)| ≤
            ((2:ℝ)^n*A)*(9*((2.1:ℝ)^(md (d+r))-1)*(2:ℝ)^(-(2*(M:ℤ)))) := by
  classical
  dsimp only
  let sv:(Fin d→ℝ)→Fin (S.dim (S.depth+1))→ℝ:=fun x j=>S.eval (fun t=>x (Fin.cast hinS t)) j
  let Pr:((Fin d→ℝ)→ℝ)→Prop:=fun g=>
    (∃(j:Fin (S.dim (S.depth+1))) (a b:ℝ),|a| ≤ 2*C/A ∧ ∀x∈Omega,g x=a*sv x j+b) ∧
    (∀x∈Omega,g x∈Set.Icc (0:ℝ) 1)
  let Atom:Type:={g:(Fin d→ℝ)→ℝ//Pr g}
  let atom:Atom→(Fin d→ℝ)→ℝ:=fun g=>g.val
  have hnorm (j:Fin (S.dim (S.depth+1))) (b:ℝ) (hb:0 < b) (hcap:A/b ≤ 2*C)
      (hval:∀x∈Omega,sv x j∈Set.Icc 0 b) : Pr (fun x=>sv x j/b):=by
    constructor
    · refine ⟨j,b⁻¹,0,?_,?_⟩
      · rw[abs_of_pos (inv_pos.mpr hb)]
        apply (le_div_iff₀ hA).2
        simpa only[div_eq_mul_inv,mul_comm] using hcap
      · intro x hx;dsimp only;ring
    · intro x hx
      obtain ⟨h0,h1⟩:=hval x hx
      exact ⟨div_nonneg h0 hb.le,(div_le_one hb).2 h1⟩
  have hnormX (i:Fin (n-1)→Fin 2) (b:Fin 2) : Pr (fun x=>sv x (ix i b)/A):=by
    apply hnorm _ A hA (by rw[div_self hA.ne'];linarith)
    exact hxr i b
  have hendpoint (i:Fin (d-n)) : Pr (fun x=>if (nu i:ℕ)=0 then 1-sv x (ie i) else sv x (ie i)):=by
    have hs:1 ≤ 2*C/A:=by apply (le_div_iff₀ hA).2;linarith
    by_cases hi:(nu i:ℕ)=0
    · constructor
      · refine ⟨ie i,-1,1,by simpa using hs,?_⟩
        intro x hx;simp only[if_pos hi];ring
      · intro x hx;dsimp only;rw[if_pos hi];have he:=her i x hx;constructor <;> linarith[he.1,he.2]
    · constructor
      · refine ⟨ie i,1,0,by simpa using hs,?_⟩
        intro x hx;simp only[if_neg hi,one_mul,add_zero]
      · intro x hx;dsimp only;rw[if_neg hi];exact her i x hx
  apply state_product_readout d n q r B M hn hnd hqd hr hrd hM al hal hsum eta S hinS hwS Omega A C hA (by linarith)
    Atom atom (fun a=>a.property.1) (fun a=>a.property.2)
    (fun i b x=>sv x (ix i b)/A) (fun i b x=>sv x (iy i b)/bf i)
    (fun i x=>sv x (ir i)/bc i) (fun i b x=>sv x (ih i b)/bc i)
    (fun i x=>if (nu i:ℕ)=0 then 1-sv x (ie i) else sv x (ie i))
  · intro i b;exact ⟨⟨_,hnormX i b⟩,rfl⟩
  · intro i b;exact ⟨⟨_,hnorm _ _ (hbf i) (hcapf i) (hyr i b)⟩,rfl⟩
  · intro i;exact ⟨⟨_,hnorm _ _ (hbc i) (hcapc i) (hrr i)⟩,rfl⟩
  · intro i b;exact ⟨⟨_,hnorm _ _ (hbc i) (hcapc i) (hhr i b)⟩,rfl⟩
  · intro i;exact ⟨⟨_,hendpoint i⟩,rfl⟩
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.normalized_state_component

