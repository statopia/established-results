import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.StateProductCertificateFin

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
set_option maxHeartbeats 1000000

theorem state_product_target_bound (d n q r:ℕ) (hn:1 ≤ n) (hnd:n ≤ d) (hqd:q ≤ d) (hrd:r ≤ d)
    (al:Fin q→ℕ) (hal:∀i,1 ≤ al i) (hsum:∑i,al i=r) (eta:Fin q→Fin 2)
    (A:ℝ) (hA:0 ≤ A)
    (X:(Fin (n-1)→Fin 2)→Fin 2→ℝ) (Y:Fin (n-1)→Fin 2→ℝ)
    (R:Fin q→ℝ) (H:Fin q→Fin 2→ℝ) (E:Fin (d-n)→ℝ)
    (hX:∀i b,X i b∈Set.Icc (0:ℝ) 1) (hY:∀i b,Y i b∈Set.Icc (0:ℝ) 1)
    (hR:∀i,R i∈Set.Icc (0:ℝ) 1) (hH:∀i b,H i b∈Set.Icc (0:ℝ) 1) (hE:∀i,E i∈Set.Icc (0:ℝ) 1) :
    |A*(∑xi:Fin (n-1)→Fin 2,(X xi 0-X xi 1)*∏v,Y v (xi v))*
      (∏i,R i*((H i 1)^(al i-1)+(-1:ℝ)^(al i+(eta i:ℕ))*(H i 0)^(al i-1))/2)*
      (∏j,E j)| ≤ (2:ℝ)^n*A := by
  classical
  obtain ⟨Sig,inst,hcard,hcardle,eps,F,hFl,hFk,hFP,hEq,heps,hsumeps⟩:=
    state_product_certificate_strong (D:=Unit) d n q r hn hnd hqd hrd al hal hsum eta A hA
      (fun i b _=>X i b) (fun i b _=>Y i b) (fun i _=>R i) (fun i b _=>H i b) (fun i _=>E i)
      (fun f=>∀u:Unit,f u∈Set.Icc (0:ℝ) 1)
      (fun i b _=>hX i b) (fun i b _=>hY i b) (fun i _=>hR i) (fun i b _=>hH i b) (fun i _=>hE i)
  letI:Fintype Sig:=inst
  have hprod (l:List ℝ) (hl:∀a∈l,a∈Set.Icc (0:ℝ) 1) : l.prod∈Set.Icc (0:ℝ) 1:=by
    induction l with
    | nil=>simp
    | cons a l ih=>
      have ha:=hl a (by simp)
      have hh:=ih (fun b hb=>hl b (by simp[hb]))
      simp only[List.prod_cons]
      constructor
      · exact mul_nonneg ha.1 hh.1
      · exact (mul_le_mul ha.2 hh.2 hh.1 (by norm_num)).trans_eq (by ring)
  have hF:∀i:Sig,|((F i).map (fun f=>f ())).prod| ≤ 1:=by
    intro i
    have hh:=hprod ((F i).map (fun f=>f ())) (by
      intro a ha
      obtain ⟨f,hf,rfl⟩:=List.mem_map.mp ha
      exact hFP i f hf ())
    rw[abs_of_nonneg hh.1]
    exact hh.2
  rw[hEq ()]
  calc
    _ ≤ ∑i:Sig,|eps i*((F i).map (fun f=>f ())).prod|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑i:Sig,|eps i|:=Finset.sum_le_sum (fun i _=>by rw[abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (hF i))
    _ = _:=hsumeps
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.state_product_target_bound

