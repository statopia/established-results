import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_c23e38b59a9142ed90d0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_da8a828e262d467f91bd
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_9ca1bdff0467425a8ba0

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
theorem source_scanner_half_reset_budget (d : ℕ) (hd:2 ≤ d) (K:Fin d→ℕ) (h:Fin d→ℝ)
    (hKpos:∀k,0 < K k) (hhpos:∀k,0 < h k)
    (hKh:∀k,(K k:ℝ)*h k=1) (hfirst:h ⟨0,by omega⟩ ≤ 1/2)
    (A C:ℝ) (hSq:∀q:Fin d,A^2 ≤ C^2*(h q)^2*∏k:Fin d,h k) :
    ∀q:Fin d,0 < q.val→
      (∏k∈(Finset.univ:Finset (Fin d)).filter (fun k=>0 < k.val),(K k:ℝ))*A^2/(h q)^2 ≤ C^2/2 := by
  classical
  let i0:Fin d:=⟨0,by omega⟩
  let T:Finset (Fin d):=Finset.univ.erase i0
  have hT : (Finset.univ:Finset (Fin d)).filter (fun k=>0 < k.val)=T := by
    ext k
    simp only[Finset.mem_filter,Finset.mem_univ,true_and,T,Finset.mem_erase,and_true]
    constructor
    · intro hk heq
      have : (k:ℕ)=0:=congrArg Fin.val heq
      omega
    · intro hk
      have : (k:ℕ)≠0:=by intro hz;exact hk (Fin.ext hz)
      omega
  have hprod : (∏k∈T,(K k:ℝ))*(∏k:Fin d,h k)=h i0 := by
    have hsplit : (∏k:Fin d,h k)=h i0*∏k∈T,h k :=
      (Finset.mul_prod_erase Finset.univ h (Finset.mem_univ i0)).symm
    rw[hsplit]
    calc
      _=h i0*((∏k∈T,(K k:ℝ))*(∏k∈T,h k)):=by ring
      _=h i0:=by rw[←Finset.prod_mul_distrib];simp[hKh]
  have hN:0 ≤ ∏k∈T,(K k:ℝ):=Finset.prod_nonneg (fun k _=>Nat.cast_nonneg _)
  intro q hq
  rw[hT]
  apply (div_le_iff₀ (sq_pos_of_pos (hhpos q))).mpr
  calc
    (∏k∈T,(K k:ℝ))*A^2
        ≤ (∏k∈T,(K k:ℝ))*(C^2*(h q)^2*∏k:Fin d,h k) :=
          mul_le_mul_of_nonneg_left (hSq q) hN
    _=(C^2*(h q)^2)*h i0 := by
      calc
        _=(C^2*(h q)^2)*((∏k∈T,(K k:ℝ))*(∏k:Fin d,h k)):=by ring
        _=_:=by rw[hprod]
    _ ≤ (C^2*(h q)^2)*(1/2):=
      mul_le_mul_of_nonneg_left hfirst (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _=(C^2/2)*(h q)^2:=by ring

end Statlib.Imported
#print axioms Statlib.Imported.source_scanner_half_reset_budget

