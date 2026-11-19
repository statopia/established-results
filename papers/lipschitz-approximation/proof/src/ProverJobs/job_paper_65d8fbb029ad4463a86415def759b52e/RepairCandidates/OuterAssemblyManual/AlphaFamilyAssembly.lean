import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OuterAssemblyManual.NestedGeneral
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OuterAssemblyManual.AlphaEtaCounts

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

theorem source72_from_alpha_families (d : ℕ) (hd : 2 ≤ d) (s : ℝ)
    (J r M : ℕ) (hr : r ≤ d) (f : (Fin d→ℝ)→ℝ) (B : ℝ) (hB : 1 ≤ B)
    (hfamily : ∀alpha : Fin d→ℕ,midxNorm alpha=r→
      ∃n : ℕ,0<n ∧ ∃(D : Fin n→ℕ), (∀i,1 ≤ D i) ∧
      ∃(N : (i:Fin n)→ReLUNet (20*d*4^d) (D i))
        (c err : Fin n→ℝ) (U : Fin n→(Fin d→ℝ)→ℝ),
        (∀i,0 ≤ c i) ∧ (∀i,(N i).rho d ≤ Gd d) ∧
        (∀i,∀x∈unitCube d,|netFun (N i) x| ≤ (4:ℝ)^d) ∧
        (∑i,c i) ≤ (2:ℝ)^d*(Qds d s)^(d-1) ∧
        (∑i,((D i:ℝ)+1)) ≤ B*((2:ℝ)^J)^d+B*((J:ℝ)+2)^(d-1)*((M:ℝ)+1) ∧
        (∀x∈unitCube d,TKalpha (2^J) f alpha x=∑i,U i x) ∧
        (∀i,∀x∈unitCube d,|c i*netFun (N i) x-U i x| ≤ err i) ∧
        (∑i,err i) ≤ (2:ℝ)^(3*d)*(((2:ℝ)^J)^r)⁻¹*(2:ℝ)^(-(2*(M:ℤ)))) :
    ∃(W D : ℕ)(N : ReLUNet W D),1 ≤ D ∧ W ≤ Wd d ∧
      (D:ℝ) ≤ ((Nd d:ℝ)*B+1)*((2:ℝ)^J)^d+
        ((Nd d:ℝ)*B+1)*((J:ℝ)+2)^(d-1)*((M:ℝ)+1) ∧
      N.rho d ≤ Gds d s ∧ ∀x∈unitCube d,
        |netFun N x-TKr r (2^J) f x| ≤
          (2:ℝ)^(3*d)*(Nd d:ℝ)*(((2:ℝ)^J)^r)⁻¹*(2:ℝ)^(-(2*(M:ℤ))) := by
  classical
  let A := {a : Fin d→Fin (r+1) // midxNorm (fun j=>(a j:ℕ))=r}
  have hF (a:A) := hfamily (fun j=>(a.val j:ℕ)) a.property
  choose n hn D hD N c err U hc hR hBd hcs hdep hfun he hes using hF
  apply source_outer72_nested_general d hd s J r M f B hB A
    (source_alpha_nonempty d r (by omega)) (source_alpha_count_le d r (by omega) hr)
    (fun a=>Fin (n a)) (by intro a;simpa using hn a) D hD N c err U hc hR hBd hcs hdep
  · intro x hx
    rw [source_TKr_subtype]
    exact Finset.sum_congr rfl (fun a _=>hfun a x hx)
  · exact he
  · exact hes
#print axioms source72_from_alpha_families
end
end Statlib.Imported

