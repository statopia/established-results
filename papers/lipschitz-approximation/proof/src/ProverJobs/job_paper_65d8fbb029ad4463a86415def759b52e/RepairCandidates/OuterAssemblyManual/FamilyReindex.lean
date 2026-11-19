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
set_option maxHeartbeats 1000000

theorem source_family_reindex (d : ℕ) (s : ℝ) (J r M : ℕ)
    (f : (Fin d→ℝ)→ℝ) (alpha : Fin d→ℕ) (B : ℝ)
    (L : Type) [Fintype L] [DecidableEq L] (hL : 0<Fintype.card L)
    (D : L→ℕ) (hD : ∀i,1 ≤ D i)
    (N : (i:L)→ReLUNet (20*d*4^d) (D i))
    (c err : L→ℝ) (U : L→(Fin d→ℝ)→ℝ)
    (hc : ∀i,0 ≤ c i) (hR : ∀i,(N i).rho d ≤ Gd d)
    (hBd : ∀i,∀x∈unitCube d,|netFun (N i) x| ≤ (4:ℝ)^d)
    (hcs : (∑i,c i) ≤ (2:ℝ)^d*(Qds d s)^(d-1))
    (hdep : (∑i,((D i:ℝ)+1)) ≤ B*((2:ℝ)^J)^d+B*((J:ℝ)+2)^(d-1)*((M:ℝ)+1))
    (hfun : ∀x∈unitCube d,TKalpha (2^J) f alpha x=∑i,U i x)
    (he : ∀i,∀x∈unitCube d,|c i*netFun (N i) x-U i x| ≤ err i)
    (hes : (∑i,err i) ≤ (2:ℝ)^(3*d)*(((2:ℝ)^J)^r)⁻¹*(2:ℝ)^(-(2*(M:ℤ)))) :
∃n : ℕ,0<n ∧ ∃(D : Fin n→ℕ), (∀i,1 ≤ D i) ∧
      ∃(N : (i:Fin n)→ReLUNet (20*d*4^d) (D i))
        (c err : Fin n→ℝ) (U : Fin n→(Fin d→ℝ)→ℝ),
        (∀i,0 ≤ c i) ∧ (∀i,(N i).rho d ≤ Gd d) ∧
        (∀i,∀x∈unitCube d,|netFun (N i) x| ≤ (4:ℝ)^d) ∧
        (∑i,c i) ≤ (2:ℝ)^d*(Qds d s)^(d-1) ∧
        (∑i,((D i:ℝ)+1)) ≤ B*((2:ℝ)^J)^d+B*((J:ℝ)+2)^(d-1)*((M:ℝ)+1) ∧
        (∀x∈unitCube d,TKalpha (2^J) f alpha x=∑i,U i x) ∧
        (∀i,∀x∈unitCube d,|c i*netFun (N i) x-U i x| ≤ err i) ∧
        (∑i,err i) ≤ (2:ℝ)^(3*d)*(((2:ℝ)^J)^r)⁻¹*(2:ℝ)^(-(2*(M:ℤ))) := by
  classical
  let e : Fin (Fintype.card L)≃L := (Fintype.equivFin L).symm
  refine ⟨Fintype.card L,hL,(fun i=>D (e i)),(fun i=>hD (e i)),
    (fun i=>N (e i)),(fun i=>c (e i)),(fun i=>err (e i)),(fun i=>U (e i)),
    (fun i=>hc (e i)),(fun i=>hR (e i)),(fun i=>hBd (e i)),?_,?_,?_,(fun i=>he (e i)),?_⟩
  · rw [e.sum_comp c]
    exact hcs
  · rw [e.sum_comp (fun i=>(D i:ℝ)+1)]
    exact hdep
  · intro x hx
    rw [e.sum_comp (fun i=>U i x)]
    exact hfun x hx
  · rw [e.sum_comp err]
    exact hes
#print axioms source_family_reindex
end
end Statlib.Imported

