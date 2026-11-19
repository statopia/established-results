import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OuterAssemblyManual.AlphaFamilyAssembly
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OuterAssemblyManual.SupportSort
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_1080757272_0905e82e_7ded82ab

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

theorem source72_from_sorted_families : ∀(d : ℕ)(hd : 2 ≤ d)(s : ℝ)
    (J r M : ℕ) (hr : r ≤ min d (Nat.ceil s-1)) (hr1 : 1 ≤ r)
    (f : (Fin d→ℝ)→ℝ) (hf : f∈HolderClass d s 1) (B : ℝ) (hB : 1 ≤ B),
    (let Family : ((Fin d→ℝ)→ℝ)→(Fin d→ℕ)→Prop := fun f alpha=>
∃n : ℕ,0<n ∧ ∃(D : Fin n→ℕ), (∀i,1 ≤ D i) ∧
      ∃(N : (i:Fin n)→ReLUNet (20*d*4^d) (D i))
        (c err : Fin n→ℝ) (U : Fin n→(Fin d→ℝ)→ℝ),
        (∀i,0 ≤ c i) ∧ (∀i,(N i).rho d ≤ Gd d) ∧
        (∀i,∀x∈unitCube d,|netFun (N i) x| ≤ (4:ℝ)^d) ∧
        (∑i,c i) ≤ (2:ℝ)^d*(Qds d s)^(d-1) ∧
        (∑i,((D i:ℝ)+1)) ≤ B*((2:ℝ)^J)^d+B*((J:ℝ)+2)^(d-1)*((M:ℝ)+1) ∧
        (∀x∈unitCube d,TKalpha (2^J) f alpha x=∑i,U i x) ∧
        (∀i,∀x∈unitCube d,|c i*netFun (N i) x-U i x| ≤ err i) ∧
        (∑i,err i) ≤ (2:ℝ)^(3*d)*(((2:ℝ)^J)^r)⁻¹*(2:ℝ)^(-(2*(M:ℤ)))
    ; (∀g,g∈HolderClass d s 1→∀alpha,midxNorm alpha=r→∀q,1 ≤ q→q ≤ d→q ≤ r→
      (∀i:Fin d,0 < alpha i ↔ i.val < q)→Family g alpha)→
    ∃(W D : ℕ)(N : ReLUNet W D),1 ≤ D ∧ W ≤ Wd d ∧
      (D:ℝ) ≤ ((Nd d:ℝ)*B+1)*((2:ℝ)^J)^d+
        ((Nd d:ℝ)*B+1)*((J:ℝ)+2)^(d-1)*((M:ℝ)+1) ∧
      N.rho d ≤ Gds d s ∧ ∀x∈unitCube d,
        |netFun N x-TKr r (2^J) f x| ≤
          (2:ℝ)^(3*d)*(Nd d:ℝ)*(((2:ℝ)^J)^r)⁻¹*(2:ℝ)^(-(2*(M:ℤ)))) := by
  intro d hd s J r M hr hr1 f hf B hB Family hsorted
  apply source72_from_alpha_families d hd s J r M (hr.trans (min_le_left _ _)) f B hB
  intro alpha halpha
  classical
  obtain ⟨q,hq,hqd,hqr,sigma,hsort⟩ := source_sort_nonzero_multiindex d r alpha hr1 halpha
  let g : (Fin d→ℝ)→ℝ := fun y=>f (fun i=>y (sigma i))
  let beta : Fin d→ℕ := fun i=>alpha (sigma.symm i)
  have hg : g∈HolderClass d s 1 := (statopia_math_node_1080757272_0905e82e d sigma).2.1 s f hf
  have hb : midxNorm beta=r := by
    change (∑i:Fin d,alpha (sigma.symm i))=r
    rw [sigma.symm.sum_comp]
    exact halpha
  obtain ⟨n,hn,D,hD,N,c,err,U,hc,hR,hBd,hcs,hdep,hfun,he,hes⟩ :=
    hsorted g hg beta hb q hq hqd hqr hsort
  have hdW : d ≤ 20*d*4^d := by have hp:=Nat.one_le_pow d 4 (by norm_num);nlinarith
  have hchoose (i:Fin n) := (statopia_math_node_1080757272_0905e82e d sigma.symm).2.2.2.2
    (20*d*4^d) (D i) hdW (N i)
  choose N' hNf hNr hNb using hchoose
  refine ⟨n,hn,D,hD,N',c,err,(fun i x=>U i (fun j=>x (sigma.symm j))),hc,
    (fun i=>(hNr i).trans (hR i)),(fun i=>hNb i _ (hBd i)),hcs,hdep,?_,?_,hes⟩
  · intro x hx
    have hy : (fun j=>x (sigma.symm j))∈unitCube d := ⟨fun i=>hx.1 (sigma.symm i),fun i=>hx.2 (sigma.symm i)⟩
    have hTK := (statopia_math_node_1080757272_0905e82e d sigma).2.2.2.1 s 1 f hf
      (2^J) alpha x (by rw [halpha];exact hr.trans (min_le_right _ _))
    rw [hTK]
    exact hfun _ hy
  · intro i x hx
    rw [hNf i]
    exact he i _ ⟨fun j=>hx.1 (sigma.symm j),fun j=>hx.2 (sigma.symm j)⟩
#print axioms source72_from_sorted_families
end
end Statlib.Imported

