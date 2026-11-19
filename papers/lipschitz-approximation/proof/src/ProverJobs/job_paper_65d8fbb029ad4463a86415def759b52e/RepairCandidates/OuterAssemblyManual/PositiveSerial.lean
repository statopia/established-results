import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OuterAssemblyManual.SSNPPadOne
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.SerialFiniteSSNP
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.SSNPToLocal

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SharpSerialManual then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SharpSerialManual))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.SharpSerialManual
noncomputable section
set_option maxHeartbeats 1000000

theorem source_positive_depth_serial (d : ℕ) (hd : 1 ≤ d) (ι : Type) [Fintype ι] [DecidableEq ι]
    (hι : 0<Fintype.card ι) (Wv Dv : ι→ℕ) (hdW : ∀ν,d ≤ Wv ν) (hDv : ∀ν,1 ≤ Dv ν)
    (Nv : (ν : ι)→ReLUNet (Wv ν) (Dv ν)) (c : ι→ℝ) (hc : ∀ν,0 ≤ c ν)
    (Γ : ℝ) (hΓ : 0<Γ) (hrho : ∀ν,(Nv ν).rho d ≤ Γ)
    (hbound : ∀ν,∀x∈unitCube d,|netFun (Nv ν) x| ≤ (4:ℝ)^d) :
    ∃ (W D : ℕ) (N : ReLUNet W D),1 ≤ D ∧ W ≤ Finset.univ.sup Wv+d+1 ∧
      D ≤ (∑ν : ι,(Dv ν+1))+1 ∧ N.rho d ≤ ∏ν : ι,(1+c ν*Γ) ∧
      ∀x∈unitCube d,netFun N x=∑ν : ι,c ν*netFun (Nv ν) x := by
  classical
  let e : Fin (Fintype.card ι)≃ι := (Fintype.equivFin ι).symm
  obtain ⟨D,p,T,hi,ho,hw,hD,hr,hf⟩ := sharp_serial_finite_ssnp d (Fintype.card ι) hd hι
    (fun i=>Wv (e i)) (fun i=>Dv (e i)) (fun i=>hdW (e i)) (fun i=>hDv (e i))
    (fun i=>Nv (e i)) (fun i=>c (e i)) Γ (fun i=>hc (e i)) hΓ (fun i=>hrho (e i))
    (fun i=>hbound (e i)) 0
  let W := (Finset.univ : Finset ι).sup Wv+d+1
  have hW : SSNP.width D p ≤ W := hw.trans (by
    apply Nat.add_le_add_right
    apply Nat.add_le_add_right
    apply Finset.sup_le
    intro i hi
    exact Finset.le_sup (Finset.mem_univ (e i)))
  let B : ℝ := ∑ν : ι,c ν*(4:ℝ)^d
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _=>mul_nonneg (hc i) (by positivity))
  have hsum (x : Fin d→ℝ) (hx : x∈unitCube d) :
      SSNP.netFun T (fun j=>x (Fin.cast hi j)) (Fin.cast ho.symm 0)=∑ν : ι,c ν*netFun (Nv ν) x := by
    rw [hf x hx,zero_add]
    exact e.sum_comp (fun ν=>c ν*netFun (Nv ν) x)
  have hb : ∀x∈unitCube d,|SSNP.netFun T (fun j=>x (Fin.cast hi j)) (Fin.cast ho.symm 0)| ≤ B := by
    intro x hx
    rw [hsum x hx]
    calc
      _ ≤ ∑ν : ι,|c ν*netFun (Nv ν) x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ν : ι,c ν*(4:ℝ)^d := Finset.sum_le_sum (fun ν _=>by
        rw [abs_mul,abs_of_nonneg (hc ν)]
        exact mul_le_mul_of_nonneg_left (hbound ν x hx) (hc ν))
  obtain ⟨q,U,hin,hout,huW,huR,huF⟩ := source_ssnp_pad_one d D W p T hi ho hW B hB hb
  obtain ⟨N,hNr,hNf⟩ := sharp_ssnp_to_local d (D+1) W q U hin hout huW
  have hsumD : (∑i : Fin (Fintype.card ι),(Dv (e i)+1))=∑ν : ι,(Dv ν+1) := e.sum_comp (fun ν=>Dv ν+1)
  have hprod : (∏i : Fin (Fintype.card ι),(1+c (e i)*Γ))=∏ν : ι,(1+c ν*Γ) := e.prod_comp (fun ν=>1+c ν*Γ)
  refine ⟨W,D+1,N,by omega,le_rfl,?_,hNr.trans (huR.trans (by simpa only [hprod] using hr)),?_⟩
  · rw [hsumD] at hD
    omega
  · intro x hx
    exact (hNf x).trans ((huF x hx).trans (hsum x hx))
#print axioms source_positive_depth_serial
end
end Statlib.Imported

