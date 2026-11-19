import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SourceParameterInstantiation.Native.ActualParameters
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SourceIndexNative.Bundle
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.ActualScannerParameters.EmbeddingComplement

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.LipschitzIntermediateRepair
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem actual_scanner_parameter_packet (d q r J : ℕ) (hd : 2≤ d) (hq : 1≤ q) (hqr : q≤ r)
    (hrd : r≤ d) (hqd : q≤ d) (hJ : 1≤ J) (s : ℝ) (hs : (d:ℝ)/2+1< s)
    (f : (Fin d→ℝ)→ℝ) (hf : f∈HolderClass d s 1) (α : Fin d→ℕ)
    (hr : midxNorm α=r) (hα : r≤ Nat.ceil s-1)
    (hactive : ∀i : Fin q,1≤α ⟨i,lt_of_lt_of_le i.isLt hqd⟩)
    (hzero : ∀i : Fin d,q≤(i:ℕ)→α i=0) (η : Fin q→Fin 2)
    (hη : ∀i : Fin q,α ⟨i,lt_of_lt_of_le i.isLt hqd⟩=1→η i=1)
    (lam : passiveLambda (d-q) J) :
    let h : ℝ:=((2:ℝ)^J)⁻¹
    let H : passiveDetailSet (d-q) J lam→ℝ := fun i=>
      Sum.elim (fun _ : Fin 2=>(1:ℝ)) (fun l : Fin J=>((2:ℝ)^(l:ℕ))⁻¹) (lam i)
    let cscale : ℝ:=∏i,(H i)^(kappa d s)
    let coeff := fun (k : Fin q→Fin (2^J)) (b : passiveCells (d-q) J lam)=>
      ((2:ℝ)^q)⁻¹*h^r/cscale*intermediateTensorCoefficient d q J hqd α f (fun i=>(η i:ℕ)) lam k b
    0< cscale ∧ cscale≤1 ∧
    ∃(n : ℕ) (hn : 1≤ n) (e : (Fin q⊕passiveDetailSet (d-q) J lam)≃Fin n)
      (ell : Fin n→ℕ) (idx : Fin n↪Fin d)
      (E : ((Fin q→Fin (2^J)) × passiveCells (d-q) J lam)≃((i : Fin n)→Fin (2^(ell i))))
      (Eroot : Fin d≃Fin n⊕Fin (d-n)),
      n=q+(passiveDetailSet (d-q) J lam).card ∧ q≤ n ∧ n≤ d ∧
      ell ⟨0,hn⟩=J ∧ (idx ⟨0,hn⟩).val=0 ∧
      (∀i,ell i≤ J) ∧
      (∀a : Fin q,(e (Sum.inl a)).val=a.val) ∧
      (∀a : Fin q,idx (e (Sum.inl a))=⟨a.val,lt_of_lt_of_le a.isLt hqd⟩) ∧
      (∀j : passiveDetailSet (d-q) J lam,(idx (e (Sum.inr j))).val=q+j.val.val) ∧
      (∀i,Eroot.symm (Sum.inl i)=idx i) ∧
      (∀i,0<((2:ℝ)^(ell i))⁻¹ ∧ ((2:ℝ)^(ell i))⁻¹≤1) ∧
      ((2:ℝ)^(ell ⟨0,hn⟩))⁻¹≤1/2 ∧
      (∏i : Fin n,2^(ell i))=2^(J*q)*Fintype.card (passiveCells (d-q) J lam) ∧
      (∀(F : (Fin q→Fin (2^J))→passiveCells (d-q) J lam→ℝ) (x : Fin d→ℝ),
        (∑k : Fin q→Fin (2^J),∑b : passiveCells (d-q) J lam,F k b*
          (∏i : Fin q,(2:ℝ)^(J+1)*vTentLvl J (k i).val (actPart q x i))*passiveDetailProduct (d-q) J lam b (pasPart q x))=
        ∑a : (i : Fin n)→Fin (2^(ell i)),F (E.symm a).1 (E.symm a).2*
          (∏i : Fin n,(2:ℝ)^(ell i+1)*vTentLvl (ell i) (a i).val (x (idx i)))) ∧
      ∃D C : ℝ,0≤ D ∧ D≤(2:ℝ)^d ∧ 1≤ C ∧ C≤(2:ℝ)^(d-2) ∧ C≤(2:ℝ)^(d-r) ∧
        (∀k b,|intermediateTensorCoefficient d q J hqd α f (fun i=>(η i:ℕ)) lam k b|≤D) ∧
        (∃k b,|intermediateTensorCoefficient d q J hqd α f (fun i=>(η i:ℕ)) lam k b|=D) ∧
        let A:=((2:ℝ)^q)⁻¹*h^r/cscale*D
        let array : ((i : Fin n)→Fin (2^(ell i)))→ℝ:=fun a=>coeff (E.symm a).1 (E.symm a).2
        (0≤ A ∧ A≤ C) ∧ (∀a,|array a|≤ A) ∧ (∃a,|array a|=A) ∧
        (∀i,A^2≤ C^2*(((2:ℝ)^(ell i))⁻¹)^2*∏j : Fin n,((2:ℝ)^(ell j))⁻¹) ∧
        (∀i,A/((((2:ℝ)^(ell i))⁻¹)^(3/2:ℝ)/2)≤2*C) ∧
        A/((2*h)^(3/2:ℝ)/2)≤2*C := by
  classical
  dsimp only
  let I:=passiveDetailSet (d-q) J lam
  let h : ℝ:=((2:ℝ)^J)⁻¹
  let H : I→ℝ:=fun i=>Sum.elim (fun _ : Fin 2=>(1:ℝ)) (fun l : Fin J=>((2:ℝ)^(l:ℕ))⁻¹) (lam i)
  let oldmesh : Fin q⊕I→ℝ:=Sum.elim (fun _=>h) H
  let cscale : ℝ:=∏i : I,(H i)^(kappa d s)
  let coeff := fun (k : Fin q→Fin (2^J)) (b : passiveCells (d-q) J lam)=>
      ((2:ℝ)^q)⁻¹*h^r/cscale*intermediateTensorCoefficient d q J hqd α f (fun i=>(η i:ℕ)) lam k b
  obtain ⟨hc,hc1,hmeshrange,D,C,hD,hDb,hC,hCap,hRead,hAA,hBound,hatt,hSq,hFine,hCoarse⟩ :=
    native_actual_source_parameters d q r J hd hq hqr hrd hqd hJ s hs f hf α hr hα hactive hzero η hη lam
  refine ⟨hc,hc1,?_⟩
  obtain ⟨n,e,ell,idx0,E,hcard,hnd,heactive,hlevel,hell,hidx,hprod,hcount,hTensor⟩ := source_scanner_index_bundle q (d-q) J lam
  have hqn : q≤ n := by omega
  have hn : 1≤ n := by omega
  have hnd' : n≤ d := by omega
  let ec : Fin (q+(d-q))≃Fin d:=finCongr (Nat.add_sub_of_le hqd)
  let idx : Fin n↪Fin d:=idx0.trans ec.toEmbedding
  obtain ⟨Eroot,hEroot⟩:=scanner_embedding_complement n d idx
  have he0 : e (Sum.inl (⟨0,hq⟩ : Fin q))=⟨0,hn⟩ := Fin.ext (heactive _)
  have hes0 : e.symm ⟨0,hn⟩=Sum.inl (⟨0,hq⟩ : Fin q) := by rw [←he0,e.symm_apply_apply]
  have hell0 : ell ⟨0,hn⟩=J := by rw [hlevel,hes0]
  have hidxa (a : Fin q) : idx (e (Sum.inl a))=⟨a.val,lt_of_lt_of_le a.isLt hqd⟩ := by
    apply Fin.ext
    change (idx0 (e (Sum.inl a))).val=a.val
    rw [hidx,e.symm_apply_apply]
    rfl
  have hidxp (j : passiveDetailSet (d-q) J lam) : (idx (e (Sum.inr j))).val=q+j.val.val := by
    change (idx0 (e (Sum.inr j))).val=q+j.val.val
    rw [hidx,e.symm_apply_apply]
    rfl
  have hidxzero : (idx ⟨0,hn⟩).val=0 := by rw [←he0,hidxa]
  have hm (i : Fin n) : ((2:ℝ)^(ell i))⁻¹=oldmesh (e.symm i) := by
    rw [hlevel]
    cases he : e.symm i with
    | inl a=>simp only [he,oldmesh,Sum.elim_inl,h]
    | inr j=>cases hj : lam j <;> simp [he,oldmesh,H,hj]
  have hmp : (∏i : Fin n,((2:ℝ)^(ell i))⁻¹)=∏j : Fin q⊕I,oldmesh j := by
    simp_rw [hm]
    exact e.symm.prod_comp oldmesh
  have hfirst : ((2:ℝ)^(ell ⟨0,hn⟩))⁻¹≤1/2 := by
    rw [hell0]
    have hp : (2:ℝ)≤(2:ℝ)^J := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hJ
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hp
  have happend (x : Fin d→ℝ) (j : Fin (q+(d-q))) :
      Fin.append (actPart q x) (pasPart q x) j=x (ec j) := by
    refine Fin.addCases (fun a=>?_) (fun b=>?_) j
    · rw [Fin.append_left]
      simp only [actPart,dif_pos (lt_of_lt_of_le a.isLt hqd)]
      rfl
    · rw [Fin.append_right]
      have hb : q+b.val< d := by have :=b.isLt;omega
      simp only [pasPart,dif_pos hb]
      rfl
  refine ⟨n,hn,e,ell,idx,E,Eroot,hcard,hqn,hnd',hell0,hidxzero,hell,heactive,hidxa,hidxp,hEroot,?_,hfirst,hcount,?_,?_⟩
  · intro i
    rw [hm]
    exact hmeshrange (e.symm i)
  · intro F x
    have ht:=hTensor F (actPart q x) (pasPart q x)
    simpa only [happend,idx,Function.Embedding.trans_apply,Equiv.toEmbedding_apply] using ht
  · let w : ℝ:=((2:ℝ)^q)⁻¹*h^r/cscale
    have hw : 0<w := by dsimp only [w,h];positivity
    have hraw : ∀k b,|intermediateTensorCoefficient d q J hqd α f (fun i=>(η i:ℕ)) lam k b|≤D := by
      intro k b
      have hb:=hBound k b
      change |w*intermediateTensorCoefficient d q J hqd α f (fun i=>(η i:ℕ)) lam k b|≤w*D at hb
      rw [abs_mul,abs_of_pos hw] at hb
      exact (mul_le_mul_iff_right₀ hw).1 hb
    have hattraw : ∃k b,|intermediateTensorCoefficient d q J hqd α f (fun i=>(η i:ℕ)) lam k b|=D := by
      obtain ⟨k,b,hb⟩:=hatt
      refine ⟨k,b,?_⟩
      change |w*intermediateTensorCoefficient d q J hqd α f (fun i=>(η i:ℕ)) lam k b|=w*D at hb
      rw [abs_mul,abs_of_pos hw] at hb
      exact (mul_left_cancel₀ hw.ne') hb
    refine ⟨D,C,hD,hDb,hC,hCap,hRead,hraw,hattraw,hAA,?_,?_,?_,?_,hCoarse⟩
    · intro a;exact hBound (E.symm a).1 (E.symm a).2
    · obtain ⟨k,b,hkb⟩:=hatt
      refine ⟨E (k,b),?_⟩
      simpa only [Equiv.symm_apply_apply] using hkb
    · intro i
      rw [hm,hmp]
      exact hSq (e.symm i)
    · intro i
      rw [hm]
      exact hFine (e.symm i)
end
end Statlib.Imported
#print axioms Statlib.Imported.actual_scanner_parameter_packet

