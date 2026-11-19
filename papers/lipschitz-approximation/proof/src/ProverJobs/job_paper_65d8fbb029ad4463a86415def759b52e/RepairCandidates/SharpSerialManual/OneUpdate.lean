import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.LocalTrimBridge
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.ConstantUpdate
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.ModelPort.PositiveUpdate
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.ModelPort.ReluCarrier_zero_Relu_SSNP_carrier

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
namespace Statlib.Imported.SharpSerialManual
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SharpSerialManual then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SharpSerialManual))
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem sharp_local_update (d W D : ℕ) (hd : 1≤d) (hdW : d≤W) (hD : 1≤D)
    (N : ReLUNet W D) (c Γ : ℝ) (hc : 0≤c) (hΓ : 0<Γ) (hrho : N.rho d≤Γ) :
    ∃ (K : ℕ) (p : ℕ→ℕ) (T : SSNP.Representation K p)
      (hi : p 0=d+1) (ho : p (K+1)=d+1),
      K≤D+1 ∧ SSNP.width K p≤W+d+1 ∧ SSNP.rho T≤1+c*Γ ∧
      ∀v : Fin (d+1)→ℝ,(∀i,0≤v i)→0≤v 0+c*netFun N (fun j=>v j.succ)→∀i,
        SSNP.netFun T (fun j=>v (Fin.cast hi j)) (Fin.cast ho.symm i)=
          @Fin.cons d (fun _=>ℝ) (v 0+c*netFun N (fun j=>v j.succ)) (fun j=>v j.succ) i := by
  classical
  have hconstant (β : ℝ) (hβ : ∀x : Fin d→ℝ,c*netFun N x=β) :
      ∃ (K : ℕ) (p : ℕ→ℕ) (T : SSNP.Representation K p)
        (hi : p 0=d+1) (ho : p (K+1)=d+1),
        K≤D+1 ∧ SSNP.width K p≤W+d+1 ∧ SSNP.rho T≤1+c*Γ ∧
        ∀v : Fin (d+1)→ℝ,(∀i,0≤v i)→0≤v 0+c*netFun N (fun j=>v j.succ)→∀i,
          SSNP.netFun T (fun j=>v (Fin.cast hi j)) (Fin.cast ho.symm i)=
            @Fin.cons d (fun _=>ℝ) (v 0+c*netFun N (fun j=>v j.succ)) (fun j=>v j.succ) i := by
    obtain ⟨p,T,hi,ho,hw,hr,hf⟩ := sharp_constant_update d β
    refine ⟨0,p,T,hi,ho,by omega,hw.trans (by omega),hr.trans (by nlinarith),?_⟩
    intro v hv hs i
    simpa only [hβ] using hf v i
  by_cases hc0 : c=0
  · exact hconstant 0 (by intro x;simp only [hc0,zero_mul])
  by_cases hn : ∃x y : Fin d→ℝ,netFun N x≠netFun N y
  · obtain ⟨pN,hp0,hpout,R,hmid,hp,hRfun,hRrho⟩ := local_to_relu d W D hd hdW hD N
    subst d
    have hRfun' : ∀x : Fin (pN 0)→ℝ,R.eval hpout x=netFun N x := by
      simpa only [Fin.cast_refl] using hRfun
    have hRnc : ∃x y : Fin (pN 0)→ℝ,R.eval hpout x≠R.eval hpout y := by
      obtain ⟨x,y,hxy⟩ := hn
      exact ⟨x,y,by simpa only [hRfun'] using hxy⟩
    let z : Fin (pN 0)→ℝ := fun _=>0
    let S : ℝ := max 0 (-(c*R.eval hpout z))
    have hS : 0≤S := le_max_left _ _
    have hSz : 0≤S+c*R.eval hpout z := by have := le_max_right 0 (-(c*R.eval hpout z));dsimp only [S];linarith
    obtain ⟨Rb,pa,hpa0,hpao,Ra,hbval,hbal,hwa,hca,hba,hra,hnna,hb1,hb2⟩ :=
      PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.paper_f367a057f4a44a01b64864a6cf587ded
        (pN 0) D pN R hD rfl hpout hRnc Γ c hΓ hc (hRrho.trans hrho)
        S z hS (by intro i;exact le_rfl) (by intro i;exact zero_le_one) hSz
    obtain ⟨p,hi,ho,Ru,hwidth,hcomp,hbalanced,hnorm,hfull⟩ :=
      sharp_zero_update_positive_full (pN 0) D pN Rb hD hpout Γ c hΓ (lt_of_le_of_ne hc (Ne.symm hc0)) hbal
    obtain ⟨hvalue,hcarriernorm⟩ := sharp_zero_Relu_SSNP_carrier (pN 0+1) (D+1) p Ru hfull
    let T : SSNP.Representation (D+1) p := ⟨Ru.W,Ru.b⟩
    have hRbfun : ∀x : Fin (pN 0)→ℝ,Rb.eval hpout x=netFun N x := fun x=>(hbval x).trans (hRfun' x)
    refine ⟨D+1,p,T,hi,ho,le_rfl,?_,hcarriernorm.trans hnorm,?_⟩
    · apply Finset.sup_le
      intro k hk
      have hk' : k≤D+2 := by have := Finset.mem_range.mp hk;omega
      by_cases hk0 : k=0
      · subst k;rw [hi];omega
      · by_cases hkt : k=D+2
        · subst k;rw [ho];omega
        · exact (hwidth k (by omega) (by omega)).trans (by have := hp k;omega)
    · intro v hv hs i
      have hsum : 0≤v 0+c*Rb.eval hpout (fun j=>v j.succ) := by simpa only [hRbfun] using hs
      have hh := hcomp v hv hsum (Fin.cast ho.symm i)
      have htransport : ∀(m n : ℕ) (h : m=n) (a : Fin m),(h ▸ a : Fin n)=Fin.cast h a := by
        intro m n h a;subst n;rfl
      simp only [htransport] at hh
      change SSNP.netFun T (fun j=>v (Fin.cast hi j)) (Fin.cast ho.symm i)=_
      rw [hvalue]
      rw [hh]
      simp only [PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet.updateFun,
        Fin.cast_trans,Fin.cast_refl,hRbfun]
      rfl
  · have hcf : ∀x : Fin d→ℝ,netFun N x=netFun N (0 : Fin d→ℝ) := by
      intro x
      by_contra h
      exact hn ⟨x,0,h⟩
    exact hconstant (c*netFun N (0 : Fin d→ℝ)) (fun x=>by rw [hcf])
#print axioms sharp_local_update
end
end Statlib.Imported.SharpSerialManual

