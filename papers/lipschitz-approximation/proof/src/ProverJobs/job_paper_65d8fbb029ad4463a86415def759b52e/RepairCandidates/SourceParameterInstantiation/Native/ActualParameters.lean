import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SourceParameterInstantiation.Native.GenericBudget
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SourceParameterInstantiation.Native.ActualMaximum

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
set_option maxRecDepth 10000
set_option autoImplicit false in
theorem native_actual_source_parameters : (∀ (d q r J : ℕ) (hd : 2≤ d) (hq : 1≤ q) (hqr : q≤ r)
    (hrd : r≤ d) (hqd : q≤ d) (hJ : 1≤ J) (s : ℝ) (hs : (d:ℝ)/2+1< s)
    (f : (Fin d→ℝ)→ℝ) (hf : f∈HolderClass d s 1) (α : Fin d→ℕ)
    (hr : midxNorm α=r) (hα : r≤ Nat.ceil s-1)
    (hactive : ∀i : Fin q,1≤α ⟨i,lt_of_lt_of_le i.isLt hqd⟩)
    (hzero : ∀i : Fin d,q≤(i:ℕ)→α i=0) (η : Fin q→Fin 2)
    (hη : ∀i : Fin q,α ⟨i,lt_of_lt_of_le i.isLt hqd⟩=1→η i=1)
    (lam : passiveLambda (d-q) J),
let h : ℝ:=((2:ℝ)^J)⁻¹
    let H : passiveDetailSet (d-q) J lam→ℝ := fun i=>
      Sum.elim (fun _ : Fin 2=>(1:ℝ)) (fun l : Fin J=>((2:ℝ)^(l:ℕ))⁻¹) (lam i)
    let cscale : ℝ:=∏i,(H i)^(kappa d s)
    let mesh : Fin q⊕passiveDetailSet (d-q) J lam→ℝ:=Sum.elim (fun _=>h) H
    let coeff := fun (k : Fin q→Fin (2^J)) (b : passiveCells (d-q) J lam)=>
      ((2:ℝ)^q)⁻¹*h^r/cscale*intermediateTensorCoefficient d q J hqd α f (fun i=>(η i:ℕ)) lam k b
    0< cscale ∧ cscale≤1 ∧ (∀i,0< mesh i ∧ mesh i≤1) ∧
    ∃D C : ℝ,0≤ D ∧ D≤(2:ℝ)^d ∧ 1≤ C ∧ C≤(2:ℝ)^(d-2) ∧ C≤(2:ℝ)^(d-r) ∧
      let A:=((2:ℝ)^q)⁻¹*h^r/cscale*D
      (0≤ A ∧ A≤ C) ∧
      (∀k b,|coeff k b|≤ A) ∧ (∃k b,|coeff k b|=A) ∧
      (∀i,A^2≤ C^2*(mesh i)^2*∏j,mesh j) ∧
      (∀i,A/((mesh i)^(3/2:ℝ)/2)≤2*C) ∧
      A/((2*h)^(3/2:ℝ)/2)≤2*C) := by
  /- @proof-region region.native.SourceParameters.ActualParameters begin -/
  classical
  intro d q r J hd hq hqr hrd hqd hJ s hs f hf α hr hα hactive hzero η hη lam
  classical
  dsimp only
  let I:=passiveDetailSet (d-q) J lam
  let h : ℝ:=((2:ℝ)^J)⁻¹
  let H : I→ℝ := fun i=>Sum.elim (fun _ : Fin 2=>(1:ℝ))
    (fun l : Fin J=>((2:ℝ)^(l:ℕ))⁻¹) (lam i)
  have hh : 0< h := by dsimp only [h];positivity
  have hh1 : h≤1 := by dsimp only [h];exact (inv_le_one₀ (by positivity)).2 (one_le_pow₀ (by norm_num))
  have hH : ∀i : I,0< H i ∧ H i≤1 ∧ h≤ H i := by
    intro i
    dsimp only [H]
    cases he : lam i with
    | inl e=>simp only [Sum.elim_inl];exact ⟨by norm_num,le_rfl,hh1⟩
    | inr l=>
      simp only [Sum.elim_inr]
      refine ⟨by positivity,?_,?_⟩
      · exact (inv_le_one₀ (by positivity)).2 (one_le_pow₀ (by norm_num))
      · dsimp only [h]
        exact (inv_le_inv₀ (by positivity) (by positivity)).2 (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt l.isLt))
  have hk : 0< kappa d s := by
    unfold kappa
    apply lt_min (by norm_num)
    apply div_pos (by linarith) (by positivity)
  let cscale : ℝ:=∏i : I,(H i)^(kappa d s)
  have hc : 0< cscale := Finset.prod_pos (fun i _=>Real.rpow_pos_of_pos (hH i).1 _)
  have hc1 : cscale≤1 := Finset.prod_le_one
    (fun i _=>Real.rpow_nonneg (hH i).1.le _) (fun i _=>Real.rpow_le_one (hH i).1.le (hH i).2.1 hk.le)
  refine ⟨hc,hc1,?_,?_⟩
  · intro i
    cases i with
    | inl j=>exact ⟨hh,hh1⟩
    | inr j=>exact ⟨(hH j).1,(hH j).2.1⟩
  obtain ⟨D,C,hD,hDb,hC,hCap,hRead,hBound,hatt,hGain⟩ :=
    native_actual_parameter_weighted_maximum d q r J hd hq hqr hrd hqd s hs f hf α hr hα hactive hzero η hη lam
  have hp:=native_source_parameter_budget_generic q r hq h hh hh1 H (fun i=>(hH i).1)
    (fun i=>(hH i).2.1) (fun i=>(hH i).2.2) (kappa d s) D C hk.le hD hC hGain
  dsimp only at hp
  refine ⟨D,C,hD,hDb,hC,hCap,hRead,⟨hp.1,hp.2.1⟩,?_,?_,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2⟩
  · intro k b
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤((2:ℝ)^q)⁻¹*h^r/cscale)]
    exact mul_le_mul_of_nonneg_left (hBound k b) (by positivity)
  · obtain ⟨k,b,hkb⟩:=hatt
    refine ⟨k,b,?_⟩
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤((2:ℝ)^q)⁻¹*h^r/cscale),hkb]
  /- @proof-region region.native.SourceParameters.ActualParameters end -/
end
end Statlib.Imported

