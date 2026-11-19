import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeActualCompat.ActualHigherMaximumFactorial
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeActualCompat.ActualZeroHigherMaximumFactorial
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeActualCompat.ActualFirstMaximumSharp
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeActualCompat.ActualZeroFirstMaximumSharp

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
theorem native_actual_parameter_weighted_maximum : (∀ (d q r J : ℕ) (hd : 2≤ d) (hq : 1≤ q) (hqr : q≤ r)
    (hrd : r≤ d) (hqd : q≤ d) (s : ℝ) (hs : (d:ℝ)/2+1< s)
    (f : (Fin d→ℝ)→ℝ) (hf : f∈HolderClass d s 1) (α : Fin d→ℕ)
    (hr : midxNorm α=r) (hα : r≤ Nat.ceil s-1)
    (hactive : ∀i : Fin q,1≤α ⟨i,lt_of_lt_of_le i.isLt hqd⟩)
    (hzero : ∀i : Fin d,q≤(i:ℕ)→α i=0) (η : Fin q→Fin 2)
    (hη : ∀i : Fin q,α ⟨i,lt_of_lt_of_le i.isLt hqd⟩=1→η i=1)
    (lam : passiveLambda (d-q) J),
let H : passiveDetailSet (d-q) J lam→ℝ := fun i=>
      Sum.elim (fun _ : Fin 2=>(1:ℝ)) (fun l : Fin J=>((2:ℝ)^(l:ℕ))⁻¹) (lam i)
    ∃D C : ℝ,0≤ D ∧ D≤(2:ℝ)^d ∧ 1≤ C ∧ C≤(2:ℝ)^(d-2) ∧ C≤(2:ℝ)^(d-r) ∧
      (∀(k : Fin q→Fin (2^J)) (b : passiveCells (d-q) J lam),
        |intermediateTensorCoefficient d q J hqd α f (fun i=>(η i:ℕ)) lam k b|≤ D) ∧
      (∃(k : Fin q→Fin (2^J)) (b : passiveCells (d-q) J lam),
        |intermediateTensorCoefficient d q J hqd α f (fun i=>(η i:ℕ)) lam k b|=D) ∧
      (((2:ℝ)^J)⁻¹)^((r:ℝ)-1-(q:ℝ)/2)*D≤
        ((2:ℝ)^q*C)*∏i,(H i)^(1/2+2*kappa d s)) := by
  /- @proof-region region.native.SourceParameters.ActualMaximum begin -/
  classical
  have factorial_ge_binary : ∀ (n:ℕ),
2^(n-1) ≤ n.factorial := by
    intro n
    induction n with
    | zero=>norm_num
    | succ n ih=>
      by_cases hn:n=0
      · subst n
        norm_num
      · have hn1:1 ≤ n:=by omega
        have he:n-1+1=n:=by omega
        rw[Nat.succ_sub_one,Nat.factorial_succ]
        calc
          2^n=2^(n-1+1):=by rw[he]
          _=2*2^(n-1):=by rw[pow_succ];ring
          _ ≤ (n+1)*n.factorial:=Nat.mul_le_mul (by omega) ih
  have active_factorial_ge_binary : ∀ (q:ℕ) (alpha:Fin q→ℕ) (ha:∀i,1 ≤ alpha i),
2^((∑i:Fin q,alpha i)-q) ≤ ∏i:Fin q,(alpha i).factorial := by
    intro q alpha ha
    have he:(∑i:Fin q,alpha i)=(∑i:Fin q,(alpha i-1))+q := by
      calc
        _=∑i:Fin q,((alpha i-1)+1):=Finset.sum_congr rfl (fun i _=>(Nat.sub_add_cancel (ha i)).symm)
        _=_:=by rw[Finset.sum_add_distrib];simp
    have hsum:(∑i:Fin q,alpha i)-q=∑i:Fin q,(alpha i-1):=by omega
    rw[hsum,←Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod (fun i _=>Nat.zero_le _) (fun i _=>factorial_ge_binary (alpha i))
  have factorial_scale_bound : ∀ (d q r F:ℕ) (hqr:q ≤ r) (hrd:r ≤ d)
    (hF:2^(r-q) ≤ F),
(2:ℝ)^(d-q)/(F:ℝ) ≤ (2:ℝ)^(d-r) := by
    intro d q r F hqr hrd hF
    have hFp:0 < F:=lt_of_lt_of_le (pow_pos (by norm_num : 0 < 2) _) hF
    have hFreal:(2:ℝ)^(r-q) ≤ (F:ℝ):=by exact_mod_cast hF
    have hpow:(2:ℝ)^(d-q)=(2:ℝ)^(d-r)*(2:ℝ)^(r-q) := by
      rw[←pow_add]
      congr 1
      omega
    apply (div_le_iff₀ (by exact_mod_cast hFp : (0:ℝ) < (F:ℝ))).mpr
    rw[hpow]
    exact mul_le_mul_of_nonneg_left hFreal (by positivity)
  have active_support_sum_fact : ∀ (d q : ℕ) (hqd : q≤d) (α : Fin d→ℕ)
    (hzero : ∀i : Fin d,q≤(i:ℕ)→α i=0),
Statlib.Imported.midxNorm α=(∑i : Fin q,α ⟨i,lt_of_lt_of_le i.isLt hqd⟩) ∧
    Statlib.Imported.midxFact α=(∏i : Fin q,(α ⟨i,lt_of_lt_of_le i.isLt hqd⟩).factorial) := by
    intro d q hqd α hzero
    classical
    let E : Fin (q+(d-q))≃Fin d:=finCongr (Nat.add_sub_of_le hqd)
    have hz (i : Fin (d-q)) : α (E (Fin.natAdd q i))=0 := hzero _ (by change q≤q+i.val;omega)
    constructor
    · unfold Statlib.Imported.midxNorm
      rw [←E.sum_comp α,Fin.sum_univ_add]
      simp_rw [hz]
      simp only [Finset.sum_const_zero,add_zero]
      apply Finset.sum_congr rfl
      intro i hi
      rfl
    · unfold Statlib.Imported.midxFact
      rw [←E.prod_comp (fun i=>(α i).factorial),Fin.prod_univ_add]
      simp_rw [hz]
      simp only [Nat.factorial_zero,Finset.prod_const_one,mul_one]
      apply Finset.prod_congr rfl
      intro i hi
      rfl
  have active_support_factorial_binary : ∀ (d q r : ℕ) (hqd : q≤d) (α : Fin d→ℕ)
    (hr : Statlib.Imported.midxNorm α=r)
    (hactive : ∀i : Fin q,1≤α ⟨i,lt_of_lt_of_le i.isLt hqd⟩)
    (hzero : ∀i : Fin d,q≤(i:ℕ)→α i=0),
2^(r-q)≤Statlib.Imported.midxFact α := by
    intro d q r hqd α hr hactive hzero
    have hs:=active_support_sum_fact d q hqd α hzero
    have hh:=active_factorial_ge_binary q (fun i=>α ⟨i,lt_of_lt_of_le i.isLt hqd⟩) hactive
    rw [←hs.1,hr,←hs.2] at hh
    exact hh
  intro d q r J hd hq hqr hrd hqd s hs f hf α hr hα hactive hzero η hη lam
  classical
  dsimp only
  let I:=passiveDetailSet (d-q) J lam
  let H : I→ℝ := fun i=>Sum.elim (fun _ : Fin 2=>(1:ℝ))
    (fun l : Fin J=>((2:ℝ)^(l:ℕ))⁻¹) (lam i)
  let p:=Fintype.card I
  let E : Fin p≃I := (Fintype.equivFin I).symm
  have hpCard : p=(passiveDetailSet (d-q) J lam).card := by simp [p,I]
  have hpd : p+q≤ d := by
    have hh : (passiveDetailSet (d-q) J lam).card≤ d-q := (Finset.card_le_univ _).trans (by simp)
    omega
  have hprod (θ : ℝ) :
      (∏i : Fin p,(Sum.elim (fun _ : Fin 2=>(1:ℝ))
        (fun l : Fin J=>((2:ℝ)^(l:ℕ))⁻¹) (lam (E i)))^θ)=∏i : I,(H i)^θ := by
    exact E.prod_comp (fun i : I=>(H i)^θ)
  have hα' : midxNorm α≤ Nat.ceil s-1 := by omega
  have hF : 2^(r-q)≤ midxFact α := active_support_factorial_binary d q r hqd α hr hactive hzero
  have hFp : 0<(midxFact α:ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0<2^(r-q)) hF)
  have hpower : ((2:ℝ)^q)*((2:ℝ)^(d-q))=(2:ℝ)^d := by rw [←pow_add,Nat.add_sub_of_le hqd]
  have hTwoOne : (1:ℝ)≤(2:ℝ)^(d-2) := one_le_pow₀ (by norm_num)
  have hReadOne : (1:ℝ)≤(2:ℝ)^(d-r) := one_le_pow₀ (by norm_num)
  by_cases hr2 : 2≤ r
  · let C : ℝ := max 1 ((2:ℝ)^(d-q)/(midxFact α:ℝ))
    have hCr : C≤(2:ℝ)^(d-r) := max_le hReadOne (factorial_scale_bound d q r (midxFact α) hqr hrd hF)
    have hCc : C≤(2:ℝ)^(d-2) := hCr.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have hconst : (2:ℝ)^d/(midxFact α:ℝ)≤(2:ℝ)^q*C := by
      calc
        _=(2:ℝ)^q*((2:ℝ)^(d-q)/(midxFact α:ℝ)) := by rw [←hpower];ring
        _≤_ := mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)
    have hpH : ∀t : ℝ,0≤∏i : I,(H i)^t := fun t=>Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (by
      dsimp only [H];cases lam i <;> simp <;> positivity) _)
    by_cases hp : 1≤ p
    · obtain ⟨D,hD,hDb,hBound,hatt,hGain⟩ := intermediate_source_higher_weighted_maximum_factorial
        d q p J (by omega) hp hqd (by omega) s hs f hf α hα' (by omega) (by omega) (fun i=>(η i:ℕ)) lam E
      have hg : (((2:ℝ)^J)⁻¹)^((r:ℝ)-1-(q:ℝ)/2)*D≤
          ((2:ℝ)^d/(midxFact α:ℝ))*∏i : I,(H i)^(1/2+2*kappa d s) := by
        calc
          _≤((2:ℝ)^d/(midxFact α:ℝ))*(∏i : Fin p,(H (E i))^(1/2+2*kappa d s)) := by
            simpa only [hr,kappa,H] using hGain
          _=_ := congrArg (fun t : ℝ=>((2:ℝ)^d/(midxFact α:ℝ))*t) (E.prod_comp (fun i : I=>(H i)^(1/2+2*kappa d s)))
      exact ⟨D,C,hD,hDb,le_max_left ..,hCc,hCr,hBound,hatt,
        hg.trans (mul_le_mul_of_nonneg_right hconst (hpH _))⟩
    · have hp0 : p=0 := by omega
      have hS : passiveDetailSet (d-q) J lam=∅ := Finset.card_eq_zero.mp (by omega)
      have hprod0 : (∏i : I,(H i)^(1/2+2*kappa d s))=1 := by
        rw [←hprod]
        apply Finset.prod_eq_one
        intro i hi
        have hb:=i.isLt
        omega
      obtain ⟨D,hD,hDb,hBound,hatt,hGain⟩ := intermediate_source_zero_higher_weighted_maximum_factorial
        d q J hqd s f hf α hα' (by omega) (by omega) (fun i=>(η i:ℕ)) lam
      have hg : (((2:ℝ)^J)⁻¹)^((r:ℝ)-1-(q:ℝ)/2)*D≤
          ((2:ℝ)^q*C)*∏i : I,(H i)^(1/2+2*kappa d s) := by
        rw [hprod0,mul_one]
        simpa only [hr] using hGain.trans hconst
      exact ⟨D,C,hD,hDb,le_max_left ..,hCc,hCr,hBound,hatt,hg⟩
  · have hr1 : r=1 := by omega
    have hq1 : q=1 := by omega
    have hrα1 : midxNorm α=1 := hr.trans hr1
    clear hr
    subst r;subst q
    let j : Fin d := ⟨0,by omega⟩
    have haj : α j=1 := by
      have hlo:=hactive (0:Fin 1)
      have hup : α j≤ midxNorm α := Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ j)
      change 1≤α j at hlo
      rw [hrα1] at hup
      omega
    have hae : α=(fun i=>([j] : List (Fin d)).count i) := by
      funext i
      by_cases hi : i=j
      · subst i;simp [haj]
      · have hv : (1:ℕ)≤(i:ℕ) := by by_contra hv;have : i=j := Fin.ext (by dsimp [j];omega);exact hi this
        simp [List.count_cons,hi,Ne.symm hi,hzero i hv]
    have heq : η=(fun _=>1) := by
      funext i
      have hi : i=(0:Fin 1) := Subsingleton.elim _ _
      subst i
      exact hη _ haj
    let C : ℝ := (2:ℝ)^(d-2)
    have hCr : C≤(2:ℝ)^(d-1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hconst : (2:ℝ)^d/2=(2:ℝ)^1*C := by
      dsimp only [C]
      have he : d=d-2+2 := by omega
      conv_lhs => rw [he,pow_add]
      ring
    by_cases hp : 1≤ p
    · obtain ⟨D,hD,hDb,hBound,hatt,hGain⟩ := intermediate_source_first_weighted_maximum_sharp
        d p J hd hp (by omega) s hs f hf lam E
      have hg : (((2:ℝ)^J)⁻¹)^((1:ℝ)-1-(1:ℝ)/2)*D≤
          ((2:ℝ)^d/2)*∏i : I,(H i)^(1/2+2*kappa d s) := by
        calc
          _≤((2:ℝ)^d/2)*(∏i : Fin p,(H (E i))^(1/2+2*kappa d s)) := by
            simpa only [kappa,H,show (1:ℝ)-1-(1:ℝ)/2= -(1/2:ℝ) by ring] using hGain
          _=_ := congrArg (fun t : ℝ=>((2:ℝ)^d/2)*t) (E.prod_comp (fun i : I=>(H i)^(1/2+2*kappa d s)))
      refine ⟨D,C,hD,hDb,hTwoOne,le_rfl,hCr,?_,?_,?_⟩
      · simpa only [hae,heq,j] using hBound
      · simpa only [hae,heq,j] using hatt
      · simpa only [hconst,Nat.cast_one,H] using hg
    · have hp0 : p=0 := by omega
      have hS : passiveDetailSet (d-1) J lam=∅ := Finset.card_eq_zero.mp (by omega)
      have hprod0 : (∏i : I,(H i)^(1/2+2*kappa d s))=1 := by
        rw [←hprod]
        apply Finset.prod_eq_one
        intro i hi
        have hb:=i.isLt
        omega
      have hs15 : 3/2<s := by
        have hdR : (2:ℝ)≤d := by exact_mod_cast hd
        linarith
      obtain ⟨D,hD,hDb,hBound,hatt,hGain⟩ := intermediate_source_zero_first_weighted_maximum_sharp
        d J (by omega) s hs15 f hf lam hS
      refine ⟨D,C,hD,hDb,hTwoOne,le_rfl,hCr,?_,?_,?_⟩
      · simpa only [hae,heq,j] using hBound
      · simpa only [hae,heq,j] using hatt
      · norm_num only [Nat.cast_one]
        change (((2:ℝ)^J)⁻¹)^(-(1/2:ℝ))*D≤
          (2*C)*∏i : I,(H i)^(1/2+2*kappa d s)
        rw [hprod0,mul_one]
        exact hGain.trans (show (1:ℝ)≤2*C by dsimp only [C];nlinarith [hTwoOne])
  /- @proof-region region.native.SourceParameters.ActualMaximum end -/
end
end Statlib.Imported

