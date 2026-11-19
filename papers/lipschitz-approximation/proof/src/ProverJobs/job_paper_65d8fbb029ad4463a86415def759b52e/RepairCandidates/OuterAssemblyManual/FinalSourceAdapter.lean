import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OuterAssemblyManual.Original72Reduction
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SourceLambdaNative.Native.ActualElambda

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported (md Dd)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem source_original72_from_member (hMember : (
∀ (d q r J M:ℕ) (hd:2≤d) (hq:1≤q) (hqr:q≤r)
    (hrd:r≤d) (hqd:q≤d) (hJ:1≤J) (s:ℝ) (hs:(d:ℝ)/2+1<s)
    (f:(Fin d→ℝ)→ℝ) (hf:f∈HolderClass d s 1) (alpha:Fin d→ℕ)
    (hr:midxNorm alpha=r) (horder:r≤Nat.ceil s-1)
    (hactive:∀i:Fin q,1≤alpha ⟨i,lt_of_lt_of_le i.isLt hqd⟩)
    (hzero:∀i:Fin d,q≤(i:ℕ)→alpha i=0)
    (eta:Fin q→Fin 2) (heta:∀i:Fin q,alpha ⟨i,lt_of_lt_of_le i.isLt hqd⟩=1→eta i=1)
    (lam:passiveLambda (d-q) J),
let R:ℕ→Fin 2→ℝ→ℝ:=fun K e x=>∑j:Fin (K+1),if (j:ℕ)%2=(e:ℕ) then max (1-|((K:ℝ)*x)-(j:ℝ)|) 0 else 0
    ∀(Theta:(Fin q→ℕ)→(Fin q→ℝ)→ℝ),
    (∀(etaN:Fin q→ℕ) (z:Fin q→ℝ),Theta etaN z=
      ∏i:Fin q,max (R (2^J) 0 (max 0 (min 1 (z i)))) (R (2^J) 1 (max 0 (min 1 (z i))))*
      ((R (2^J) 1 (max 0 (min 1 (z i))))^(alpha ⟨i,lt_of_lt_of_le i.isLt hqd⟩-1)+
        (-1:ℝ)^(alpha ⟨i,lt_of_lt_of_le i.isLt hqd⟩+etaN i%2)*
        (R (2^J) 0 (max 0 (min 1 (z i))))^(alpha ⟨i,lt_of_lt_of_le i.isLt hqd⟩-1))/2)→
    let h:ℝ:=((2:ℝ)^J)⁻¹
    let cscale:ℝ:=∏i:passiveDetailSet (d-q) J lam,
      (Sum.elim (fun _:Fin 2=>(1:ℝ)) (fun l:Fin J=>((2:ℝ)^(l:ℕ))⁻¹) (lam i))^(kappa d s)
    let a:(Fin q→Fin (2^J))→(Fin (d-q)→ℝ)→ℝ:=fun k z=>
      coefA q h (fun w=>partialDeriv f alpha w/(midxFact alpha:ℝ))
        (fun i:Fin q=>alpha ⟨i,lt_of_lt_of_le i.isLt hqd⟩) (fun i=>(eta i:ℕ)) (fun i=>(k i:ℕ)) z
    let U:(Fin d→ℝ)→ℝ:=fun y=>Theta (fun i=>(eta i:ℕ)) (actPart q y)*h^(r-q)*
      ∑k:Fin q→Fin (2^J),(∏i,vTent h (k i:ℕ) (actPart q y i))*passiveLambdaComponent (d-q) J (a k) lam (pasPart q y)
    ∃D:ℕ,∃N:ReLUNet (20*d*4^d) D,
      1≤D ∧ D≤(2*d+6)*(2^(J*q)*Fintype.card (passiveCells (d-q) J lam))+d*2^J+2*d+1+
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r)*Dd (d+r) (M+d*J+10*d+10) ∧
      N.rho d≤Gd d ∧ (∀x∈unitCube d,|netFun N x|≤(4:ℝ)^d) ∧
      ∀x∈unitCube d,|cscale*netFun N x-U x|≤h^r*(4:ℝ)^d*
        (9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r))-1))*(2:ℝ)^(-(2*((M+d*J+10*d+10:ℕ):ℤ))))) :
∀ (d : ℕ), 2 ≤ d →
      ∃ B : ℝ, 1 ≤ B ∧
        ∀ (s : ℝ), (d : ℝ) / 2 + 1 < s →
          ∀ (f : (Fin d → ℝ) → ℝ), f ∈ HolderClass d s 1 →
            ∀ (J : ℕ), 1 ≤ J →
              ∀ (r : ℕ), 1 ≤ r → r ≤ min d (Nat.ceil s - 1) →
                ∀ (M : ℕ), 1 ≤ M →
                  ∃ (W D : ℕ) (N : ReLUNet W D),
                    1 ≤ D ∧
                      W ≤ Wd d ∧
                        (D : ℝ) ≤ B * ((2 : ℝ) ^ J) ^ d +
                            B * (((J : ℝ) + 2) ^ (d - 1)) * ((M : ℝ) + 1) ∧
                          ReLUNet.rho d N ≤ Gds d s ∧
                            ∀ x ∈ unitCube d,
                              |netFun N x - TKr r (2 ^ J) f x| ≤
                                (2 : ℝ) ^ (3 * d) * (Nd d : ℝ) * (((2 : ℝ) ^ J) ^ r)⁻¹ *
                                  (2 : ℝ) ^ (-(2 * (M : ℤ))) := by
  intro d hd
  apply source_original72_from_components d hd
  intro s hs f hf J hJ r hr1 hr2 M hM alpha halpha q hq hqd hqr hactive
  classical
  obtain ⟨E,Theta,hE,hT,hcont,hshape,hodd,hcard,hfun⟩ :=
    native_source_Elambda_decomposition d hd s hs f hf J hJ r hr1 hr2 alpha halpha q hqd hactive
  let U : (Fin q→ℕ)→passiveLambda (d-q) J→(Fin d→ℝ)→ℝ := fun eta lam y=>
    Theta eta (actPart q y)*(((2:ℝ)^J)⁻¹)^(r-q)*
      ∑k:Fin q→Fin (2^J),(∏i,vTent (((2:ℝ)^J)⁻¹) (k i:ℕ) (actPart q y i))*
        passiveLambdaComponent (d-q) J
          (fun z=>coefA q (((2:ℝ)^J)⁻¹) (fun w=>partialDeriv f alpha w/(midxFact alpha:ℝ))
            (fun i:Fin q=>alpha ⟨i,lt_of_lt_of_le i.isLt hqd⟩) eta (fun i=>(k i:ℕ)) z) lam (pasPart q y)
  refine ⟨E,U,hE,hfun,?_⟩
  intro c err eta heta lam
  let eb : Fin q→Fin 2 := fun i=>⟨eta i,by have := hE eta heta i;omega⟩
  have heb : (fun i=>(eb i:ℕ))=eta := rfl
  have hfilter : ∀i:Fin q,alpha ⟨i,lt_of_lt_of_le i.isLt hqd⟩=1→eb i=1 := by
    intro i hi
    apply Fin.ext
    exact hodd eta heta i hi
  have hapos : ∀i:Fin q,1 ≤ alpha ⟨i,lt_of_lt_of_le i.isLt hqd⟩ := by
    intro i
    exact (hactive _).2 i.isLt
  have hzero : ∀i:Fin d,q ≤ i.val→alpha i=0 := by
    intro i hi
    have hn : ¬0<alpha i := by rw [hactive i];omega
    omega
  obtain ⟨D,N,hD,hcap,hR,hBd,he⟩ := hMember d q r J M hd hq hqr
    (hr2.trans (min_le_left _ _)) hqd hJ s hs f hf alpha halpha
    (hr2.trans (min_le_right _ _)) hapos hzero eb hfilter lam Theta hshape
  refine ⟨D,N,hD,hcap,hR,hBd,?_⟩
  intro x hx
  have hh := he x hx
  simpa only [heb,U,md,inv_pow,Nat.add_assoc] using hh
#print axioms source_original72_from_member
end
end Statlib.Imported

