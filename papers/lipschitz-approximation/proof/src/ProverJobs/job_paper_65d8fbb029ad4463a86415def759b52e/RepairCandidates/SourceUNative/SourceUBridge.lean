import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_c23e38b59a9142ed90d0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SourceLambdaNative.Native.Normalized

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported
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
theorem native_source_u_bridge : ((∀ (d q n J:ℕ) (hqd:q ≤ d) (hnd:n ≤ d)
    (lam:passiveLambda (d-q) J)
    (hcard:n=q+(passiveDetailSet (d-q) J lam).card)
    (e:(Fin q⊕passiveDetailSet (d-q) J lam)≃Fin n) (idx:Fin n↪Fin d)
    (hactive:∀a:Fin q,(idx (e (Sum.inl a))).val=a.val)
    (hdetail:∀j:passiveDetailSet (d-q) J lam,(idx (e (Sum.inr j))).val=q+j.val.val)
    (Eroot:Fin d≃Fin n⊕Fin (d-n)) (hEroot:∀i:Fin n,Eroot.symm (Sum.inl i)=idx i),
    ∃nu:Fin (d-n)→Fin 2,∀x:Fin d→ℝ,
      passiveEndpointProduct (d-q) J lam (pasPart q x)=
        ∏t:Fin (d-n),rhoEnd (nu t) (x (Eroot.symm (Sum.inr t)))) ∧
(∀ (d J:ℕ) (hJ:1 ≤ J) (i:Fin (d+1)),
    2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK (fun _:Fin (d+1)=>J-1) i=2^J) ∧
(∀ (d J:ℕ) (hJ:1 ≤ J) (i:Fin (d+1)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh (fun _:Fin (d+1)=>J-1) i=2*((2:ℝ)^J)⁻¹) ∧
(∀ (d J:ℕ) (hJ:1 ≤ J),
    2*(∑i:{i:Fin (d+1)//i≠0},PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK (fun _:Fin (d+1)=>J-1) i.val)=d*2^J) ∧
(∀ (d q J:ℕ) (hqd:q ≤ d) (al:Fin q→ℕ) (eta:Fin q→Fin 2),
    let R:ℕ→Fin 2→ℝ→ℝ:=fun K e x=>∑j:Fin (K+1),if (j:ℕ)%2=(e:ℕ) then max (1-|((K:ℝ)*x)-(j:ℝ)|) 0 else 0
    ∀(Theta:(Fin q→ℕ)→(Fin q→ℝ)→ℝ),
      (∀(etaN:Fin q→ℕ) (z:Fin q→ℝ),Theta etaN z=
        ∏i:Fin q,max (R (2^J) 0 (max 0 (min 1 (z i)))) (R (2^J) 1 (max 0 (min 1 (z i))))*
          ((R (2^J) 1 (max 0 (min 1 (z i))))^(al i-1)+(-1:ℝ)^(al i+etaN i%2)*
            (R (2^J) 0 (max 0 (min 1 (z i))))^(al i-1))/2)→
      ∀x∈unitCube d,Theta (fun i=>(eta i:ℕ)) (actPart q x)=
        ∏i:Fin q,max (R (2^J) 0 (x (Fin.castLE hqd i))) (R (2^J) 1 (x (Fin.castLE hqd i)))*
          ((R (2^J) 1 (x (Fin.castLE hqd i)))^(al i-1)+(-1:ℝ)^(al i+(eta i:ℕ))*
            (R (2^J) 0 (x (Fin.castLE hqd i)))^(al i-1))/2) ∧
(∀ (d q n J r:ℕ) (hqd:q ≤ d) (hqr:q ≤ r)
    (alpha:Fin d→ℕ) (f:(Fin d→ℝ)→ℝ) (Theta:(Fin q→ℕ)→(Fin q→ℝ)→ℝ)
    (eta:Fin q→Fin 2) (lam:passiveLambda (d-q) J) (cscale:ℝ) (hcscale:0 < cscale)
    (ell:Fin n→ℕ) (idx:Fin n↪Fin d)
    (E:((Fin q→Fin (2^J))×passiveCells (d-q) J lam)≃((i:Fin n)→Fin (2^(ell i))))
    (Eroot:Fin d≃Fin n⊕Fin (d-n)) (hEroot:∀i,Eroot.symm (Sum.inl i)=idx i)
    (nu:Fin (d-n)→Fin 2)
    (hEndpoint:∀x:Fin d→ℝ,passiveEndpointProduct (d-q) J lam (pasPart q x)=
      ∏i:Fin (d-n),rhoEnd (nu i) (x (Eroot.symm (Sum.inr i))))
    (hTensor:∀(F:(Fin q→Fin (2^J))→passiveCells (d-q) J lam→ℝ) (x:Fin d→ℝ),
      (∑k:Fin q→Fin (2^J),∑b:passiveCells (d-q) J lam,F k b*
        (∏i:Fin q,(2:ℝ)^(J+1)*vTentLvl J (k i).val (actPart q x i))*passiveDetailProduct (d-q) J lam b (pasPart q x))=
      ∑a:(i:Fin n)→Fin (2^(ell i)),F (E.symm a).1 (E.symm a).2*
        (∏i:Fin n,(2:ℝ)^(ell i+1)*vTentLvl (ell i) (a i).val (x (idx i))))
    (thetaTarget:(Fin d→ℝ)→ℝ)
    (hTheta:∀x∈unitCube d,Theta (fun i=>(eta i:ℕ)) (actPart q x)=thetaTarget x),
    let h:ℝ:=((2:ℝ)^J)⁻¹
    let a: (Fin q→Fin (2^J))→(Fin (d-q)→ℝ)→ℝ:=fun k z=>
      coefA q h (fun w=>partialDeriv f alpha w/(midxFact alpha:ℝ))
        (fun i:Fin q=>alpha ⟨i,lt_of_lt_of_le i.isLt hqd⟩) (fun i=>(eta i:ℕ)) (fun i=>(k i:ℕ)) z
    let U:(Fin d→ℝ)→ℝ:=fun y=>Theta (fun i=>(eta i:ℕ)) (actPart q y)*h^(r-q)*
      ∑k:Fin q→Fin (2^J),(∏i,vTent h (k i:ℕ) (actPart q y i))*
        passiveLambdaComponent (d-q) J (a k) lam (pasPart q y)
    let coeff:(Fin q→Fin (2^J))→passiveCells (d-q) J lam→ℝ:=fun k b=>
      ((2:ℝ)^q)⁻¹*h^r/cscale*intermediateTensorCoefficient d q J hqd alpha f (fun i=>(eta i:ℕ)) lam k b
    let array:((i:Fin n)→Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i))→ℝ:=fun aa=>coeff (E.symm aa).1 (E.symm aa).2
    let Ffine:(Fin d→ℝ)→ℝ:=fun x=>∑aa:((i:Fin n)→Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i)),
      (((2:ℝ)^n/∏i:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i)*array aa)*∏i:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell i (aa i) (x (Eroot.symm (Sum.inl i)))
    let End:(Fin d→ℝ)→ℝ:=fun x=>∏i:Fin (d-n),if (nu i:ℕ)=0 then 1-x (Eroot.symm (Sum.inr i)) else x (Eroot.symm (Sum.inr i))
    ∀x∈unitCube d,U x/cscale=Ffine x*thetaTarget x*End x)) := by
  /- @proof-region region.native.SourceUBridge begin -/
  have safe_cross_tent_eq_vTentLvl : (∀ (d : ℕ) (ℓ : Fin d→ℕ) (k : Fin d)
    (a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (x : ℝ), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x=vTentLvl (ℓ k) (a:ℕ) x) := by
    intro d ℓ k a x
    have hpos : (0:ℝ) < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k := by unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK;positivity
    have htent : ∀ c : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k), ∀ x : ℝ,
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k c x = max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - |x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k c PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero|) := by
      intro c x
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord]
      have hz : ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) - ((c:ℕ):ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 := by ring
      have hp : ((((c:ℕ):ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 := by ring
      by_cases h1 : x ∈ Set.Icc (((c:ℕ):ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)
      · rw [if_pos h1]
        obtain ⟨hx1, hx2⟩ := h1
        have habs : |x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)| = ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) - x := by
          rw [abs_of_nonpos (by linarith : x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ≤ 0)]; ring
        rw [habs, max_eq_right (by linarith [hz] : (0:ℝ) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k - x))]
        linarith [hz]
      · by_cases h2 : x ∈ Set.Icc ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ((((c:ℕ):ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)
        · rw [if_neg h1, if_pos h2]
          obtain ⟨hx1, hx2⟩ := h2
          have habs : |x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)| = x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) := by
            rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k))]
          rw [habs, max_eq_right (by linarith [hp] : (0:ℝ) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - (x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)))]
          linarith [hp]
        · rw [if_neg h1, if_neg h2]
          have h1' : x < ((c:ℕ):ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k ∨ ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) < x := by
            simpa only [Set.mem_Icc, not_and_or, not_le] using h1
          have h2' : x < ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ∨ ((((c:ℕ):ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) < x := by
            simpa only [Set.mem_Icc, not_and_or, not_le] using h2
          have hoff : x < ((c:ℕ):ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k ∨ ((((c:ℕ):ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) < x := by
            rcases h1' with hh | hh
            · exact Or.inl hh
            · rcases h2' with hh2 | hh2
              · exact absurd hh2 (by linarith)
              · exact Or.inr hh2
          have hle : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - |x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)| ≤ 0 := by
            rcases hoff with hlt | hgt
            · have habs : |x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)| = ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) - x := by
                rw [abs_of_neg (by linarith : x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) < 0)]; ring
              rw [habs]; linarith [hz]
            · have habs : |x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)| = x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) := by
                rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k))]
              rw [habs]; linarith [hp]
          rw [max_eq_left hle]
    rw [htent a x,vTentLvl,vTent,zpow_neg,zpow_natCast]
    have hmesh : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k=((2:ℝ)^(ℓ k))⁻¹ := by simp only[PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK,Nat.cast_pow,Nat.cast_ofNat]
    rw [hmesh]
    simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord,hmesh]
    exact max_comm _ _
  have source_endpoint_factorization : (∀ (d q n J:ℕ) (hqd:q ≤ d) (hnd:n ≤ d)
    (lam:passiveLambda (d-q) J)
    (hcard:n=q+(passiveDetailSet (d-q) J lam).card)
    (e:(Fin q⊕passiveDetailSet (d-q) J lam)≃Fin n) (idx:Fin n↪Fin d)
    (hactive:∀a:Fin q,(idx (e (Sum.inl a))).val=a.val)
    (hdetail:∀j:passiveDetailSet (d-q) J lam,(idx (e (Sum.inr j))).val=q+j.val.val)
    (Eroot:Fin d≃Fin n⊕Fin (d-n)) (hEroot:∀i:Fin n,Eroot.symm (Sum.inl i)=idx i),
    ∃nu:Fin (d-n)→Fin 2,∀x:Fin d→ℝ,
      passiveEndpointProduct (d-q) J lam (pasPart q x)=
        ∏t:Fin (d-n),rhoEnd (nu t) (x (Eroot.symm (Sum.inr t)))) := by
    intro d q n J hqd hnd lam hcard e idx hactive hdetail Eroot hEroot
    classical
    let S:=passiveDetailSet (d-q) J lam
    let End:Type:={j:Fin (d-q)//j∉S}
    let root:Fin (d-n)→Fin d:=fun t=>Eroot.symm (Sum.inr t)
    have hnot:∀t:Fin (d-n),∀i:Fin n,root t≠idx i:=by
      intro t i hi
      rw[←hEroot i] at hi
      have hh:=congrArg Eroot hi
      simpa only[root,Equiv.apply_symm_apply,Sum.inr_ne_inl] using hh
    have hge:∀t:Fin (d-n),q ≤ (root t).val:=by
      intro t
      by_contra hlt
      have hlt':(root t).val<q:=Nat.lt_of_not_ge hlt
      let a:Fin q:=⟨(root t).val,hlt'⟩
      have hi:root t=idx (e (Sum.inl a)):=by apply Fin.ext;exact (hactive a).symm
      exact hnot t _ hi
    let psi:Fin (d-n)→End:=fun t=>
      let j:Fin (d-q):=⟨(root t).val-q,by have :=(root t).isLt;have :=hge t;omega⟩
      ⟨j,by
        intro hj
        let sj:S:=⟨j,hj⟩
        apply hnot t (e (Sum.inr sj))
        apply Fin.ext
        have hh:(idx (e (Sum.inr sj))).val=q+((root t).val-q):=hdetail sj
        have hg:=hge t
        omega⟩
    have hpsi:Function.Injective psi:=by
      intro t u hu
      have hv:=congrArg (fun j:End=>j.val.val) hu
      dsimp only[psi] at hv
      have ht:=hge t
      have hu:=hge u
      have he:root t=root u:=by apply Fin.ext;omega
      have hh:=congrArg Eroot he
      simp only[root,Equiv.apply_symm_apply] at hh
      exact Sum.inr.inj hh
    have hend:Fintype.card End=d-n:=by
      rw[Fintype.card_subtype_compl (fun j:Fin (d-q)=>j∈S)]
      simp only[Fintype.card_fin,Fintype.card_coe]
      change d-q-S.card=d-n
      dsimp only[S] at *
      omega
    let Efin:End≃Fin (d-n):=Fintype.equivFinOfCardEq hend
    have hs:Function.Surjective (fun t=>Efin (psi t)):=Finite.surjective_of_injective (Efin.injective.comp hpsi)
    have hsurj:Function.Surjective psi:=by
      intro j
      obtain ⟨t,ht⟩:=hs (Efin j)
      exact ⟨t,Efin.injective ht⟩
    let Ep:Fin (d-n)≃End:=Equiv.ofBijective psi ⟨hpsi,hsurj⟩
    let nu:Fin (d-n)→Fin 2:=fun t=>Sum.elim (fun a:Fin 2=>a) (fun _:Fin J=>0) (lam (psi t).val)
    refine ⟨nu,?_⟩
    intro x
    let f:Fin (d-q)→ℝ:=fun j=>hierarchicalEndpointBasis J (lam j) (pasPart q x j)
    let split:(S⊕End)≃Fin (d-q):=Equiv.Set.sumCompl (S:Set (Fin (d-q)))
    have hleft:(∏j:S,f j.val)=1:=by
      apply Finset.prod_eq_one
      intro j hj
      have hmem:=j.property
      cases ht:lam j.val with
      | inl a=>
        simp only[S,passiveDetailSet,Finset.mem_filter,Finset.mem_univ,true_and,ht,Sum.isRight_inl] at hmem
        cases hmem
      | inr l=>simp only[f,ht,hierarchicalEndpointBasis]
    unfold passiveEndpointProduct
    change (∏j:Fin (d-q),f j)=_
    rw[←split.prod_comp f,Fintype.prod_sum_type]
    change (∏j:S,f j.val)*(∏j:End,f j.val)=_
    rw[hleft,one_mul,←Ep.prod_comp (fun j:End=>f j.val)]
    apply Finset.prod_congr rfl
    intro t ht
    have hp:(Ep t).val=(psi t).val:=rfl
    rw[hp]
    have hpas:pasPart q x (psi t).val=x ⟨q+(psi t).val.val,by have :=(psi t).val.isLt;omega⟩:=by
      have hj:q+(psi t).val.val<d:=by have :=(psi t).val.isLt;omega
      simp only[pasPart,dif_pos hj]
    have hroot:((⟨q+(psi t).val.val,by have :=(psi t).val.isLt;omega⟩ : Fin d))=root t:=by
      apply Fin.ext
      dsimp only[psi]
      have hg:=hge t
      omega
    have hnemem:¬(psi t).val∈S:=(psi t).property
    cases hl:lam (psi t).val with
    | inl a=>
      simp only[f,hl,hierarchicalEndpointBasis,nu,Sum.elim_inl]
      rw[hpas,hroot]
    | inr l=>
      apply False.elim
      apply hnemem
      simp only[S,passiveDetailSet,Finset.mem_filter,Finset.mem_univ,true_and,hl,Sum.isRight_inr]
  have source_normalized_tent_conversion : (∀ (n:ℕ) (ell:Fin n→ℕ) (i:Fin n)
    (a:Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i)) (x:ℝ),
    (2:ℝ)^(ell i+1)*vTentLvl (ell i) (a:ℕ) x=(2/PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i)*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell i a x) := by
    intro n ell i a x
    rw[safe_cross_tent_eq_vTentLvl]
    congr 1
    simp only[PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK,Nat.cast_pow,Nat.cast_ofNat,div_inv_eq_mul,pow_succ]
    ring
  have source_tensor_conversion : (∀ (n:ℕ) (ell:Fin n→ℕ)
    (c:((i:Fin n)→Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i))→ℝ) (x:Fin n→ℝ),
    (∑a:((i:Fin n)→Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i)),c a*∏i:Fin n,
      (2:ℝ)^(ell i+1)*vTentLvl (ell i) (a i:ℕ) (x i))=
    ∑a:((i:Fin n)→Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i)),(((2:ℝ)^n/∏i:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i)*c a)*∏i:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell i (a i) (x i)) := by
    intro n ell c x
    classical
    apply Finset.sum_congr rfl
    intro a ha
    simp_rw[source_normalized_tent_conversion]
    rw[Finset.prod_mul_distrib,Finset.prod_div_distrib]
    simp only[Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    ring
  have source_active_normalized_tent : (∀ (J:ℕ) (k:Fin (2^J)) (x:ℝ),
    (2/(((2:ℝ)^J)⁻¹))*vTent (((2:ℝ)^J)⁻¹) (k:ℕ) x=
      (2:ℝ)^(J+1)*vTentLvl J (k:ℕ) x) := by
    intro J k x
    unfold vTentLvl
    rw[zpow_neg,zpow_natCast,div_inv_eq_mul,pow_succ]
    ring
  have uniform_coarse_double : (∀ (d J:ℕ) (hJ:1 ≤ J) (i:Fin (d+1)),
    2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK (fun _:Fin (d+1)=>J-1) i=2^J) := by
    intro d J hJ i
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK
    dsimp only
    rw[←pow_succ']
    congr 1
    omega
  have uniform_coarse_mesh : (∀ (d J:ℕ) (hJ:1 ≤ J) (i:Fin (d+1)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh (fun _:Fin (d+1)=>J-1) i=2*((2:ℝ)^J)⁻¹) := by
    intro d J hJ i
    have hh:=uniform_coarse_double d J hJ i
    have hr:(2:ℝ)*(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK (fun _:Fin (d+1)=>J-1) i:ℕ)=(2:ℝ)^J:=by exact_mod_cast hh
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh
    rw[←hr]
    field_simp
  have uniform_coarse_depth : (∀ (d J:ℕ) (hJ:1 ≤ J),
    2*(∑i:{i:Fin (d+1)//i≠0},PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK (fun _:Fin (d+1)=>J-1) i.val)=d*2^J) := by
    intro d J hJ
    classical
    have hcard:Fintype.card {i:Fin (d+1)//i≠0}=d:=by rw[Fintype.card_subtype_compl (fun i:Fin (d+1)=>i=0)];simp
    simp only[PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK,Finset.sum_const,Finset.card_univ,hcard,smul_eq_mul]
    have hh:2*2^(J-1)=2^J:=by rw[←pow_succ'];congr 1;omega
    nlinarith
  have source_theta_on_cube : (∀ (d q J:ℕ) (hqd:q ≤ d) (al:Fin q→ℕ) (eta:Fin q→Fin 2),
    let R:ℕ→Fin 2→ℝ→ℝ:=fun K e x=>∑j:Fin (K+1),if (j:ℕ)%2=(e:ℕ) then max (1-|((K:ℝ)*x)-(j:ℝ)|) 0 else 0
    ∀(Theta:(Fin q→ℕ)→(Fin q→ℝ)→ℝ),
      (∀(etaN:Fin q→ℕ) (z:Fin q→ℝ),Theta etaN z=
        ∏i:Fin q,max (R (2^J) 0 (max 0 (min 1 (z i)))) (R (2^J) 1 (max 0 (min 1 (z i))))*
          ((R (2^J) 1 (max 0 (min 1 (z i))))^(al i-1)+(-1:ℝ)^(al i+etaN i%2)*
            (R (2^J) 0 (max 0 (min 1 (z i))))^(al i-1))/2)→
      ∀x∈unitCube d,Theta (fun i=>(eta i:ℕ)) (actPart q x)=
        ∏i:Fin q,max (R (2^J) 0 (x (Fin.castLE hqd i))) (R (2^J) 1 (x (Fin.castLE hqd i)))*
          ((R (2^J) 1 (x (Fin.castLE hqd i)))^(al i-1)+(-1:ℝ)^(al i+(eta i:ℕ))*
            (R (2^J) 0 (x (Fin.castLE hqd i)))^(al i-1))/2) := by
    intro d q J hqd al eta
    intro R Theta hShape x hx
    have hc:∀i:Fin q,max 0 (min 1 (actPart q x i))=x (Fin.castLE hqd i):=by
      intro i
      have hi:i.val<d:=lt_of_lt_of_le i.isLt hqd
      simp only[actPart,dif_pos hi]
      change max 0 (min 1 (x (Fin.castLE hqd i)))=x (Fin.castLE hqd i)
      have h0:(0:ℝ) ≤ x (Fin.castLE hqd i):=hx.1 _
      have h1:x (Fin.castLE hqd i) ≤ (1:ℝ):=hx.2 _
      rw[min_eq_right h1,max_eq_right h0]
    rw[hShape]
    simp only[hc,Nat.mod_eq_of_lt (eta _).isLt]
  have source_lambda_target_bridge : (∀ (d q n J r:ℕ) (hqd:q ≤ d) (hqr:q ≤ r)
    (alpha:Fin d→ℕ) (f:(Fin d→ℝ)→ℝ) (Theta:(Fin q→ℕ)→(Fin q→ℝ)→ℝ)
    (eta:Fin q→Fin 2) (lam:passiveLambda (d-q) J) (cscale:ℝ) (hcscale:0 < cscale)
    (ell:Fin n→ℕ) (idx:Fin n↪Fin d)
    (E:((Fin q→Fin (2^J))×passiveCells (d-q) J lam)≃((i:Fin n)→Fin (2^(ell i))))
    (Eroot:Fin d≃Fin n⊕Fin (d-n)) (hEroot:∀i,Eroot.symm (Sum.inl i)=idx i)
    (nu:Fin (d-n)→Fin 2)
    (hEndpoint:∀x:Fin d→ℝ,passiveEndpointProduct (d-q) J lam (pasPart q x)=
      ∏i:Fin (d-n),rhoEnd (nu i) (x (Eroot.symm (Sum.inr i))))
    (hTensor:∀(F:(Fin q→Fin (2^J))→passiveCells (d-q) J lam→ℝ) (x:Fin d→ℝ),
      (∑k:Fin q→Fin (2^J),∑b:passiveCells (d-q) J lam,F k b*
        (∏i:Fin q,(2:ℝ)^(J+1)*vTentLvl J (k i).val (actPart q x i))*passiveDetailProduct (d-q) J lam b (pasPart q x))=
      ∑a:(i:Fin n)→Fin (2^(ell i)),F (E.symm a).1 (E.symm a).2*
        (∏i:Fin n,(2:ℝ)^(ell i+1)*vTentLvl (ell i) (a i).val (x (idx i))))
    (thetaTarget:(Fin d→ℝ)→ℝ)
    (hTheta:∀x∈unitCube d,Theta (fun i=>(eta i:ℕ)) (actPart q x)=thetaTarget x),
    let h:ℝ:=((2:ℝ)^J)⁻¹
    let a: (Fin q→Fin (2^J))→(Fin (d-q)→ℝ)→ℝ:=fun k z=>
      coefA q h (fun w=>partialDeriv f alpha w/(midxFact alpha:ℝ))
        (fun i:Fin q=>alpha ⟨i,lt_of_lt_of_le i.isLt hqd⟩) (fun i=>(eta i:ℕ)) (fun i=>(k i:ℕ)) z
    let U:(Fin d→ℝ)→ℝ:=fun y=>Theta (fun i=>(eta i:ℕ)) (actPart q y)*h^(r-q)*
      ∑k:Fin q→Fin (2^J),(∏i,vTent h (k i:ℕ) (actPart q y i))*
        passiveLambdaComponent (d-q) J (a k) lam (pasPart q y)
    let coeff:(Fin q→Fin (2^J))→passiveCells (d-q) J lam→ℝ:=fun k b=>
      ((2:ℝ)^q)⁻¹*h^r/cscale*intermediateTensorCoefficient d q J hqd alpha f (fun i=>(eta i:ℕ)) lam k b
    let array:((i:Fin n)→Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i))→ℝ:=fun aa=>coeff (E.symm aa).1 (E.symm aa).2
    let Ffine:(Fin d→ℝ)→ℝ:=fun x=>∑aa:((i:Fin n)→Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i)),
      (((2:ℝ)^n/∏i:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i)*array aa)*∏i:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell i (aa i) (x (Eroot.symm (Sum.inl i)))
    let End:(Fin d→ℝ)→ℝ:=fun x=>∏i:Fin (d-n),if (nu i:ℕ)=0 then 1-x (Eroot.symm (Sum.inr i)) else x (Eroot.symm (Sum.inr i))
    ∀x∈unitCube d,U x/cscale=Ffine x*thetaTarget x*End x) := by
    intro d q n J r hqd hqr alpha f Theta eta lam cscale hcscale ell idx E Eroot hEroot nu hEndpoint hTensor thetaTarget hTheta
    classical
    dsimp only
    let h:ℝ:=((2:ℝ)^J)⁻¹
    let coeff:(Fin q→Fin (2^J))→passiveCells (d-q) J lam→ℝ:=fun k b=>
      ((2:ℝ)^q)⁻¹*h^r/cscale*intermediateTensorCoefficient d q J hqd alpha f (fun i=>(eta i:ℕ)) lam k b
    intro x hx
    have hn:=native_source_lambda_component_normalized d q J r hqd hqr alpha f Theta (fun i=>(eta i:ℕ)) lam x cscale hcscale
    dsimp only at hn
    simp_rw[source_active_normalized_tent] at hn
    have hi:=hTensor coeff x
    have hconv:(∑aa:(i:Fin n)→Fin (2^(ell i)),coeff (E.symm aa).1 (E.symm aa).2*
          (∏i:Fin n,(2:ℝ)^(ell i+1)*vTentLvl (ell i) (aa i).val (x (idx i))))=
        ∑aa:(i:Fin n)→Fin (2^(ell i)),(((2:ℝ)^n/∏i:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i)*coeff (E.symm aa).1 (E.symm aa).2)*
          ∏i:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell i (aa i) (x (idx i)):=by
      apply Finset.sum_congr rfl
      intro aa ha
      simp_rw[source_normalized_tent_conversion]
      rw[Finset.prod_mul_distrib,Finset.prod_div_distrib]
      simp only[Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      ring
    rw[hi,hconv,hEndpoint x,hTheta x hx] at hn
    have hEndVal:∀i:Fin (d-n),rhoEnd (nu i) (x (Eroot.symm (Sum.inr i)))=
        if (nu i:ℕ)=0 then 1-x (Eroot.symm (Sum.inr i)) else x (Eroot.symm (Sum.inr i)):=by
      intro i
      have h0:(0:ℝ) ≤ x (Eroot.symm (Sum.inr i)):=hx.1 (Eroot.symm (Sum.inr i))
      have h1:x (Eroot.symm (Sum.inr i)) ≤ (1:ℝ):=hx.2 (Eroot.symm (Sum.inr i))
      simp only[rhoEnd,max_eq_left h0,max_eq_left (show 0 ≤ 1-x (Eroot.symm (Sum.inr i)) by linarith),
        max_eq_right (show -x (Eroot.symm (Sum.inr i)) ≤ 0 by linarith),
        max_eq_right (show x (Eroot.symm (Sum.inr i))-1 ≤ 0 by linarith),sub_zero]
    simp only[hEndVal,hEroot] at hn ⊢
    dsimp only[coeff,h] at hn ⊢
    rw[hTheta x hx]
    simp only[PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK] at hn ⊢
    exact hn.trans (by ac_rfl)
  exact ⟨source_endpoint_factorization,uniform_coarse_double,uniform_coarse_mesh,uniform_coarse_depth,source_theta_on_cube,source_lambda_target_bridge⟩
  /- @proof-region region.native.SourceUBridge end -/
end
end Statlib.Imported
#print axioms Statlib.Imported.native_source_u_bridge

