import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeArrayComponent.GroupD
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.ActualScannerParameters.Packet
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SourceUNative.SourceUBridge
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OuterAssemblyManual.ActiveOrder
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OuterAssemblyManual.LocalZero
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_2876086105_aa060100_2ef160ef
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.ScannerDepthBudget
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.PrecisionCountBudget
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.ActualComponentBudget
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SingleAxisComponent.ArrayAdapter

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported (levK mesh tent Dscan Dd)
local notation "crossCube" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem source_sorted_lambda_component (d q r J M:ℕ) (hd:2≤d) (hq:1≤q) (hqr:q≤r)
    (hrd:r≤d) (hqd:q≤d) (hJ:1≤J) (s:ℝ) (hs:(d:ℝ)/2+1<s)
    (f:(Fin d→ℝ)→ℝ) (hf:f∈HolderClass d s 1) (alpha:Fin d→ℕ)
    (hr:midxNorm alpha=r) (horder:r≤Nat.ceil s-1)
    (hactive:∀i:Fin q,1≤alpha ⟨i,lt_of_lt_of_le i.isLt hqd⟩)
    (hzero:∀i:Fin d,q≤(i:ℕ)→alpha i=0)
    (eta:Fin q→Fin 2) (heta:∀i:Fin q,alpha ⟨i,lt_of_lt_of_le i.isLt hqd⟩=1→eta i=1)
    (lam:passiveLambda (d-q) J) :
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
        (9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r))-1))*(2:ℝ)^(-(2*((M+d*J+10*d+10:ℕ):ℤ))) := by
  classical
  intro R Theta hShape h cscale a U
  let al:Fin q→ℕ:=fun i=>alpha ⟨i,lt_of_lt_of_le i.isLt hqd⟩
  have hsum:∑i,al i=r:=(source_active_order d q hqd alpha hzero).trans hr
  obtain ⟨hcscale,hcscale1,n,hn,e,ell,idx,E,Eroot,hcard,hqn,hnd,hell0,hidx0,hellJ,heactive,hidxa,hidxp,hEroot,
    hmesh,hfirst,hcount,hTensor,Dstar,C,hDstar,hDb,hC,hCap,hRead,hraw,hattraw,hAA,hc,hatt,hSq,hFine,hCoarse⟩:=
    actual_scanner_parameter_packet d q r J hd hq hqr hrd hqd hJ s hs f hf alpha hr horder hactive hzero eta heta lam
  let A:ℝ:=((2:ℝ)^q)⁻¹*h^r/cscale*Dstar
  let coeff:(Fin q→Fin (2^J))→passiveCells (d-q) J lam→ℝ:=fun k b=>
    ((2:ℝ)^q)⁻¹*h^r/cscale*intermediateTensorCoefficient d q J hqd alpha f (fun i=>(eta i:ℕ)) lam k b
  let arr:((i:Fin n)→Fin (levK ell i))→ℝ:=fun aa=>coeff (E.symm aa).1 (E.symm aa).2
  have hA0:0≤A:=hAA.1
  have hAC:A≤C:=hAA.2
  obtain ⟨nu,hEndpoint⟩:=native_source_u_bridge.1 d q n J hqd hnd lam hcard e idx
    (fun i=>congrArg Fin.val (hidxa i)) hidxp Eroot hEroot
  let geo:Fin (d+1)→ℕ:=fun _=>J-1
  let thetaTarget:(Fin d→ℝ)→ℝ:=fun x=>∏i:Fin q,
    max (R (2^J) 0 (x (Fin.castLE hqd i))) (R (2^J) 1 (x (Fin.castLE hqd i)))*
      ((R (2^J) 1 (x (Fin.castLE hqd i)))^(al i-1)+(-1:ℝ)^(al i+(eta i:ℕ))*
        (R (2^J) 0 (x (Fin.castLE hqd i)))^(al i-1))/2
  have hTheta:∀x∈unitCube d,Theta (fun i=>(eta i:ℕ)) (actPart q x)=thetaTarget x:=
    native_source_u_bridge.2.2.2.2.1 d q J hqd al eta Theta hShape
  have hTarget:=native_source_u_bridge.2.2.2.2.2 d q n J r hqd hqr alpha f Theta eta lam cscale hcscale
    ell idx E Eroot hEroot nu hEndpoint hTensor thetaTarget hTheta
  let P:ℕ:=M+d*J+10*d+10
  let eps:ℝ:=9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r))-1)*(2:ℝ)^(-(2*(P:ℤ)))
  have heps0:0≤eps:=by
    have hp:=one_le_pow₀ (by norm_num:(1:ℝ)≤2.1) (n:=PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r))
    dsimp only[eps];exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hp)) (le_of_lt (zpow_pos (by norm_num) _))
  have hP:1≤P:=by dsimp only[P];omega
  have hPrecision:eps≤1:=by
    simpa only[P,eps,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md,Nat.add_assoc] using product_precision_error_le_one d J M (d+r) (by omega)
  have hxCross:∀x∈unitCube d,x∈crossCube d:=by intro x hx i;exact ⟨hx.1 i,hx.2 i⟩
  have hUC:0≤h:=by dsimp only[h];positivity
  have hError:∀(g:(Fin d→ℝ)→ℝ),
      (∀x∈unitCube d,|g x-U x/cscale|≤(2:ℝ)^n*A*eps)→
      ∀x∈unitCube d,|cscale*g x-U x|≤h^r*(4:ℝ)^d*(9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r))-1))*(2:ℝ)^(-(2*(P:ℤ))):=by
    intro g hg x hx
    have he:=actual_component_weighted_error d n q r hnd h Dstar cscale eps (g x) (U x) (U x/cscale)
      hUC hDstar hDb hcscale heps0 rfl (hg x hx)
    simpa only[eps,mul_assoc] using he
  by_cases hA:A=0
  · have harr:∀aa,arr aa=0:=by
      intro aa
      have hh:=hc aa
      change |arr aa|≤A at hh
      rw[hA] at hh
      exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
    have hU:∀x∈unitCube d,U x=0:=by
      intro x hx
      have ht:=hTarget x hx
      change U x/cscale=(∑aa:((i:Fin n)→Fin (levK ell i)),
        (((2:ℝ)^n/∏i:Fin n,mesh ell i)*arr aa)*∏i:Fin n,tent ell i (aa i) (x (Eroot.symm (Sum.inl i))))*
        thetaTarget x*(∏i:Fin (d-n),if (nu i:ℕ)=0 then 1-x (Eroot.symm (Sum.inr i)) else x (Eroot.symm (Sum.inr i))) at ht
      simp only[harr,mul_zero,Finset.sum_const_zero,zero_mul] at ht
      exact (div_eq_zero_iff.mp ht).resolve_right hcscale.ne'
    obtain ⟨N,hNr,hNz⟩:=source_local_zero d (20*d*4^d)
    refine ⟨1,N,le_rfl,by omega,?_,?_,?_⟩
    · rw[hNr];unfold Gd;positivity
    · intro x hx;rw[hNz];simp
    · apply hError (netFun N)
      intro x hx
      rw[hNz,hU x hx,zero_div,sub_self,abs_zero]
      exact mul_nonneg (mul_nonneg (by positivity) hA0) heps0
  · have hApos:0<A:=lt_of_le_of_ne hA0 (Ne.symm hA)
    by_cases hn2:2≤n
    · obtain ⟨T,hin,hout,hdepth,hwidth,hrho,hbound,herror⟩:=native_array_group_d n d q r P hn2 hnd hqd (by omega) hrd hP
        ell geo al hactive hsum eta arr A C hApos hC hAC hc (by simpa only[A,h,cscale,mesh,levK,Nat.cast_pow] using hSq) (by simpa only[mesh,levK,Nat.cast_pow] using hfirst) Eroot nu (by simpa only[A,h,cscale,mesh,levK,Nat.cast_pow] using hFine)
        (by intro i;simpa only[geo,native_source_u_bridge.2.2.1 d J hJ (Fin.castLE hqd i).succ] using hCoarse)
        hRead hCap hPrecision
      let g:(Fin d→ℝ)→ℝ:=fun x=>T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm 0)
      obtain ⟨N,hNg,hNr⟩:=statopia_math_node_2876086105_aa060100 d T.depth (20*d*4^d) (Gd d) g
        ⟨T,rfl,hin,hout,hwidth,hrho,fun _=>rfl⟩
      have hdepth':T.depth≤(2*d+6)*(2^(J*q)*Fintype.card (passiveCells (d-q) J lam))+d*2^J+2*d+1+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r)*Dd (d+r) P:=by
        have hs: Dscan n ell≤(2*d+6)*(2^(J*q)*Fintype.card (passiveCells (d-q) J lam)):=by
          have hh:=scanner_depth_product_bound n ell
          simp only[levK,hcount] at hh
          exact hh.trans (Nat.mul_le_mul_right _ (by omega))
        rw[hdepth,native_source_u_bridge.2.2.2.1 d J hJ]
        omega
      refine ⟨T.depth,N,by omega,hdepth',hNr,?_,?_⟩
      · intro x hx;rw[hNg];exact hbound x (hxCross x hx)
      · apply hError (netFun N)
        intro x hx
        rw[hNg,hTarget x hx]
        have he:=herror x (hxCross x hx)
        change |g x-(∑aa:((i:Fin n)→Fin (levK ell i)),
          (((2:ℝ)^n/∏i:Fin n,mesh ell i)*arr aa)*∏i:Fin n,tent ell i (aa i) (x (Eroot.symm (Sum.inl i))))*
          (∏i:Fin q,max (R (2*levK geo (Fin.castLE hqd i).succ) 0 (x (Fin.castLE hqd i)))
            (R (2*levK geo (Fin.castLE hqd i).succ) 1 (x (Fin.castLE hqd i)))*
            ((R (2*levK geo (Fin.castLE hqd i).succ) 1 (x (Fin.castLE hqd i)))^(al i-1)+
              (-1:ℝ)^(al i+(eta i:ℕ))*(R (2*levK geo (Fin.castLE hqd i).succ) 0 (x (Fin.castLE hqd i)))^(al i-1))/2)*
          (∏i:Fin (d-n),if (nu i:ℕ)=0 then 1-x (Eroot.symm (Sum.inr i)) else x (Eroot.symm (Sum.inr i)))|≤(2:ℝ)^n*A*eps at he
        simp_rw[show ∀i:Fin q,2*levK geo (Fin.castLE hqd i).succ=2^J from fun i=>native_source_u_bridge.2.1 d J hJ _] at he
        simpa only[thetaTarget,R,al,g,arr,coeff,h] using he
    · have hn1:n=1:=by omega
      clear hcard
      subst n
      have hq1:q=1:=by omega
      subst q
      obtain ⟨T,hin,hout,hdepth,hwidth,hrho,hbound,herror⟩:=single_axis_array_component_network d J r P hd (by omega) hrd hP
        geo al hactive hsum eta ell hell0 arr A C hApos hC hAC hc
        (by simpa only[A,h,cscale,mesh,levK,Nat.cast_pow] using hSq) Eroot nu
        (by intro i;simpa only[geo,native_source_u_bridge.2.2.1 d J hJ (Fin.castLE hqd i).succ] using hCoarse)
        hRead hCap hPrecision
      let g:(Fin d→ℝ)→ℝ:=fun x=>T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm 0)
      obtain ⟨N,hNg,hNr⟩:=statopia_math_node_2876086105_aa060100 d T.depth (20*d*4^d) (Gd d) g
        ⟨T,rfl,hin,hout,hwidth,hrho,fun _=>rfl⟩
      have hkP:2^J=2^(J*1)*Fintype.card (passiveCells (d-1) J lam):=by
        have he0:ell (0:Fin 1)=J:=hell0
        simpa only[Fin.prod_univ_one,he0] using hcount
      have hdepth':T.depth≤(2*d+6)*(2^(J*1)*Fintype.card (passiveCells (d-1) J lam))+d*2^J+2*d+1+
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r)*Dd (d+r) P:=by
        have hscale:2*Statlib.Imported.OneDimIntermediateManual.Kj J≤(2*d+6)*(2^(J*1)*Fintype.card (passiveCells (d-1) J lam)):=by
          change 2*2^J≤_
          rw[hkP]
          exact Nat.mul_le_mul_right _ (by omega)
        rw[hdepth,native_source_u_bridge.2.2.2.1 d J hJ]
        omega
      refine ⟨T.depth,N,by omega,hdepth',hNr,?_,?_⟩
      · intro x hx;rw[hNg];exact hbound x (hxCross x hx)
      · apply hError (netFun N)
        intro x hx
        rw[hNg,hTarget x hx]
        have he:=herror x (hxCross x hx)
        change |g x-(∑aa:((i:Fin 1)→Fin (levK ell i)),
          (((2:ℝ)^1/∏i:Fin 1,mesh ell i)*arr aa)*∏i:Fin 1,tent ell i (aa i) (x (Eroot.symm (Sum.inl i))))*
          (∏i:Fin 1,max (R (2*levK geo (Fin.castLE hqd i).succ) 0 (x (Fin.castLE hqd i)))
            (R (2*levK geo (Fin.castLE hqd i).succ) 1 (x (Fin.castLE hqd i)))*
            ((R (2*levK geo (Fin.castLE hqd i).succ) 1 (x (Fin.castLE hqd i)))^(al i-1)+
              (-1:ℝ)^(al i+(eta i:ℕ))*(R (2*levK geo (Fin.castLE hqd i).succ) 0 (x (Fin.castLE hqd i)))^(al i-1))/2)*
          (∏i:Fin (d-1),if (nu i:ℕ)=0 then 1-x (Eroot.symm (Sum.inr i)) else x (Eroot.symm (Sum.inr i)))|≤2*A*eps at he
        simp_rw[show ∀i:Fin 1,2*levK geo (Fin.castLE hqd i).succ=2^J from fun i=>native_source_u_bridge.2.1 d J hJ _] at he
        simpa only[thetaTarget,R,al,g,arr,coeff,h,pow_one] using he
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.source_sorted_lambda_component

