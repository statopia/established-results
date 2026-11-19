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
set_option maxRecDepth 10000
set_option autoImplicit false in
theorem source_scanner_index_bundle : ∀ (q m J : ℕ) (lam : passiveLambda m J),
    ∃ (n : ℕ) (e : (Fin q ⊕ passiveDetailSet m J lam)≃Fin n)
      (ell : Fin n→ℕ) (idx : Fin n↪Fin (q+m))
      (E : ((Fin q→Fin (2^J)) × passiveCells m J lam)≃((i : Fin n)→Fin (2^(ell i)))),
      n=q+(passiveDetailSet m J lam).card ∧ n ≤ q+m ∧
      (∀a : Fin q,(e (Sum.inl a)).val=a.val) ∧
      (∀i,ell i=match e.symm i with
        | Sum.inl _=>J
        | Sum.inr j=>match lam j with | Sum.inl _=>0 | Sum.inr l=>l.val) ∧
      (∀i,ell i ≤ J) ∧
      (∀i,idx i=finSumFinEquiv (match e.symm i with | Sum.inl a=>Sum.inl a | Sum.inr j=>Sum.inr j.val)) ∧
      (∀F : ℕ→ℝ,(∏i : Fin n,F (ell i))=F J^q*
        ∏j : passiveDetailSet m J lam,F (match lam j with | Sum.inl _=>0 | Sum.inr l=>l.val)) ∧
      (∏i : Fin n,2^(ell i))=2^(J*q)*Fintype.card (passiveCells m J lam) ∧
      (∀(C : (Fin q→Fin (2^J))→passiveCells m J lam→ℝ) (xa : Fin q→ℝ) (z : Fin m→ℝ),
        (∑k : Fin q→Fin (2^J),∑b : passiveCells m J lam,C k b*
          (∏i : Fin q,(2:ℝ)^(J+1)*vTentLvl J (k i).val (xa i))*passiveDetailProduct m J lam b z)=
        ∑a : (i : Fin n)→Fin (2^(ell i)),C (E.symm a).1 (E.symm a).2*
          (∏i : Fin n,(2:ℝ)^(ell i+1)*vTentLvl (ell i) (a i).val (Fin.append xa z (idx i)))) := by
  /- @proof-region region.native.SourceIndexBundle begin -/
  classical
  intro q m J lam
  let S := passiveDetailSet m J lam
  let lev : Fin 2 ⊕ Fin J→ℕ := fun t=>match t with | Sum.inl _=>0 | Sum.inr l=>l.val
  let T := Fin q ⊕ S
  let n := q+S.card
  let e : T≃Fin n := (Equiv.sumCongr (Equiv.refl (Fin q)) (Fintype.equivFinOfCardEq (show Fintype.card S=S.card by simp))).trans finSumFinEquiv
  let al : T→ℕ := fun u=>match u with | Sum.inl _=>J | Sum.inr j=>lev (lam j)
  let ell : Fin n→ℕ := fun i=>al (e.symm i)
  letI hn : ∀j : Fin m,Nonempty (hierarchicalCell J (lam j)) := fun j=>by
    cases ht : lam j with
    | inl a=>exact ⟨⟨0,by simp [hierarchicalCell,ht]⟩⟩
    | inr l=>exact ⟨⟨0,by simpa only [hierarchicalCell,ht] using (pow_pos (by norm_num : (0:ℕ)<2) l.val)⟩⟩
  have hsub (j : Fin m) (hj : j∉S) : Subsingleton (hierarchicalCell J (lam j)) := by
    have hh : ¬(lam j).isRight := by simpa only [S,passiveDetailSet,Finset.mem_filter,Finset.mem_univ,true_and] using hj
    cases ht : lam j with
    | inl a=>simp only [hierarchicalCell,ht];infer_instance
    | inr l=>simp [ht] at hh
  let R : passiveCells m J lam≃((j : S)→hierarchicalCell J (lam j)) :=
    {toFun:=fun b j=>b j,
      invFun:=fun b j=>if hj:j∈S then b ⟨j,hj⟩ else Classical.choice (hn j),
      left_inv:=by
        intro b
        funext j
        dsimp only
        by_cases hj:j∈S
        · exact dif_pos hj
        · rw [dif_neg hj];exact (hsub j hj).allEq _ _,
      right_inv:=by intro b;funext j;exact dif_pos j.property}
  let pc (t : Fin 2 ⊕ Fin J) : hierarchicalCell J t≃Fin (2^(lev t)) := by
    cases t <;> exact Equiv.refl _
  let ce (u : T) : Sum.elim (fun _ : Fin q=>Fin (2^J)) (fun j : S=>hierarchicalCell J (lam j)) u≃Fin (2^(al u)) := by
    cases u with
    | inl a=>exact Equiv.refl _
    | inr j=>exact pc (lam j)
  let E : ((Fin q→Fin (2^J)) × passiveCells m J lam)≃((i : Fin n)→Fin (2^(ell i))) :=
    (((Equiv.prodCongr (Equiv.refl _) R).trans
      (Equiv.prodPiEquivSumPi (fun _ : Fin q=>Fin (2^J)) (fun j : S=>hierarchicalCell J (lam j)))).trans
      (Equiv.piCongrRight ce)).trans
      (Equiv.piCongrLeft' (fun u : T=>Fin (2^(al u))) e)
  let idx : Fin n↪Fin (q+m) :=
    {toFun:=fun i=>finSumFinEquiv (match e.symm i with | Sum.inl a=>Sum.inl a | Sum.inr j=>Sum.inr j.val),
      inj':=by
        intro i j hij
        apply e.symm.injective
        have h:=finSumFinEquiv.injective hij
        cases hi:e.symm i with
        | inl a=>
          cases hj:e.symm j with
          | inl b=>exact congrArg Sum.inl (by simpa only [hi,hj,Sum.inl.injEq] using h)
          | inr b=>simp only [hi,hj,Sum.inl_ne_inr] at h
        | inr a=>
          cases hj:e.symm j with
          | inl b=>simp only [hi,hj,Sum.inr_ne_inl] at h
          | inr b=>
            have hab : a.val=b.val := by simpa only [hi,hj,Sum.inr.injEq] using h
            exact congrArg Sum.inr (Subtype.ext hab)}
  have hcard : n=q+S.card := rfl
  have hdim : n ≤ q+m := by
    have hS : S.card ≤ m := by simpa using S.card_le_univ
    omega
  have hel (i : Fin n) : ell i ≤ J := by
    dsimp [ell,al]
    cases hu:e.symm i with
    | inl a=>exact le_rfl
    | inr j=>
      dsimp only [lev]
      cases ht : lam j with
      | inl a=>simp
      | inr l=>exact Nat.le_of_lt l.isLt
  have hlevels (F : ℕ→ℝ) : (∏i : Fin n,F (ell i))=F J^q*∏j : S,F (lev (lam j)) := by
    rw [←e.prod_comp (fun i=>F (ell i))]
    simp only [ell,Equiv.symm_apply_apply]
    rw [Fintype.prod_sum_type]
    simp only [al,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hcount : (∏i : Fin n,2^(ell i))=2^(J*q)*Fintype.card (passiveCells m J lam) := by
    have hh := (Fintype.card_congr E).symm
    simpa only [Fintype.card_pi,Fintype.card_fin,Fintype.card_prod,Fintype.card_fun,
      Finset.prod_const,Finset.card_univ,←pow_mul] using hh
  let tent (l : ℕ) (a : Fin (2^l)) (y : ℝ) : ℝ := (2:ℝ)^(l+1)*vTentLvl l a.val y
  have hpass (b : passiveCells m J lam) (z : Fin m→ℝ) :
      passiveDetailProduct m J lam b z=∏j : S,tent (lev (lam j)) (pc (lam j) (b j)) (z j) := by
    have ho (t : Fin 2 ⊕ Fin J) (bb : hierarchicalCell J t) (ht : ¬t.isRight) (y : ℝ) :
        hierarchicalDetailBasis J t bb y=1 := by
      cases t with | inl e=>rfl | inr l=>simp at ht
    have hi (t : Fin 2 ⊕ Fin J) (bb : hierarchicalCell J t) (ht : t.isRight) (y : ℝ) :
        hierarchicalDetailBasis J t bb y=tent (lev t) (pc t bb) y := by
      cases t with | inl e=>simp at ht | inr l=>rfl
    unfold passiveDetailProduct
    have hp : (∏j : Fin m,hierarchicalDetailBasis J (lam j) (b j) (z j))=
        ∏j : S,hierarchicalDetailBasis J (lam j) (b j) (z j) := by
      rw [Finset.prod_coe_sort S (fun j=>hierarchicalDetailBasis J (lam j) (b j) (z j))]
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro j hj hnot
      apply ho _ _ _ _
      simpa only [S,passiveDetailSet,Finset.mem_filter,Finset.mem_univ,true_and] using hnot
    rw [hp]
    apply Finset.prod_congr rfl
    intro j hj
    exact hi (lam j) (b j) (Finset.mem_filter.mp j.property).2 (z j)
  refine ⟨n,e,ell,idx,E,hcard,hdim,(fun a=>by rfl),(fun i=>by cases he:e.symm i <;> simp [ell,al,lev,he]),hel,(fun i=>by cases he:e.symm i <;> simp [idx,he]),hlevels,hcount,?_⟩
  intro C xa z
  rw [←Fintype.sum_prod_type (fun kb : ((Fin q→Fin (2^J)) × passiveCells m J lam)=>
    C kb.1 kb.2*(∏i : Fin q,tent J (kb.1 i) (xa i))*passiveDetailProduct m J lam kb.2 z)]
  apply Fintype.sum_equiv E
  intro kb
  rw [Equiv.symm_apply_apply,hpass,mul_assoc]
  congr 1
  let ax : T→ℝ := fun u=>match u with | Sum.inl i=>xa i | Sum.inr j=>z j
  let aSum : (u : T)→Fin (2^(al u)) := fun u=>match u with
    | Sum.inl i=>kb.1 i
    | Sum.inr j=>pc (lam j) (kb.2 j)
  have ha (i : Fin n) : E kb i=aSum (e.symm i) := by
    dsimp only [E]
    change ce (e.symm i) ((Equiv.prodPiEquivSumPi (fun _ : Fin q=>Fin (2^J))
      (fun j : S=>hierarchicalCell J (lam j))) (kb.1,R kb.2) (e.symm i))=_
    cases he:e.symm i <;> rfl
  have hx (i : Fin n) : Fin.append xa z (idx i)=ax (e.symm i) := by
    dsimp only [idx,ax]
    cases he:e.symm i <;> simp [he]
  change (∏i : Fin q,tent J (kb.1 i) (xa i))*(∏j : S,tent (lev (lam j)) (pc (lam j) (kb.2 j)) (z j))=
    ∏i : Fin n,tent (ell i) (E kb i) (Fin.append xa z (idx i))
  simp_rw [ha,hx]
  have hprod := Fintype.prod_equiv e
    (fun u : T=>tent (al u) (aSum u) (ax u))
    (fun i : Fin n=>tent (ell i) (aSum (e.symm i)) (ax (e.symm i)))
    (fun u=>by
      change tent (al u) (aSum u) (ax u)=tent (al (e.symm (e u))) (aSum (e.symm (e u))) (ax (e.symm (e u)))
      exact (congrArg (fun v=>tent (al v) (aSum v) (ax v)) (e.symm_apply_apply u)).symm)
  rw [←hprod,Fintype.prod_sum_type]
  /- @proof-region region.native.SourceIndexBundle end -/
#print axioms source_scanner_index_bundle
end
end Statlib.Imported

