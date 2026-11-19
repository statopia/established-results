import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeActualCompat.OperatorBridge

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators Topology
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
set_option autoImplicit false in
theorem intermediate_actual_tensor_as_mixed : ∀ (m J p : ℕ) (lam : passiveLambda m J) (b : passiveCells m J lam) (E : Fin p ≃ passiveDetailSet m J lam),
    ∃(H xc : Fin p → ℝ) (a : Fin m → ℝ),
      (a∈unitCube m) ∧ (∀i,0<H i ∧ H i ≤ 1) ∧
      (∀i,H i/2 ≤ xc i ∧ xc i ≤ 1-H i/2) ∧ (∀i,((2:ℝ)^J)⁻¹ ≤ H i) ∧
      (∀i,H i=Sum.elim (fun _ : Fin 2=>(1:ℝ)) (fun l : Fin J=>((2:ℝ)^(l:ℕ))⁻¹) (lam (E i))) ∧
      (∀F : (Fin m → ℝ) → ℝ,passiveTensorCoefficient m J F (passiveAssemble m J lam b)=
        IntermediateMixed.mixedCenteredDiff
          (fun z=>F (fun j=>(∑i : Fin p,if (E i).val=j then z i else 0)+(if ∃i,(E i).val=j then 0 else a j))) H xc) := by
  /- @proof-region region.native.ActualTensorAsMixed begin -/
  intro m J p lam b E
  let coordinateInsertionLinear {d p : ℕ} (e : Fin p→Fin d) :
      (Fin p→ℝ)→ₗ[ℝ](Fin d→ℝ) := {
    toFun y i:=∑j:Fin p,if e j=i then y j else 0
    map_add' y z:=by
      funext i
      change (∑j:Fin p,if e j=i then y j+z j else 0)=
        (∑j:Fin p,if e j=i then y j else 0)+(∑j:Fin p,if e j=i then z j else 0)
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      split_ifs <;> ring
    map_smul' r y:=by
      funext i
      change (∑j:Fin p,if e j=i then r*y j else 0)=r*(∑j:Fin p,if e j=i then y j else 0)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      split_ifs <;> ring
  }

  let coordinateInsertion {d p : ℕ} (e : Fin p→Fin d) :
      (Fin p→ℝ)→L[ℝ](Fin d→ℝ) := (coordinateInsertionLinear e).toContinuousLinearMap

  let coordinateOffset {d p : ℕ} (e : Fin p→Fin d) (anchor : Fin d→ℝ) : Fin d→ℝ :=
    fun i=>if ∃j,e j=i then 0 else anchor i
  have coordinateInsertion_image : ∀ {d p : ℕ} (e : Fin p→Fin d) (he : Function.Injective e) (y : Fin p→ℝ) (j : Fin p),
      coordinateInsertion e y (e j)=y j := by
    intro d p e he y j
    change (∑k:Fin p,if e k=e j then y k else 0)=y j
    simpa only [he.eq_iff,Finset.mem_univ,if_true] using (Finset.sum_ite_eq' (Finset.univ:Finset (Fin p)) j y)
  have coordinateInsertion_outside : ∀ {d p : ℕ} (e : Fin p→Fin d) (y : Fin p→ℝ) (i : Fin d) (hi : ¬∃j,e j=i),
      coordinateInsertion e y i=0 := by
    intro d p e y i hi
    change (∑j:Fin p,if e j=i then y j else 0)=0
    apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg (fun hh=>hi ⟨j,hh⟩)]
  have hierarchicalNodeNat_le : ∀ (J : ℕ) (u : hierarchicalIndex J) (v : Fin 3),
      hierarchicalNodeNat J u v≤2^J := by
    intro J u v
    cases u with
    | inl e =>
      have he : (e:ℕ)≤1 := by omega
      simpa [hierarchicalNodeNat] using Nat.mul_le_mul_right (2^J) he
    | inr lp =>
      have hv : centeredNumerator v≤2 := by fin_cases v <;> norm_num [centeredNumerator]
      have hl : (lp.1:ℕ)+1≤J := by have := lp.1.isLt;omega
      have hp : (lp.2:ℕ)<2^(lp.1:ℕ) := lp.2.isLt
      have hn : 2*(lp.2:ℕ)+centeredNumerator v≤2^((lp.1:ℕ)+1) := by rw [pow_succ];omega
      calc _ ≤ 2^((lp.1:ℕ)+1)*2^(J-((lp.1:ℕ)+1)) := Nat.mul_le_mul_right _ hn
        _ = 2^J := by rw [←pow_add,Nat.add_sub_of_le hl]
  have hierarchicalNode_real : ∀ (J : ℕ) (lp : Σl:Fin J,Fin (2^(l:ℕ))) (v : Fin 3),
      ((hierarchicalNode J (Sum.inr lp) v:ℕ):ℝ)/((2:ℝ)^J)=
        (((lp.2:ℕ):ℝ)+(centeredNumerator v:ℝ)/2)*((2:ℝ)^(lp.1:ℕ))⁻¹ := by
    intro J lp v
    have hl : (lp.1:ℕ)+1≤J := by have := lp.1.isLt;omega
    have hpow : (2:ℝ)^J=(2:ℝ)^((lp.1:ℕ)+1)*(2:ℝ)^(J-((lp.1:ℕ)+1)) := by
      rw [←pow_add,Nat.add_sub_of_le hl]
    change (((2*(lp.2:ℕ)+centeredNumerator v)*2^(J-((lp.1:ℕ)+1)):ℕ):ℝ)/((2:ℝ)^J)=_
    push_cast
    rw [hpow,pow_succ]
    field_simp
    <;> ring
  have tensor_centered_restrict : ∀ {I D : Type} [Fintype I] [DecidableEq I] (S : Finset I) (w : I→Fin 3→ℝ) (P : (I→Fin 3)→D) (a : D→ℝ) (hw : ∀j∉S,∀v:Fin 3,w j v=if v=0 then 1 else 0),
      (∑nu:I→Fin 3,(∏j,w j (nu j))*a (P nu))=
        ∑nu:S→Fin 3,(∏j:S,w j (nu j))*a (P (extendCentered S nu)) := by
    intro I D _ _ S w P a hw
    classical
    let T : Finset (I→Fin 3) := Finset.univ.filter (fun nu=>∀j∉S,nu j=0)
    have hprod (nu : I→Fin 3) (hnu : ∀j∉S,nu j=0) :
        (∏j:I,w j (nu j))=∏j:S,w j (nu j) := by
      rw [Finset.prod_coe_sort S (fun j=>w j (nu j))]
      symm
      apply Finset.prod_subset (Finset.subset_univ S)
      intro j hj hnot
      rw [hw j hnot,hnu j hnot,if_pos rfl]
    have hfiltered : (∑nu∈T,(∏j,w j (nu j))*a (P nu))=
        ∑nu:I→Fin 3,(∏j,w j (nu j))*a (P nu) := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro nu hnu hnot
      have hn : ¬∀j∉S,nu j=0 := by
        intro hh
        exact hnot (Finset.mem_filter.mpr ⟨hnu,hh⟩)
      obtain ⟨j,hj,hne⟩ : ∃j,j∉S ∧ nu j≠0 := by
        by_contra hh
        apply hn
        intro j hj
        by_contra hne
        exact hh ⟨j,hj,hne⟩
      have hz : (∏j,w j (nu j))=0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hw j hj,if_neg hne])
      rw [hz,zero_mul]
    rw [←hfiltered]
    symm
    apply Finset.sum_bij (fun nu _=>extendCentered S nu)
    · intro nu hnu
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      intro j hj
      exact dif_neg hj
    · intro nu hnu mu hmu heq
      funext j
      have hh := congrFun heq j
      simpa only [extendCentered,dif_pos j.2] using hh
    · intro nu hnu
      refine ⟨fun j:S=>nu j,Finset.mem_univ _,?_⟩
      funext j
      by_cases hj:j∈S
      · simp only [extendCentered,dif_pos hj]
      · simp only [extendCentered,dif_neg hj]
        exact ((Finset.mem_filter.mp hnu).2 j hj).symm
    · intro nu hnu
      have hx : ∀j∉S,extendCentered S nu j=0 := by intro j hj;exact dif_neg hj
      rw [hprod _ hx]
      apply congrArg (fun t:ℝ=>t*a (P (extendCentered S nu)))
      apply Finset.prod_congr rfl
      intro j hj
      simp only [extendCentered,dif_pos j.2]
  have passiveTensorCoefficient_restrict : ∀ (m J : ℕ) (a : (Fin m→ℝ)→ℝ) (lam : passiveLambda m J) (b : passiveCells m J lam),
      passiveTensorCoefficient m J a (passiveAssemble m J lam b)=
        ∑nu:passiveDetailSet m J lam→Fin 3,(∏j:passiveDetailSet m J lam,LipschitzIntermediateRepair.centeredWeight (nu j))*
          a (fun j=>((hierarchicalNode J (passiveAssemble m J lam b j)
            (LipschitzIntermediateRepair.extendCentered (passiveDetailSet m J lam) nu j):ℕ):ℝ)/((2:ℝ)^J)) := by
    intro m J a lam b
    classical
    have hout (t : Fin 2 ⊕ Fin J) (bb : hierarchicalCell J t) (ht : ¬t.isRight) (v : Fin 3) :
        hierarchicalWeight J (hierarchicalAssemble J t bb) v=if v=0 then 1 else 0 := by
      cases t with
      | inl e=>simp only [hierarchicalAssemble,hierarchicalWeight,Fin.ext_iff,Fin.val_zero]
      | inr l=>simp at ht
    have hin (t : Fin 2 ⊕ Fin J) (bb : hierarchicalCell J t) (ht : t.isRight) (v : Fin 3) :
        hierarchicalWeight J (hierarchicalAssemble J t bb) v=LipschitzIntermediateRepair.centeredWeight v := by
      cases t with
      | inl e=>simp at ht
      | inr l=>rfl
    unfold passiveTensorCoefficient
    rw [tensor_centered_restrict (passiveDetailSet m J lam)
      (fun j v=>hierarchicalWeight J (passiveAssemble m J lam b j) v)
      (fun nu:Fin m→Fin 3=>fun j=>((hierarchicalNode J (passiveAssemble m J lam b j) (nu j):ℕ):ℝ)/((2:ℝ)^J)) a
      (by
        intro j hj v
        have hnot : ¬(lam j).isRight := by simpa only [passiveDetailSet,Finset.mem_filter,Finset.mem_univ,true_and] using hj
        exact hout (lam j) (b j) hnot v)]
    apply Finset.sum_congr rfl
    intro nu hnu
    apply congrArg (fun t:ℝ=>t*a (fun j=>((hierarchicalNode J (passiveAssemble m J lam b j)
      (LipschitzIntermediateRepair.extendCentered (passiveDetailSet m J lam) nu j):ℕ):ℝ)/((2:ℝ)^J)))
    apply Finset.prod_congr rfl
    intro j hj
    exact hin (lam j) (b j) (Finset.mem_filter.mp j.2).2 (nu j)
  have dyadic_center_admissible : ∀ (l : ℕ) (b : Fin (2^l)),
      0<((2:ℝ)^l)⁻¹ ∧ ((2:ℝ)^l)⁻¹≤1 ∧
        ((2:ℝ)^l)⁻¹/2≤(((b:ℕ):ℝ)+1/2)*((2:ℝ)^l)⁻¹ ∧
        (((b:ℕ):ℝ)+1/2)*((2:ℝ)^l)⁻¹≤1-((2:ℝ)^l)⁻¹/2 := by
    intro l b
    have hk : (0:ℝ)<(2:ℝ)^l := by positivity
    have hmul : (2:ℝ)^l*((2:ℝ)^l)⁻¹=1 := mul_inv_cancel₀ (ne_of_gt hk)
    have hb : ((b:ℕ):ℝ)+1≤(2:ℝ)^l := by exact_mod_cast b.isLt
    have hb0 : (0:ℝ)≤((b:ℕ):ℝ) := by positivity
    have hK1 : (1:ℝ)≤(2:ℝ)^l := one_le_pow₀ (by norm_num)
    have hHpos : (0:ℝ)<((2:ℝ)^l)⁻¹ := by positivity
    refine ⟨hHpos,?_,?_,?_⟩
    · exact (inv_le_one₀ hk).mpr hK1
    · nlinarith [mul_nonneg hb0 (le_of_lt hHpos)]
    · nlinarith [mul_le_mul_of_nonneg_right hb (le_of_lt hHpos)]
  have hierarchicalNode_shift : ∀ (J : ℕ) (lp : Σl:Fin J,Fin (2^(l:ℕ))) (v : Fin 3),
      ((hierarchicalNode J (Sum.inr lp) v:ℕ):ℝ)/((2:ℝ)^J)=
        (((lp.2:ℕ):ℝ)+1/2)*((2:ℝ)^(lp.1:ℕ))⁻¹+
          (2*LipschitzIntermediateRepair.centeredOffset v-1)*((2:ℝ)^(lp.1:ℕ))⁻¹/2 := by
    intro J lp v
    rw [hierarchicalNode_real]
    have hn : (centeredNumerator v:ℝ)=2*LipschitzIntermediateRepair.centeredOffset v := by
      fin_cases v <;> norm_num [centeredNumerator,LipschitzIntermediateRepair.centeredOffset]
    rw [hn]
    ring
  have intermediate_centered_sum_as_mixed : ∀ (p : ℕ) (g : (Fin p → ℝ) → ℝ) (h x0 : Fin p → ℝ),
      (∑nu : Fin p → Fin 3,(∏i,centeredWeight (nu i))*
        g (fun i=>x0 i+(2*centeredOffset (nu i)-1)*h i/2))=IntermediateMixed.mixedCenteredDiff g h x0 := by
    intro p g h x0
    classical
    let e : Fin 3≃Fin 3 := Equiv.swap 0 1
    have hw (v : Fin 3) : centeredWeight v=IntermediateMixed.holderOmega (e v) := by
      fin_cases v <;> norm_num [centeredWeight,IntermediateMixed.holderOmega,e,Equiv.swap_apply_def]
    have hs (v : Fin 3) : 2*centeredOffset v-1=IntermediateMixed.holderEps (e v) := by
      fin_cases v <;> norm_num [centeredOffset,IntermediateMixed.holderEps,e,Equiv.swap_apply_def]
    unfold IntermediateMixed.mixedCenteredDiff
    apply Fintype.sum_equiv (Equiv.piCongrRight (fun _i : Fin p=>e))
    intro nu
    unfold IntermediateMixed.holderWprod IntermediateMixed.holderXshift
    change (∏i,centeredWeight (nu i))*g (fun i=>x0 i+(2*centeredOffset (nu i)-1)*h i/2)=
      (∏i,IntermediateMixed.holderOmega (e (nu i)))*g (fun i=>x0 i+IntermediateMixed.holderEps (e (nu i))*h i/2)
    simp_rw [hw,hs]
  change ∃(H xc : Fin p → ℝ) (a : Fin m → ℝ),
      (a∈unitCube m) ∧ (∀i,0<H i ∧ H i ≤ 1) ∧
      (∀i,H i/2 ≤ xc i ∧ xc i ≤ 1-H i/2) ∧ (∀i,((2:ℝ)^J)⁻¹ ≤ H i) ∧
      (∀i,H i=Sum.elim (fun _ : Fin 2=>(1:ℝ)) (fun l : Fin J=>((2:ℝ)^(l:ℕ))⁻¹) (lam (E i))) ∧
      (∀F : (Fin m → ℝ) → ℝ,passiveTensorCoefficient m J F (passiveAssemble m J lam b)=
        IntermediateMixed.mixedCenteredDiff
          (fun z=>F (coordinateInsertion (fun i=>(E i).val) z+coordinateOffset (fun i=>(E i).val) a)) H xc)
  classical
  let S := passiveDetailSet m J lam
  have hS (j : S) : (lam j).isRight=true := (Finset.mem_filter.mp j.2).2
  have hAssemble (t : Fin 2 ⊕ Fin J) (bb : hierarchicalCell J t) :
      (hierarchicalAssemble J t bb).isRight=t.isRight := by cases t <;> rfl
  have hU (j : S) : (passiveAssemble m J lam b j).isRight=true := by
    change (hierarchicalAssemble J (lam j) (b j)).isRight=true
    rw [hAssemble]
    exact hS j
  let lp : (j : S) → Σl : Fin J,Fin (2^(l:ℕ)) := fun j=>(passiveAssemble m J lam b j).getRight (hU j)
  have hlp (j : S) : passiveAssemble m J lam b j=Sum.inr (lp j) := (Sum.inr_getRight _ (hU j)).symm
  let H : Fin p → ℝ := fun i=>((2:ℝ)^((lp (E i)).1:ℕ))⁻¹
  let xc : Fin p → ℝ := fun i=>(((lp (E i)).2:ℕ)+1/2)*H i
  let a : Fin m → ℝ := fun j=>((hierarchicalNode J (passiveAssemble m J lam b j) 0:ℕ):ℝ)/((2:ℝ)^J)
  have he : Function.Injective (fun i : Fin p=>(E i).val) := by
    intro i j hij; apply E.injective; exact Subtype.ext hij
  refine ⟨H,xc,a,?_,?_,?_,?_,?_,?_⟩
  · constructor <;> intro j
    · dsimp [a]; positivity
    · dsimp [a]
      apply (div_le_one (by positivity)).mpr
      exact_mod_cast hierarchicalNodeNat_le J (passiveAssemble m J lam b j) 0
  · intro i
    exact ⟨(dyadic_center_admissible _ (lp (E i)).2).1,(dyadic_center_admissible _ (lp (E i)).2).2.1⟩
  · intro i
    exact (dyadic_center_admissible _ (lp (E i)).2).2.2
  · intro i
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    exact pow_le_pow_right₀ (by norm_num) (lp (E i)).1.isLt.le
  · intro i
    have hlevel (t : Fin 2 ⊕ Fin J) (bb : hierarchicalCell J t) :
        Sum.map id Sigma.fst (hierarchicalAssemble J t bb)=t := by cases t <;> rfl
    have hl := congrArg (Sum.map id Sigma.fst) (hlp (E i))
    change Sum.map id Sigma.fst (hierarchicalAssemble J (lam (E i)) (b (E i)))=Sum.inr (lp (E i)).1 at hl
    rw [hlevel] at hl
    rw [hl]
    rfl
  · intro F
    rw [passiveTensorCoefficient_restrict]
    let Q := Equiv.piCongrLeft (fun _ : S=>Fin 3) E
    have heq : (∑nu : S → Fin 3,(∏j : S,centeredWeight (nu j))*
        F (fun j=>((hierarchicalNode J (passiveAssemble m J lam b j) (extendCentered S nu j):ℕ):ℝ)/((2:ℝ)^J))) =
        ∑nu : Fin p → Fin 3,(∏i,centeredWeight (nu i))*
          F (coordinateInsertion (fun i=>(E i).val) (fun i=>xc i+(2*centeredOffset (nu i)-1)*H i/2)+
            coordinateOffset (fun i=>(E i).val) a) := by
      symm
      apply Fintype.sum_equiv Q
      intro nu
      have hw : (∏i : Fin p,centeredWeight (nu i))=(∏j : S,centeredWeight (Q nu j)) := by
        apply Fintype.prod_equiv E
        intro i
        exact congrArg centeredWeight (Equiv.piCongrLeft_apply_apply (fun _ : S=>Fin 3) E nu i).symm
      rw [hw]
      apply congrArg₂ (· * ·) rfl
      apply congrArg F
      funext j
      by_cases hj : j∈S
      · let jj : S := ⟨j,hj⟩
        let i : Fin p := E.symm jj
        have heij : (E i).val=j := congrArg Subtype.val (E.apply_symm_apply jj)
        rw [←heij,Pi.add_apply,coordinateInsertion_image _ he]
        simp only [coordinateOffset,if_pos (show ∃k,(E k).val=(E i).val from ⟨i,rfl⟩),add_zero]
        have hl := hlp (E i)
        rw [hl]
        have hnu : extendCentered S (Q nu) (E i).val=nu i := by
          unfold extendCentered
          rw [dif_pos (E i).2]
          exact Equiv.piCongrLeft_apply_apply (fun _ : S=>Fin 3) E nu i
        rw [hnu,hierarchicalNode_shift]
      · have hout : ¬∃i : Fin p,(E i).val=j := by rintro ⟨i,hi⟩; exact hj (hi ▸ (E i).2)
        simp only [Pi.add_apply,coordinateInsertion_outside _ _ j hout,coordinateOffset,if_neg hout,zero_add]
        simp only [extendCentered,dif_neg hj]
        rfl
    rw [heq]
    exact intermediate_centered_sum_as_mixed p (fun z=>F (coordinateInsertion (fun i=>(E i).val) z+coordinateOffset (fun i=>(E i).val) a)) H xc
  /- @proof-region region.native.ActualTensorAsMixed end -/
end
end Statlib.Imported
#print axioms Statlib.Imported.intermediate_actual_tensor_as_mixed

