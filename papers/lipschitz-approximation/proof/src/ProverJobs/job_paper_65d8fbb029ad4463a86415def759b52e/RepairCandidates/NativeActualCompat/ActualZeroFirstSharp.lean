import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeActualCompat.OperatorBridge
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeActualCompat.FirstLowSmoothness
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeActualCompat.ZeroPassiveFirstSharp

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
theorem intermediate_actual_zero_first_gain_sharp : ∀ (d J : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : 3/2<s) (f : (Fin d → ℝ) → ℝ) (hf : f∈HolderClass d s 1) (lam : passiveLambda (d-1) J) (hS : passiveDetailSet (d-1) J lam=∅) (k : Fin 1 → Fin (2^J)) (b : passiveCells (d-1) J lam),
    (((2:ℝ)^J)⁻¹)^(-(1/2:ℝ))*
      |intermediateTensorCoefficient d 1 J hd (fun i=>([⟨0,by omega⟩] : List (Fin d)).count i)
        f (fun _=>1) lam k b| ≤ 1 := by
  /- @proof-region region.native.ActualZeroFirstSharp begin -/
  intro d J hd s hs f hf lam hS k b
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
  have intermediate_coefA_one : ∀ {d : ℕ} (h : ℝ) (g : (Fin d → ℝ) → ℝ) (k : Fin 1 → ℕ) (z : Fin (d-1) → ℝ),
      coefA 1 h g (fun _=>1) (fun _=>1) k z=
        g (splitPt 1 h k (fun _=>0) z)-g (splitPt 1 h k (fun _=>1) z) := by
    intro d h g k z
    classical
    have hsum (F : (Fin 1 → Fin 2) → ℝ) : ∑ν,F ν=F (fun _=>0)+F (fun _=>1) := by
      rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) F (fun b=>F (fun _=>b)) (by intro ν; congr; funext i; exact congrArg ν (Subsingleton.elim i default))]
      exact Fin.sum_univ_two _
    unfold coefA
    rw [hsum]
    simp only [Fin.sum_univ_one,one_mul,Fin.val_zero,Fin.val_one,mul_zero,pow_zero,mul_one]
    rw [pow_mul]
    norm_num
    ring
  have intermediate_splitPt_one_add : ∀ (d : ℕ) (hd : 1 ≤ d) (h : ℝ) (k : Fin 1 → ℕ) (z : Fin (d-1) → ℝ),
      splitPt 1 h k (fun _=>1) z=splitPt 1 h k (fun _=>0) z+h•dirVec ⟨0,by omega⟩ := by
    intro d hd h k z
    funext i
    by_cases hi : (i:ℕ)<1
    · have hie : i=⟨0,by omega⟩ := by apply Fin.ext; change (i:ℕ)=0; omega
      simp only [splitPt,dif_pos hi,Pi.add_apply,Pi.smul_apply,smul_eq_mul,dirVec,if_pos hie]
      push_cast
      ring
    · have hie : i≠⟨0,by omega⟩ := by intro he; have hh:=congrArg Fin.val he; change (i:ℕ)=0 at hh; omega
      simp [splitPt,hi,dirVec,hie]
  classical
  let j : Fin d := ⟨0,by omega⟩
  let α : Fin d → ℕ := fun i=>([j] : List (Fin d)).count i
  let h := ((2:ℝ)^J)⁻¹
  let a : Fin (d-1) → ℝ := fun i=>((hierarchicalNode J (passiveAssemble (d-1) J lam b i) 0:ℕ):ℝ)/((2:ℝ)^J)
  have ha : a∈unitCube (d-1) := by
    constructor <;> intro i
    · dsimp [a]; positivity
    · dsimp [a]
      apply (div_le_one (by positivity)).mpr
      exact_mod_cast hierarchicalNodeNat_le J (passiveAssemble (d-1) J lam b i) 0
  have hfact : midxFact α=1 := by
    apply Finset.prod_eq_one
    intro i hi
    by_cases hij : i=j
    · simp [α,List.count_cons,hij]
    · simp [α,List.count_cons,hij,Ne.symm hij]
  have htensor : intermediateTensorCoefficient d 1 J hd α f (fun _=>1) lam k b=
      coefA 1 h (fun w=>partialDeriv f α w/(midxFact α:ℝ)) (fun _=>1) (fun _=>1) (fun i=>(k i:ℕ)) a := by
    unfold intermediateTensorCoefficient
    simp only [intermediate_sourcePartial_eq]
    rw [passiveTensorCoefficient_restrict,hS]
    simp only [LipschitzIntermediateRepair.extendCentered,dif_neg,Finset.univ_eq_empty,Finset.prod_empty,one_mul]
    simp [a,h,α,j,List.count_cons,midxFact,Nat.cast_prod]
  have hh : 0<h ∧ h ≤ 1 := ⟨by dsimp [h];positivity,(inv_le_one₀ (by positivity)).mpr (one_le_pow₀ (by norm_num))⟩
  have hmc : Set.MapsTo (fun t : ℝ=>splitPt 1 h (fun i=>(k i:ℕ)) (fun _=>0) a+t•(h•dirVec j))
      (Set.Icc (0:ℝ) 1) (unitCube d) := by
    intro t ht
    have hka : h*((k 0:ℕ)+1) ≤ 1 := by
      have hb : ((k 0:ℕ):ℝ)+1 ≤ (2:ℝ)^J := by exact_mod_cast (k 0).isLt
      calc _ ≤ h*((2:ℝ)^J) := mul_le_mul_of_nonneg_left hb hh.1.le
        _ = 1 := inv_mul_cancel₀ (by positivity)
    constructor <;> intro i <;> by_cases hi : (i:ℕ)<1
    · have hie : i=j := by apply Fin.ext;change (i:ℕ)=0;omega
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,splitPt,dif_pos hi,dirVec,if_pos hie]
      have hki : (⟨i,hi⟩ : Fin 1)=0 := Subsingleton.elim _ _
      rw [hki]
      simp only [Nat.cast_zero,add_zero,mul_one,Pi.zero_apply]
      change (0:ℝ) ≤ h*((k 0:ℕ):ℝ)+t*h
      exact add_nonneg (mul_nonneg hh.1.le (by positivity)) (mul_nonneg ht.1 hh.1.le)
    · have hie : i≠j := by intro he;have hh:=congrArg Fin.val he;change (i:ℕ)=0 at hh;omega
      simpa [splitPt,hi,dirVec,hie] using ha.1 ⟨(i:ℕ)-1,by omega⟩
    · have hie : i=j := by apply Fin.ext;change (i:ℕ)=0;omega
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,splitPt,dif_pos hi,dirVec,if_pos hie]
      have hki : (⟨i,hi⟩ : Fin 1)=0 := Subsingleton.elim _ _
      rw [hki]
      simp only [Nat.cast_zero,add_zero,mul_one,Pi.one_apply]
      change h*((k 0:ℕ):ℝ)+t*h ≤ (1:ℝ)
      nlinarith [mul_le_mul_of_nonneg_right ht.2 hh.1.le]
    · have hie : i≠j := by intro he;have hh:=congrArg Fin.val he;change (i:ℕ)=0 at hh;omega
      simpa [splitPt,hi,dirVec,hie] using ha.2 ⟨(i:ℕ)-1,by omega⟩
  change h^(-(1/2:ℝ))*|intermediateTensorCoefficient d 1 J hd α f (fun _=>1) lam k b| ≤ _
  rw [htensor,intermediate_coefA_one,intermediate_splitPt_one_add d hd,hfact]
  simp only [Nat.cast_one,div_one]
  by_cases hs2 : s ≤ 2
  · have hx := hmc (show (0:ℝ)∈Set.Icc 0 1 by norm_num)
    have hy := hmc (show (1:ℝ)∈Set.Icc 0 1 by norm_num)
    simp only [zero_smul,add_zero] at hx
    simp only [one_smul] at hy
    exact intermediate_first_holder_low_smoothness s hs hs2 f hf j _ h hh hx hy
  · exact intermediate_zero_passive_first_gain_sharp d s (lt_of_not_ge hs2) f hf j _ h hh hmc
  /- @proof-region region.native.ActualZeroFirstSharp end -/
end
end Statlib.Imported
#print axioms Statlib.Imported.intermediate_actual_zero_first_gain_sharp

