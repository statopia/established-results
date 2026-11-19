import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeActualCompat.SharpFirstGain

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators Topology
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
theorem intermediate_coefA_passive_first_gain_sharp : ∀ (d p : ℕ) (hp : 1 ≤ p) (hd : 1 ≤ d) (hpd : p+1 ≤ d) (s θ : ℝ) (hs : 2<s) (hθ : 1/2 ≤ θ ∧ θ ≤ 2) (hmargin : (p:ℝ)*θ-1/2<s-2) (f : (Fin d → ℝ) → ℝ) (hf : f∈HolderClass d s 1) (e : Fin p → Fin (d-1)) (he : Function.Injective e) (a : Fin (d-1) → ℝ) (ha : a∈unitCube (d-1)) (h : ℝ) (hh : 0<h ∧ h ≤ 1) (k : Fin 1 → ℕ) (hactive : ∀ν : Fin 1 → Fin 2,∀i,0 ≤ h*((k i:ℝ)+(ν i:ℕ)) ∧ h*((k i:ℝ)+(ν i:ℕ)) ≤ 1) (H x0 : Fin p → ℝ) (hH : ∀i,0<H i ∧ H i ≤ 1) (hx0 : ∀i,H i/2 ≤ x0 i ∧ x0 i ≤ 1-H i/2) (hhH : ∀i,h ≤ H i),
    h^(-(1/2:ℝ))*|IntermediateMixed.mixedCenteredDiff
      (fun z=>coefA 1 h (fun w=>partialDeriv f (fun i=>([⟨0,by omega⟩] : List (Fin d)).count i) w/
        (midxFact (fun i=>([⟨0,by omega⟩] : List (Fin d)).count i):ℝ))
        (fun _=>1) (fun _=>1) k (fun i=>(∑j : Fin p,if e j=i then z j else 0)+(if ∃j,e j=i then 0 else a i))) H x0| ≤
      ((2:ℝ)^d/2)*∏i : Fin p,(H i)^θ := by
  /- @proof-region region.native.CoefAFirstSharp begin -/
  intro d p hp hd hpd s θ hs hθ hmargin f hf e he a ha h hh k hactive H x0 hH hx0 hhH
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
  have coordinateInsertion_basis : ∀ {d p : ℕ} (e : Fin p→Fin d) (j : Fin p),
      coordinateInsertion e (dirVec j)=dirVec (e j) := by
    intro d p e j
    funext i
    change (∑k:Fin p,if e k=i then dirVec j k else 0)=dirVec (e j) i
    rw [Finset.sum_eq_single j]
    · simp [dirVec,eq_comm]
    · intro k hk hne
      simp [dirVec,hne]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  have coordinateInsertion_mapsTo : ∀ {d p : ℕ} (e : Fin p→Fin d) (he : Function.Injective e) (anchor : Fin d→ℝ) (ha : anchor∈unitCube d),
      Set.MapsTo (fun y=>coordinateInsertion e y+coordinateOffset e anchor) (unitCube p) (unitCube d) := by
    intro d p e he anchor ha
    intro y hy
    have hcoord (i : Fin d) :
        0≤(coordinateInsertion e y+coordinateOffset e anchor) i ∧
        (coordinateInsertion e y+coordinateOffset e anchor) i≤1 := by
      by_cases hi:∃j,e j=i
      · obtain ⟨j,rfl⟩ := hi
        simp only [Pi.add_apply,coordinateOffset,if_pos (show ∃k,e k=e j from ⟨j,rfl⟩),add_zero,
          coordinateInsertion_image e he]
        exact ⟨hy.1 j,hy.2 j⟩
      · simp only [Pi.add_apply,coordinateOffset,if_neg hi,coordinateInsertion_outside e y i hi,zero_add]
        exact ⟨ha.1 i,ha.2 i⟩
    exact ⟨fun i=>(hcoord i).1,fun i=>(hcoord i).2⟩
  have coordinateInsertion_l2norm : ∀ {d p : ℕ} (e : Fin p→Fin d) (he : Function.Injective e) (y : Fin p→ℝ),
      l2norm (coordinateInsertion e y)=l2norm y := by
    intro d p e he y
    have hcoord (i : Fin d) : (coordinateInsertion e y i)^2=∑j:Fin p,if e j=i then (y j)^2 else 0 := by
      by_cases hi:∃j,e j=i
      · obtain ⟨j,rfl⟩ := hi
        rw [coordinateInsertion_image e he]
        symm
        simpa only [he.eq_iff,Finset.mem_univ,if_true] using (Finset.sum_ite_eq' (Finset.univ:Finset (Fin p)) j (fun j=>(y j)^2))
      · rw [coordinateInsertion_outside e y i hi]
        simp only [zero_pow (by decide:2≠0)]
        symm
        apply Finset.sum_eq_zero
        intro j hj
        exact if_neg (fun hh=>hi ⟨j,hh⟩)
    unfold l2norm
    congr 1
    simp_rw [hcoord]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    simp
  have coordinateInsertion_l2distance : ∀ {d p : ℕ} (e : Fin p→Fin d) (he : Function.Injective e) (c : Fin d→ℝ) (x y : Fin p→ℝ),
      l2norm ((coordinateInsertion e x+c)-(coordinateInsertion e y+c))=l2norm (x-y) := by
    intro d p e he c x y
    have hh : (coordinateInsertion e x+c)-(coordinateInsertion e y+c)=coordinateInsertion e (x-y) := by
      rw [map_sub]
      abel
    rw [hh,coordinateInsertion_l2norm e he]
  have intermediate_split_passive_affine : ∀ (d q p : ℕ) (hqd : q ≤ d) (e : Fin p → Fin (d-q)) (he : Function.Injective e) (a : Fin (d-q) → ℝ) (h : ℝ),
      ∃(L : (Fin p → ℝ) →L[ℝ] (Fin d → ℝ)),∀k ν : Fin q → ℕ,∃(c : Fin d → ℝ),
        (∀j,L (dirVec j)=dirVec ⟨q+(e j:ℕ),by have:= (e j).isLt; omega⟩) ∧
        (∀z,splitPt q h k ν (coordinateInsertion e z+coordinateOffset e a)=L z+c) ∧
        (∀x y,l2norm ((L x+c)-(L y+c))=l2norm (x-y)) ∧
        ((a∈unitCube (d-q)) → (∀i : Fin q,0 ≤ h*((k i:ℝ)+(ν i:ℝ)) ∧ h*((k i:ℝ)+(ν i:ℝ)) ≤ 1) →
          Set.MapsTo (fun z=>L z+c) (unitCube p) (unitCube d)) := by
    intro d q p hqd e he a h
    let E : Fin p → Fin d := fun j=>⟨q+(e j:ℕ),by have:= (e j).isLt; omega⟩
    have hE : Function.Injective E := by
      intro i j hij
      apply he
      apply Fin.ext
      have hh := congrArg Fin.val hij
      dsimp [E] at hh
      omega
    refine ⟨coordinateInsertion E,?_⟩
    intro k ν
    let A : Fin d → ℝ := splitPt q h k ν a
    refine ⟨coordinateOffset E A,coordinateInsertion_basis E,?_,coordinateInsertion_l2distance E hE _,?_⟩
    · intro z
      funext i
      by_cases hi : (i:ℕ)<q
      · have hout : ¬∃j,E j=i := by
          rintro ⟨j,hj⟩
          have hj' := congrArg Fin.val hj
          dsimp [E] at hj'
          omega
        simp only [splitPt,dif_pos hi,Pi.add_apply,coordinateInsertion_outside E z i hout,
          coordinateOffset,if_neg hout,zero_add,A]
      · let ii : Fin (d-q) := ⟨(i:ℕ)-q,by omega⟩
        by_cases him : ∃j,e j=ii
        · obtain ⟨j,hj⟩ := him
          have hEi : E j=i := by apply Fin.ext; dsimp [E]; have hh:=congrArg Fin.val hj; dsimp [ii] at hh; omega
          rw [←hEi]
          have hnot : ¬(E j:ℕ)<q := by dsimp [E]; omega
          simp only [splitPt,dif_neg hnot,Pi.add_apply,coordinateInsertion_image E hE,coordinateOffset,
            if_pos (show ∃k,E k=E j from ⟨j,rfl⟩),add_zero]
          have heq : (⟨(E j:ℕ)-q,by omega⟩ : Fin (d-q))=e j := by apply Fin.ext; dsimp [E]; omega
          rw [heq,coordinateInsertion_image e he]
          simp only [coordinateOffset,if_pos (show ∃k,e k=e j from ⟨j,rfl⟩),add_zero]
        · have hout : ¬∃j,E j=i := by
            rintro ⟨j,hj⟩
            apply him
            refine ⟨j,?_⟩
            apply Fin.ext
            have hh:=congrArg Fin.val hj
            dsimp [E,ii] at *
            omega
          simp only [splitPt,dif_neg hi,Pi.add_apply,coordinateInsertion_outside E z i hout,
            coordinateOffset,if_neg hout,zero_add,A]
          change coordinateInsertion e z ii+(if ∃j,e j=ii then 0 else a ii)=a ii
          rw [coordinateInsertion_outside e z ii him,if_neg him,zero_add]
    · intro ha hactive
      apply coordinateInsertion_mapsTo E hE A
      constructor <;> intro i <;> dsimp [A,splitPt] <;> split_ifs with hi
      · exact (hactive ⟨i,hi⟩).1
      · exact ha.1 _
      · exact (hactive ⟨i,hi⟩).2
      · exact ha.2 _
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
  change h^(-(1/2:ℝ))*|IntermediateMixed.mixedCenteredDiff
      (fun z=>coefA 1 h (fun w=>partialDeriv f (fun i=>([⟨0,by omega⟩] : List (Fin d)).count i) w/
        (midxFact (fun i=>([⟨0,by omega⟩] : List (Fin d)).count i):ℝ))
        (fun _=>1) (fun _=>1) k (coordinateInsertion e z+coordinateOffset e a)) H x0| ≤
      ((2:ℝ)^d/2)*∏i : Fin p,(H i)^θ
  classical
  let j : Fin d := ⟨0,by omega⟩
  let α : Fin d → ℕ := fun i=>([j] : List (Fin d)).count i
  have hfact : midxFact α=1 := by
    apply Finset.prod_eq_one
    intro i hi
    by_cases hij : i=j
    · simp [α,List.count_cons,hij]
    · simp [α,List.count_cons,hij,Ne.symm hij]
  obtain ⟨L,hL⟩ := intermediate_split_passive_affine d 1 p hd e he a h
  obtain ⟨c,hbasis,heq,hcontract,hmaps⟩ := hL k (fun _=>0)
  have hmaps0 : Set.MapsTo (fun z=>L z+c) (unitCube p) (unitCube d) := hmaps ha (hactive (fun _=>0))
  have hmaps1 : Set.MapsTo (fun z=>L z+c+h•dirVec j) (unitCube p) (unitCube d) := by
    intro z hz
    have hh1 := (Classical.choose_spec (hL k (fun _=>1))).2.2.2 ha (hactive (fun _=>1)) hz
    dsimp only at hh1
    rw [←(Classical.choose_spec (hL k (fun _=>1))).2.1 z] at hh1
    rw [intermediate_splitPt_one_add d hd,heq z] at hh1
    exact hh1
  have hmc : ∀t∈Set.Icc (0:ℝ) 1,Set.MapsTo (fun z=>L z+(c+t•(h•dirVec j))) (unitCube p) (unitCube d) := by
    intro t ht z hz
    have hc : Convex ℝ (unitCube d) := convex_Icc _ _
    have hm := hc (hmaps0 hz) (hmaps1 hz) (show 0 ≤ 1-t by linarith [ht.2]) ht.1 (by ring : 1-t+t=1)
    convert hm using 1 <;> module
  have hfn : (fun z=>coefA 1 h (fun w=>partialDeriv f α w/(midxFact α:ℝ))
      (fun _=>1) (fun _=>1) k (coordinateInsertion e z+coordinateOffset e a)) =
      (fun z=>partialDeriv f α (L z+c)-partialDeriv f α (L z+c+h•dirVec j)) := by
    funext z
    rw [intermediate_coefA_one,intermediate_splitPt_one_add d hd,heq z,hfact]
    simp [j]
  change h^(-(1/2:ℝ))*|IntermediateMixed.mixedCenteredDiff
    (fun z=>coefA 1 h (fun w=>partialDeriv f α w/(midxFact α:ℝ)) (fun _=>1) (fun _=>1) k
      (coordinateInsertion e z+coordinateOffset e a)) H x0| ≤ _
  rw [hfn]
  exact intermediate_source_first_coefficient_gain_sharp d p hp hpd s θ hs hθ hmargin f hf j
    (fun i=>⟨1+(e i:ℕ),by have:= (e i).isLt;omega⟩) L c hbasis h hh hmc
    (fun x y=>by simpa only [add_sub_add_right_eq_sub] using (hcontract x y).le) H x0 hH hx0 hhH
  /- @proof-region region.native.CoefAFirstSharp end -/
end
end Statlib.Imported
#print axioms Statlib.Imported.intermediate_coefA_passive_first_gain_sharp

