import Lean
import Mathlib

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
noncomputable section

def productFactors {D : Type*} (n q d : ℕ) (al : Fin q→ℕ)
    (X : D→ℝ) (Y : Fin (n-1)→D→ℝ) (R H : Fin q→D→ℝ) (E : Fin (d-n)→D→ℝ) : List (D→ℝ) :=
  [X] ++ List.ofFn Y ++ List.ofFn R ++
    (List.ofFn (fun i : Fin q => List.replicate (al i-1) (H i))).flatten ++ List.ofFn E

theorem productFactors_length {D : Type*} (n q d r : ℕ) (hn : 1≤n) (hnd : n≤d)
    (al : Fin q→ℕ) (hal : ∀i, 1≤al i) (hr : ∑i,al i=r)
    (X : D→ℝ) (Y : Fin (n-1)→D→ℝ) (R H : Fin q→D→ℝ) (E : Fin (d-n)→D→ℝ) :
    (productFactors n q d al X Y R H E).length = d+r := by
  have hs : (∑ i : Fin q, (al i-1))+q=r := by
    calc _ = ∑ i : Fin q, (al i-1+1) := by simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
      _ = ∑ i : Fin q, al i := Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hal i))
      _ = r := hr
  simp only [productFactors,List.length_append,List.length_singleton,List.length_ofFn,List.length_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply,List.length_replicate]
  omega

theorem productFactors_prod {D : Type*} (n q d : ℕ) (al : Fin q→ℕ)
    (X : D→ℝ) (Y : Fin (n-1)→D→ℝ) (R H : Fin q→D→ℝ) (E : Fin (d-n)→D→ℝ) (x : D) :
    ((productFactors n q d al X Y R H E).map (fun f => f x)).prod =
      X x * (∏ i,Y i x) * (∏ i,R i x) * (∏ i,(H i x)^(al i-1)) * ∏ i,E i x := by
  simp only [productFactors,List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    List.map_ofFn,List.prod_ofFn,List.map_flatten,List.prod_flatten,List.prod_replicate,List.map_replicate,Function.comp_apply]

 theorem productFactors_members {D : Type*} (n q d : ℕ) (al : Fin q→ℕ)
    (X : D→ℝ) (Y : Fin (n-1)→D→ℝ) (R H : Fin q→D→ℝ) (E : Fin (d-n)→D→ℝ)
    (P : (D→ℝ)→Prop) (hX : P X) (hY : ∀i,P (Y i)) (hR : ∀i,P (R i))
    (hH : ∀i,P (H i)) (hE : ∀i,P (E i)) :
    ∀ f ∈ productFactors n q d al X Y R H E, P f := by
  intro f hf
  unfold productFactors at hf
  simp only [List.mem_append] at hf
  rcases hf with (((hx|hy)|hr)|hh)|he
  · exact (List.mem_singleton.mp hx) ▸ hX
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy; exact hY i
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr; exact hR i
  · obtain ⟨fs,hfs,hf⟩ := List.mem_flatten.mp hh
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hfs
    exact (List.mem_replicate.mp hf).2 ▸ hH i
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he; exact hE i

theorem binary_power_product (q : ℕ) (al : Fin q→ℕ) (R H0 H1 S : Fin q→ℝ) :
    (∏ i, R i * ((H1 i)^(al i-1)+S i*(H0 i)^(al i-1))/2) = (1/2:ℝ)^q *
      ∑ mu : Fin q→Fin 2, (∏ i, if (mu i:ℕ)=0 then 1 else S i) *
        (∏ i,R i) * ∏ i,(if (mu i:ℕ)=0 then H1 i else H0 i)^(al i-1) := by
  classical
  let h : Fin q→Fin 2→ℝ := fun i b =>
    (1/2:ℝ)*(if (b:ℕ)=0 then 1 else S i)*R i*(if (b:ℕ)=0 then H1 i else H0 i)^(al i-1)
  have hh : (∏ i, R i * ((H1 i)^(al i-1)+S i*(H0 i)^(al i-1))/2) = ∏ i, ∑ b : Fin 2,h i b := by
    apply Finset.prod_congr rfl
    intro i _
    rw [Fin.sum_univ_two]
    dsimp only[h]
    norm_num only[Fin.val_zero,Fin.val_one,ite_true,Nat.one_ne_zero,ite_false]
    ring
  rw [hh,Fintype.prod_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro mu _
  dsimp only[h]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ring

theorem signed_array_expansion {I M : Type*} [Fintype I] [Fintype M]
    (A C R E : ℝ) (X : I→Fin 2→ℝ) (Y : I→ℝ) (c H : M→ℝ) :
    (∑ sig : Fin 2×I×M,
      (A*C*(if (sig.1:ℕ)=0 then 1 else -1)*c sig.2.2) *
        (X sig.2.1 sig.1 * Y sig.2.1 * R * H sig.2.2 * E)) =
      A*(∑ i,(X i 0-X i 1)*Y i)*(C*∑ m,c m*R*H m)*E := by
  classical
  simp only [Fintype.sum_prod_type]
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,ite_true,Nat.one_ne_zero,ite_false]
  have hh : A*(∑ i,(X i 0-X i 1)*Y i)*(C*∑ m,c m*R*H m)*E =
      ∑ i,∑ m,
        ((A*C*c m)*(X i 0*Y i*R*H m*E) +
          (A*C*(-1)*c m)*(X i 1*Y i*R*H m*E)) := by
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [hh,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem state_product_certificate {D : Type*} (d n q r : ℕ) (hn : 1≤n) (hnd : n≤d)
    (hqd : q≤d) (hrd : r≤d) (al : Fin q→ℕ) (hal : ∀i,1≤al i) (hr : (∑i,al i)=r)
    (eta : Fin q→Fin 2) (A : ℝ) (hA : 0≤A)
    (X : (Fin (n-1)→Fin 2)→Fin 2→D→ℝ)
    (Y : Fin (n-1)→Fin 2→D→ℝ) (R : Fin q→D→ℝ) (H : Fin q→Fin 2→D→ℝ)
    (E : Fin (d-n)→D→ℝ)
    (P : (D→ℝ)→Prop) (hX : ∀i b,P (X i b)) (hY : ∀i b,P (Y i b))
    (hR : ∀i,P (R i)) (hH : ∀i b,P (H i b)) (hE : ∀i,P (E i)) :
    ∃ (Sig : Type) (_ : Fintype Sig),
      Fintype.card Sig≤4^d ∧ ∃ (eps : Sig→ℝ) (F : Sig→List (D→ℝ)),
        (∀i,(F i).length=d+r) ∧ (∀i,(F i).length≤2*d) ∧
        (∀i,∀f∈F i,P f) ∧
        (∀x : D,
          A*(∑ ξ : Fin (n-1)→Fin 2,(X ξ 0 x-X ξ 1 x)*∏v,Y v (ξ v) x)*
            (∏i,R i x*((H i 1 x)^(al i-1)+(-1:ℝ)^(al i+(eta i:ℕ))*(H i 0 x)^(al i-1))/2)*
            (∏j,E j x) = ∑i,eps i*((F i).map (fun f=>f x)).prod) ∧
        (∀i,|eps i|≤A) ∧ ((∑i,|eps i|)=(2:ℝ)^n*A) := by
  classical
  let Sig := Fin 2×(Fin (n-1)→Fin 2)×(Fin q→Fin 2)
  let sc : (Fin q→Fin 2)→ℝ := fun mu => ∏i,if (mu i:ℕ)=0 then 1 else (-1:ℝ)^(al i+(eta i:ℕ))
  let eps : Sig→ℝ := fun sig => A*(1/2:ℝ)^q*(if (sig.1:ℕ)=0 then 1 else -1)*sc sig.2.2
  let F : Sig→List (D→ℝ) := fun sig => productFactors n q d al (X sig.2.1 sig.1)
    (fun v=>Y v (sig.2.1 v)) R
    (fun i=>if (sig.2.2 i:ℕ)=0 then H i 1 else H i 0) E
  have hcard : Fintype.card Sig = 2^(n+q) := by
    dsimp only[Sig]
    simp only[Fintype.card_prod,Fintype.card_fin,Fintype.card_fun]
    rw [show 2*(2^(n-1)*2^q)=(2^(n-1)*2)*2^q by ring,
      ←pow_succ,Nat.sub_add_cancel hn,←pow_add]
  have hsc : ∀mu,|sc mu|=1 := by
    intro mu
    dsimp only[sc]
    rw [Finset.abs_prod]
    apply Finset.prod_eq_one
    intro i _
    split_ifs <;> simp [abs_pow]
  have habs : ∀sig:Sig,|eps sig|=A*(1/2:ℝ)^q := by
    intro sig
    dsimp only[eps]
    rw [abs_mul,abs_mul,abs_mul,hsc,abs_of_nonneg hA,
      abs_of_nonneg (by positivity : 0≤(1/2:ℝ)^q)]
    by_cases hh : (sig.1:ℕ)=0 <;> simp [hh]
  have hcardle : Fintype.card Sig≤4^d := by
    rw [hcard,show (4:ℕ)^d=2^(2*d) by rw [pow_mul];norm_num]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨Sig,inferInstance,hcardle,eps,F,?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact productFactors_length n q d r hn hnd al hal hr _ _ _ _ _
  · intro i
    rw [productFactors_length n q d r hn hnd al hal hr]
    omega
  · intro i
    apply productFactors_members n q d al _ _ _ _ _ P
    · exact hX _ _
    · intro v; exact hY _ _
    · exact hR
    · intro v; split_ifs; exact hH _ _; exact hH _ _
    · exact hE
  · intro x
    dsimp only[F]
    simp_rw [productFactors_prod]
    rw [binary_power_product q al (fun i=>R i x) (fun i=>H i 0 x) (fun i=>H i 1 x)
      (fun i=>(-1:ℝ)^(al i+(eta i:ℕ)))]
    simpa only[eps,sc,ite_apply] using (signed_array_expansion A ((1/2:ℝ)^q)
      (∏i,R i x) (∏j,E j x) (fun ξ b=>X ξ b x) (fun ξ=>∏v,Y v (ξ v) x)
      sc (fun mu=>∏i,(if (mu i:ℕ)=0 then H i 1 x else H i 0 x)^(al i-1))).symm
  · intro i
    rw [habs]
    calc A*(1/2:ℝ)^q ≤ A*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) hA
      _ = A := mul_one A
  · simp_rw [habs]
    rw [Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul]
    push_cast
    rw [pow_add]
    have hc : (2:ℝ)^q*(1/2:ℝ)^q=1 := by rw [←mul_pow];norm_num
    calc (2:ℝ)^n*2^q*(A*(1/2:ℝ)^q) = 2^n*A*(2^q*(1/2:ℝ)^q) := by ring
      _ = _ := by rw [hc,mul_one]

theorem state_product_certificate_strong {D : Type*} (d n q r : ℕ) (hn : 1≤n) (hnd : n≤d)
    (hqd : q≤d) (hrd : r≤d) (al : Fin q→ℕ) (hal : ∀i,1≤al i) (hr : (∑i,al i)=r)
    (eta : Fin q→Fin 2) (A : ℝ) (hA : 0≤A)
    (X : (Fin (n-1)→Fin 2)→Fin 2→D→ℝ)
    (Y : Fin (n-1)→Fin 2→D→ℝ) (R : Fin q→D→ℝ) (H : Fin q→Fin 2→D→ℝ)
    (E : Fin (d-n)→D→ℝ)
    (P : (D→ℝ)→Prop) (hX : ∀i b,P (X i b)) (hY : ∀i b,P (Y i b))
    (hR : ∀i,P (R i)) (hH : ∀i b,P (H i b)) (hE : ∀i,P (E i)) :
    ∃ (Sig : Type) (_ : Fintype Sig),
      Fintype.card Sig=2^(n+q) ∧ Fintype.card Sig≤4^d ∧ ∃ (eps : Sig→ℝ) (F : Sig→List (D→ℝ)),
        (∀i,(F i).length=d+r) ∧ (∀i,(F i).length≤2*d) ∧
        (∀i,∀f∈F i,P f) ∧
        (∀x : D,
          A*(∑ ξ : Fin (n-1)→Fin 2,(X ξ 0 x-X ξ 1 x)*∏v,Y v (ξ v) x)*
            (∏i,R i x*((H i 1 x)^(al i-1)+(-1:ℝ)^(al i+(eta i:ℕ))*(H i 0 x)^(al i-1))/2)*
            (∏j,E j x) = ∑i,eps i*((F i).map (fun f=>f x)).prod) ∧
        (∀i,|eps i|=A*(1/2:ℝ)^q) ∧ ((∑i,|eps i|)=(2:ℝ)^n*A) := by
  classical
  let Sig := Fin 2×(Fin (n-1)→Fin 2)×(Fin q→Fin 2)
  let sc : (Fin q→Fin 2)→ℝ := fun mu => ∏i,if (mu i:ℕ)=0 then 1 else (-1:ℝ)^(al i+(eta i:ℕ))
  let eps : Sig→ℝ := fun sig => A*(1/2:ℝ)^q*(if (sig.1:ℕ)=0 then 1 else -1)*sc sig.2.2
  let F : Sig→List (D→ℝ) := fun sig => productFactors n q d al (X sig.2.1 sig.1)
    (fun v=>Y v (sig.2.1 v)) R
    (fun i=>if (sig.2.2 i:ℕ)=0 then H i 1 else H i 0) E
  have hcard : Fintype.card Sig = 2^(n+q) := by
    dsimp only[Sig]
    simp only[Fintype.card_prod,Fintype.card_fin,Fintype.card_fun]
    rw [show 2*(2^(n-1)*2^q)=(2^(n-1)*2)*2^q by ring,
      ←pow_succ,Nat.sub_add_cancel hn,←pow_add]
  have hsc : ∀mu,|sc mu|=1 := by
    intro mu
    dsimp only[sc]
    rw [Finset.abs_prod]
    apply Finset.prod_eq_one
    intro i _
    split_ifs <;> simp [abs_pow]
  have habs : ∀sig:Sig,|eps sig|=A*(1/2:ℝ)^q := by
    intro sig
    dsimp only[eps]
    rw [abs_mul,abs_mul,abs_mul,hsc,abs_of_nonneg hA,
      abs_of_nonneg (by positivity : 0≤(1/2:ℝ)^q)]
    by_cases hh : (sig.1:ℕ)=0 <;> simp [hh]
  have hcardle : Fintype.card Sig≤4^d := by
    rw [hcard,show (4:ℕ)^d=2^(2*d) by rw [pow_mul];norm_num]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨Sig,inferInstance,hcard,hcardle,eps,F,?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact productFactors_length n q d r hn hnd al hal hr _ _ _ _ _
  · intro i
    rw [productFactors_length n q d r hn hnd al hal hr]
    omega
  · intro i
    apply productFactors_members n q d al _ _ _ _ _ P
    · exact hX _ _
    · intro v; exact hY _ _
    · exact hR
    · intro v; split_ifs; exact hH _ _; exact hH _ _
    · exact hE
  · intro x
    dsimp only[F]
    simp_rw [productFactors_prod]
    rw [binary_power_product q al (fun i=>R i x) (fun i=>H i 0 x) (fun i=>H i 1 x)
      (fun i=>(-1:ℝ)^(al i+(eta i:ℕ)))]
    simpa only[eps,sc,ite_apply] using (signed_array_expansion A ((1/2:ℝ)^q)
      (∏i,R i x) (∏j,E j x) (fun ξ b=>X ξ b x) (fun ξ=>∏v,Y v (ξ v) x)
      sc (fun mu=>∏i,(if (mu i:ℕ)=0 then H i 1 x else H i 0 x)^(al i-1))).symm
  · exact habs
  · simp_rw [habs]
    rw [Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul]
    push_cast
    rw [pow_add]
    have hc : (2:ℝ)^q*(1/2:ℝ)^q=1 := by rw [←mul_pow];norm_num
    calc (2:ℝ)^n*2^q*(A*(1/2:ℝ)^q) = 2^n*A*(2^q*(1/2:ℝ)^q) := by ring
      _ = _ := by rw [hc,mul_one]

theorem list_factors_to_fin {D : Type*} (Sig : Type*) [Fintype Sig]
    (F : Sig→List (D→ℝ)) (eps : Sig→ℝ) (U : D→ℝ) (P : (D→ℝ)→Prop)
    (hP : ∀i,∀f∈F i,P f)
    (hU : ∀x,U x=∑i,eps i*((F i).map (fun f=>f x)).prod) :
    ∃ (m : Sig→ℕ) (phi : (i:Sig)→Fin (m i)→D→ℝ),
      (∀i,m i=(F i).length) ∧ (∀i t,P (phi i t)) ∧
      (∀x,U x=∑i,eps i*∏t:Fin (m i),phi i t x) := by
  classical
  refine ⟨fun i=>(F i).length,fun i t=>(F i).get t,fun _=>rfl,?_,?_⟩
  · intro i t
    exact hP i _ (List.get_mem _ _)
  · intro x
    rw [hU x]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    calc ((F i).map (fun f=>f x)).prod = (List.ofFn (fun t:Fin (F i).length => (F i).get t x)).prod := by
            congr 1
            calc (F i).map (fun f=>f x) = (List.ofFn (List.get (F i))).map (fun f=>f x) :=
                    congrArg (List.map (fun f=>f x)) (List.ofFn_get (F i)).symm
              _ = _ := by rw [List.map_ofFn]; rfl
      _ = _ := List.prod_ofFn

end
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.state_product_certificate

#print axioms LipschitzIntermediateRepair.list_factors_to_fin

