import Lean
import Mathlib

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
def nodalHat (t : ℝ) : ℝ := max (1-|t|) 0
noncomputable def nodalParity (K : ℕ) (e : Fin 2) (x : ℝ) : ℝ :=
  ∑ j : Fin (K+1), if (j : ℕ)%2 = (e : ℕ) then nodalHat ((K:ℝ)*x-(j:ℝ)) else 0

theorem nodalParity_on_cell (K k : ℕ) (hk : k < K) (e : Fin 2)
    (x t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx : (K:ℝ)*x = (k:ℝ)+t) :
    nodalParity K e x = if k%2=(e:ℕ) then 1-t else t := by
  classical
  let a : Fin (K+1) := ⟨k,by omega⟩
  let b : Fin (K+1) := ⟨k+1,by omega⟩
  have hab : a ≠ b := by intro he; have := congrArg Fin.val he; dsimp [a,b] at this; omega
  have hpsi0 : nodalHat ((K:ℝ)*x-(a:ℝ)) = 1-t := by
    dsimp only [a]
    rw [hx]
    simp only [add_sub_cancel_left, nodalHat, abs_of_nonneg ht0]
    exact max_eq_left (by linarith)
  have hpsi1 : nodalHat ((K:ℝ)*x-(b:ℝ)) = t := by
    dsimp only [b]
    rw [hx]
    have he : (k:ℝ)+t-((k+1:ℕ):ℝ)=t-1 := by push_cast;ring
    rw [he]
    simp only [nodalHat, abs_of_nonpos (by linarith : t-1≤0)]
    rw [show 1 - -(t-1) = t by ring, max_eq_left ht0]
  have hoff : ∀ j : Fin (K+1), j ≠ a → j ≠ b → nodalHat ((K:ℝ)*x-(j:ℝ)) = 0 := by
    intro j hja hjb
    have h0 : (j:ℕ) ≠ k := by intro he; apply hja; exact Fin.ext he
    have h1 : (j:ℕ) ≠ k+1 := by intro he; apply hjb; exact Fin.ext he
    have hj : (j:ℕ) < k ∨ k+1 < (j:ℕ) := by omega
    rw [hx]
    have hg : 1 ≤ |(k:ℝ)+t-(j:ℝ)| := by
      rcases hj with hj|hj
      · have he : (j:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast hj
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have he : (k:ℝ)+2 ≤ (j:ℝ) := by exact_mod_cast hj
        rw [abs_of_nonpos (by linarith)]
        linarith
    exact max_eq_right (by linarith)
  let f : Fin (K+1) → ℝ := fun j => if (j:ℕ)%2=(e:ℕ) then nodalHat ((K:ℝ)*x-(j:ℝ)) else 0
  have hsum : (∑ j, f j) = f a + f b := by
    calc _ = ∑ j ∈ ({a,b} : Finset (Fin (K+1))), f j := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro j _ hj
            have hja : j ≠ a := by intro he; apply hj; simp [he]
            have hjb : j ≠ b := by intro he; apply hj; simp [he]
            simp only [f, hoff j hja hjb, ite_self]
      _ = _ := Finset.sum_pair hab
  change (∑ j, f j) = _
  rw [hsum]
  dsimp only [f]
  rw [hpsi0,hpsi1]
  change (if k%2=(e:ℕ) then 1-t else 0) + (if (k+1)%2=(e:ℕ) then t else 0) = _
  by_cases he : k%2=(e:ℕ)
  · have he1 : (k+1)%2 ≠ (e:ℕ) := by have := e.isLt; omega
    rw [if_pos he, if_neg he1, if_pos he, add_zero]
  · have he1 : (k+1)%2=(e:ℕ) := by have := e.isLt; omega
    rw [if_neg he, if_pos he1, if_neg he, zero_add]

 theorem endpoint_pairing (m : ℕ) (hm : 1 ≤ m) (nu : Fin 2) (t : ℝ) :
    (if (nu:ℕ)=0 then 1-t else t) * (t-(nu:ℝ))^m =
      (t*(1-t)/2) * ∑ eta : Fin 2, (-1:ℝ)^((eta:ℕ)*(nu:ℕ)) *
        (t^(m-1)+(-1:ℝ)^(m+(eta:ℕ))*(1-t)^(m-1)) := by
  have hm1 : m = (m-1)+1 := by omega
  have hpowt : t^m = t^(m-1)*t := by conv_lhs => rw [hm1,pow_add,pow_one]
  fin_cases nu <;> rw [Fin.sum_univ_two] <;> simp only [Fin.val_zero,Fin.val_one,Nat.mul_zero,Nat.mul_one,pow_zero,one_mul,Nat.add_zero,Nat.cast_zero,Nat.cast_one,ite_true,Nat.one_ne_zero,ite_false,sub_zero]
  · rw [pow_add, pow_one]
    rw [hpowt]
    ring
  · have hminus : (t-1)^m = (-1:ℝ)^m * (1-t)^m := by rw [show t-1 = (-1:ℝ)*(1-t) by ring, mul_pow]
    rw [hminus]
    rw [show m+1 = m+1 by rfl, pow_add, pow_one]
    have hpow : (1-t)^m = (1-t)^(m-1)*(1-t) := by conv_lhs => rw [hm1,pow_add,pow_one]
    rw [hpow]
    ring
theorem nodal_parity_conversion (K k : ℕ) (hk : k < K) (eta : Fin 2)
    (m : ℕ) (x t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx : (K:ℝ)*x=(k:ℝ)+t) :
    (t^(m-1)+(-1:ℝ)^(m+(eta:ℕ))*(1-t)^(m-1))/2 =
      (-1:ℝ)^((m+(eta:ℕ))*k) *
        ((nodalParity K 1 x)^(m-1)+(-1:ℝ)^(m+(eta:ℕ))*(nodalParity K 0 x)^(m-1))/2 := by
  rw [nodalParity_on_cell K k hk 1 x t ht0 ht1 hx,
      nodalParity_on_cell K k hk 0 x t ht0 ht1 hx]
  have hpow : (-1:ℝ)^((m+(eta:ℕ))*k) = ((-1:ℝ)^k)^(m+(eta:ℕ)) := by rw [Nat.mul_comm,pow_mul]
  rw [hpow,neg_one_pow_eq_pow_mod_two (R:=ℝ) k]
  have hs : ((-1:ℝ)^(m+(eta:ℕ)))^2=1 := by
    rw [←pow_mul]
    rw [Nat.mul_comm, pow_mul]
    norm_num
  rcases Nat.mod_two_eq_zero_or_one k with he|he
  · simp only [he,Fin.val_zero,Fin.val_one,zero_ne_one,if_false,ite_true,pow_zero,one_pow,one_mul]
  · simp only [he,Fin.val_zero,Fin.val_one,one_ne_zero,if_false,ite_true,pow_one]
    linear_combination -(t^(m-1)/2)*hs

theorem nodalParity_continuous (K : ℕ) (e : Fin 2) : Continuous (nodalParity K e) := by
  unfold nodalParity
  apply continuous_finset_sum
  intro j _
  split_ifs
  · unfold nodalHat
    fun_prop
  · fun_prop

theorem exists_closed_cell (K : ℕ) (hK : 0 < K) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ k : ℕ, k<K ∧ ∃ t : ℝ, 0≤t ∧ t≤1 ∧ (K:ℝ)*x=(k:ℝ)+t := by
  have hKR : (0:ℝ)<K := by exact_mod_cast hK
  by_cases hx1 : x=1
  · refine ⟨K-1,by omega,1,by norm_num,by norm_num,?_⟩
    have hsum : K-1+1=K := by omega
    have hc : ((K-1:ℕ):ℝ)+1=(K:ℝ) := by exact_mod_cast hsum
    rw [hx1,mul_one,hc]
  · have hxlt : x<1 := lt_of_le_of_ne hx.2 hx1
    let k : ℕ := ⌊(K:ℝ)*x⌋₊
    have hk : k<K := (Nat.floor_lt (mul_nonneg hKR.le hx.1)).mpr (by nlinarith)
    refine ⟨k,hk,(K:ℝ)*x-(k:ℝ),?_,?_,?_⟩
    · exact sub_nonneg.mpr (Nat.floor_le (mul_nonneg hKR.le hx.1))
    · have hh := Nat.lt_floor_add_one ((K:ℝ)*x)
      dsimp only [k]
      linarith
    · ring

theorem nodalParity_bounds (K : ℕ) (hK : 0<K) (e : Fin 2) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ nodalParity K e x ∧ nodalParity K e x ≤ 1 := by
  obtain ⟨k,hk,t,ht0,ht1,he⟩ := exists_closed_cell K hK x hx
  rw [nodalParity_on_cell K k hk e x t ht0 ht1 he]
  split_ifs <;> constructor <;> linarith

noncomputable def sourceGeom (q K : ℕ) (al : Fin q → ℕ) (eta : Fin q → Fin 2) (x : Fin q → ℝ) : ℝ :=
  ∏ i, max (nodalParity K 0 (x i)) (nodalParity K 1 (x i)) *
    ((nodalParity K 1 (x i))^(al i-1)+(-1:ℝ)^(al i+(eta i:ℕ))*(nodalParity K 0 (x i))^(al i-1))/2

theorem sourceGeom_continuous (q K : ℕ) (al : Fin q → ℕ) (eta : Fin q → Fin 2) :
    Continuous (sourceGeom q K al eta) := by
  unfold sourceGeom
  apply continuous_finset_prod
  intro i _
  have h0 : Continuous (fun x : Fin q → ℝ => nodalParity K 0 (x i)) :=
    (nodalParity_continuous K 0).comp (continuous_apply i)
  have h1 : Continuous (fun x : Fin q → ℝ => nodalParity K 1 (x i)) :=
    (nodalParity_continuous K 1).comp (continuous_apply i)
  exact ((h0.max h1).mul ((h1.pow _).add (continuous_const.mul (h0.pow _)))).div_const 2

theorem sourceGeom_bound (q K : ℕ) (hK : 0<K) (al : Fin q → ℕ) (eta : Fin q → Fin 2)
    (x : Fin q → ℝ) (hx : ∀i, x i ∈ Set.Icc (0:ℝ) 1) : |sourceGeom q K al eta x| ≤ 1 := by
  unfold sourceGeom
  rw [Finset.abs_prod]
  apply Finset.prod_le_one (fun _ _ => abs_nonneg _)
  intro i _
  have h0 := nodalParity_bounds K hK 0 (x i) (hx i)
  have h1 := nodalParity_bounds K hK 1 (x i) (hx i)
  have hp0 : 0 ≤ (nodalParity K 0 (x i))^(al i-1) := pow_nonneg h0.1 _
  have hp1 : 0 ≤ (nodalParity K 1 (x i))^(al i-1) := pow_nonneg h1.1 _
  have hle0 : (nodalParity K 0 (x i))^(al i-1) ≤ 1 := pow_le_one₀ h0.1 h0.2
  have hle1 : (nodalParity K 1 (x i))^(al i-1) ≤ 1 := pow_le_one₀ h1.1 h1.2
  have hm0 : 0 ≤ max (nodalParity K 0 (x i)) (nodalParity K 1 (x i)) := le_trans h0.1 (le_max_left _ _)
  have hm1 : max (nodalParity K 0 (x i)) (nodalParity K 1 (x i)) ≤ 1 := max_le h0.2 h1.2
  have habs : |(nodalParity K 1 (x i))^(al i-1)+(-1:ℝ)^(al i+(eta i:ℕ))*(nodalParity K 0 (x i))^(al i-1)| ≤ 2 := by
    calc _ ≤ |(nodalParity K 1 (x i))^(al i-1)| + |(-1:ℝ)^(al i+(eta i:ℕ))*(nodalParity K 0 (x i))^(al i-1)| := abs_add_le _ _
      _ = (nodalParity K 1 (x i))^(al i-1)+(nodalParity K 0 (x i))^(al i-1) := by
        rw [abs_of_nonneg hp1,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg hp0]
      _ ≤ 2 := by linarith
  rw [abs_div,abs_mul,abs_of_nonneg hm0]
  norm_num only [abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by nlinarith [abs_nonneg ((nodalParity K 1 (x i))^(al i-1)+(-1:ℝ)^(al i+(eta i:ℕ))*(nodalParity K 0 (x i))^(al i-1))])
theorem sourceGeom_binary_expansion (q K : ℕ) (al : Fin q → ℕ) (eta : Fin q → Fin 2) (x : Fin q → ℝ) :
    sourceGeom q K al eta x = (1/2:ℝ)^q *
      ∑ mu : Fin q → Fin 2,
        (∏ i, if (mu i:ℕ)=0 then (1:ℝ) else (-1:ℝ)^(al i+(eta i:ℕ))) *
        (∏ i, max (nodalParity K 0 (x i)) (nodalParity K 1 (x i))) *
        ∏ i, (if (mu i:ℕ)=0 then nodalParity K 1 (x i) else nodalParity K 0 (x i))^(al i-1) := by
  classical
  let R : Fin q→ℝ := fun i => max (nodalParity K 0 (x i)) (nodalParity K 1 (x i))
  let h : Fin q→Fin 2→ℝ := fun i b =>
    (1/2:ℝ) * (if (b:ℕ)=0 then (1:ℝ) else (-1:ℝ)^(al i+(eta i:ℕ))) * R i *
      (if (b:ℕ)=0 then nodalParity K 1 (x i) else nodalParity K 0 (x i))^(al i-1)
  have hh : sourceGeom q K al eta x = ∏ i, ∑ b : Fin 2, h i b := by
    unfold sourceGeom
    apply Finset.prod_congr rfl
    intro i _
    rw [Fin.sum_univ_two]
    dsimp only [h,R]
    norm_num only [Fin.val_zero,Fin.val_one,ite_true,Nat.one_ne_zero,ite_false]
    ring
  rw [hh,Fintype.prod_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro mu _
  dsimp only [h]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  dsimp only [R]
  ring
theorem nodalParity_odd_reindex (N:ℕ) (x:ℝ) :
    nodalParity (2*N) 1 x=∑a:Fin N,nodalHat ((2*(N:ℝ))*x-(2*(a:ℝ)+1)) := by
  classical
  unfold nodalParity
  rw[←Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun (a:Fin N) _=>(⟨2*(a:ℕ)+1,by omega⟩:Fin (2*N+1)))
  · intro a ha
    simp only[Finset.mem_filter,Finset.mem_univ,true_and]
    norm_num
  · intro a ha b hb hab
    apply Fin.ext
    have he:=congrArg Fin.val hab
    dsimp at he
    omega
  · intro j hj
    have ho : (j:ℕ)%2=1 := (Finset.mem_filter.mp hj).2
    have hjj:=j.isLt
    have hjN : (j:ℕ)/2 < N := by omega
    refine ⟨⟨(j:ℕ)/2,hjN⟩,Finset.mem_univ _,?_⟩
    apply Fin.ext
    simp only[Fin.val_mk]
    omega
  · intro a ha
    congr 1
    push_cast
    all_goals ring

theorem nodalHat_eq_coarse_tent (N:ℕ) (hN:0 < N) (a:Fin N) (x:ℝ) :
    nodalHat ((2*(N:ℝ))*x-(2*(a:ℝ)+1))=
      (2*(N:ℝ))*max (((N:ℝ)⁻¹)/2-|x-((a:ℝ)+1/2)*((N:ℝ)⁻¹)|) 0 := by
  have hn:(0:ℝ) < (N:ℝ):=by exact_mod_cast hN
  have he : (2*(N:ℝ))*x-(2*(a:ℝ)+1)=
      (2*(N:ℝ))*(x-((a:ℝ)+1/2)*((N:ℝ)⁻¹)) := by field_simp
  unfold nodalHat
  rw[he,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2*(N:ℝ))]
  rw[mul_max_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 2*(N:ℝ))]
  rw[mul_zero]
  congr 1
  field_simp

theorem nodalParity_coarse_tent_sum (N:ℕ) (hN:0 < N) (x:ℝ) :
    nodalParity (2*N) 1 x=(2*(N:ℝ))*
      ∑a:Fin N,max (((N:ℝ)⁻¹)/2-|x-((a:ℝ)+1/2)*((N:ℝ)⁻¹)|) 0 := by
  rw[nodalParity_odd_reindex,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  exact nodalHat_eq_coarse_tent N hN a x

theorem nodalParity_complement (K:ℕ) (hK:0 < K) (x:ℝ) (hx:x∈Set.Icc (0:ℝ) 1) :
    nodalParity K 0 x=1-nodalParity K 1 x := by
  obtain ⟨k,hk,t,ht0,ht1,he⟩:=exists_closed_cell K hK x hx
  rw[nodalParity_on_cell K k hk 0 x t ht0 ht1 he,nodalParity_on_cell K k hk 1 x t ht0 ht1 he]
  by_cases h:k%2=0
  · have hn:k%2≠1:=by omega
    simp[Fin.val_zero,Fin.val_one,h,hn]
  · have hn:k%2=1:=by omega
    simp[Fin.val_zero,Fin.val_one,h,hn]
    all_goals ring
theorem nodal_state_decoder (N:ℕ) (hN:0 < N) (x:ℝ) (hx:x∈Set.Icc (0:ℝ) 1)
    (Y:Fin 2→ℝ)
    (hY:∀gam:Fin 2,Y gam=((N:ℝ)⁻¹)^(1/2:ℝ)*
      ∑a:Fin N,if (a:ℕ)%2=(gam:ℕ) then
        max (((N:ℝ)⁻¹)/2-|x-((a:ℝ)+1/2)*((N:ℝ)⁻¹)|) 0 else 0) :
    let B:=((N:ℝ)⁻¹)^(1/2:ℝ)*((N:ℝ)⁻¹)/2
    let S:=Y 0+Y 1
    0 < B ∧ 0 ≤ S ∧ S ≤ B ∧
    nodalParity (2*N) 1 x=S/B ∧
    nodalParity (2*N) 0 x=(B-S)/B ∧
    max (nodalParity (2*N) 0 x) (nodalParity (2*N) 1 x)=max (B-S) S/B := by
  classical
  intro B S
  have hn:(0:ℝ) < (N:ℝ):=by exact_mod_cast hN
  have hH:0 < (N:ℝ)⁻¹:=inv_pos.mpr hn
  have hw:0 < ((N:ℝ)⁻¹)^(1/2:ℝ):=Real.rpow_pos_of_pos hH _
  have hB:0 < B:=by dsimp[B];positivity
  have hsum : S=((N:ℝ)⁻¹)^(1/2:ℝ)*
      ∑a:Fin N,max (((N:ℝ)⁻¹)/2-|x-((a:ℝ)+1/2)*((N:ℝ)⁻¹)|) 0 := by
    dsimp only[S]
    rw[hY 0,hY 1,←mul_add,←Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    have hm:(a:ℕ)%2=0 ∨ (a:ℕ)%2=1:=by omega
    rcases hm with hm|hm <;> simp[hm]
  have hR1:nodalParity (2*N) 1 x=S/B := by
    rw[nodalParity_coarse_tent_sum N hN,hsum]
    dsimp only[B]
    field_simp
  have hb:=nodalParity_bounds (2*N) (by omega) 1 x hx
  have hS:0 ≤ S:=by
    have heq:S=(S/B)*B:=by field_simp
    rw[heq]
    exact mul_nonneg (hR1 ▸ hb.1) hB.le
  have hSB:S ≤ B:=(div_le_one hB).mp (hR1 ▸ hb.2)
  have hR0:nodalParity (2*N) 0 x=(B-S)/B := by
    rw[nodalParity_complement (2*N) (by omega) x hx,hR1]
    field_simp
  refine ⟨hB,hS,hSB,hR1,hR0,?_⟩
  rw[hR0,hR1,max_div_div_right hB.le _ _]
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.sourceGeom_binary_expansion

#print axioms LipschitzIntermediateRepair.nodalParity_coarse_tent_sum
#print axioms LipschitzIntermediateRepair.nodalParity_complement

#print axioms LipschitzIntermediateRepair.nodal_state_decoder

