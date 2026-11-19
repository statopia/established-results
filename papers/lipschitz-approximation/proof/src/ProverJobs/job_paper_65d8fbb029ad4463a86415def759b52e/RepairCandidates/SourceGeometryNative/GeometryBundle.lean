import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_713799506_9d378bff_d6b00274

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
open Finset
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
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
theorem native_source_geometry_bundle :
(  let nodalHat (t : ℝ) : ℝ := max (1-|t|) 0
  let nodalParity (K : ℕ) (e : Fin 2) (x : ℝ) : ℝ :=
    ∑ j : Fin (K+1), if (j : ℕ)%2 = (e : ℕ) then nodalHat ((K:ℝ)*x-(j:ℝ)) else 0
  let sourceGeom (q K : ℕ) (al : Fin q → ℕ) (eta : Fin q → Fin 2) (x : Fin q → ℝ) : ℝ :=
    ∏ i, max (nodalParity K 0 (x i)) (nodalParity K 1 (x i)) *
      ((nodalParity K 1 (x i))^(al i-1)+(-1:ℝ)^(al i+(eta i:ℕ))*(nodalParity K 0 (x i))^(al i-1))/2
  (∀ (q K : ℕ) (hK : 0<K) (al : Fin q → ℕ) (eta : Fin q → Fin 2)
    (x : Fin q → ℝ) (hx : ∀i, x i ∈ Set.Icc (0:ℝ) 1), |sourceGeom q K al eta x| ≤ 1) ∧
  (∀ (q K : ℕ) (al : Fin q → ℕ) (eta : Fin q → Fin 2) (x : Fin q → ℝ),
    sourceGeom q K al eta x = (1/2:ℝ)^q *
      ∑ mu : Fin q → Fin 2,
        (∏ i, if (mu i:ℕ)=0 then (1:ℝ) else (-1:ℝ)^(al i+(eta i:ℕ))) *
        (∏ i, max (nodalParity K 0 (x i)) (nodalParity K 1 (x i))) *
        ∏ i, (if (mu i:ℕ)=0 then nodalParity K 1 (x i) else nodalParity K 0 (x i))^(al i-1)) ∧
  (∀ (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : (d : ℝ) / 2 + 1 < s)
    (f : (Fin d → ℝ) → ℝ) (hf : f ∈ HolderClass d s 1)
    (J : ℕ) (hJ : 1 ≤ J)
    (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ min d (Nat.ceil s - 1))
    (α : Fin d → ℕ) (hα : midxNorm α = r)
    (q : ℕ) (hqd : q ≤ d) (hαq : ∀ i : Fin d, 0 < α i ↔ (i : ℕ) < q),
    ∃ (E : Finset (Fin q → ℕ)) (Theta : (Fin q → ℕ) → (Fin q → ℝ) → ℝ),
      (∀ η ∈ E, ∀ i : Fin q, η i ≤ 1) ∧
      (∀ η ∈ E, ∀ z : Fin q → ℝ, |Theta η z| ≤ 1) ∧
      (∀ x ∈ unitCube d,
        TKalpha (2 ^ J) f α x =
          (((2 : ℝ) ^ J)⁻¹) ^ (r - q) *
            (∑ η ∈ E, Theta η (actPart q x) *
              (∑ k : Fin q → Fin (2 ^ J),
                (∏ i : Fin q, vTent (((2 : ℝ) ^ J)⁻¹) ((k i : ℕ)) (actPart q x i)) *
                  (∑ b : Fin (d - q) → Fin (2 ^ J + 1),
                    (∏ j : Fin (d - q),
                        psi (((2 : ℝ) ^ J) * max 0 (min 1 ((pasPart q x) j)) -
                          ((b j : ℕ) : ℝ))) *
                      coefA (d := d) q (((2 : ℝ) ^ J)⁻¹)
                        (fun w : Fin d → ℝ => partialDeriv f α w / (midxFact α : ℝ))
                        (fun i : Fin q => α ⟨(i : ℕ), lt_of_lt_of_le i.isLt hqd⟩)
                        η (fun i : Fin q => ((k i : ℕ)))
                        (fun j : Fin (d - q) => ((b j : ℕ) : ℝ) / ((2 : ℝ) ^ J)))))
      ) ∧ (∀ (η:Fin q→ℕ) (z:Fin q→ℝ),Theta η z=sourceGeom q (2^J)
          (fun i:Fin q=>α ⟨(i:ℕ),lt_of_lt_of_le i.isLt hqd⟩)
          (fun i=>⟨η i%2,Nat.mod_lt _ (by norm_num)⟩) (fun i=>max 0 (min 1 (z i)))) ∧
      (∀η:Fin q→ℕ,Continuous (Theta η)) ∧ (∀eta∈E,∀i:Fin q,α ⟨(i:ℕ),lt_of_lt_of_le i.isLt hqd⟩=1→eta i=1))) := by
  /- @proof-region region.native.SourceGeometry begin -/
  intro nodalHat nodalParity sourceGeom
  have nodalParity_on_cell : ∀ (K k : ℕ) (hk : k < K) (e : Fin 2)
    (x t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx : (K:ℝ)*x = (k:ℝ)+t),
    nodalParity K e x = if k%2=(e:ℕ) then 1-t else t := by
    intro K k hk e x t ht0 ht1 hx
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
  have endpoint_pairing : ∀ (m : ℕ) (hm : 1 ≤ m) (nu : Fin 2) (t : ℝ),
    (if (nu:ℕ)=0 then 1-t else t) * (t-(nu:ℝ))^m =
      (t*(1-t)/2) * ∑ eta : Fin 2, (-1:ℝ)^((eta:ℕ)*(nu:ℕ)) *
        (t^(m-1)+(-1:ℝ)^(m+(eta:ℕ))*(1-t)^(m-1)) := by
    intro m hm nu t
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
  have nodal_parity_conversion : ∀ (K k : ℕ) (hk : k < K) (eta : Fin 2)
    (m : ℕ) (x t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx : (K:ℝ)*x=(k:ℝ)+t),
    (t^(m-1)+(-1:ℝ)^(m+(eta:ℕ))*(1-t)^(m-1))/2 =
      (-1:ℝ)^((m+(eta:ℕ))*k) *
        ((nodalParity K 1 x)^(m-1)+(-1:ℝ)^(m+(eta:ℕ))*(nodalParity K 0 x)^(m-1))/2 := by
    intro K k hk eta m x t ht0 ht1 hx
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
  have nodalParity_continuous : ∀ (K : ℕ) (e : Fin 2), Continuous (nodalParity K e) := by
    intro K e
    unfold nodalParity
    apply continuous_finset_sum
    intro j _
    split_ifs
    · unfold nodalHat
      fun_prop
    · fun_prop
  have exists_closed_cell : ∀ (K : ℕ) (hK : 0 < K) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1),
    ∃ k : ℕ, k<K ∧ ∃ t : ℝ, 0≤t ∧ t≤1 ∧ (K:ℝ)*x=(k:ℝ)+t := by
    intro K hK x hx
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
  have nodalParity_bounds : ∀ (K : ℕ) (hK : 0<K) (e : Fin 2) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1),
    0 ≤ nodalParity K e x ∧ nodalParity K e x ≤ 1 := by
    intro K hK e x hx
    obtain ⟨k,hk,t,ht0,ht1,he⟩ := exists_closed_cell K hK x hx
    rw [nodalParity_on_cell K k hk e x t ht0 ht1 he]
    split_ifs <;> constructor <;> linarith
  have sourceGeom_continuous : ∀ (q K : ℕ) (al : Fin q → ℕ) (eta : Fin q → Fin 2),
    Continuous (sourceGeom q K al eta) := by
    intro q K al eta
    unfold sourceGeom
    apply continuous_finset_prod
    intro i _
    have h0 : Continuous (fun x : Fin q → ℝ => nodalParity K 0 (x i)) :=
      (nodalParity_continuous K 0).comp (continuous_apply i)
    have h1 : Continuous (fun x : Fin q → ℝ => nodalParity K 1 (x i)) :=
      (nodalParity_continuous K 1).comp (continuous_apply i)
    exact ((h0.max h1).mul ((h1.pow _).add (continuous_const.mul (h0.pow _)))).div_const 2
  have sourceGeom_bound : ∀ (q K : ℕ) (hK : 0<K) (al : Fin q → ℕ) (eta : Fin q → Fin 2)
    (x : Fin q → ℝ) (hx : ∀i, x i ∈ Set.Icc (0:ℝ) 1), |sourceGeom q K al eta x| ≤ 1 := by
    intro q K hK al eta x hx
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
  have sourceGeom_binary_expansion : ∀ (q K : ℕ) (al : Fin q → ℕ) (eta : Fin q → Fin 2) (x : Fin q → ℝ),
    sourceGeom q K al eta x = (1/2:ℝ)^q *
      ∑ mu : Fin q → Fin 2,
        (∏ i, if (mu i:ℕ)=0 then (1:ℝ) else (-1:ℝ)^(al i+(eta i:ℕ))) *
        (∏ i, max (nodalParity K 0 (x i)) (nodalParity K 1 (x i))) *
        ∏ i, (if (mu i:ℕ)=0 then nodalParity K 1 (x i) else nodalParity K 0 (x i))^(al i-1) := by
    intro q K al eta x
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
  have signed_cell_moment : ∀ (K k : ℕ) (hk : k<K) (eta : Fin 2) (m : ℕ) (hm : 1 ≤ m)
    (h x t : ℝ) (ht0 : 0≤t) (ht1 : t≤1) (hx : (K:ℝ)*x=(k:ℝ)+t),
    (∑nu:Fin 2,(-1:ℝ)^((eta:ℕ)*(k+(nu:ℕ)))*nodalHat (t-(nu:ℝ))*(h*(t-(nu:ℝ)))^m) =
      (-1:ℝ)^(m*k)*h^m*(2*min t (1-t))*
        (max (nodalParity K 0 x) (nodalParity K 1 x)*
          ((nodalParity K 1 x)^(m-1)+(-1:ℝ)^(m+(eta:ℕ))*(nodalParity K 0 x)^(m-1))/2) := by
    intro K k hk eta m hm h x t ht0 ht1 hx
    have hh0 : nodalHat t=1-t := by unfold nodalHat; rw [abs_of_nonneg ht0,max_eq_left (by linarith)]
    have hh1 : nodalHat (t-1)=t := by
      unfold nodalHat
      rw [abs_of_nonpos (by linarith),show 1- -(t-1)=t by ring,max_eq_left ht0]
    have hpowt : t^m=t^(m-1)*t := by conv_lhs => rw [show m=(m-1)+1 by omega,pow_add,pow_one]
    have hpow1 : (1-t)^m=(1-t)^(m-1)*(1-t) := by conv_lhs => rw [show m=(m-1)+1 by omega,pow_add,pow_one]
    have hpowm : (t-1)^m=(-1:ℝ)^m*(1-t)^m := by rw [show t-1=(-1:ℝ)*(1-t) by ring,mul_pow]
    have hcalc : (∑nu:Fin 2,(-1:ℝ)^((eta:ℕ)*(k+(nu:ℕ)))*nodalHat (t-(nu:ℝ))*(h*(t-(nu:ℝ)))^m) =
        (-1:ℝ)^((eta:ℕ)*k)*h^m*(t*(1-t))*
          (t^(m-1)+(-1:ℝ)^(m+(eta:ℕ))*(1-t)^(m-1)) := by
      rw [Fin.sum_univ_two]
      simp only[Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one,Nat.add_zero,sub_zero]
      rw [hh0,hh1,Nat.mul_add,pow_add,pow_add,mul_pow,mul_pow,hpowm,hpowt,hpow1]
      ring
    have hsign : (-1:ℝ)^((eta:ℕ)*k)*(-1:ℝ)^((m+(eta:ℕ))*k)=(-1:ℝ)^(m*k) := by
      calc _ = (-1:ℝ)^(m*k)*(-1:ℝ)^(2*((eta:ℕ)*k)) := by
              rw [←pow_add,←pow_add]
              congr 1
              ring
        _ = _ := by rw [pow_mul];norm_num
    have hR : max (nodalParity K 0 x) (nodalParity K 1 x) = max t (1-t) := by
      rw [nodalParity_on_cell K k hk 0 x t ht0 ht1 hx,nodalParity_on_cell K k hk 1 x t ht0 ht1 hx]
      rcases Nat.mod_two_eq_zero_or_one k with he|he <;> simp [he,max_comm]
    have hmr : min t (1-t)*max (nodalParity K 0 x) (nodalParity K 1 x)=t*(1-t) := by
      rw [hR]
      rcases le_total t (1-t) with he|he
      · rw [min_eq_left he,max_eq_right he]
      · rw [min_eq_right he,max_eq_left he];ring
    have hp := nodal_parity_conversion K k hk eta m x t ht0 ht1 hx
    have hp' : t^(m-1)+(-1:ℝ)^(m+(eta:ℕ))*(1-t)^(m-1) =
        (-1:ℝ)^((m+(eta:ℕ))*k)*
          ((nodalParity K 1 x)^(m-1)+(-1:ℝ)^(m+(eta:ℕ))*(nodalParity K 0 x)^(m-1)) := by linarith [hp]
    rw [hcalc,←hmr,hp']
    calc _ = ((-1:ℝ)^((eta:ℕ)*k)*(-1:ℝ)^((m+(eta:ℕ))*k))*h^m*min t (1-t)*
          max (nodalParity K 0 x) (nodalParity K 1 x)*
          ((nodalParity K 1 x)^(m-1)+(-1:ℝ)^(m+(eta:ℕ))*(nodalParity K 0 x)^(m-1)) := by ring
      _ = _ := by rw [hsign];ring
  have signed_tensor_moment : ∀ (q K r : ℕ) (k al : Fin q→ℕ) (hk : ∀i,k i<K)
    (hal : ∀i,1≤al i) (hr : (∑i,al i)=r) (eta : Fin q→Fin 2)
    (h : ℝ) (x t : Fin q→ℝ) (ht0 : ∀i,0≤t i) (ht1 : ∀i,t i≤1)
    (hx : ∀i,(K:ℝ)*x i=(k i:ℝ)+t i),
    (∑nu:Fin q→Fin 2,(-1:ℝ)^(∑i,(eta i:ℕ)*(k i+(nu i:ℕ)))*
      ∏i,nodalHat (t i-(nu i:ℝ))*(h*(t i-(nu i:ℝ)))^(al i)) =
      (-1:ℝ)^(∑i,al i*k i)*h^r*(2:ℝ)^q*(∏i,min (t i) (1-t i))*sourceGeom q K al eta x := by
    intro q K r k al hk hal hr eta h x t ht0 ht1 hx
    classical
    let f : (i:Fin q)→Fin 2→ℝ := fun i b =>
      (-1:ℝ)^((eta i:ℕ)*(k i+(b:ℕ))) *
        (nodalHat (t i-(b:ℝ))*(h*(t i-(b:ℝ)))^(al i))
    have hsum : (∑nu:Fin q→Fin 2,(-1:ℝ)^(∑i,(eta i:ℕ)*(k i+(nu i:ℕ)))*
        ∏i,nodalHat (t i-(nu i:ℝ))*(h*(t i-(nu i:ℝ)))^(al i)) =
        ∏i,∑b:Fin 2,f i b := by
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro nu _
      dsimp only[f]
      symm
      rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
    rw [hsum]
    have hf : ∀i, (∑b:Fin 2,f i b) =
        (-1:ℝ)^(al i*k i)*h^(al i)*(2*min (t i) (1-t i))*
          (max (nodalParity K 0 (x i)) (nodalParity K 1 (x i))*
            ((nodalParity K 1 (x i))^(al i-1)+(-1:ℝ)^(al i+(eta i:ℕ))*(nodalParity K 0 (x i))^(al i-1))/2) := by
      intro i
      simpa only[f,mul_assoc] using signed_cell_moment K (k i) (hk i) (eta i) (al i) (hal i) h (x i) (t i) (ht0 i) (ht1 i) (hx i)
    rw [Finset.prod_congr rfl (fun i _=>hf i)]
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_mul_distrib,
      Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum,hr,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    unfold sourceGeom
    ring
  have source_theta_on_cell : ∀ (q K r : ℕ) (k al : Fin q→ℕ) (hk : ∀i,k i<K)
    (hal : ∀i,1≤al i) (hr : (∑i,al i)=r) (eta : Fin q→Fin 2)
    (h : ℝ) (hh : 0<h) (x t : Fin q→ℝ) (ht0 : ∀i,0<t i) (ht1 : ∀i,t i<1)
    (hx : ∀i,(K:ℝ)*x i=(k i:ℝ)+t i),
    (-1:ℝ)^(∑i,al i*k i)*((2:ℝ)^q)⁻¹*(h^(r-q))⁻¹*
      ((∑nu:Fin q→Fin 2,(-1:ℝ)^(∑i,(eta i:ℕ)*(k i+(nu i:ℕ)))*
        ∏i,nodalHat (t i-(nu i:ℝ))*(h*(t i-(nu i:ℝ)))^(al i)) /
          (h^q*∏i,min (t i) (1-t i))) = sourceGeom q K al eta x := by
    intro q K r k al hk hal hr eta h hh x t ht0 ht1 hx
    have hqr : q≤r := by
      calc q = ∑_i:Fin q,1 := by simp
        _ ≤ ∑i:Fin q,al i := Finset.sum_le_sum (fun i _=>hal i)
        _ = r := hr
    have hpow : h^r=h^(r-q)*h^q := by rw [←pow_add,Nat.sub_add_cancel hqr]
    have hmin : (∏i,min (t i) (1-t i))≠0 := by
      apply ne_of_gt
      apply Finset.prod_pos
      intro i _
      exact lt_min (ht0 i) (by linarith [ht1 i])
    have hs : ((-1:ℝ)^(∑i,al i*k i))^2=1 := by
      rw [←pow_mul,Nat.mul_comm,pow_mul]
      norm_num
    rw [signed_tensor_moment q K r k al hk hal hr eta h x t (fun i=>(ht0 i).le) (fun i=>(ht1 i).le) hx,hpow]
    field_simp [hmin,ne_of_gt hh]
    linear_combination sourceGeom q K al eta x * hs
  have raw_active_source_factorization : ∀ (d q : ℕ) (hqd : q ≤ d) (J : ℕ) (hJ : 1 ≤ J) (α : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) (r : ℕ)
    (b : Fin (d - q) → Fin (2 ^ J + 1))
    (a : Fin q → ℝ) (ha0 : ∀ i : Fin q, 0 ≤ a i) (ha1 : ∀ i : Fin q, a i ≤ 1)
    (hal : ∀ i : Fin q, 0 < α ⟨(i : ℕ), lt_of_lt_of_le i.isLt hqd⟩)
    (hr : r = ∑ i : Fin q, α ⟨(i : ℕ), lt_of_lt_of_le i.isLt hqd⟩),
    let K : ℝ := (2 : ℝ) ^ J;
    let h : ℝ := K⁻¹;
    let al : Fin q → ℕ := fun i => α ⟨(i : ℕ), lt_of_lt_of_le i.isLt hqd⟩;
    let k0 : Fin q → ℕ := fun i => ⌊K * a i⌋₊;
    let t : Fin q → ℝ := fun i => K * a i - (k0 i : ℝ);
    let z : Fin (d - q) → ℝ := fun j => ((b j : ℕ) : ℝ) / K;
    let Psi : (Fin q → Fin 2) → ℝ := fun nu =>
      ∏ i : Fin q,
        psi (t i - ((nu i : Fin 2) : ℝ)) *
          (a i - ((k0 i : ℝ) + ((nu i : Fin 2) : ℝ)) * h) ^ (al i);
    let V : ℝ := ∏ i : Fin q, vTent h (k0 i) (a i);
    let Theta : (Fin q → ℕ) → ℝ := fun eta =>
      sourceGeom q (2^J) al
        (fun i=>⟨eta i%2,Nat.mod_lt _ (by norm_num)⟩) a;
    let E : Finset (Fin q → ℕ) :=
      (Finset.univ : Finset (Fin q → Fin 2)).image (fun m i => ((m i : Fin 2) : ℕ));
    (∑ tau' : Fin q → Fin (2 ^ J + 1),
        (partialDeriv f α
            (splitPt (d := d) q h (fun i => ((tau' i : Fin (2 ^ J + 1)) : ℕ)) (fun _ => 0) z) /
          (midxFact α : ℝ)) *
          (∏ i : Fin q, psi (K * a i - (((tau' i : Fin (2 ^ J + 1)) : ℕ) : ℝ))) *
          (∏ i : Fin q, (a i - (((tau' i : Fin (2 ^ J + 1)) : ℕ) : ℝ) * h) ^ (al i))) =
      h ^ (r - q) *
        (∑ eta ∈ E, Theta eta *
          ∑ k : Fin q → Fin (2 ^ J),
            (∏ i : Fin q, vTent h ((k i : ℕ)) (a i)) *
              coefA (d := d) q h
                (fun w : Fin d → ℝ => partialDeriv f α w / (midxFact α : ℝ))
                al eta (fun i : Fin q => ((k i : ℕ))) z) := by
    intro d q hqd J hJ α f r b0 a ha0 ha1 hal hr
    classical
    set h : ℝ := (((2 : ℝ) ^ J))⁻¹ with hh
    let al : Fin q → ℕ := fun i => α ⟨(i : ℕ), lt_of_lt_of_le i.isLt hqd⟩
    let E : Finset (Fin q → ℕ) :=
      (Finset.univ : Finset (Fin q → Fin 2)).image (fun m i => ((m i : Fin 2) : ℕ))
    let cl : (Fin q → ℝ) → Fin q → ℝ := fun z i => max 0 (min 1 (z i))
    let kk : (Fin q → ℝ) → Fin q → ℕ := fun z i => ⌊((2 : ℝ) ^ J) * cl z i⌋₊
    let tt : (Fin q → ℝ) → Fin q → ℝ :=
      fun z i => ((2 : ℝ) ^ J) * cl z i - ((kk z i : ℕ) : ℝ)
    let Psi : (Fin q → ℝ) → (Fin q → Fin 2) → ℝ := fun z ν =>
      ∏ i : Fin q,
        psi (tt z i - ((ν i : Fin 2) : ℝ)) *
          (cl z i - (((kk z i : ℕ) : ℝ) + ((ν i : Fin 2) : ℝ)) * h) ^ (al i)
    let V : (Fin q → ℝ) → ℝ := fun z => ∏ i : Fin q, vTent h (kk z i) (cl z i)
    let ThetaRaw : (Fin q → ℕ) → (Fin q → ℝ) → ℝ := fun η z =>
      if V z = 0 then 0 else
        (-1 : ℝ) ^ (∑ i : Fin q, al i * kk z i) * ((2 : ℝ) ^ q)⁻¹ * (h ^ (r - q))⁻¹ *
          ((∑ ν : Fin q → Fin 2,
            (-1 : ℝ) ^ (∑ i : Fin q, η i * (kk z i + ((ν i : Fin 2) : ℕ))) * Psi z ν) / V z)
    let Theta : (Fin q→ℕ)→(Fin q→ℝ)→ℝ := fun eta z=>
      sourceGeom q (2^J) al
        (fun i=>⟨eta i%2,Nat.mod_lt _ (by norm_num)⟩) (cl z)
    have hαpos : ∀ i : Fin q, 1 ≤ α ⟨(i : ℕ), lt_of_lt_of_le i.isLt hqd⟩ := hal
    have hsum : (∑ i : Fin q, al i) = r := hr.symm
    have hhpos : 0 < h := by
      rw [hh]
      positivity
    have hvTent_pos : ∀ (k : ℕ) (y : ℝ),
        0 < vTent h k y ↔ |y - ((k : ℝ) + 1 / 2) * h| < h / 2 := by
      intro k y
      simp only [vTent]
      constructor
      · intro h0
        by_contra hge
        push_neg at hge
        have hz : max (h / 2 - |y - ((k : ℝ) + 1 / 2) * h|) 0 = 0 := max_eq_right (by linarith)
        linarith
      · intro hlt
        exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hvTent_formula : ∀ (k : ℕ) (t : ℝ), 0 ≤ t → t ≤ 1 →
        vTent h k (((k : ℝ) + t) * h) = h * min t (1 - t) := by
      intro k t ht0 ht1
      have hmin : min t (1 - t) = 1 / 2 - |t - 1 / 2| := by
        rcases le_total t (1 / 2) with hle | hle
        · rw [min_eq_left (by linarith), abs_of_nonpos (by linarith)]
          ring
        · rw [min_eq_right (by linarith), abs_of_nonneg (by linarith)]
          ring
      have habs : |((k : ℝ) + t) * h - ((k : ℝ) + 1 / 2) * h| = |t - 1 / 2| * h := by
        have h1 : ((k : ℝ) + t) * h - ((k : ℝ) + 1 / 2) * h = (t - 1 / 2) * h := by ring
        rw [h1, abs_mul, abs_of_pos hhpos]
      have hnonneg : 0 ≤ 1 / 2 - |t - 1 / 2| := by
        rw [← hmin]
        exact le_min ht0 (by linarith)
      simp only [vTent]
      rw [habs, hmin, max_eq_left (by nlinarith)]
      ring
    have hKpos : (0:ℝ) < (2:ℝ)^J := by positivity
    have hKh : ((2:ℝ)^J) * h = 1 := by
      rw [hh]
      exact mul_inv_cancel₀ (ne_of_gt hKpos)
    have hcastK : ((2 ^ J : ℕ) : ℝ) = (2:ℝ)^J := by norm_cast
    have hclA' : ∀ i : Fin q, cl a i = a i := by
      intro i
      dsimp only [cl]
      rw [min_eq_right (ha1 i), max_eq_right (ha0 i)]
    have hvTent_range : ∀ (y : ℝ) (k : ℕ), 0 < vTent h k y →
        (k : ℝ) < (2 : ℝ) ^ J * y ∧ (2 : ℝ) ^ J * y < (k : ℝ) + 1 := by
      intro y k hk
      have habs0 := (hvTent_pos k y).mp hk
      have habs := abs_lt.mp habs0
  
      have h1 : ((k : ℝ) + 1 / 2) * h - h / 2 < y := by linarith [habs.1]
      have h2 : y < ((k : ℝ) + 1 / 2) * h + h / 2 := by linarith [habs.2]
      have h3 : ((k : ℝ) + 1 / 2) * h - h / 2 = (k : ℝ) * h := by ring
      have h4 : ((k : ℝ) + 1 / 2) * h + h / 2 = ((k : ℝ) + 1) * h := by ring
      rw [h3] at h1
      rw [h4] at h2
      constructor
      · nlinarith [h1, hKh, hKpos]
      · nlinarith [h2, hKh, hKpos]
    have hcl_tt : ∀ (z : Fin q → ℝ) (i : Fin q),
        cl z i = (((kk z i : ℕ) : ℝ) + tt z i) * h := by
      intro z i
      have h1 : (((kk z i : ℕ) : ℝ) + tt z i) = ((2 : ℝ) ^ J) * cl z i := by
        simp only [tt]
        ring
      rw [h1, mul_comm ((2 : ℝ) ^ J) (cl z i), mul_assoc, hKh, mul_one]
    have hTheta_val : ∀ (η : Fin q → ℕ) (z : Fin q → ℝ), V z ≠ 0 →
        ThetaRaw η z = (-1 : ℝ) ^ (∑ i : Fin q, al i * kk z i) * ((2 : ℝ) ^ q)⁻¹ *
          (h ^ (r - q))⁻¹ *
            ((∑ ν : Fin q → Fin 2,
              (-1 : ℝ) ^ (∑ i : Fin q, η i * (kk z i + ((ν i : Fin 2) : ℕ))) * Psi z ν) / V z) := by
      intro η z hV
      simp only [ThetaRaw, if_neg hV]
  
    have hshift_real : ∀ (z : Fin q → ℝ) (i : Fin q) (ν : Fin q → Fin 2),
        cl z i - (((kk z i : ℕ) : ℝ) + ((ν i : Fin 2) : ℝ)) * h =
          h * (tt z i - ((ν i : Fin 2) : ℝ)) := by
      intro z i ν
      rw [hcl_tt z i]
      ring
    have hV_formula : ∀ z : Fin q → ℝ,
        V z = h ^ q * ∏ i : Fin q, min (tt z i) (1 - tt z i) := by
      intro z
      have hvT : ∀ i : Fin q, vTent h (kk z i) (cl z i) = h * min (tt z i) (1 - tt z i) := by
        intro i
        have h0 : 0 ≤ tt z i := by
          have hk : ((kk z i : ℕ) : ℝ) ≤ ((2 : ℝ) ^ J) * cl z i := Nat.floor_le (by positivity)
          simp only [tt]
          linarith
        have h1 : tt z i < 1 := by
          have hk : ((2 : ℝ) ^ J) * cl z i < ((kk z i : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
          simp only [tt]
          linarith
        have h2 := hvTent_formula (kk z i) (tt z i) h0 (le_of_lt h1)
        rw [← hcl_tt z i] at h2
        exact h2
      simp only [V]
      rw [Finset.prod_congr rfl (fun i _ => hvT i), Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    have htt_mem : ∀ (z : Fin q → ℝ) (i : Fin q), 0 ≤ tt z i ∧ tt z i < 1 := by
      intro z i
      have hk0 : ((kk z i : ℕ) : ℝ) ≤ ((2 : ℝ) ^ J) * cl z i := Nat.floor_le (by positivity)
      have hk1 : ((2 : ℝ) ^ J) * cl z i < ((kk z i : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
      simp only [tt]
      constructor <;> linarith
    have hvTent_k_eq : ∀ (y : ℝ) (k : ℕ), 0 < vTent h k y →
        k = ⌊((2 : ℝ) ^ J) * y⌋₊ := by
      intro y k hk
      have hr := hvTent_range y k hk
      have hfl_le : ((⌊((2 : ℝ) ^ J) * y⌋₊ : ℕ) : ℝ) ≤ ((2 : ℝ) ^ J) * y :=
        Nat.floor_le (by linarith [hr.1])
      have hfl_lt : ((2 : ℝ) ^ J) * y < ((⌊((2 : ℝ) ^ J) * y⌋₊ : ℕ) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have h3 : ((k + 1 : ℕ) : ℝ) ≤ ((⌊((2 : ℝ) ^ J) * y⌋₊ : ℕ) : ℝ) := by
          exact_mod_cast h
        push_cast at h3
        linarith [hr.2, hfl_le, h3]
      · have h3 : ((⌊((2 : ℝ) ^ J) * y⌋₊ + 1 : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) := by
          exact_mod_cast h
        push_cast at h3
        linarith [hr.1, hfl_lt, h3]
    have hkk_lt : ∀ (z : Fin q → ℝ), V z ≠ 0 → ∀ i : Fin q, kk z i < 2 ^ J := by
      intro z hV i
      have hfac : 0 < vTent h (kk z i) (cl z i) := by
        rcases lt_or_ge 0 (vTent h (kk z i) (cl z i)) with hlt0 | hle0
        · exact hlt0
        · have hz : vTent h (kk z i) (cl z i) = 0 := le_antisymm hle0 (le_max_right _ _)
          exact absurd (Finset.prod_eq_zero (Finset.mem_univ i) hz) hV
      have hr := hvTent_range (cl z i) (kk z i) hfac
      have hcl1 : cl z i ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have h1 : ((kk z i : ℕ) : ℝ) < (2 : ℝ) ^ J := by
        have h2 : (2 : ℝ) ^ J * cl z i ≤ (2 : ℝ) ^ J * 1 :=
          mul_le_mul_of_nonneg_left hcl1 (le_of_lt hKpos)
        linarith [hr.1, h2]
      have hcast : ((kk z i : ℕ) : ℝ) < ((2 ^ J : ℕ) : ℝ) := by
        rw [hcastK]
        exact h1
      exact_mod_cast hcast
    have hsum_zero : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ),
        (∀ i ∈ s, f i = 0) → ∑ i ∈ s, f i = 0 := by
      intro ι s f hf
      rw [Finset.sum_congr rfl hf]
      simp
    have hkill_tent : ∀ (z : Fin q → ℝ) (k : Fin q → Fin (2 ^ J)) (i : Fin q),
        ((k i : ℕ)) ≠ kk z i → (∏ j : Fin q, vTent h ((k j : ℕ)) (cl z j)) = 0 := by
      intro z k i hne
      have hz : vTent h ((k i : ℕ)) (cl z i) = 0 := by
        rcases lt_or_ge 0 (vTent h ((k i : ℕ)) (cl z i)) with hlt0 | hle0
        · exact absurd (hvTent_k_eq (cl z i) ((k i : ℕ)) hlt0) hne
        · exact le_antisymm hle0 (le_max_right _ _)
      exact Finset.prod_eq_zero (Finset.mem_univ i) hz
    have hk_sum_zero : ∀ (z : Fin q → ℝ), V z = 0 →
        ∀ (F : (Fin q → Fin (2 ^ J)) → ℝ),
          (∑ k : Fin q → Fin (2 ^ J),
            (∏ i : Fin q, vTent h ((k i : ℕ)) (cl z i)) * F k) = 0 := by
      intro z hV F
      apply hsum_zero
      intro k _
      by_cases hk : ∀ i : Fin q, ((k i : ℕ)) = kk z i
      · have hprod : (∏ i : Fin q, vTent h ((k i : ℕ)) (cl z i)) = 0 := by
          have h1 : (∏ i : Fin q, vTent h ((k i : ℕ)) (cl z i))
              = (∏ i : Fin q, vTent h (kk z i) (cl z i)) :=
            Finset.prod_congr rfl (fun i _ => by rw [hk i])
          rw [h1]
          exact hV
        rw [hprod, zero_mul]
      · push_neg at hk
        obtain ⟨i, hi⟩ := hk
        rw [hkill_tent z k i hi, zero_mul]
    have hV_min_ne : ∀ (z : Fin q → ℝ), V z ≠ 0 → ∀ i : Fin q,
        min (tt z i) (1 - tt z i) ≠ 0 := by
      intro z hV i
      have h1 : h ^ q * (∏ j ∈ (Finset.univ : Finset (Fin q)),
          min (tt z j) (1 - tt z j)) ≠ 0 := by
        rw [← hV_formula z]
        exact hV
      have h2 : (∏ j ∈ (Finset.univ : Finset (Fin q)), min (tt z j) (1 - tt z j)) ≠ 0 :=
        fun hz => h1 (by rw [hz, mul_zero])
      exact (Finset.prod_ne_zero_iff.mp h2) i (Finset.mem_univ i)
    have hV_tt_ne : ∀ (z : Fin q → ℝ), V z ≠ 0 → ∀ i : Fin q,
        0 < tt z i ∧ tt z i < 1 := by
      intro z hV i
      have hmn := hV_min_ne z hV i
      have h0 : 0 ≤ tt z i := (htt_mem z i).1
      have h1 : tt z i < 1 := (htt_mem z i).2
      have hpos : tt z i ≠ 0 := by
        intro h
        apply hmn
        rw [h]
        rw [min_eq_left (by linarith)]
      exact ⟨lt_of_le_of_ne h0 (Ne.symm hpos), h1⟩
    have hper : ∀ b : Fin (d - q) → Fin (2 ^ J + 1),
        (∑ τ' : Fin q → Fin (2 ^ J + 1),
          (partialDeriv f α (splitPt q h (fun i => ((τ' i : Fin (2 ^ J + 1)) : ℕ)) (fun _ => 0)
              (fun j => (((b j : Fin (2 ^ J + 1)) : ℕ) : ℝ) / ((2 : ℝ) ^ J))) /
            (midxFact α : ℝ)) *
            (∏ i : Fin q, psi (((2 : ℝ) ^ J) * a i -
              (((τ' i : Fin (2 ^ J + 1)) : ℕ) : ℝ))) *
            (∏ i : Fin q,
              (a i - (((τ' i : Fin (2 ^ J + 1)) : ℕ) : ℝ) * h) ^ (al i))) =
          h ^ (r - q) * (∑ η ∈ E, ThetaRaw η a *
            ∑ k : Fin q → Fin (2 ^ J),
              (∏ i : Fin q, vTent h ((k i : ℕ)) (a i)) *
                coefA (d := d) q h (fun w : Fin d → ℝ => partialDeriv f α w / (midxFact α : ℝ))
                  al η (fun i : Fin q => ((k i : ℕ)))
                  (fun j : Fin (d - q) => (((b j : Fin (2 ^ J + 1)) : ℕ) : ℝ) / ((2 : ℝ) ^ J))) := by
      intro b
      have hc := statopia_math_node_713799506_9d378bff d q hqd J hJ α f r b a ha0 ha1 hal hr
      simpa only [ThetaRaw,Psi,V,kk,tt,al,E,hh,hclA'] using hc
    have hnew : ∀ b : Fin (d - q) → Fin (2 ^ J + 1),
        (∑ τ' : Fin q → Fin (2 ^ J + 1),
          (partialDeriv f α (splitPt q h (fun i => ((τ' i : Fin (2 ^ J + 1)) : ℕ)) (fun _ => 0)
              (fun j => (((b j : Fin (2 ^ J + 1)) : ℕ) : ℝ) / ((2 : ℝ) ^ J))) /
            (midxFact α : ℝ)) *
            (∏ i : Fin q, psi (((2 : ℝ) ^ J) * a i -
              (((τ' i : Fin (2 ^ J + 1)) : ℕ) : ℝ))) *
            (∏ i : Fin q,
              (a i - (((τ' i : Fin (2 ^ J + 1)) : ℕ) : ℝ) * h) ^ (al i))) =
          h ^ (r - q) * (∑ η ∈ E, Theta η a *
            ∑ k : Fin q → Fin (2 ^ J),
              (∏ i : Fin q, vTent h ((k i : ℕ)) (a i)) *
                coefA (d := d) q h (fun w : Fin d → ℝ => partialDeriv f α w / (midxFact α : ℝ))
                  al η (fun i : Fin q => ((k i : ℕ)))
                  (fun j : Fin (d - q) => (((b j : Fin (2 ^ J + 1)) : ℕ) : ℝ) / ((2 : ℝ) ^ J))) := by
      intro b
      rw [hper b]
      congr 1
      apply Finset.sum_congr rfl
      intro eta heta
      let S : ℝ := ∑ k : Fin q→Fin (2^J), (∏ i : Fin q,vTent h (k i:ℕ) (a i)) *
        coefA q h (fun w:Fin d→ℝ=>partialDeriv f α w/(midxFact α:ℝ)) al eta
          (fun i=>(k i:ℕ)) (fun j:Fin (d-q)=>((b j:ℕ):ℝ)/(2:ℝ)^J)
      change ThetaRaw eta a*S=Theta eta a*S
      by_cases hV : V a=0
      · have hS : S=0 := by
          have hh0 := hk_sum_zero a hV
            (fun k : Fin q→Fin (2^J)=>coefA q h (fun w:Fin d→ℝ=>partialDeriv f α w/(midxFact α:ℝ)) al eta
              (fun i=>(k i:ℕ)) (fun j:Fin (d-q)=>((b j:ℕ):ℝ)/(2:ℝ)^J))
          simpa only[S,hclA'] using hh0
        rw [hS,mul_zero,mul_zero]
      · congr 1
        obtain ⟨et,_,rfl⟩ := Finset.mem_image.mp heta
        have hmod : (fun i:Fin q=>(⟨(et i:ℕ)%2,Nat.mod_lt _ (by norm_num)⟩:Fin 2))=et := by
          funext i
          apply Fin.ext
          exact Nat.mod_eq_of_lt (et i).isLt
        have hP : ∀nu:Fin q→Fin 2,Psi a nu=∏i:Fin q,
            nodalHat (tt a i-(nu i:ℝ))*(h*(tt a i-(nu i:ℝ)))^(al i) := by
          intro nu
          dsimp only[Psi]
          apply Finset.prod_congr rfl
          intro i _
          rw [hshift_real a i nu]
          rfl
        have hcell : ∀i:Fin q,((2^J:ℕ):ℝ)*cl a i=(kk a i:ℝ)+tt a i := by
          intro i
          rw [hcastK]
          dsimp only[tt]
          ring
        have H := source_theta_on_cell q (2^J) r (kk a) al
          (hkk_lt a hV) (fun i=>hαpos i) hsum et h hhpos (cl a) (tt a)
          (fun i=>(hV_tt_ne a hV i).1) (fun i=>(hV_tt_ne a hV i).2) hcell
        dsimp only[Theta]
        rw [hmod,hTheta_val _ _ hV,hV_formula a]
        simp_rw [hP]
        exact H
    have hclfun : cl a=a := funext hclA'
    simpa only [Theta,Psi,V,kk,tt,al,E,hh,hclA',hclfun] using hnew b0
  have source_geometric_active_reduction : ∀ (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : (d : ℝ) / 2 + 1 < s)
    (f : (Fin d → ℝ) → ℝ) (hf : f ∈ HolderClass d s 1)
    (J : ℕ) (hJ : 1 ≤ J)
    (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ min d (Nat.ceil s - 1))
    (α : Fin d → ℕ) (hα : midxNorm α = r)
    (q : ℕ) (hqd : q ≤ d) (hαq : ∀ i : Fin d, 0 < α i ↔ (i : ℕ) < q),
    ∃ (E : Finset (Fin q → ℕ)) (Theta : (Fin q → ℕ) → (Fin q → ℝ) → ℝ),
      (∀ η ∈ E, ∀ i : Fin q, η i ≤ 1) ∧
      (∀ η ∈ E, ∀ z : Fin q → ℝ, |Theta η z| ≤ 1) ∧
      (∀ x ∈ unitCube d,
        TKalpha (2 ^ J) f α x =
          (((2 : ℝ) ^ J)⁻¹) ^ (r - q) *
            (∑ η ∈ E, Theta η (actPart q x) *
              (∑ k : Fin q → Fin (2 ^ J),
                (∏ i : Fin q, vTent (((2 : ℝ) ^ J)⁻¹) ((k i : ℕ)) (actPart q x i)) *
                  (∑ b : Fin (d - q) → Fin (2 ^ J + 1),
                    (∏ j : Fin (d - q),
                        psi (((2 : ℝ) ^ J) * max 0 (min 1 ((pasPart q x) j)) -
                          ((b j : ℕ) : ℝ))) *
                      coefA (d := d) q (((2 : ℝ) ^ J)⁻¹)
                        (fun w : Fin d → ℝ => partialDeriv f α w / (midxFact α : ℝ))
                        (fun i : Fin q => α ⟨(i : ℕ), lt_of_lt_of_le i.isLt hqd⟩)
                        η (fun i : Fin q => ((k i : ℕ)))
                        (fun j : Fin (d - q) => ((b j : ℕ) : ℝ) / ((2 : ℝ) ^ J)))))
      ) ∧ (∀ (η:Fin q→ℕ) (z:Fin q→ℝ),Theta η z=sourceGeom q (2^J)
          (fun i:Fin q=>α ⟨(i:ℕ),lt_of_lt_of_le i.isLt hqd⟩)
          (fun i=>⟨η i%2,Nat.mod_lt _ (by norm_num)⟩) (fun i=>max 0 (min 1 (z i)))) ∧
      (∀η:Fin q→ℕ,Continuous (Theta η)) := by
    /- @proof-region region.target-node.session.50831423f2f4d1c6 begin -/
    intro d hd s hs f hf J hJ r hr1 hr2 α hα q hqd hαq
    classical
    set h : ℝ := (((2 : ℝ) ^ J))⁻¹ with hh
    let al : Fin q → ℕ := fun i => α ⟨(i : ℕ), lt_of_lt_of_le i.isLt hqd⟩
    let E : Finset (Fin q → ℕ) :=
      (Finset.univ : Finset (Fin q → Fin 2)).image (fun m i => ((m i : Fin 2) : ℕ))
    let cl : (Fin q → ℝ) → Fin q → ℝ := fun z i => max 0 (min 1 (z i))
    let kk : (Fin q → ℝ) → Fin q → ℕ := fun z i => ⌊((2 : ℝ) ^ J) * cl z i⌋₊
    let tt : (Fin q → ℝ) → Fin q → ℝ :=
      fun z i => ((2 : ℝ) ^ J) * cl z i - ((kk z i : ℕ) : ℝ)
    let Psi : (Fin q → ℝ) → (Fin q → Fin 2) → ℝ := fun z ν =>
      ∏ i : Fin q,
        psi (tt z i - ((ν i : Fin 2) : ℝ)) *
          (cl z i - (((kk z i : ℕ) : ℝ) + ((ν i : Fin 2) : ℝ)) * h) ^ (al i)
    let V : (Fin q → ℝ) → ℝ := fun z => ∏ i : Fin q, vTent h (kk z i) (cl z i)
    let Theta : (Fin q→ℕ)→(Fin q→ℝ)→ℝ := fun η z=>
      sourceGeom q (2^J) al
        (fun i=>⟨η i%2,Nat.mod_lt _ (by norm_num)⟩) (cl z)
    have hαzero : ∀ j : Fin d, q ≤ (j : ℕ) → α j = 0 := by
      intro j hj
      by_contra hne
      have hpos : 0 < α j := Nat.pos_of_ne_zero hne
      have := (hαq j).mp hpos
      omega
    have hαpos : ∀ i : Fin q, 1 ≤ α ⟨(i : ℕ), lt_of_lt_of_le i.isLt hqd⟩ := by
      intro i
      have hpos : 0 < α ⟨(i : ℕ), lt_of_lt_of_le i.isLt hqd⟩ := (hαq _).mpr i.isLt
      omega
    have hhpos : 0 < h := by
      rw [hh]
      positivity
    have hKpos : (0:ℝ) < (2:ℝ)^J := by positivity
    have hsplit_sum : ∀ (n : ℕ) (β : Fin n → ℕ) (q : ℕ) (hq : q ≤ n),
        (∀ j : Fin n, 0 < β j → (j : ℕ) < q) →
        ∑ i : Fin q, β ⟨(i : ℕ), lt_of_lt_of_le i.isLt hq⟩ = ∑ j : Fin n, β j := by
      intro n
      induction n with
      | zero =>
          intro β q hq hsupp
          have hq0 : q = 0 := Nat.le_zero.mp hq
          subst hq0
          simp
      | succ n ih =>
          intro β q hq hsupp
          rcases lt_or_ge q (n + 1) with hlt | hge
          · have hqn : q ≤ n := Nat.lt_succ_iff.mp hlt
            have hlast : β (Fin.last n) = 0 := by
              by_contra hne
              have hpos : 0 < β (Fin.last n) := Nat.pos_of_ne_zero hne
              have hltq := hsupp (Fin.last n) hpos
              have hval : (n : ℕ) < q := by simpa using hltq
              omega
            rw [Fin.sum_univ_castSucc, hlast, add_zero]
            exact ih (fun j : Fin n => β j.castSucc) q hqn (fun j hj => by
              have := hsupp j.castSucc hj
              simpa using this)
          · have hqeq : q = n + 1 := le_antisymm hq hge
            subst hqeq
            exact Finset.sum_congr rfl (fun i _ => rfl)
    have hsum : ∑ i : Fin q, al i = r := by
      have hkey := hsplit_sum d α q hqd (fun j hj => (hαq j).mp hj)
      have hmid : (∑ j : Fin d, α j) = r := by
        rw [← hα]
        rfl
      show ∑ i : Fin q, α ⟨(i : ℕ), lt_of_lt_of_le i.isLt hqd⟩ = r
      rw [hkey, hmid]
    refine ⟨E, Theta, ?_, ?_, ?_, ?_, ?_⟩
    · rintro η hη i
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hη
      simpa using Nat.le_of_lt_succ (m i).isLt
    · intro η hη z
      exact sourceGeom_bound q (2^J) (by positivity) al
        (fun i=>⟨η i%2,Nat.mod_lt _ (by norm_num)⟩) (cl z)
        (fun i=>⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩)
    · intro x hx
      simp only [unitCube, Set.mem_Icc] at hx
      have hx0 : ∀ i : Fin d, 0 ≤ x i := fun i => hx.1 i
      have hx1 : ∀ i : Fin d, x i ≤ 1 := fun i => hx.2 i
      have hclA : ∀ i : Fin q, max 0 (min 1 (actPart q x i)) = actPart q x i := by
        intro i
        have hd1 : (i : ℕ) < d := lt_of_lt_of_le i.isLt hqd
        have h0 : 0 ≤ actPart q x i := by
          simp only [actPart, dif_pos hd1]
          exact hx0 ⟨(i : ℕ), hd1⟩
        have h1 : actPart q x i ≤ 1 := by
          simp only [actPart, dif_pos hd1]
          exact hx1 ⟨(i : ℕ), hd1⟩
        rw [min_eq_right h1, max_eq_right h0]
      have hclP : ∀ j : Fin (d - q), max 0 (min 1 (pasPart q x j)) = pasPart q x j := by
        intro j
        have hdj : q + (j : ℕ) < d := by
          have := j.isLt
          omega
        have h0 : 0 ≤ pasPart q x j := by
          simp only [pasPart, dif_pos hdj]
          exact hx0 ⟨q + (j : ℕ), hdj⟩
        have h1 : pasPart q x j ≤ 1 := by
          simp only [pasPart, dif_pos hdj]
          exact hx1 ⟨q + (j : ℕ), hdj⟩
        rw [min_eq_right h1, max_eq_right h0]
      have hclA' : ∀ i : Fin q, cl (actPart q x) i = actPart q x i := fun i => hclA i
  
      have hsplit_pass : ∀ (F : Fin d → ℝ),
          (∏ j : Fin d, F j) =
            (∏ j ∈ (Finset.univ.filter (fun j : Fin d => (j : ℕ) < q)), F j) *
              ∏ j ∈ (Finset.univ.filter (fun j : Fin d => ¬ ((j : ℕ) < q))), F j := by
        intro F
        exact (Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin d)))
          (p := fun j : Fin d => (j : ℕ) < q) (f := F)).symm
      have hfilter_prod : ∀ (n : ℕ) (F : Fin n → ℝ) (m : ℕ) (hm : m ≤ n),
          (∏ j ∈ (Finset.univ.filter (fun j : Fin n => (j : ℕ) < m)), F j) =
            ∏ i : Fin m, F ⟨(i : ℕ), lt_of_lt_of_le i.isLt hm⟩ := by
        intro n
        induction n with
        | zero =>
            intro F m hm
            have hm0 : m = 0 := Nat.le_zero.mp hm
            subst hm0
            simp
        | succ n ih =>
            intro F m hm
            rcases lt_or_ge m (n + 1) with hlt | hge
            · have hmn : m ≤ n := Nat.lt_succ_iff.mp hlt
              have hset : (Finset.univ.filter (fun j : Fin (n + 1) => (j : ℕ) < m)) =
                  (Finset.univ.filter (fun j : Fin n => (j : ℕ) < m)).map Fin.castSuccEmb := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
                constructor
                · intro hj
                  have hjn : (j : ℕ) < n := by omega
                  exact ⟨⟨(j : ℕ), hjn⟩, by simpa using hj, Fin.ext rfl⟩
                · rintro ⟨a, ha, hcast⟩
                  rw [← hcast]
                  simpa using ha
              rw [hset, Finset.prod_map]
              exact ih (fun j : Fin n => F (Fin.castSuccEmb j)) m hmn
            · have hmeq : m = n + 1 := le_antisymm hm hge
              subst hmeq
              rw [Finset.filter_true_of_mem (fun j _ => j.isLt)]
  
  
  
      have hmono : ∀ (τ : Fin d → Fin (2 ^ J + 1)),
          monomial (x - gridPt (2 ^ J) (fun j => ((τ j : Fin (2 ^ J + 1)) : ℕ))) α =
            ∏ i : Fin q, (actPart q x i -
              (((τ ⟨(i : ℕ), lt_of_lt_of_le i.isLt hqd⟩ : Fin (2 ^ J + 1)) : ℕ) : ℝ) * h) ^ (al i) := by
        intro τ
        have hpass1 : (∏ j ∈ (Finset.univ.filter (fun j : Fin d => ¬ ((j : ℕ) < q))),
            (x - gridPt (2 ^ J) (fun j => ((τ j : Fin (2 ^ J + 1)) : ℕ))) j ^ α j) = 1 := by
          apply Finset.prod_eq_one
          intro j hj
          rw [Finset.mem_filter] at hj
          have hz : α j = 0 := hαzero j (by omega)
          rw [hz, pow_zero]
        have hact1 : (∏ j ∈ (Finset.univ.filter (fun j : Fin d => (j : ℕ) < q)),
            (x - gridPt (2 ^ J) (fun j => ((τ j : Fin (2 ^ J + 1)) : ℕ))) j ^ α j)
            = ∏ i : Fin q, ((x - gridPt (2 ^ J) (fun j => ((τ j : Fin (2 ^ J + 1)) : ℕ)))
                ⟨(i : ℕ), lt_of_lt_of_le i.isLt hqd⟩) ^ (al i) :=
          hfilter_prod d (fun j => (x - gridPt (2 ^ J) (fun j => ((τ j : Fin (2 ^ J + 1)) : ℕ))) j ^ α j) q hqd
        have hpt : ∀ i : Fin q,
            (x - gridPt (2 ^ J) (fun j => ((τ j : Fin (2 ^ J + 1)) : ℕ)))
                ⟨(i : ℕ), lt_of_lt_of_le i.isLt hqd⟩
              = actPart q x i - (((τ ⟨(i : ℕ), lt_of_lt_of_le i.isLt hqd⟩ : Fin (2 ^ J + 1)) : ℕ) : ℝ) * h := by
          intro i
          have hd1 : (i : ℕ) < d := lt_of_lt_of_le i.isLt hqd
          simp only [Pi.sub_apply, gridPt, actPart, dif_pos hd1, hh, div_eq_mul_inv]
          push_cast
          ring
        show (∏ j : Fin d, (x - gridPt (2 ^ J) (fun j => ((τ j : Fin (2 ^ J + 1)) : ℕ))) j ^ α j) = _
        rw [hsplit_pass (fun j => (x - gridPt (2 ^ J) (fun j => ((τ j : Fin (2 ^ J + 1)) : ℕ))) j ^ α j)]
        rw [hpass1, mul_one, hact1]
        apply Finset.prod_congr rfl
        intro i _
        rw [hpt i]
      have hgrid_split : ∀ (τ : Fin d → Fin (2 ^ J + 1)) (k ν : Fin q → ℕ) (z : Fin (d - q) → ℝ),
          (∀ i : Fin q,
            ((τ ⟨(i : ℕ), lt_of_lt_of_le i.isLt hqd⟩ : Fin (2 ^ J + 1)) : ℕ) = k i + ν i) →
          (∀ j : Fin (d - q),
            (((τ ⟨q + (j : ℕ), by omega⟩ : Fin (2 ^ J + 1)) : ℕ) : ℝ) / ((2 ^ J : ℕ) : ℝ) = z j) →
          gridPt (2 ^ J) (fun j => ((τ j : Fin (2 ^ J + 1)) : ℕ)) = splitPt q h k ν z := by
        intro τ k ν z hact hpas
        funext i
        have hcast : (((2 : ℕ) ^ J : ℕ) : ℝ) = ((2 : ℝ) ^ J) := by push_cast; ring
        by_cases hi : (i : ℕ) < q
        · have hτ : ((τ i : Fin (2 ^ J + 1)) : ℕ) = k ⟨(i : ℕ), hi⟩ + ν ⟨(i : ℕ), hi⟩ :=
            hact ⟨(i : ℕ), hi⟩
          simp only [splitPt, dif_pos hi, gridPt]
          rw [hcast, hτ, hh, div_eq_mul_inv]
          push_cast
          ring
        · have hieq : i = (⟨q + ((i : ℕ) - q), by omega⟩ : Fin d) := by
            apply Fin.ext
            show (i : ℕ) = q + ((i : ℕ) - q)
            omega
          simp only [splitPt, dif_neg hi, gridPt]
          have hnum : ((τ i : Fin (2 ^ J + 1)) : ℕ) =
              ((τ ⟨q + ((i : ℕ) - q), by omega⟩ : Fin (2 ^ J + 1)) : ℕ) :=
            congrArg (fun a : Fin d => ((τ a : Fin (2 ^ J + 1)) : ℕ)) hieq
          rw [hnum]
          exact hpas ⟨(i : ℕ) - q, by omega⟩
      have hxact : ∀ i : Fin q, x ⟨(i : ℕ), lt_of_lt_of_le i.isLt hqd⟩ = actPart q x i := by
        intro i
        have hd1 : (i : ℕ) < d := lt_of_lt_of_le i.isLt hqd
        simp only [actPart, dif_pos hd1]
      have hxpas : ∀ j : Fin (d - q), x ⟨q + (j : ℕ), by omega⟩ = pasPart q x j := by
        intro j
        have hdj : q + (j : ℕ) < d := by
          have := j.isLt
          omega
        simp only [pasPart, dif_pos hdj]
      have hPsiK_split : ∀ (τ : Fin d → Fin (2 ^ J + 1)),
          PsiK (2 ^ J) (fun j => ((τ j : Fin (2 ^ J + 1)) : ℕ)) x =
            (∏ j ∈ (Finset.univ.filter (fun j : Fin d => (j : ℕ) < q)),
              psi (((2 ^ J : ℕ) : ℝ) * x j - (((τ j : Fin (2 ^ J + 1)) : ℕ) : ℝ))) *
            ∏ j ∈ (Finset.univ.filter (fun j : Fin d => ¬ ((j : ℕ) < q))),
              psi (((2 ^ J : ℕ) : ℝ) * x j - (((τ j : Fin (2 ^ J + 1)) : ℕ) : ℝ)) := by
        intro τ
        show (∏ j : Fin d,
          psi (((2 ^ J : ℕ) : ℝ) * x j - (((τ j : Fin (2 ^ J + 1)) : ℕ) : ℝ))) = _
        exact hsplit_pass (fun j =>
          psi (((2 ^ J : ℕ) : ℝ) * x j - (((τ j : Fin (2 ^ J + 1)) : ℕ) : ℝ)))
      have hcastK : ((2 ^ J : ℕ) : ℝ) = ((2 : ℝ) ^ J) := by push_cast; ring
      have hPsiK_act : ∀ (τ : Fin d → Fin (2 ^ J + 1)),
          (∏ j ∈ (Finset.univ.filter (fun j : Fin d => (j : ℕ) < q)),
            psi (((2 ^ J : ℕ) : ℝ) * x j - (((τ j : Fin (2 ^ J + 1)) : ℕ) : ℝ)))
          = ∏ i : Fin q, psi (((2 : ℝ) ^ J) * actPart q x i -
              (((τ ⟨(i : ℕ), lt_of_lt_of_le i.isLt hqd⟩ : Fin (2 ^ J + 1)) : ℕ) : ℝ)) := by
        intro τ
        rw [hfilter_prod d (fun j =>
          psi (((2 ^ J : ℕ) : ℝ) * x j - (((τ j : Fin (2 ^ J + 1)) : ℕ) : ℝ))) q hqd]
        apply Finset.prod_congr rfl
        intro i _
        rw [hcastK, hxact i]
      have htau_split : ∀ (F : (Fin d → Fin (2 ^ J + 1)) → ℝ),
          (∑ τ : Fin d → Fin (2 ^ J + 1), F τ) =
            ∑ τ' : Fin q → Fin (2 ^ J + 1), ∑ b : Fin (d - q) → Fin (2 ^ J + 1),
              F (fun i => if hi : (i : ℕ) < q then τ' ⟨(i : ℕ), hi⟩
                          else b ⟨(i : ℕ) - q, by omega⟩) := by
        intro F
        let φ : (Fin d → Fin (2 ^ J + 1)) →
            ((Fin q → Fin (2 ^ J + 1)) × (Fin (d - q) → Fin (2 ^ J + 1))) :=
          fun τ => (fun i => τ ⟨(i : ℕ), lt_of_lt_of_le i.isLt hqd⟩,
                    fun j => τ ⟨q + (j : ℕ), by omega⟩)
        let ψ : ((Fin q → Fin (2 ^ J + 1)) × (Fin (d - q) → Fin (2 ^ J + 1))) →
            (Fin d → Fin (2 ^ J + 1)) :=
          fun p => fun i => if hi : (i : ℕ) < q then p.1 ⟨(i : ℕ), hi⟩
                            else p.2 ⟨(i : ℕ) - q, by omega⟩
        have hleft : ∀ τ, ψ (φ τ) = τ := by
          intro τ
          funext i
          by_cases hi : (i : ℕ) < q
          · simp only [ψ, φ, dif_pos hi]
          · have hsub : q + ((i : ℕ) - q) = (i : ℕ) := by omega
            simp only [ψ, φ, dif_neg hi]
            exact congrArg τ (Fin.ext hsub)
        have hright : ∀ p, φ (ψ p) = p := by
          rintro ⟨a, b⟩
          have hcomp1 : (fun i : Fin q => ψ (a, b) ⟨(i : ℕ), lt_of_lt_of_le i.isLt hqd⟩) = a := by
            funext i
            simp only [ψ, dif_pos i.isLt]
  
          have hcomp2 : (fun j : Fin (d - q) => ψ (a, b) ⟨q + (j : ℕ), by omega⟩) = b := by
            funext j
            have hlt : ¬ (q + (j : ℕ) < q) := by omega
            simp only [ψ, dif_neg hlt]
            exact congrArg b (Fin.ext (Nat.add_sub_cancel_left q (j : ℕ)))
          exact Prod.ext hcomp1 hcomp2
        let e : (Fin d → Fin (2 ^ J + 1)) ≃
            ((Fin q → Fin (2 ^ J + 1)) × (Fin (d - q) → Fin (2 ^ J + 1))) :=
          { toFun := φ, invFun := ψ, left_inv := hleft, right_inv := hright }
        have hsep : (∑ τ : Fin d → Fin (2 ^ J + 1), F τ) =
            ∑ p : (Fin q → Fin (2 ^ J + 1)) × (Fin (d - q) → Fin (2 ^ J + 1)),
              F (ψ p) :=
          Fintype.sum_equiv e F (fun p => F (ψ p)) (fun τ => by
            show F τ = F (ψ (φ τ))
            rw [hleft τ])
        rw [hsep]
        exact Fintype.sum_prod_type (f := fun p : (Fin q → Fin (2 ^ J + 1)) ×
          (Fin (d - q) → Fin (2 ^ J + 1)) => F (ψ p))
      have hfilter_prod_not : ∀ (n : ℕ) (F : Fin n → ℝ) (m : ℕ) (hm : m ≤ n),
          (∏ j ∈ (Finset.univ.filter (fun j : Fin n => ¬ ((j : ℕ) < m))), F j) =
            ∏ i : Fin (n - m), F (⟨m + (i : ℕ), by omega⟩ : Fin n) := by
        intro n F m hm
        let emb : Fin (n - m) ↪ Fin n :=
          ⟨fun (i : Fin (n - m)) => ⟨m + (i : ℕ), by
            have hi := i.isLt
            omega⟩,
           fun x y hxy => by
             have h : m + (x : ℕ) = m + (y : ℕ) := by
               simpa using congrArg (fun z : Fin n => (z : ℕ)) hxy
             exact Fin.ext (by omega)⟩
        have hval : ∀ (i : Fin (n - m)), ((emb i : Fin n) : ℕ) = m + (i : ℕ) := fun i => rfl
  
        have hset : (Finset.univ.filter (fun j : Fin n => ¬ ((j : ℕ) < m))) =
            (Finset.univ : Finset (Fin (n - m))).map emb := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · intro hj
            have hlt : (j : ℕ) - m < n - m := by omega
            refine ⟨(⟨(j : ℕ) - m, hlt⟩ : Fin (n - m)), ?_⟩
            have hv := hval (⟨(j : ℕ) - m, hlt⟩ : Fin (n - m))
            have hred : ((⟨(j : ℕ) - m, hlt⟩ : Fin (n - m)) : ℕ) = (j : ℕ) - m := rfl
            apply Fin.ext
            rw [hv, hred]
            show m + ((j : ℕ) - m) = (j : ℕ)
            omega
          · rintro ⟨i, hi⟩
            have h : m + (i : ℕ) = (j : ℕ) := by
              rw [← hval i]
              exact congrArg (fun z : Fin n => (z : ℕ)) hi
            show ¬ ((j : ℕ) < m)
            omega
        rw [hset, Finset.prod_map]
        apply Finset.prod_congr rfl
        intro i _
        apply congrArg F
        apply Fin.ext
        exact hval i
      have hPsiK_pas : ∀ (τ : Fin d → Fin (2 ^ J + 1)),
          (∏ j ∈ (Finset.univ.filter (fun j : Fin d => ¬ ((j : ℕ) < q))),
            psi (((2 ^ J : ℕ) : ℝ) * x j - (((τ j : Fin (2 ^ J + 1)) : ℕ) : ℝ)))
          = ∏ j : Fin (d - q), psi (((2 : ℝ) ^ J) * pasPart q x j -
              (((τ ⟨q + (j : ℕ), by omega⟩ : Fin (2 ^ J + 1)) : ℕ) : ℝ)) := by
        intro τ
        rw [hfilter_prod_not d (fun j =>
          psi (((2 ^ J : ℕ) : ℝ) * x j - (((τ j : Fin (2 ^ J + 1)) : ℕ) : ℝ))) q hqd]
        apply Finset.prod_congr rfl
        intro j _
        rw [hcastK, hxpas j]
      let cmb : (Fin q → Fin (2 ^ J + 1)) → (Fin (d - q) → Fin (2 ^ J + 1)) →
          (Fin d → Fin (2 ^ J + 1)) :=
        fun τ' b => fun i => if hi : (i : ℕ) < q then τ' ⟨(i : ℕ), hi⟩
                            else b ⟨(i : ℕ) - q, by omega⟩
      have hcmbA : ∀ (τ' : Fin q → Fin (2 ^ J + 1)) (b : Fin (d - q) → Fin (2 ^ J + 1))
          (i : Fin q), cmb τ' b ⟨(i : ℕ), lt_of_lt_of_le i.isLt hqd⟩ = τ' i := by
        intro τ' b i
        simp only [cmb, dif_pos i.isLt]
      have hcmbP : ∀ (τ' : Fin q → Fin (2 ^ J + 1)) (b : Fin (d - q) → Fin (2 ^ J + 1))
          (j : Fin (d - q)), cmb τ' b ⟨q + (j : ℕ), by omega⟩ = b j := by
        intro τ' b j
        have hlt : ¬ (q + (j : ℕ) < q) := by omega
        simp only [cmb, dif_neg hlt]
        exact congrArg b (Fin.ext (Nat.add_sub_cancel_left q (j : ℕ)))
      have hPsiK_full : ∀ (τ' : Fin q → Fin (2 ^ J + 1)) (b : Fin (d - q) → Fin (2 ^ J + 1)),
          PsiK (2 ^ J) (fun j => ((cmb τ' b j : Fin (2 ^ J + 1)) : ℕ)) x =
            (∏ i : Fin q, psi (((2 : ℝ) ^ J) * actPart q x i -
                (((τ' i : Fin (2 ^ J + 1)) : ℕ) : ℝ))) *
              ∏ j : Fin (d - q), psi (((2 : ℝ) ^ J) * pasPart q x j -
                (((b j : Fin (2 ^ J + 1)) : ℕ) : ℝ)) := by
        intro τ' b
        rw [hPsiK_split (cmb τ' b), hPsiK_act (cmb τ' b), hPsiK_pas (cmb τ' b)]
        congr 1
        · apply Finset.prod_congr rfl
          intro i _
          rw [congrArg (fun a : Fin (2 ^ J + 1) => ((a : ℕ) : ℝ)) (hcmbA τ' b i)]
        · apply Finset.prod_congr rfl
          intro j _
          rw [congrArg (fun a : Fin (2 ^ J + 1) => ((a : ℕ) : ℝ)) (hcmbP τ' b j)]
      have hmono_full : ∀ (τ' : Fin q → Fin (2 ^ J + 1)) (b : Fin (d - q) → Fin (2 ^ J + 1)),
          monomial (x - gridPt (2 ^ J) (fun j => ((cmb τ' b j : Fin (2 ^ J + 1)) : ℕ))) α =
            ∏ i : Fin q,
              (actPart q x i - (((τ' i : Fin (2 ^ J + 1)) : ℕ) : ℝ) * h) ^ (al i) := by
        intro τ' b
        rw [hmono (cmb τ' b)]
        apply Finset.prod_congr rfl
        intro i _
        rw [congrArg (fun a : Fin (2 ^ J + 1) => ((a : ℕ) : ℝ)) (hcmbA τ' b i)]
      have hPt_cmb : ∀ (τ' : Fin q → Fin (2 ^ J + 1)) (b : Fin (d - q) → Fin (2 ^ J + 1)),
          gridPt (2 ^ J) (fun j => ((cmb τ' b j : Fin (2 ^ J + 1)) : ℕ)) =
            splitPt q h (fun i => ((τ' i : Fin (2 ^ J + 1)) : ℕ)) (fun _ => 0)
              (fun j => (((b j : Fin (2 ^ J + 1)) : ℕ) : ℝ) / ((2 : ℝ) ^ J)) := by
        intro τ' b
        refine hgrid_split (cmb τ' b) (fun i => ((τ' i : Fin (2 ^ J + 1)) : ℕ)) (fun _ => 0)
          (fun j => (((b j : Fin (2 ^ J + 1)) : ℕ) : ℝ) / ((2 : ℝ) ^ J)) ?_ ?_
        · intro i
          rw [congrArg (fun a : Fin (2 ^ J + 1) => (a : ℕ)) (hcmbA τ' b i)]
          simp
  
        · intro j
          rw [congrArg (fun a : Fin (2 ^ J + 1) => ((a : ℕ) : ℝ)) (hcmbP τ' b j), hcastK]
      have hTK_summand : ∀ (τ' : Fin q → Fin (2 ^ J + 1)) (b : Fin (d - q) → Fin (2 ^ J + 1)),
          (partialDeriv f α (gridPt (2 ^ J) (fun j => ((cmb τ' b j : Fin (2 ^ J + 1)) : ℕ))) /
              (midxFact α : ℝ)) *
            PsiK (2 ^ J) (fun j => ((cmb τ' b j : Fin (2 ^ J + 1)) : ℕ)) x *
            monomial (x - gridPt (2 ^ J) (fun j => ((cmb τ' b j : Fin (2 ^ J + 1)) : ℕ))) α =
            (partialDeriv f α (splitPt q h (fun i => ((τ' i : Fin (2 ^ J + 1)) : ℕ)) (fun _ => 0)
                (fun j => (((b j : Fin (2 ^ J + 1)) : ℕ) : ℝ) / ((2 : ℝ) ^ J))) /
              (midxFact α : ℝ)) *
              (∏ i : Fin q, psi (((2 : ℝ) ^ J) * actPart q x i -
                (((τ' i : Fin (2 ^ J + 1)) : ℕ) : ℝ))) *
              (∏ j : Fin (d - q), psi (((2 : ℝ) ^ J) * pasPart q x j -
                (((b j : Fin (2 ^ J + 1)) : ℕ) : ℝ))) *
              (∏ i : Fin q,
                (actPart q x i - (((τ' i : Fin (2 ^ J + 1)) : ℕ) : ℝ) * h) ^ (al i)) := by
        intro τ' b
        rw [hPsiK_full τ' b, hmono_full τ' b, hPt_cmb τ' b]
        ring
      have hTK_split : TKalpha (2 ^ J) f α x =
          ∑ τ' : Fin q → Fin (2 ^ J + 1), ∑ b : Fin (d - q) → Fin (2 ^ J + 1),
            (partialDeriv f α (splitPt q h (fun i => ((τ' i : Fin (2 ^ J + 1)) : ℕ)) (fun _ => 0)
                (fun j => (((b j : Fin (2 ^ J + 1)) : ℕ) : ℝ) / ((2 : ℝ) ^ J))) /
              (midxFact α : ℝ)) *
  
              (∏ i : Fin q, psi (((2 : ℝ) ^ J) * actPart q x i -
                (((τ' i : Fin (2 ^ J + 1)) : ℕ) : ℝ))) *
              (∏ j : Fin (d - q), psi (((2 : ℝ) ^ J) * pasPart q x j -
                (((b j : Fin (2 ^ J + 1)) : ℕ) : ℝ))) *
              (∏ i : Fin q,
                (actPart q x i - (((τ' i : Fin (2 ^ J + 1)) : ℕ) : ℝ) * h) ^ (al i)) := by
        unfold TKalpha
        rw [htau_split (fun τ : Fin d → Fin (2 ^ J + 1) =>
          (partialDeriv f α (gridPt (2 ^ J) (fun j => ((τ j : Fin (2 ^ J + 1)) : ℕ))) /
              (midxFact α : ℝ)) *
            PsiK (2 ^ J) (fun j => ((τ j : Fin (2 ^ J + 1)) : ℕ)) x *
            monomial (x - gridPt (2 ^ J) (fun j => ((τ j : Fin (2 ^ J + 1)) : ℕ))) α)]
        apply Finset.sum_congr rfl
        intro τ' _
        apply Finset.sum_congr rfl
        intro b _
        exact hTK_summand τ' b
      have hTK_bsum : TKalpha (2 ^ J) f α x =
          ∑ b : Fin (d - q) → Fin (2 ^ J + 1),
            (∏ j : Fin (d - q), psi (((2 : ℝ) ^ J) * pasPart q x j -
                (((b j : Fin (2 ^ J + 1)) : ℕ) : ℝ))) *
              ∑ τ' : Fin q → Fin (2 ^ J + 1),
                (partialDeriv f α (splitPt q h (fun i => ((τ' i : Fin (2 ^ J + 1)) : ℕ)) (fun _ => 0)
                    (fun j => (((b j : Fin (2 ^ J + 1)) : ℕ) : ℝ) / ((2 : ℝ) ^ J))) /
                  (midxFact α : ℝ)) *
                  (∏ i : Fin q, psi (((2 : ℝ) ^ J) * actPart q x i -
                    (((τ' i : Fin (2 ^ J + 1)) : ℕ) : ℝ))) *
                  (∏ i : Fin q,
                    (actPart q x i - (((τ' i : Fin (2 ^ J + 1)) : ℕ) : ℝ) * h) ^ (al i)) := by
        rw [hTK_split, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro τ' _
        ring
      have hrearr : ∀ {ι κ υ : Type} (s : Finset ι) (t : Finset κ) (u : Finset υ)
          (T : ι → ℝ) (P : κ → ℝ) (W : υ → ℝ) (c : ι → κ → υ → ℝ),
          (∑ η ∈ s, T η * (∑ k ∈ t, P k * ∑ b ∈ u, W b * c η k b)) =
            ∑ b ∈ u, W b * ∑ η ∈ s, T η * ∑ k ∈ t, P k * c η k b := by
        intro ι κ υ s t u T P W c
        have hL : (∑ η ∈ s, T η * (∑ k ∈ t, P k * ∑ b ∈ u, W b * c η k b))
            = ∑ η ∈ s, ∑ k ∈ t, ∑ b ∈ u, T η * (P k * (W b * c η k b)) := by
          apply Finset.sum_congr rfl
          intro η _
          simp only [Finset.mul_sum]
        have hR : (∑ b ∈ u, W b * ∑ η ∈ s, T η * ∑ k ∈ t, P k * c η k b)
            = ∑ b ∈ u, ∑ η ∈ s, ∑ k ∈ t, T η * (P k * (W b * c η k b)) := by
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro η _
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
        rw [hL, hR]
        calc ∑ η ∈ s, ∑ k ∈ t, ∑ b ∈ u, T η * (P k * (W b * c η k b))
            = ∑ η ∈ s, ∑ b ∈ u, ∑ k ∈ t, T η * (P k * (W b * c η k b)) :=
              Finset.sum_congr rfl (fun η _ => Finset.sum_comm)
          _ = ∑ b ∈ u, ∑ η ∈ s, ∑ k ∈ t, T η * (P k * (W b * c η k b)) := Finset.sum_comm
      simp only [hclP]
      have hper : ∀ b : Fin (d - q) → Fin (2 ^ J + 1),
          (∑ τ' : Fin q → Fin (2 ^ J + 1),
            (partialDeriv f α (splitPt q h (fun i => ((τ' i : Fin (2 ^ J + 1)) : ℕ)) (fun _ => 0)
                (fun j => (((b j : Fin (2 ^ J + 1)) : ℕ) : ℝ) / ((2 : ℝ) ^ J))) /
              (midxFact α : ℝ)) *
              (∏ i : Fin q, psi (((2 : ℝ) ^ J) * actPart q x i -
                (((τ' i : Fin (2 ^ J + 1)) : ℕ) : ℝ))) *
              (∏ i : Fin q,
                (actPart q x i - (((τ' i : Fin (2 ^ J + 1)) : ℕ) : ℝ) * h) ^ (al i))) =
            h ^ (r - q) * (∑ η ∈ E, Theta η (actPart q x) *
              ∑ k : Fin q → Fin (2 ^ J),
                (∏ i : Fin q, vTent h ((k i : ℕ)) (actPart q x i)) *
                  coefA (d := d) q h (fun w : Fin d → ℝ => partialDeriv f α w / (midxFact α : ℝ))
                    al η (fun i : Fin q => ((k i : ℕ)))
                    (fun j : Fin (d - q) => (((b j : Fin (2 ^ J + 1)) : ℕ) : ℝ) / ((2 : ℝ) ^ J))) := by
        intro b
        have hchild := raw_active_source_factorization d q hqd J hJ α f r b (actPart q x)
          (fun i => by rw [← hclA' i]; exact le_max_left _ _)
          (fun i => by rw [← hclA' i]; exact max_le zero_le_one (min_le_left _ _))
          (fun i => by have hp := hαpos i; omega) hsum.symm
        have hclfun : cl (actPart q x)=actPart q x := funext hclA'
        simpa only [Theta,al,E,hh,hclfun] using hchild
  
  
  
  
  
      rw [hTK_bsum]
      rw [hrearr E (Finset.univ : Finset (Fin q → Fin (2 ^ J)))
        (Finset.univ : Finset (Fin (d - q) → Fin (2 ^ J + 1)))
        (fun η => Theta η (actPart q x))
        (fun k => ∏ i : Fin q, vTent h ((k i : ℕ)) (actPart q x i))
        (fun b => ∏ j : Fin (d - q),
          psi (((2 : ℝ) ^ J) * pasPart q x j - (((b j : Fin (2 ^ J + 1)) : ℕ) : ℝ)))
        (fun η k b => coefA (d := d) q h (fun w : Fin d → ℝ => partialDeriv f α w / (midxFact α : ℝ))
          al η (fun i : Fin q => ((k i : ℕ)))
          (fun j : Fin (d - q) => (((b j : Fin (2 ^ J + 1)) : ℕ) : ℝ) / ((2 : ℝ) ^ J)))]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [hper b]
      ring
  
    · intro η z
      rfl
    · intro η
      exact (sourceGeom_continuous q (2^J) al
        (fun i=>⟨η i%2,Nat.mod_lt _ (by norm_num)⟩)).comp (by dsimp only[cl];fun_prop)
  have sourceGeom_unit_degree_zero : ∀ (q K : ℕ) (al : Fin q→ℕ) (eta : Fin q→Fin 2)
    (x : Fin q→ℝ) (i : Fin q) (ha : al i=1) (he : eta i=0), sourceGeom q K al eta x=0 := by
    intro q K al eta x i ha he
    unfold sourceGeom
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [ha,he]
  have source_geometric_active_reduction_filtered : ∀ (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : (d : ℝ) / 2 + 1 < s)
    (f : (Fin d → ℝ) → ℝ) (hf : f ∈ HolderClass d s 1)
    (J : ℕ) (hJ : 1 ≤ J)
    (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ min d (Nat.ceil s - 1))
    (α : Fin d → ℕ) (hα : midxNorm α = r)
    (q : ℕ) (hqd : q ≤ d) (hαq : ∀ i : Fin d, 0 < α i ↔ (i : ℕ) < q),
    ∃ (E : Finset (Fin q → ℕ)) (Theta : (Fin q → ℕ) → (Fin q → ℝ) → ℝ),
      (∀ η ∈ E, ∀ i : Fin q, η i ≤ 1) ∧
      (∀ η ∈ E, ∀ z : Fin q → ℝ, |Theta η z| ≤ 1) ∧
      (∀ x ∈ unitCube d,
        TKalpha (2 ^ J) f α x =
          (((2 : ℝ) ^ J)⁻¹) ^ (r - q) *
            (∑ η ∈ E, Theta η (actPart q x) *
              (∑ k : Fin q → Fin (2 ^ J),
                (∏ i : Fin q, vTent (((2 : ℝ) ^ J)⁻¹) ((k i : ℕ)) (actPart q x i)) *
                  (∑ b : Fin (d - q) → Fin (2 ^ J + 1),
                    (∏ j : Fin (d - q),
                        psi (((2 : ℝ) ^ J) * max 0 (min 1 ((pasPart q x) j)) -
                          ((b j : ℕ) : ℝ))) *
                      coefA (d := d) q (((2 : ℝ) ^ J)⁻¹)
                        (fun w : Fin d → ℝ => partialDeriv f α w / (midxFact α : ℝ))
                        (fun i : Fin q => α ⟨(i : ℕ), lt_of_lt_of_le i.isLt hqd⟩)
                        η (fun i : Fin q => ((k i : ℕ)))
                        (fun j : Fin (d - q) => ((b j : ℕ) : ℝ) / ((2 : ℝ) ^ J)))))
      ) ∧ (∀ (η:Fin q→ℕ) (z:Fin q→ℝ),Theta η z=sourceGeom q (2^J)
          (fun i:Fin q=>α ⟨(i:ℕ),lt_of_lt_of_le i.isLt hqd⟩)
          (fun i=>⟨η i%2,Nat.mod_lt _ (by norm_num)⟩) (fun i=>max 0 (min 1 (z i)))) ∧
      (∀η:Fin q→ℕ,Continuous (Theta η)) ∧ (∀eta∈E,∀i:Fin q,α ⟨(i:ℕ),lt_of_lt_of_le i.isLt hqd⟩=1→eta i=1) := by
    intro d hd s hs f hf J hJ r hr1 hr2 α hα q hqd hαq
    classical
    obtain ⟨E,Theta,hE,hT,hfact,hsrc,hcont⟩ := source_geometric_active_reduction d hd s hs f hf J hJ r hr1 hr2 α hα q hqd hαq
    let P : (Fin q→ℕ)→Prop := fun eta=>∀i:Fin q,α ⟨(i:ℕ),lt_of_lt_of_le i.isLt hqd⟩=1→eta i=1
    let E' := E.filter P
    have hzero : ∀eta∈E,¬P eta→∀z,Theta eta z=0 := by
      intro eta heta hp z
      obtain ⟨i,hai,hne⟩ : ∃i:Fin q,α ⟨(i:ℕ),lt_of_lt_of_le i.isLt hqd⟩=1 ∧ eta i≠1 := by
        by_contra hn
        apply hp
        intro i hai
        by_contra hne
        exact hn ⟨i,hai,hne⟩
      have he0 : eta i=0 := by have := hE eta heta i;omega
      rw [hsrc]
      apply sourceGeom_unit_degree_zero _ _ _ _ _ i hai
      apply Fin.ext
      simp [he0]
    refine ⟨E',Theta,?_,?_,?_,hsrc,hcont,?_⟩
    · intro eta heta
      exact hE eta (Finset.mem_filter.mp heta).1
    · intro eta heta
      exact hT eta (Finset.mem_filter.mp heta).1
    · intro x hx
      rw [hfact x hx]
      congr 1
      symm
      apply Finset.sum_subset (Finset.filter_subset P E)
      intro eta heta hnot
      have hp : ¬P eta := by
        intro hp
        exact hnot (Finset.mem_filter.mpr ⟨heta,hp⟩)
      rw [hzero eta heta hp]
      ring
    · intro eta heta
      exact (Finset.mem_filter.mp heta).2
  exact ⟨sourceGeom_bound,sourceGeom_binary_expansion,source_geometric_active_reduction_filtered⟩
  /- @proof-region region.native.SourceGeometry end -/
end Statlib.Imported
#print axioms Statlib.Imported.native_source_geometry_bundle

