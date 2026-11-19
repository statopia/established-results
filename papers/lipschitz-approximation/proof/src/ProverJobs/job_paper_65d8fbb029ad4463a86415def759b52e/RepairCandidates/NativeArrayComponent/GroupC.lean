import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_c23e38b59a9142ed90d0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SafeScannerPort.Generic.GenericReadoutApproximation

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators Matrix
open Finset
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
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
theorem native_array_group_c : ((∀ (d n q r B M:ℕ) (hn:1 ≤ n) (hnd:n ≤ d) (hqd:q ≤ d) (hr:1 ≤ r) (hrd:r ≤ d) (hM:1 ≤ M)
    (al:Fin q→ℕ) (hal:∀i,1 ≤ al i) (hsum:∑i,al i=r) (eta:Fin q→Fin 2)
    (S:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hinS:S.dim 0=d) (hwS:∀j,j ≤ S.depth+1→S.dim j ≤ B)
    (Omega:Set (Fin d→ℝ)) (A C:ℝ) (hA:0 < A) (hC:1 ≤ C) (hAC:A ≤ C)
    (bf:Fin (n-1)→ℝ) (bc:Fin q→ℝ) (hbf:∀i,0 < bf i) (hbc:∀i,0 < bc i)
    (hcapf:∀i,A/bf i ≤ 2*C) (hcapc:∀i,A/bc i ≤ 2*C)
    (ix:(Fin (n-1)→Fin 2)→Fin 2→Fin (S.dim (S.depth+1)))
    (iy:Fin (n-1)→Fin 2→Fin (S.dim (S.depth+1)))
    (ir:Fin q→Fin (S.dim (S.depth+1))) (ih:Fin q→Fin 2→Fin (S.dim (S.depth+1)))
    (ie:Fin (d-n)→Fin (S.dim (S.depth+1))) (nu:Fin (d-n)→Fin 2)
    (hxr:∀i b,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (ix i b)∈Set.Icc 0 A)
    (hyr:∀i b,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (iy i b)∈Set.Icc 0 (bf i))
    (hrr:∀i,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (ir i)∈Set.Icc 0 (bc i))
    (hhr:∀i b,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (ih i b)∈Set.Icc 0 (bc i))
    (her:∀i,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (ie i)∈Set.Icc (0:ℝ) 1)
    (hd2:2 ≤ d) (hSize:B ≤ 2^d+7*d) (hRead:C ≤ (2:ℝ)^(d-r)) (hCap:C ≤ (2:ℝ)^(d-2))
    (N:ℝ) (hN:0 ≤ N) (hNB:N ≤ (2:ℝ)^d+7*d)
    (hRho:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S ≤ Real.exp (((n:ℝ)-1)/2+((n:ℝ)+1)*C^2)*Real.exp ((d:ℝ)/2)*Real.sqrt 2*N^2)
    (hPrecision:9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r))-1)*(2:ℝ)^(-(2*(M:ℤ))) ≤ 1),
    let sv:(Fin d→ℝ)→Fin (S.dim (S.depth+1))→ℝ:=fun x j=>S.eval (fun t=>x (Fin.cast hinS t)) j
    let X:=fun i b x=>sv x (ix i b)/A
    let Y:=fun i b x=>sv x (iy i b)/bf i
    let R:=fun i x=>sv x (ir i)/bc i
    let H:=fun i b x=>sv x (ih i b)/bc i
    let E:=fun i x=>if (nu i:ℕ)=0 then 1-sv x (ie i) else sv x (ie i)
    ∃(T:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin:T.dim 0=d) (hout:T.dim (T.depth+1)=1),
      T.depth=S.depth+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r)*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd (d+r) M ∧
      (∀j,j ≤ T.depth+1→T.dim j ≤ 20*d*4^d) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ Statlib.Imported.Gd d ∧
      (∀x∈Omega,|T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm 0)| ≤ (4:ℝ)^d) ∧
      ∀x∈Omega,
        |T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm 0)-
          A*(∑xi:Fin (n-1)→Fin 2,(X xi 0 x-X xi 1 x)*∏v,Y v (xi v) x)*
          (∏i,R i x*((H i 1 x)^(al i-1)+(-1:ℝ)^(al i+(eta i:ℕ))*(H i 0 x)^(al i-1))/2)*
          (∏j,E j x)| ≤
            ((2:ℝ)^n*A)*(9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r))-1)*(2:ℝ)^(-(2*(M:ℤ))))) ∧
(∀ (d J M k:ℕ) (hk:k ≤ 2*d),
    (9*((2.1:ℝ)^(Nat.clog 2 k)-1)) *
      (2:ℝ)^(-(2*((M+(d*J+10*d+10):ℕ):ℤ))) ≤ 1) ∧
(∀ (d p J M k:ℕ) (hp:p ≤ d) (hk:k ≤ 2*d),
    (((J:ℝ)+2)^p * (4:ℝ)^d * (9*((2.1:ℝ)^(Nat.clog 2 k)-1))) *
      (2:ℝ)^(-(2*((M+(d*J+10*d+10):ℕ):ℤ))) ≤ (2:ℝ)^(-(2*(M:ℤ)))) ∧
(∀ (d p J M:ℕ) (hp:p+1 ≤ d),
    ((J:ℝ)+2)^p*((M:ℝ)+d*J+10*d+11) ≤
      (((11*d+10:ℕ):ℝ)*(3:ℝ)^d)*((2:ℝ)^J)^d + ((J:ℝ)+2)^(d-1)*((M:ℝ)+1))) := by
  /- @proof-region region.native.ArrayNetwork.C begin -/
  have zero_generic_product_readout : (∀ (n k m B M : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (hM : 1 ≤ M)
    (S : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hinS : S.dim 0 = n)
    (hwidthS : ∀ j, j ≤ S.depth+1 → S.dim j ≤ B)
    (Nmat : Matrix (Fin (m*k)) (Fin (S.dim (S.depth+1))) ℝ)
    (bias : Fin (m*k) → ℝ) (a : Fin m → ℝ),
    ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0 = n) (hout : T.dim (T.depth+1) = 1),
      T.depth = S.depth + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd k M ∧
      (∀ j, j ≤ T.depth+1 → T.dim j ≤ max B (m*(10*k))) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Nmat *
        (6 * Real.sqrt (2 * Real.exp 1))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k) *
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (_:Fin 1) (j:Fin m) => a j) ∧
      ∀ (x : Fin n → ℝ),
        let z : Fin (m*k) → ℝ := fun t =>
          (∑ q, Nmat t q * S.eval (fun j => x (Fin.cast hinS j)) q) + bias t
        (∀ t, z t ∈ Set.Icc (0:ℝ) 1) →
        |T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0) -
            ∑ cop : Fin m, a cop * ∏ j : Fin k, z (finProdFinEquiv (cop,j))| ≤
          (∑ cop : Fin m, |a cop|) *
            (9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k)-1)*(2:ℝ)^(-(2*(M:ℤ))))) := by
    exact Statlib.Imported.zero_generic_product_readout
  let productFactors {D : Type} (n q d : ℕ) (al : Fin q→ℕ)
    (X : D→ℝ) (Y : Fin (n-1)→D→ℝ) (R H : Fin q→D→ℝ) (E : Fin (d-n)→D→ℝ) : List (D→ℝ)  := [X] ++ List.ofFn Y ++ List.ofFn R ++
      (List.ofFn (fun i : Fin q => List.replicate (al i-1) (H i))).flatten ++ List.ofFn E
  have source_exponential_reserve : (∀ (d:ℕ) (hd:2 ≤ d),
    ((3*(d:ℝ)+1)/2)*((4:ℝ)^(d-2))+((2*(d:ℝ)-1)/2)+9 ≤
      ((d:ℝ)+1)*((4:ℝ)^(d-1))+(5*(d:ℝ)-2)/4) := by
    intro d hd
    have hp:(1:ℝ) ≤ (4:ℝ)^(d-2):=one_le_pow₀ (by norm_num)
    have he:(4:ℝ)^(d-1)=(4:ℝ)^(d-2)*4:=by
      rw[←pow_succ]
      congr 1
      omega
    have hdR:(2:ℝ) ≤ (d:ℝ):=by exact_mod_cast hd
    have hprod:(17:ℝ)/2 ≤ ((5*(d:ℝ)+7)/2)*((4:ℝ)^(d-2)) := by
      calc
        (17:ℝ)/2 ≤ (5*(d:ℝ)+7)/2:=by linarith
        _ ≤ ((5*(d:ℝ)+7)/2)*((4:ℝ)^(d-2)):=by nlinarith
    rw[he]
    nlinarith
  have source_extra_factor_budget_20 : (∀ (d:ℕ) (hd:2 ≤ d),
    ((2:ℝ)^d+7*(d:ℝ))^2*20 ≤
      Real.exp ((((d:ℝ)+1)*((4:ℝ)^(d-1))+(5*(d:ℝ)-2)/4)-
        (((3*(d:ℝ)+1)/2)*((4:ℝ)^(d-2))+((2*(d:ℝ)-1)/2)))) := by
    intro d hd
    by_cases h2:d=2
    · subst d
      norm_num
      have he:(2.7:ℝ) ≤ Real.exp 1:=by linarith[Real.exp_one_gt_d9]
      have hp:((2.7:ℝ)^9) ≤ (Real.exp 1)^9:=pow_le_pow_left₀ (by norm_num) he _
      have he9:(Real.exp 1)^9=Real.exp 9:=by rw[←Real.exp_nat_mul];norm_num
      rw[he9] at hp
      exact le_trans (by norm_num) hp
    · have hd3:3 ≤ d:=by omega
      have hp:(4:ℝ) ≤ (4:ℝ)^(d-2):=by
        have hle:1 ≤ d-2:=by omega
        simpa using pow_le_pow_right₀ (by norm_num:(1:ℝ) ≤ 4) hle
      have he:(4:ℝ)^(d-1)=(4:ℝ)^(d-2)*4:=by
        rw[←pow_succ]
        congr 1
        omega
      have hdR:(3:ℝ) ≤ (d:ℝ):=by exact_mod_cast hd3
      have hgap : (2*(d:ℝ)+11) ≤ (((d:ℝ)+1)*((4:ℝ)^(d-1))+(5*(d:ℝ)-2)/4)-
          (((3*(d:ℝ)+1)/2)*((4:ℝ)^(d-2))+((2*(d:ℝ)-1)/2)) := by
        rw[he]
        have hh : ((5*(d:ℝ)+7)/2)*4 ≤ ((5*(d:ℝ)+7)/2)*((4:ℝ)^(d-2)) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
        nlinarith
      have hdim:(d:ℝ) ≤ (2:ℝ)^d:=by exact_mod_cast (show d ≤ 2^d from Nat.lt_two_pow_self.le)
      have hdim2:0 ≤ (2:ℝ)^d:=by positivity
      have hdimB : (2:ℝ)^d+7*(d:ℝ) ≤ 8*(2:ℝ)^d:=by linarith
      have hsmall : ((2:ℝ)^d+7*(d:ℝ))^2*20 ≤ (2:ℝ)^(2*d+11) := by
        have hs:((2:ℝ)^d+7*(d:ℝ))^2 ≤ (8*(2:ℝ)^d)^2 :=
          (sq_le_sq₀ (by positivity) (by positivity)).mpr hdimB
        rw[pow_add,pow_mul]
        norm_num
        have he2:(4:ℝ)^d=((2:ℝ)^d)^2:=by rw[pow_two,←mul_pow];norm_num
        rw[he2]
        nlinarith[sq_nonneg ((2:ℝ)^d)]
      have hexp:(2:ℝ)^(2*d+11) ≤ Real.exp (2*(d:ℝ)+11) := by
        calc
          _ ≤ (Real.exp 1)^(2*d+11):=pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
          _=Real.exp (2*(d:ℝ)+11):=by rw[←Real.exp_nat_mul];push_cast;congr 1;ring
      exact hsmall.trans (hexp.trans (Real.exp_le_exp.mpr hgap))
  have productFactors_length : (∀ {D : Type} (n q d r : ℕ) (hn : 1≤n) (hnd : n≤d)
    (al : Fin q→ℕ) (hal : ∀i, 1≤al i) (hr : ∑i,al i=r)
    (X : D→ℝ) (Y : Fin (n-1)→D→ℝ) (R H : Fin q→D→ℝ) (E : Fin (d-n)→D→ℝ),
    (productFactors n q d al X Y R H E).length = d+r) := by
    intro D n q d r hn hnd al hal hr X Y R H E
    have hs : (∑ i : Fin q, (al i-1))+q=r := by
      calc _ = ∑ i : Fin q, (al i-1+1) := by simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
        _ = ∑ i : Fin q, al i := Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hal i))
        _ = r := hr
    simp only [productFactors,List.length_append,List.length_singleton,List.length_ofFn,List.length_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply,List.length_replicate]
    omega
  have productFactors_prod : (∀ {D : Type} (n q d : ℕ) (al : Fin q→ℕ)
    (X : D→ℝ) (Y : Fin (n-1)→D→ℝ) (R H : Fin q→D→ℝ) (E : Fin (d-n)→D→ℝ) (x : D),
    ((productFactors n q d al X Y R H E).map (fun f => f x)).prod =
      X x * (∏ i,Y i x) * (∏ i,R i x) * (∏ i,(H i x)^(al i-1)) * ∏ i,E i x) := by
    intro D n q d al X Y R H E x
    simp only [productFactors,List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      List.map_ofFn,List.prod_ofFn,List.map_flatten,List.prod_flatten,List.prod_replicate,List.map_replicate,Function.comp_apply]
  have productFactors_members : (∀ {D : Type} (n q d : ℕ) (al : Fin q→ℕ)
    (X : D→ℝ) (Y : Fin (n-1)→D→ℝ) (R H : Fin q→D→ℝ) (E : Fin (d-n)→D→ℝ)
    (P : (D→ℝ)→Prop) (hX : P X) (hY : ∀i,P (Y i)) (hR : ∀i,P (R i))
    (hH : ∀i,P (H i)) (hE : ∀i,P (E i)),
    ∀ f ∈ productFactors n q d al X Y R H E, P f) := by
    intro D n q d al X Y R H E P hX hY hR hH hE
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
  have binary_power_product : (∀ (q : ℕ) (al : Fin q→ℕ) (R H0 H1 S : Fin q→ℝ),
    (∏ i, R i * ((H1 i)^(al i-1)+S i*(H0 i)^(al i-1))/2) = (1/2:ℝ)^q *
      ∑ mu : Fin q→Fin 2, (∏ i, if (mu i:ℕ)=0 then 1 else S i) *
        (∏ i,R i) * ∏ i,(if (mu i:ℕ)=0 then H1 i else H0 i)^(al i-1)) := by
    intro q al R H0 H1 S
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
  have signed_array_expansion : (∀ {I M : Type} [Fintype I] [Fintype M]
    (A C R E : ℝ) (X : I→Fin 2→ℝ) (Y : I→ℝ) (c H : M→ℝ),
    (∑ sig : Fin 2×I×M,
      (A*C*(if (sig.1:ℕ)=0 then 1 else -1)*c sig.2.2) *
        (X sig.2.1 sig.1 * Y sig.2.1 * R * H sig.2.2 * E)) =
      A*(∑ i,(X i 0-X i 1)*Y i)*(C*∑ m,c m*R*H m)*E) := by
    intro I M _ _ A C R E X Y c H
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
  have state_product_certificate_strong : (∀ {D : Type} (d n q r : ℕ) (hn : 1≤n) (hnd : n≤d)
    (hqd : q≤d) (hrd : r≤d) (al : Fin q→ℕ) (hal : ∀i,1≤al i) (hr : (∑i,al i)=r)
    (eta : Fin q→Fin 2) (A : ℝ) (hA : 0≤A)
    (X : (Fin (n-1)→Fin 2)→Fin 2→D→ℝ)
    (Y : Fin (n-1)→Fin 2→D→ℝ) (R : Fin q→D→ℝ) (H : Fin q→Fin 2→D→ℝ)
    (E : Fin (d-n)→D→ℝ)
    (P : (D→ℝ)→Prop) (hX : ∀i b,P (X i b)) (hY : ∀i b,P (Y i b))
    (hR : ∀i,P (R i)) (hH : ∀i b,P (H i b)) (hE : ∀i,P (E i)),
    ∃ (Sig : Type) (_ : Fintype Sig),
      Fintype.card Sig=2^(n+q) ∧ Fintype.card Sig≤4^d ∧ ∃ (eps : Sig→ℝ) (F : Sig→List (D→ℝ)),
        (∀i,(F i).length=d+r) ∧ (∀i,(F i).length≤2*d) ∧
        (∀i,∀f∈F i,P f) ∧
        (∀x : D,
          A*(∑ ξ : Fin (n-1)→Fin 2,(X ξ 0 x-X ξ 1 x)*∏v,Y v (ξ v) x)*
            (∏i,R i x*((H i 1 x)^(al i-1)+(-1:ℝ)^(al i+(eta i:ℕ))*(H i 0 x)^(al i-1))/2)*
            (∏j,E j x) = ∑i,eps i*((F i).map (fun f=>f x)).prod) ∧
        (∀i,|eps i|=A*(1/2:ℝ)^q) ∧ ((∑i,|eps i|)=(2:ℝ)^n*A)) := by
    intro D d n q r hn hnd hqd hrd al hal hr eta A hA X Y R H E P hX hY hR hH hE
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
  have list_factors_to_fin : (∀ {D : Type} (Sig : Type) [Fintype Sig]
    (F : Sig→List (D→ℝ)) (eps : Sig→ℝ) (U : D→ℝ) (P : (D→ℝ)→Prop)
    (hP : ∀i,∀f∈F i,P f)
    (hU : ∀x,U x=∑i,eps i*((F i).map (fun f=>f x)).prod),
    ∃ (m : Sig→ℕ) (phi : (i:Sig)→Fin (m i)→D→ℝ),
      (∀i,m i=(F i).length) ∧ (∀i t,P (phi i t)) ∧
      (∀x,U x=∑i,eps i*∏t:Fin (m i),phi i t x)) := by
    intro D Sig _ F eps U P hP hU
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
  have selector_matrix_norm : (∀ {R C:Type} [Fintype R] [Fintype C] [DecidableEq C]
    (e:R→C) (a:R→ℝ) (B:ℝ) (hB:0 ≤ B) (ha:∀r,|a r| ≤ B),
    ‖(Matrix.toEuclideanLin (fun (r:R) (c:C)=>if c=e r then a r else 0)).toContinuousLinearMap‖
      ≤ Real.sqrt (Fintype.card R)*B) := by
    intro R C _ _ _ e a B hB ha
    classical
    let M:Matrix R C ℝ:=fun r c=>if c=e r then a r else 0
    let K:ℝ:=Real.sqrt (Fintype.card R)*B
    have hK:0 ≤ K:=mul_nonneg (Real.sqrt_nonneg _) hB
    change ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ ≤ K
    apply (Matrix.toEuclideanLin M).toContinuousLinearMap.opNorm_le_bound hK
    intro v
    change ‖(Matrix.toEuclideanLin M) v‖ ≤ K*‖v‖
    rw[EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    simp only[Matrix.ofLp_toEuclideanLin_apply,Real.norm_eq_abs,sq_abs]
    have hrow:∀r:R,(∑c:C,M r c*v.ofLp c)=a r*v.ofLp (e r):=by intro r;simp[M]
    simp only[Matrix.mulVec,dotProduct] at *
    simp only[hrow]
    have hV:0 ≤ ∑c:C,(v.ofLp c)^2:=Finset.sum_nonneg (fun c _=>sq_nonneg _)
    have hstep:∀r:R,(a r*v.ofLp (e r))^2 ≤ B^2*∑c:C,(v.ofLp c)^2 := by
      intro r
      have har:(a r)^2 ≤ B^2:=by nlinarith[ha r,abs_nonneg (a r),sq_abs (a r)]
      have hvr:(v.ofLp (e r))^2 ≤ ∑c:C,(v.ofLp c)^2:=
        Finset.single_le_sum (fun c _=>sq_nonneg _) (Finset.mem_univ (e r))
      rw[mul_pow]
      exact mul_le_mul har hvr (sq_nonneg _) (sq_nonneg B)
    have hsq:K^2=(Fintype.card R:ℝ)*B^2:=by
      dsimp[K]
      rw[mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    have hs:(∑r:R,(a r*v.ofLp (e r))^2) ≤ K^2*(∑c:C,(v.ofLp c)^2) := by
      calc
        _ ≤ ∑r:R,B^2*∑c:C,(v.ofLp c)^2:=Finset.sum_le_sum (fun r _=>hstep r)
        _=_:=by rw[hsq];simp;ring
    calc
      _ ≤ Real.sqrt (K^2*(∑c:C,(v.ofLp c)^2)):=Real.sqrt_le_sqrt hs
      _=K*Real.sqrt (∑c:C,(v.ofLp c)^2):=by rw[Real.sqrt_mul (sq_nonneg K),Real.sqrt_sq hK]
  have readout_matrix_norm : (∀ {C:Type} [Fintype C] [DecidableEq C]
    (a:C→ℝ) (B:ℝ) (hB:0 ≤ B) (ha:∀c,|a c| ≤ B),
    ‖(Matrix.toEuclideanLin (fun (_:Fin 1) (c:C)=>a c)).toContinuousLinearMap‖
      ≤ Real.sqrt (Fintype.card C)*B) := by
    intro C _ _ a B hB ha
    classical
    let M:Matrix (Fin 1) C ℝ:=fun _ c=>a c
    let K:ℝ:=Real.sqrt (Fintype.card C)*B
    have hK:0 ≤ K:=mul_nonneg (Real.sqrt_nonneg _) hB
    change ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ ≤ K
    apply (Matrix.toEuclideanLin M).toContinuousLinearMap.opNorm_le_bound hK
    intro v
    change ‖(Matrix.toEuclideanLin M) v‖ ≤ K*‖v‖
    rw[EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    simp only[Matrix.ofLp_toEuclideanLin_apply,Real.norm_eq_abs,sq_abs,Fin.sum_univ_one]
    have hV:0 ≤ ∑c:C,(v.ofLp c)^2:=Finset.sum_nonneg (fun c _=>sq_nonneg _)
    have ha2:(∑c:C,(a c)^2) ≤ (Fintype.card C:ℝ)*B^2 := by
      calc
        _ ≤ ∑c:C,B^2:=Finset.sum_le_sum (fun c _=>by nlinarith[ha c,abs_nonneg (a c),sq_abs (a c)])
        _=_:=by simp
    have hsq:K^2=(Fintype.card C:ℝ)*B^2:=by dsimp[K];rw[mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    have hs:(∑c:C,a c*v.ofLp c)^2 ≤ K^2*(∑c:C,(v.ofLp c)^2) := by
      rw[hsq]
      exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a v.ofLp).trans (mul_le_mul_of_nonneg_right ha2 hV)
    change Real.sqrt ((∑c:C,a c*v.ofLp c)^2) ≤ K*Real.sqrt (∑c:C,(v.ofLp c)^2)
    calc
      _ ≤ Real.sqrt (K^2*(∑c:C,(v.ofLp c)^2)):=Real.sqrt_le_sqrt hs
      _=K*Real.sqrt (∑c:C,(v.ofLp c)^2):=by rw[Real.sqrt_mul (sq_nonneg K),Real.sqrt_sq hK]
  have state_factor_network : (∀ (d k q B M:ℕ) (hk:2 ≤ k) (hM:1 ≤ M)
    (Sig:Type) [Fintype Sig] [DecidableEq Sig] (hSig:1 ≤ Fintype.card Sig)
    (S:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hinS:S.dim 0=d) (hwS:∀j,j ≤ S.depth+1→S.dim j ≤ B)
    (Omega:Set ((Fin d→ℝ))) (A C:ℝ) (hA:0 < A) (hC:0 ≤ C)
    (F:Sig→Fin k→(Fin d→ℝ)→ℝ) (w:Sig→ℝ)
    (hw:∀i,|w i| ≤ A*(1/2:ℝ)^q)
    (hRep:∀i j,∃(col:Fin (S.dim (S.depth+1))) (a b:ℝ),
      |a| ≤ 2*C/A ∧ ∀x∈Omega,F i j x=a*S.eval (fun t=>x (Fin.cast hinS t)) col+b)
    (hRange:∀i j,∀x∈Omega,F i j x∈Set.Icc (0:ℝ) 1),
    ∃(T:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin:T.dim 0=d) (hout:T.dim (T.depth+1)=1),
      T.depth=S.depth+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd k M ∧
      (∀j,j ≤ T.depth+1→T.dim j ≤ max B ((Fintype.card Sig)*(10*k))) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S*
        (Real.sqrt ((Fintype.card Sig)*k:ℕ)*(2*C/A))*
        (6*Real.sqrt (2*Real.exp 1))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k)*
        (Real.sqrt (Fintype.card Sig)*(A*(1/2:ℝ)^q)) ∧
      ∀x∈Omega,
        |T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm 0)-
          ∑i:Sig,w i*∏j:Fin k,F i j x| ≤
          ((Fintype.card Sig:ℝ)*(A*(1/2:ℝ)^q))*
            (9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k)-1)*(2:ℝ)^(-(2*(M:ℤ))))) := by
    intro d k q B M hk hM Sig _ _ hSig S hinS hwS Omega A C hA hC F w hw hRep hRange
    classical
    have hPowerOne : (1:ℝ) ≤ (2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k) := one_le_pow₀ (by norm_num)
    choose col a b hab heval using hRep
    let E:Sig≃Fin (Fintype.card Sig):=Fintype.equivFin Sig
    let row:Fin ((Fintype.card Sig)*k)→Sig×Fin k:=
      fun t=>(E.symm (finProdFinEquiv.symm t).1,(finProdFinEquiv.symm t).2)
    let Nmat:Matrix (Fin ((Fintype.card Sig)*k)) (Fin (S.dim (S.depth+1))) ℝ:=
      fun t c=>if c=col (row t).1 (row t).2 then a (row t).1 (row t).2 else 0
    let bias:Fin ((Fintype.card Sig)*k)→ℝ:=fun t=>b (row t).1 (row t).2
    let ar:Fin (Fintype.card Sig)→ℝ:=fun t=>w (E.symm t)
    have hCN:0 ≤ 2*C/A:=by positivity
    have hN:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Nmat ≤ Real.sqrt ((Fintype.card Sig)*k:ℕ)*(2*C/A):=by
      simpa only[Fintype.card_fin] using selector_matrix_norm (fun t=>col (row t).1 (row t).2)
        (fun t=>a (row t).1 (row t).2) (2*C/A) hCN (fun t=>hab _ _)
    have hR:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (_:Fin 1) t=>ar t) ≤ Real.sqrt (Fintype.card Sig)*(A*(1/2:ℝ)^q):=by
      simpa only[Fintype.card_fin] using readout_matrix_norm ar _ (by positivity) (fun t=>hw _)
    obtain ⟨T,hin,hout,hdepth,hwidth,hrho,herr⟩:=zero_generic_product_readout
      d k (Fintype.card Sig) B M hk hSig hM S hinS hwS Nmat bias ar
    have hRhoS:0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S:=by
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
      apply Finset.prod_nonneg
      intro j hj
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
      apply Real.sSup_nonneg
      rintro r ⟨I,J,hI,hJ,rfl⟩
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      split_ifs
      · exact norm_nonneg _
      · exact le_rfl
    refine ⟨T,hin,hout,hdepth,hwidth,?_,?_⟩
    · exact hrho.trans (mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hRhoS) (by positivity)) hR
        (norm_nonneg _) (by positivity))
    · intro x hx
      let z:Fin ((Fintype.card Sig)*k)→ℝ:=fun t=>
        (∑c,Nmat t c*S.eval (fun j=>x (Fin.cast hinS j)) c)+bias t
      have hz:∀t,z t=F (row t).1 (row t).2 x:=by
        intro t
        dsimp[z,Nmat,bias]
        simp only[ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
        exact (heval _ _ x hx).symm
      have hzc:∀t,z t∈Set.Icc (0:ℝ) 1:=by intro t;rw[hz];exact hRange _ _ x hx
      have he:=herr x hzc
      have hsum:(∑cop:Fin (Fintype.card Sig),ar cop*∏j:Fin k,z (finProdFinEquiv (cop,j)))=
          ∑i:Sig,w i*∏j:Fin k,F i j x := by
        rw[←E.sum_comp (fun cop=>ar cop*∏j:Fin k,z (finProdFinEquiv (cop,j)))]
        apply Finset.sum_congr rfl
        intro i hi
        dsimp[ar]
        simp only[Equiv.symm_apply_apply]
        congr 1
        apply Finset.prod_congr rfl
        intro j hj
        rw[hz]
        simp[row]
      rw[hsum] at he
      apply he.trans
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hPowerOne)) (by positivity))
      calc
        (∑cop:Fin (Fintype.card Sig),|ar cop|) ≤ ∑_cop:Fin (Fintype.card Sig),A*(1/2:ℝ)^q:=
          Finset.sum_le_sum (fun cop _=>hw _)
        _=_:=by simp
  have state_product_readout : (∀ (d n q r B M:ℕ) (hn:1 ≤ n) (hnd:n ≤ d) (hqd:q ≤ d) (hr:1 ≤ r) (hrd:r ≤ d) (hM:1 ≤ M)
    (al:Fin q→ℕ) (hal:∀i,1 ≤ al i) (hsum:∑i,al i=r) (eta:Fin q→Fin 2)
    (S:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hinS:S.dim 0=d) (hwS:∀j,j ≤ S.depth+1→S.dim j ≤ B)
    (Omega:Set (Fin d→ℝ)) (A C:ℝ) (hA:0 < A) (hC:0 ≤ C)
    (Atom:Type) (atom:Atom→(Fin d→ℝ)→ℝ)
    (hRep:∀a:Atom,∃(col:Fin (S.dim (S.depth+1))) (a0 b:ℝ),
      |a0| ≤ 2*C/A ∧ ∀x∈Omega,atom a x=a0*S.eval (fun t=>x (Fin.cast hinS t)) col+b)
    (hRange:∀a:Atom,∀x∈Omega,atom a x∈Set.Icc (0:ℝ) 1)
    (X:(Fin (n-1)→Fin 2)→Fin 2→(Fin d→ℝ)→ℝ)
    (Y:Fin (n-1)→Fin 2→(Fin d→ℝ)→ℝ)
    (R:Fin q→(Fin d→ℝ)→ℝ) (H:Fin q→Fin 2→(Fin d→ℝ)→ℝ)
    (E:Fin (d-n)→(Fin d→ℝ)→ℝ)
    (hX:∀i b,∃a,X i b=atom a) (hY:∀i b,∃a,Y i b=atom a)
    (hR:∀i,∃a,R i=atom a) (hH:∀i b,∃a,H i b=atom a) (hE:∀i,∃a,E i=atom a),
    ∃(T:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin:T.dim 0=d) (hout:T.dim (T.depth+1)=1),
      T.depth=S.depth+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r)*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd (d+r) M ∧
      (∀j,j ≤ T.depth+1→T.dim j ≤ max B (2^(n+q)*(10*(d+r)))) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S*
        (Real.sqrt (2^(n+q)*(d+r):ℕ)*(2*C/A)) *
        (6*Real.sqrt (2*Real.exp 1))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r))*
        (Real.sqrt (2^(n+q):ℕ)*(A*(1/2:ℝ)^q)) ∧
      ∀x∈Omega,
        |T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm 0)-
          A*(∑xi:Fin (n-1)→Fin 2,(X xi 0 x-X xi 1 x)*∏v,Y v (xi v) x)*
          (∏i,R i x*((H i 1 x)^(al i-1)+(-1:ℝ)^(al i+(eta i:ℕ))*(H i 0 x)^(al i-1))/2)*
          (∏j,E j x)| ≤
            ((2:ℝ)^n*A)*(9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r))-1)*(2:ℝ)^(-(2*(M:ℤ))))) := by
    intro d n q r B M hn hnd hqd hr hrd hM al hal hsum eta S hinS hwS Omega A C hA hC Atom atom hRep hRange X Y R H E hX hY hR hH hE
    classical
    let PropAtom:((Fin d→ℝ)→ℝ)→Prop:=fun f=>∃a:Atom,f=atom a
    obtain ⟨Sig,inst,hcard,hcardle,eps,F,hFl,hFk,hFP,hEq,heps,hsumeps⟩:=
      state_product_certificate_strong d n q r hn hnd hqd hrd al hal hsum eta A hA.le X Y R H E
        PropAtom hX hY hR hH hE
    letI:Fintype Sig:=inst
    let Fs:Sig→Fin (d+r)→(Fin d→ℝ)→ℝ:=fun i t=>(F i).get (Fin.cast (hFl i).symm t)
    have hget:∀i t,PropAtom (Fs i t):=by intro i t;exact hFP i _ (List.get_mem _ _)
    have hrep:∀i t,∃(col:Fin (S.dim (S.depth+1))) (a0 b:ℝ),
        |a0| ≤ 2*C/A ∧ ∀x∈Omega,Fs i t x=a0*S.eval (fun t=>x (Fin.cast hinS t)) col+b:=by
      intro i t
      obtain ⟨a,ha⟩:=hget i t
      rw[ha]
      exact hRep a
    have hrange:∀i t,∀x∈Omega,Fs i t x∈Set.Icc (0:ℝ) 1:=by
      intro i t x hx
      obtain ⟨a,ha⟩:=hget i t
      rw[ha]
      exact hRange a x hx
    have hsig:1 ≤ Fintype.card Sig:=by rw[hcard];exact Nat.one_le_pow _ _ (by norm_num)
    obtain ⟨T,hin,hout,hTd,hTw,hTr,hTe⟩:=state_factor_network d (d+r) q B M (by omega) hM Sig hsig S hinS hwS Omega A C hA hC
      Fs eps (fun i=>(heps i).le) hrep hrange
    have hprod:∀i x,((F i).map (fun f=>f x)).prod=∏t:Fin (d+r),Fs i t x:=by
      intro i x
      calc
        _ = (List.ofFn (fun t:Fin (F i).length=>(F i).get t x)).prod:=by
          congr 1
          calc (F i).map (fun f=>f x) = (List.ofFn (List.get (F i))).map (fun f=>f x):=
                congrArg (List.map (fun f=>f x)) (List.ofFn_get (F i)).symm
            _ = _:=by rw[List.map_ofFn];rfl
        _ = ∏t:Fin (F i).length,(F i).get t x:=List.prod_ofFn
        _ = _:=((finCongr (hFl i).symm).prod_comp (fun t:Fin (F i).length=>(F i).get t x)).symm
    have htarget:∀x,
        A*(∑xi:Fin (n-1)→Fin 2,(X xi 0 x-X xi 1 x)*∏v,Y v (xi v) x)*
          (∏i,R i x*((H i 1 x)^(al i-1)+(-1:ℝ)^(al i+(eta i:ℕ))*(H i 0 x)^(al i-1))/2)*
          (∏j,E j x)=∑i:Sig,eps i*∏t:Fin (d+r),Fs i t x:=by
      intro x
      rw[hEq x]
      simp only[hprod]
    have hmass:(Fintype.card Sig:ℝ)*(A*(1/2:ℝ)^q)=(2:ℝ)^n*A:=by
      rw[←hsumeps]
      simp only[heps,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    refine ⟨T,hin,hout,hTd,by simpa only[hcard] using hTw,by simpa only[hcard] using hTr,?_⟩
    intro x hx
    rw[htarget]
    simpa only[hmass] using hTe x hx
  have normalized_state_component : (∀ (d n q r B M:ℕ) (hn:1 ≤ n) (hnd:n ≤ d) (hqd:q ≤ d) (hr:1 ≤ r) (hrd:r ≤ d) (hM:1 ≤ M)
    (al:Fin q→ℕ) (hal:∀i,1 ≤ al i) (hsum:∑i,al i=r) (eta:Fin q→Fin 2)
    (S:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hinS:S.dim 0=d) (hwS:∀j,j ≤ S.depth+1→S.dim j ≤ B)
    (Omega:Set (Fin d→ℝ)) (A C:ℝ) (hA:0 < A) (hC:1 ≤ C) (hAC:A ≤ C)
    (bf:Fin (n-1)→ℝ) (bc:Fin q→ℝ) (hbf:∀i,0 < bf i) (hbc:∀i,0 < bc i)
    (hcapf:∀i,A/bf i ≤ 2*C) (hcapc:∀i,A/bc i ≤ 2*C)
    (ix:(Fin (n-1)→Fin 2)→Fin 2→Fin (S.dim (S.depth+1)))
    (iy:Fin (n-1)→Fin 2→Fin (S.dim (S.depth+1)))
    (ir:Fin q→Fin (S.dim (S.depth+1))) (ih:Fin q→Fin 2→Fin (S.dim (S.depth+1)))
    (ie:Fin (d-n)→Fin (S.dim (S.depth+1))) (nu:Fin (d-n)→Fin 2)
    (hxr:∀i b,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (ix i b)∈Set.Icc 0 A)
    (hyr:∀i b,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (iy i b)∈Set.Icc 0 (bf i))
    (hrr:∀i,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (ir i)∈Set.Icc 0 (bc i))
    (hhr:∀i b,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (ih i b)∈Set.Icc 0 (bc i))
    (her:∀i,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (ie i)∈Set.Icc (0:ℝ) 1),
    let sv:(Fin d→ℝ)→Fin (S.dim (S.depth+1))→ℝ:=fun x j=>S.eval (fun t=>x (Fin.cast hinS t)) j
    let X:=fun i b x=>sv x (ix i b)/A
    let Y:=fun i b x=>sv x (iy i b)/bf i
    let R:=fun i x=>sv x (ir i)/bc i
    let H:=fun i b x=>sv x (ih i b)/bc i
    let E:=fun i x=>if (nu i:ℕ)=0 then 1-sv x (ie i) else sv x (ie i)
    ∃(T:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin:T.dim 0=d) (hout:T.dim (T.depth+1)=1),
      T.depth=S.depth+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r)*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd (d+r) M ∧
      (∀j,j ≤ T.depth+1→T.dim j ≤ max B (2^(n+q)*(10*(d+r)))) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S*
        (Real.sqrt (2^(n+q)*(d+r):ℕ)*(2*C/A)) *
        (6*Real.sqrt (2*Real.exp 1))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r))*
        (Real.sqrt (2^(n+q):ℕ)*(A*(1/2:ℝ)^q)) ∧
      ∀x∈Omega,
        |T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm 0)-
          A*(∑xi:Fin (n-1)→Fin 2,(X xi 0 x-X xi 1 x)*∏v,Y v (xi v) x)*
          (∏i,R i x*((H i 1 x)^(al i-1)+(-1:ℝ)^(al i+(eta i:ℕ))*(H i 0 x)^(al i-1))/2)*
          (∏j,E j x)| ≤
            ((2:ℝ)^n*A)*(9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r))-1)*(2:ℝ)^(-(2*(M:ℤ))))) := by
    intro d n q r B M hn hnd hqd hr hrd hM al hal hsum eta S hinS hwS Omega A C hA hC hAC bf bc hbf hbc hcapf hcapc ix iy ir ih ie nu hxr hyr hrr hhr her
    classical
    dsimp only
    let sv:(Fin d→ℝ)→Fin (S.dim (S.depth+1))→ℝ:=fun x j=>S.eval (fun t=>x (Fin.cast hinS t)) j
    let Pr:((Fin d→ℝ)→ℝ)→Prop:=fun g=>
      (∃(j:Fin (S.dim (S.depth+1))) (a b:ℝ),|a| ≤ 2*C/A ∧ ∀x∈Omega,g x=a*sv x j+b) ∧
      (∀x∈Omega,g x∈Set.Icc (0:ℝ) 1)
    let Atom:Type:={g:(Fin d→ℝ)→ℝ//Pr g}
    let atom:Atom→(Fin d→ℝ)→ℝ:=fun g=>g.val
    have hnorm (j:Fin (S.dim (S.depth+1))) (b:ℝ) (hb:0 < b) (hcap:A/b ≤ 2*C)
        (hval:∀x∈Omega,sv x j∈Set.Icc 0 b) : Pr (fun x=>sv x j/b):=by
      constructor
      · refine ⟨j,b⁻¹,0,?_,?_⟩
        · rw[abs_of_pos (inv_pos.mpr hb)]
          apply (le_div_iff₀ hA).2
          simpa only[div_eq_mul_inv,mul_comm] using hcap
        · intro x hx;dsimp only;ring
      · intro x hx
        obtain ⟨h0,h1⟩:=hval x hx
        exact ⟨div_nonneg h0 hb.le,(div_le_one hb).2 h1⟩
    have hnormX (i:Fin (n-1)→Fin 2) (b:Fin 2) : Pr (fun x=>sv x (ix i b)/A):=by
      apply hnorm _ A hA (by rw[div_self hA.ne'];linarith)
      exact hxr i b
    have hendpoint (i:Fin (d-n)) : Pr (fun x=>if (nu i:ℕ)=0 then 1-sv x (ie i) else sv x (ie i)):=by
      have hs:1 ≤ 2*C/A:=by apply (le_div_iff₀ hA).2;linarith
      by_cases hi:(nu i:ℕ)=0
      · constructor
        · refine ⟨ie i,-1,1,by simpa using hs,?_⟩
          intro x hx;simp only[if_pos hi];ring
        · intro x hx;dsimp only;rw[if_pos hi];have he:=her i x hx;constructor <;> linarith[he.1,he.2]
      · constructor
        · refine ⟨ie i,1,0,by simpa using hs,?_⟩
          intro x hx;simp only[if_neg hi,one_mul,add_zero]
        · intro x hx;dsimp only;rw[if_neg hi];exact her i x hx
    apply state_product_readout d n q r B M hn hnd hqd hr hrd hM al hal hsum eta S hinS hwS Omega A C hA (by linarith)
      Atom atom (fun a=>a.property.1) (fun a=>a.property.2)
      (fun i b x=>sv x (ix i b)/A) (fun i b x=>sv x (iy i b)/bf i)
      (fun i x=>sv x (ir i)/bc i) (fun i b x=>sv x (ih i b)/bc i)
      (fun i x=>if (nu i:ℕ)=0 then 1-sv x (ie i) else sv x (ie i))
    · intro i b;exact ⟨⟨_,hnormX i b⟩,rfl⟩
    · intro i b;exact ⟨⟨_,hnorm _ _ (hbf i) (hcapf i) (hyr i b)⟩,rfl⟩
    · intro i;exact ⟨⟨_,hnorm _ _ (hbc i) (hcapc i) (hrr i)⟩,rfl⟩
    · intro i b;exact ⟨⟨_,hnorm _ _ (hbc i) (hcapc i) (hhr i b)⟩,rfl⟩
    · intro i;exact ⟨⟨_,hendpoint i⟩,rfl⟩
  have normalizer_readout_source_budget : (∀ (d q r n m:ℕ) (hd:1 ≤ d) (hr:1 ≤ r) (hrd:r ≤ d)
    (hn:n ≤ d) (hm:m ≤ 2*d) (C:ℝ) (hC:0 ≤ C) (hCbound:C ≤ (2:ℝ)^(d-r)),
    (((2:ℝ)^q)⁻¹*(2:ℝ)^(n+q)*(2*C))*Real.sqrt m ≤ (4:ℝ)^d*Real.sqrt (2*d:ℕ)) := by
    intro d q r n m hd hr hrd hn hm C hC hCbound
    have hs:(((2:ℝ)^q)⁻¹*(2:ℝ)^(n+q)*(2*C))=(2:ℝ)^(n+1)*C := by
      rw[pow_add,pow_succ]
      field_simp
    rw[hs]
    have hp:(2:ℝ)^(n+1)*(2:ℝ)^(d-r) ≤ (4:ℝ)^d := by
      rw[←pow_add]
      have he:n+1+(d-r) ≤ 2*d:=by omega
      have h: (2:ℝ)^(n+1+(d-r)) ≤ (2:ℝ)^(2*d):=pow_le_pow_right₀ (by norm_num) he
      simpa only[pow_mul,show (2:ℝ)^2=4 by norm_num] using h
    calc
      _ ≤ ((2:ℝ)^(n+1)*(2:ℝ)^(d-r))*Real.sqrt m:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCbound (by positivity)) (Real.sqrt_nonneg _)
      _ ≤ (4:ℝ)^d*Real.sqrt m:=mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg _)
      _ ≤ _:=mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hm)) (by positivity)
  have normalizer_readout_cancel : (∀ (d n q r:ℕ) (A C:ℝ) (hA:0 < A),
    (Real.sqrt (2^(n+q)*(d+r):ℕ)*(2*C/A)) *
      (Real.sqrt (2^(n+q):ℕ)*(A*(1/2:ℝ)^q)) =
      (((2:ℝ)^q)⁻¹*(2:ℝ)^(n+q)*(2*C))*Real.sqrt (d+r:ℕ)) := by
    intro d n q r A C hA
    push_cast
    rw[Real.sqrt_mul (by positivity)]
    have hs:Real.sqrt ((2:ℝ)^(n+q))*Real.sqrt ((2:ℝ)^(n+q))=(2:ℝ)^(n+q):=
      Real.mul_self_sqrt (by positivity)
    have hi:(1/2:ℝ)^q=((2:ℝ)^q)⁻¹:=by rw[div_pow];simp
    rw[hi]
    field_simp
    ring_nf
    rw[Real.sq_sqrt (by positivity)]
    ring
  have product_md_budget : (∀ (d r:ℕ) (hd:1 ≤ d) (hr:r ≤ d),
    Nat.clog 2 (d+r) ≤ Nat.clog 2 d+1) := by
    intro d r hd hr
    apply (Nat.clog_le_iff_le_pow (by norm_num:1<2)).2
    have h:=Nat.le_pow_clog (by norm_num:1<2) d
    rw[pow_succ']
    omega
  have normalizer_readout_collapsed_budget : (∀ (d n q r:ℕ) (hd:1 ≤ d) (hr:1 ≤ r) (hrd:r ≤ d)
    (hn:n ≤ d) (A C:ℝ) (hA:0 < A) (hC:0 ≤ C) (hCap:C ≤ (2:ℝ)^(d-r)),
    (Real.sqrt (2^(n+q)*(d+r):ℕ)*(2*C/A)) *
      (Real.sqrt (2^(n+q):ℕ)*(A*(1/2:ℝ)^q)) ≤ (4:ℝ)^d*Real.sqrt (2*d:ℕ)) := by
    intro d n q r hd hr hrd hn A C hA hC hCap
    rw[normalizer_readout_cancel d n q r A C hA]
    exact normalizer_readout_source_budget d q r n (d+r) hd hr hrd hn (by omega) C hC hCap
  have product_gamma_extra_factor : ((6*Real.sqrt (2*Real.exp 1))*Real.sqrt 2 ≤ (20:ℝ)) := by
    have he:Real.exp 1 ≤ (25/9:ℝ):=by linarith[Real.exp_one_lt_d9]
    have hp:0 ≤ Real.exp 1:=(Real.exp_pos _).le
    have hs:Real.sqrt (Real.exp 1) ≤ (5/3:ℝ) := by
      exact (Real.sqrt_le_iff).mpr ⟨by norm_num,by nlinarith⟩
    have hmul:Real.sqrt (2*Real.exp 1)*Real.sqrt 2=2*Real.sqrt (Real.exp 1) := by
      rw[←Real.sqrt_mul (by positivity)]
      have heq:(2*Real.exp 1)*2=4*Real.exp 1:=by ring
      rw[heq,Real.sqrt_mul (by norm_num),show Real.sqrt (4:ℝ)=2 by norm_num]
    nlinarith
  have source_component_rho_budget : (∀ (d n r:ℕ) (hd:2 ≤ d) (hn:n ≤ d) (hr:r ≤ d)
    (C N:ℝ) (hC:0 ≤ C) (hCap:C ≤ (2:ℝ)^(d-2)) (hN:0 ≤ N) (hNB:N ≤ (2:ℝ)^d+7*d),
    Real.exp (((n:ℝ)-1)/2+((n:ℝ)+1)*C^2) * Real.exp ((d:ℝ)/2) * Real.sqrt 2 * N^2 *
      ((4:ℝ)^d*Real.sqrt (2*d:ℕ))*(6*Real.sqrt (2*Real.exp 1))^(Nat.clog 2 (d+r)) ≤ Gd d) := by
    intro d n r hd hn hr C N hC hCap hN hNB
    let G:ℝ:=6*Real.sqrt (2*Real.exp 1)
    let Es:ℝ:=((d:ℝ)+1)*(4:ℝ)^(d-1)+(5*(d:ℝ)-2)/4
    let Ec:ℝ:=((3*(d:ℝ)+1)/2)*(4:ℝ)^(d-2)+(2*(d:ℝ)-1)/2
    let En:ℝ:=((n:ℝ)-1)/2+((n:ℝ)+1)*C^2
    have hdR:(2:ℝ) ≤ d:=by exact_mod_cast hd
    have hnR:(n:ℝ) ≤ d:=by exact_mod_cast hn
    have hC2:C^2 ≤ (4:ℝ)^(d-2):=by
      calc
        _ ≤ ((2:ℝ)^(d-2))^2:=sq_le_sq₀ hC (by positivity) |>.2 hCap
        _ = _:=by rw[←pow_mul,Nat.mul_comm,pow_mul];norm_num
    have hEn:En+(d:ℝ)/2 ≤ Ec:=by
      have hcprod:((n:ℝ)+1)*C^2 ≤ ((d:ℝ)+1)*(4:ℝ)^(d-2):=
        mul_le_mul (by linarith) hC2 (sq_nonneg _) (by positivity)
      dsimp only[En,Ec]
      have hpow:0 ≤ (4:ℝ)^(d-2):=by positivity
      nlinarith
    have hG:1 ≤ G:=by
      have he:(1:ℝ) ≤ Real.exp 1:=Real.one_le_exp (by norm_num)
      have hs:(1:ℝ) ≤ Real.sqrt (2*Real.exp 1):=by exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith)
      dsimp only[G]
      linarith
    have hG0:0 ≤ G:=by linarith
    have hgpow:G^(Nat.clog 2 (d+r)) ≤ G^(Nat.clog 2 d)*G:=by
      have hh:=pow_le_pow_right₀ hG (product_md_budget d r (by omega) hr)
      simpa only[pow_succ] using hh
    have hN2:N^2 ≤ ((2:ℝ)^d+7*d)^2:=(sq_le_sq₀ hN (by positivity)).2 hNB
    have hx:N^2*(Real.sqrt 2*G) ≤ Real.exp (Es-Ec):=by
      calc
        _ ≤ (((2:ℝ)^d+7*d)^2)*20:=mul_le_mul hN2
          (by simpa only[G,mul_comm] using product_gamma_extra_factor) (by positivity) (by positivity)
        _ ≤ _:=source_extra_factor_budget_20 d hd
    have hEx:Real.exp En*Real.exp ((d:ℝ)/2)*Real.sqrt 2*N^2*G ≤ Real.exp Es:=by
      calc
        _ = Real.exp (En+(d:ℝ)/2)*(N^2*(Real.sqrt 2*G)):=by rw[Real.exp_add En ((d:ℝ)/2)];ring
        _ ≤ Real.exp Ec * Real.exp (Es-Ec):=mul_le_mul (Real.exp_le_exp.mpr hEn) hx (by positivity) (Real.exp_pos _).le
        _ = Real.exp Es:=by rw[←Real.exp_add];congr 1;ring
    have htwo:(1:ℝ) ≤ (2:ℝ)^((d:ℝ)/2):=Real.one_le_rpow (by norm_num) (by positivity)
    have hAll:
        Real.exp En*Real.exp ((d:ℝ)/2)*Real.sqrt 2*N^2 *
          ((4:ℝ)^d*Real.sqrt (2*d:ℕ))*G^(Nat.clog 2 (d+r)) ≤
        ((4:ℝ)^d*Real.sqrt (2*d:ℕ))*G^(Nat.clog 2 d)*Real.exp Es:=by
      calc
        _ ≤ Real.exp En*Real.exp ((d:ℝ)/2)*Real.sqrt 2*N^2 *
            ((4:ℝ)^d*Real.sqrt (2*d:ℕ))*(G^(Nat.clog 2 d)*G):=
          mul_le_mul_of_nonneg_left hgpow (by positivity)
        _ = ((4:ℝ)^d*Real.sqrt (2*d:ℕ))*G^(Nat.clog 2 d)*
            (Real.exp En*Real.exp ((d:ℝ)/2)*Real.sqrt 2*N^2*G):=by ring
        _ ≤ _:=mul_le_mul_of_nonneg_left hEx (by positivity)
    have hmdOwn:Nat.clog 2 d ≤ md d:=by
      change Nat.clog 2 d ≤ ⌈Real.logb (2:ℕ) (2*d:ℕ)⌉₊
      rw[Real.natCeil_logb_natCast]
      exact Nat.clog_mono_right 2 (by omega)
    have hpowOwn:G^(Nat.clog 2 d) ≤ G^(md d):=pow_le_pow_right₀ hG hmdOwn
    apply hAll.trans
    calc
      _ ≤ ((4:ℝ)^d*Real.sqrt (2*d:ℕ))*G^(md d)*Real.exp Es:=by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowOwn (by positivity)) (Real.exp_pos _).le
      _ ≤ (2:ℝ)^((d:ℝ)/2)*(((4:ℝ)^d*Real.sqrt (2*d:ℕ))*G^(md d)*Real.exp Es):=by
        exact le_mul_of_one_le_left (by positivity) htwo
      _ = Gd d:=by unfold Gd;dsimp only[G,Es];push_cast;ring
  have source_component_width_budget : (∀ (d n q r B:ℕ) (hd:1 ≤ d) (hn:n ≤ d) (hq:q ≤ d) (hr:r ≤ d)
    (hB:B ≤ 2^d+7*d), max B (2^(n+q)*(10*(d+r))) ≤ 20*d*4^d) := by
    intro d n q r B hd hn hq hr hB
    have hpow:2^(n+q) ≤ 4^d:=by
      rw[show (4:ℕ)^d=2^(2*d) by rw[pow_mul];norm_num]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hprod:2^(n+q)*(10*(d+r)) ≤ 4^d*(20*d):=
      Nat.mul_le_mul hpow (by omega)
    apply max_le
    · have hp2:2^d ≤ 4^d:=Nat.pow_le_pow_left (by omega) d
      have hp1:1 ≤ 4^d:=Nat.one_le_pow _ _ (by omega)
      nlinarith
    · nlinarith
  have source_normalized_component : (∀ (d n q r B M:ℕ) (hn:1 ≤ n) (hnd:n ≤ d) (hqd:q ≤ d) (hr:1 ≤ r) (hrd:r ≤ d) (hM:1 ≤ M)
    (al:Fin q→ℕ) (hal:∀i,1 ≤ al i) (hsum:∑i,al i=r) (eta:Fin q→Fin 2)
    (S:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hinS:S.dim 0=d) (hwS:∀j,j ≤ S.depth+1→S.dim j ≤ B)
    (Omega:Set (Fin d→ℝ)) (A C:ℝ) (hA:0 < A) (hC:1 ≤ C) (hAC:A ≤ C)
    (bf:Fin (n-1)→ℝ) (bc:Fin q→ℝ) (hbf:∀i,0 < bf i) (hbc:∀i,0 < bc i)
    (hcapf:∀i,A/bf i ≤ 2*C) (hcapc:∀i,A/bc i ≤ 2*C)
    (ix:(Fin (n-1)→Fin 2)→Fin 2→Fin (S.dim (S.depth+1)))
    (iy:Fin (n-1)→Fin 2→Fin (S.dim (S.depth+1)))
    (ir:Fin q→Fin (S.dim (S.depth+1))) (ih:Fin q→Fin 2→Fin (S.dim (S.depth+1)))
    (ie:Fin (d-n)→Fin (S.dim (S.depth+1))) (nu:Fin (d-n)→Fin 2)
    (hxr:∀i b,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (ix i b)∈Set.Icc 0 A)
    (hyr:∀i b,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (iy i b)∈Set.Icc 0 (bf i))
    (hrr:∀i,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (ir i)∈Set.Icc 0 (bc i))
    (hhr:∀i b,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (ih i b)∈Set.Icc 0 (bc i))
    (her:∀i,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (ie i)∈Set.Icc (0:ℝ) 1)
    (hd2:2 ≤ d) (hSize:B ≤ 2^d+7*d) (hRead:C ≤ (2:ℝ)^(d-r)) (hCap:C ≤ (2:ℝ)^(d-2))
    (N:ℝ) (hN:0 ≤ N) (hNB:N ≤ (2:ℝ)^d+7*d)
    (hRho:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S ≤ Real.exp (((n:ℝ)-1)/2+((n:ℝ)+1)*C^2)*Real.exp ((d:ℝ)/2)*Real.sqrt 2*N^2),
    let sv:(Fin d→ℝ)→Fin (S.dim (S.depth+1))→ℝ:=fun x j=>S.eval (fun t=>x (Fin.cast hinS t)) j
    let X:=fun i b x=>sv x (ix i b)/A
    let Y:=fun i b x=>sv x (iy i b)/bf i
    let R:=fun i x=>sv x (ir i)/bc i
    let H:=fun i b x=>sv x (ih i b)/bc i
    let E:=fun i x=>if (nu i:ℕ)=0 then 1-sv x (ie i) else sv x (ie i)
    ∃(T:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin:T.dim 0=d) (hout:T.dim (T.depth+1)=1),
      T.depth=S.depth+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r)*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd (d+r) M ∧
      (∀j,j ≤ T.depth+1→T.dim j ≤ 20*d*4^d) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ Statlib.Imported.Gd d ∧
      ∀x∈Omega,
        |T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm 0)-
          A*(∑xi:Fin (n-1)→Fin 2,(X xi 0 x-X xi 1 x)*∏v,Y v (xi v) x)*
          (∏i,R i x*((H i 1 x)^(al i-1)+(-1:ℝ)^(al i+(eta i:ℕ))*(H i 0 x)^(al i-1))/2)*
          (∏j,E j x)| ≤
            ((2:ℝ)^n*A)*(9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r))-1)*(2:ℝ)^(-(2*(M:ℤ))))) := by
    intro d n q r B M hn hnd hqd hr hrd hM al hal hsum eta S hinS hwS Omega A C hA hC hAC bf bc hbf hbc hcapf hcapc ix iy ir ih ie nu hxr hyr hrr hhr her hd2 hSize hRead hCap N hN hNB hRho
    classical
    dsimp only
    obtain ⟨T,hin,hout,hTd,hTw,hTr,hTe⟩:=normalized_state_component d n q r B M hn hnd hqd hr hrd hM al hal hsum eta
      S hinS hwS Omega A C hA hC hAC bf bc hbf hbc hcapf hcapc ix iy ir ih ie nu hxr hyr hrr hhr her
    have hSr:0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S:=by
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
      apply Finset.prod_nonneg
      intro j hj
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
      apply Real.sSup_nonneg
      rintro a ⟨I,J,hI,hJ,rfl⟩
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      split_ifs
      · exact norm_nonneg _
      · exact le_rfl
    have hNorm:=normalizer_readout_collapsed_budget d n q r (by omega) hr hrd hnd A C hA (by linarith) hRead
    have hBound:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ Statlib.Imported.Gd d:=by
      calc
        _ ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S*(Real.sqrt (2^(n+q)*(d+r):ℕ)*(2*C/A)) *
            (6*Real.sqrt (2*Real.exp 1))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r))*(Real.sqrt (2^(n+q):ℕ)*(A*(1/2:ℝ)^q)):=hTr
        _ = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S*((Real.sqrt (2^(n+q)*(d+r):ℕ)*(2*C/A)) *
            (Real.sqrt (2^(n+q):ℕ)*(A*(1/2:ℝ)^q)))*(6*Real.sqrt (2*Real.exp 1))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r)):=by ring
        _ ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S*((4:ℝ)^d*Real.sqrt (2*d:ℕ))*(6*Real.sqrt (2*Real.exp 1))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r)):=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNorm hSr) (by positivity)
        _ ≤ (Real.exp (((n:ℝ)-1)/2+((n:ℝ)+1)*C^2)*Real.exp ((d:ℝ)/2)*Real.sqrt 2*N^2)*
            ((4:ℝ)^d*Real.sqrt (2*d:ℕ))*(6*Real.sqrt (2*Real.exp 1))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r)):=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRho (by positivity)) (by positivity)
        _ ≤ _:=source_component_rho_budget d n r hd2 hnd hrd C N (by linarith) hCap hN hNB
    exact ⟨T,hin,hout,hTd,fun j hj=>(hTw j hj).trans (source_component_width_budget d n q r B (by omega) hnd hqd hrd hSize),hBound,hTe⟩
  have state_product_target_bound : (∀ (d n q r:ℕ) (hn:1 ≤ n) (hnd:n ≤ d) (hqd:q ≤ d) (hrd:r ≤ d)
    (al:Fin q→ℕ) (hal:∀i,1 ≤ al i) (hsum:∑i,al i=r) (eta:Fin q→Fin 2)
    (A:ℝ) (hA:0 ≤ A)
    (X:(Fin (n-1)→Fin 2)→Fin 2→ℝ) (Y:Fin (n-1)→Fin 2→ℝ)
    (R:Fin q→ℝ) (H:Fin q→Fin 2→ℝ) (E:Fin (d-n)→ℝ)
    (hX:∀i b,X i b∈Set.Icc (0:ℝ) 1) (hY:∀i b,Y i b∈Set.Icc (0:ℝ) 1)
    (hR:∀i,R i∈Set.Icc (0:ℝ) 1) (hH:∀i b,H i b∈Set.Icc (0:ℝ) 1) (hE:∀i,E i∈Set.Icc (0:ℝ) 1),
    |A*(∑xi:Fin (n-1)→Fin 2,(X xi 0-X xi 1)*∏v,Y v (xi v))*
      (∏i,R i*((H i 1)^(al i-1)+(-1:ℝ)^(al i+(eta i:ℕ))*(H i 0)^(al i-1))/2)*
      (∏j,E j)| ≤ (2:ℝ)^n*A) := by
    intro d n q r hn hnd hqd hrd al hal hsum eta A hA X Y R H E hX hY hR hH hE
    classical
    obtain ⟨Sig,inst,hcard,hcardle,eps,F,hFl,hFk,hFP,hEq,heps,hsumeps⟩:=
      state_product_certificate_strong (D:=Unit) d n q r hn hnd hqd hrd al hal hsum eta A hA
        (fun i b _=>X i b) (fun i b _=>Y i b) (fun i _=>R i) (fun i b _=>H i b) (fun i _=>E i)
        (fun f=>∀u:Unit,f u∈Set.Icc (0:ℝ) 1)
        (fun i b _=>hX i b) (fun i b _=>hY i b) (fun i _=>hR i) (fun i b _=>hH i b) (fun i _=>hE i)
    letI:Fintype Sig:=inst
    have hprod (l:List ℝ) (hl:∀a∈l,a∈Set.Icc (0:ℝ) 1) : l.prod∈Set.Icc (0:ℝ) 1:=by
      induction l with
      | nil=>simp
      | cons a l ih=>
        have ha:=hl a (by simp)
        have hh:=ih (fun b hb=>hl b (by simp[hb]))
        simp only[List.prod_cons]
        constructor
        · exact mul_nonneg ha.1 hh.1
        · exact (mul_le_mul ha.2 hh.2 hh.1 (by norm_num)).trans_eq (by ring)
    have hF:∀i:Sig,|((F i).map (fun f=>f ())).prod| ≤ 1:=by
      intro i
      have hh:=hprod ((F i).map (fun f=>f ())) (by
        intro a ha
        obtain ⟨f,hf,rfl⟩:=List.mem_map.mp ha
        exact hFP i f hf ())
      rw[abs_of_nonneg hh.1]
      exact hh.2
    rw[hEq ()]
    calc
      _ ≤ ∑i:Sig,|eps i*((F i).map (fun f=>f ())).prod|:=Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑i:Sig,|eps i|:=Finset.sum_le_sum (fun i _=>by rw[abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (hF i))
      _ = _:=hsumeps
  have normalized_state_target_bound : (∀ (d n q r B M:ℕ) (hn:1 ≤ n) (hnd:n ≤ d) (hqd:q ≤ d) (hr:1 ≤ r) (hrd:r ≤ d) (hM:1 ≤ M)
    (al:Fin q→ℕ) (hal:∀i,1 ≤ al i) (hsum:∑i,al i=r) (eta:Fin q→Fin 2)
    (S:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hinS:S.dim 0=d) (hwS:∀j,j ≤ S.depth+1→S.dim j ≤ B)
    (Omega:Set (Fin d→ℝ)) (A C:ℝ) (hA:0 < A) (hC:1 ≤ C) (hAC:A ≤ C)
    (bf:Fin (n-1)→ℝ) (bc:Fin q→ℝ) (hbf:∀i,0 < bf i) (hbc:∀i,0 < bc i)
    (hcapf:∀i,A/bf i ≤ 2*C) (hcapc:∀i,A/bc i ≤ 2*C)
    (ix:(Fin (n-1)→Fin 2)→Fin 2→Fin (S.dim (S.depth+1)))
    (iy:Fin (n-1)→Fin 2→Fin (S.dim (S.depth+1)))
    (ir:Fin q→Fin (S.dim (S.depth+1))) (ih:Fin q→Fin 2→Fin (S.dim (S.depth+1)))
    (ie:Fin (d-n)→Fin (S.dim (S.depth+1))) (nu:Fin (d-n)→Fin 2)
    (hxr:∀i b,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (ix i b)∈Set.Icc 0 A)
    (hyr:∀i b,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (iy i b)∈Set.Icc 0 (bf i))
    (hrr:∀i,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (ir i)∈Set.Icc 0 (bc i))
    (hhr:∀i b,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (ih i b)∈Set.Icc 0 (bc i))
    (her:∀i,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (ie i)∈Set.Icc (0:ℝ) 1),
    let sv:(Fin d→ℝ)→Fin (S.dim (S.depth+1))→ℝ:=fun x j=>S.eval (fun t=>x (Fin.cast hinS t)) j
    let X:=fun i b x=>sv x (ix i b)/A
    let Y:=fun i b x=>sv x (iy i b)/bf i
    let R:=fun i x=>sv x (ir i)/bc i
    let H:=fun i b x=>sv x (ih i b)/bc i
    let E:=fun i x=>if (nu i:ℕ)=0 then 1-sv x (ie i) else sv x (ie i)
    ∀x∈Omega,|A*(∑xi:Fin (n-1)→Fin 2,(X xi 0 x-X xi 1 x)*∏v,Y v (xi v) x)*
          (∏i,R i x*((H i 1 x)^(al i-1)+(-1:ℝ)^(al i+(eta i:ℕ))*(H i 0 x)^(al i-1))/2)*
          (∏j,E j x)| ≤ (2:ℝ)^n*A) := by
    intro d n q r B M hn hnd hqd hr hrd hM al hal hsum eta S hinS hwS Omega A C hA hC hAC bf bc hbf hbc hcapf hcapc ix iy ir ih ie nu hxr hyr hrr hhr her
    classical
    dsimp only
    intro x hx
    have hnorm (j:Fin (S.dim (S.depth+1))) (b:ℝ) (hb:0 < b)
        (hv:S.eval (fun t=>x (Fin.cast hinS t)) j∈Set.Icc 0 b) :
        S.eval (fun t=>x (Fin.cast hinS t)) j/b∈Set.Icc (0:ℝ) 1:=
      ⟨div_nonneg hv.1 hb.le,(div_le_one hb).2 hv.2⟩
    apply state_product_target_bound d n q r hn hnd hqd hrd al hal hsum eta A hA.le
      (fun i b=>S.eval (fun t=>x (Fin.cast hinS t)) (ix i b)/A)
      (fun i b=>S.eval (fun t=>x (Fin.cast hinS t)) (iy i b)/bf i)
      (fun i=>S.eval (fun t=>x (Fin.cast hinS t)) (ir i)/bc i)
      (fun i b=>S.eval (fun t=>x (Fin.cast hinS t)) (ih i b)/bc i)
      (fun i=>if (nu i:ℕ)=0 then 1-S.eval (fun t=>x (Fin.cast hinS t)) (ie i) else S.eval (fun t=>x (Fin.cast hinS t)) (ie i))
    · intro i b;exact hnorm _ A hA (hxr i b x hx)
    · intro i b;exact hnorm _ _ (hbf i) (hyr i b x hx)
    · intro i;exact hnorm _ _ (hbc i) (hrr i x hx)
    · intro i b;exact hnorm _ _ (hbc i) (hhr i b x hx)
    · intro i
      by_cases hi:(nu i:ℕ)=0
      · simp only[if_pos hi]
        have he:=her i x hx
        constructor <;> linarith[he.1,he.2]
      · simp only[if_neg hi]
        exact her i x hx
  have level_add_two_le_three_dyadic : (∀ (J:ℕ), J+2 ≤ 3*2^J) := by
    intro J
    have hJ:=(Nat.lt_two_pow_self (n:=J))
    have hpow:1 ≤ 2^J:=Nat.one_le_pow J 2 (by norm_num)
    omega
  have lambda_count_nat_bound : (∀ (d p J:ℕ) (hp:p ≤ d),
    (J+2)^p ≤ 3^d*(2^J)^p) := by
    intro d p J hp
    calc
      _ ≤ (3*2^J)^p:=Nat.pow_le_pow_left (level_add_two_le_three_dyadic J) p
      _ = 3^p*(2^J)^p:=Nat.mul_pow _ _ _
      _ ≤ 3^d*(2^J)^p:=Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hp)
  have precision_extra_depth_nat_bound : (∀ (d p J:ℕ) (hp:p+1 ≤ d),
    J*(J+2)^p ≤ 3^d*(2^J)^d) := by
    intro d p J hp
    have hJ:J ≤ 2^J:=((Nat.lt_two_pow_self (n:=J))).le
    calc
      _ ≤ 2^J*(3^d*(2^J)^p):=Nat.mul_le_mul hJ (lambda_count_nat_bound d p J (by omega))
      _ = 3^d*(2^J)^(p+1):=by rw[pow_succ];ring
      _ ≤ 3^d*(2^J)^d:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) hp)
  have precision_extra_depth_bound : (∀ (d p J:ℕ) (hp:p+1 ≤ d),
    (J:ℝ)*((J:ℝ)+2)^p ≤ (3:ℝ)^d*((2:ℝ)^J)^d) := by
    intro d p J hp
    exact_mod_cast precision_extra_depth_nat_bound d p J hp
  have precision_clog_bound : (∀ (d k:ℕ) (hk:k ≤ 2*d), Nat.clog 2 k ≤ 2*d) := by
    intro d k hk
    exact ((Nat.clog_le_iff_le_pow (by norm_num : 1<2)).2 ((Nat.lt_two_pow_self (n:=k))).le).trans hk
  have precision_product_coefficient_bound : (∀ (d k:ℕ) (hk:k ≤ 2*d),
    9*((2.1:ℝ)^(Nat.clog 2 k)-1) ≤ (4:ℝ)^(2*d+2)) := by
    intro d k hk
    have hcl:=precision_clog_bound d k hk
    have h1: (2.1:ℝ)^(Nat.clog 2 k) ≤ 4^(Nat.clog 2 k):=pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h2:(4:ℝ)^(Nat.clog 2 k) ≤ 4^(2*d):=pow_le_pow_right₀ (by norm_num) hcl
    have hp:0 ≤ (4:ℝ)^(2*d):=by positivity
    rw[pow_add]
    norm_num
    nlinarith[h1.trans h2]
  have lambda_count_four_bound : (∀ (d p J:ℕ) (hp:p ≤ d),
    ((J:ℝ)+2)^p ≤ (4:ℝ)^(d*J+d)) := by
    intro d p J hp
    have h3:(3:ℝ)^d ≤ 4^d:=pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h2:((2:ℝ)^J)^p ≤ ((4:ℝ)^J)^d:=by
      have h24:(2:ℝ)^J ≤ (4:ℝ)^J:=pow_le_pow_left₀ (by norm_num) (by norm_num) J
      apply (pow_le_pow_left₀ (by positivity) h24 p).trans
      exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hp
    have hh:((J:ℝ)+2)^p ≤ (3:ℝ)^d*((2:ℝ)^J)^p:=by exact_mod_cast lambda_count_nat_bound d p J hp
    calc
      _ ≤ (3:ℝ)^d*((2:ℝ)^J)^p:=hh
      _ ≤ (4:ℝ)^d*((4:ℝ)^J)^d:=mul_le_mul h3 h2 (by positivity) (by positivity)
      _ = (4:ℝ)^(d*J+d):=by rw[←pow_mul,←pow_add];congr 1;ring
  have precision_total_error_budget : (∀ (d p J M k:ℕ) (hp:p ≤ d) (hk:k ≤ 2*d),
    (((J:ℝ)+2)^p * (4:ℝ)^d * (9*((2.1:ℝ)^(Nat.clog 2 k)-1))) /
      (4:ℝ)^(M+(d*J+10*d+10)) ≤ ((4:ℝ)^M)⁻¹) := by
    intro d p J M k hp hk
    have hcoef:=precision_product_coefficient_bound d k hk
    have hcoef0:0 ≤ 9*((2.1:ℝ)^(Nat.clog 2 k)-1):=by
      have hh:=one_le_pow₀ (by norm_num:(1:ℝ) ≤ 2.1) (n:=Nat.clog 2 k)
      linarith
    have hn:((J:ℝ)+2)^p * (4:ℝ)^d * (9*((2.1:ℝ)^(Nat.clog 2 k)-1)) ≤
        (4:ℝ)^(d*J+4*d+2):=by
      calc
        _ ≤ (4:ℝ)^(d*J+d)*4^d*4^(2*d+2):=mul_le_mul
          (mul_le_mul_of_nonneg_right (lambda_count_four_bound d p J hp) (by positivity)) hcoef hcoef0 (by positivity)
        _ = _:=by rw[←pow_add,←pow_add];congr 1;omega
    have hn':((J:ℝ)+2)^p * (4:ℝ)^d * (9*((2.1:ℝ)^(Nat.clog 2 k)-1)) ≤
        (4:ℝ)^(d*J+10*d+10):=hn.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    apply (div_le_iff₀ (by positivity:(0:ℝ) < 4^(M+(d*J+10*d+10)))).2
    rw[pow_add]
    simpa only[inv_mul_cancel_left₀ (by positivity:(4:ℝ)^M≠0)] using hn'
  have binary_negative_double : (∀ (D:ℕ),
    (2:ℝ)^(-(2*(D:ℤ)))=((4:ℝ)^D)⁻¹) := by
    intro D
    rw[zpow_neg]
    have he:(2:ℝ)^(2*(D:ℤ))=(4:ℝ)^D:=by
      rw[show 2*(D:ℤ)=((2*D:ℕ):ℤ) by omega,zpow_natCast,pow_mul]
      norm_num
    rw[he]
  have precision_total_error_zpow : (∀ (d p J M k:ℕ) (hp:p ≤ d) (hk:k ≤ 2*d),
    (((J:ℝ)+2)^p * (4:ℝ)^d * (9*((2.1:ℝ)^(Nat.clog 2 k)-1))) *
      (2:ℝ)^(-(2*((M+(d*J+10*d+10):ℕ):ℤ))) ≤ (2:ℝ)^(-(2*(M:ℤ)))) := by
    intro d p J M k hp hk
    simpa only[binary_negative_double,div_eq_mul_inv] using precision_total_error_budget d p J M k hp hk
  have product_precision_error_le_one : (∀ (d J M k:ℕ) (hk:k ≤ 2*d),
    (9*((2.1:ℝ)^(Nat.clog 2 k)-1)) *
      (2:ℝ)^(-(2*((M+(d*J+10*d+10):ℕ):ℤ))) ≤ 1) := by
    intro d J M k hk
    rw[binary_negative_double,←div_eq_mul_inv]
    apply (div_le_one (by positivity)).2
    exact (precision_product_coefficient_bound d k hk).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have normalized_addend_sup_bound : (∀ (d n:ℕ) (hd:1 ≤ d) (hn:n ≤ d)
    (A f v eps:ℝ) (hA:0 ≤ A) (hAcap:A ≤ (2:ℝ)^(d-1))
    (heps:eps ≤ 1) (hf:|f| ≤ (2:ℝ)^n*A)
    (hv:|v-f| ≤ (2:ℝ)^n*A*eps), |v| ≤ (4:ℝ)^d) := by
    intro d n hd hn A f v eps hA hAcap heps hf hv
    have hbase:0 ≤ (2:ℝ)^n*A:=by positivity
    have hve:|v-f| ≤ (2:ℝ)^n*A:=hv.trans (by nlinarith)
    have habs:|v| ≤ 2*((2:ℝ)^n*A):=by
      calc
        _=|(v-f)+f|:=by congr 1;ring
        _ ≤ |v-f|+|f|:=abs_add_le _ _
        _ ≤ 2*((2:ℝ)^n*A):=by linarith
    apply habs.trans
    calc
      _ ≤ 2*((2:ℝ)^n*2^(d-1)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAcap (by positivity)) (by norm_num)
      _ = (2:ℝ)^(n+d):=by
        rw[←pow_add,←pow_succ']
        congr 1 <;> omega
      _ ≤ (2:ℝ)^(2*d):=pow_le_pow_right₀ (by norm_num) (by omega)
      _ = (4:ℝ)^d:=by rw[pow_mul];norm_num
  have shifted_precision_depth_budget_nat : (∀ (d p J M:ℕ) (hp:p+1 ≤ d),
    (J+2)^p*(M+d*J+10*d+11) ≤
      ((11*d+10)*3^d)*(2^J)^d + (J+2)^(d-1)*(M+1)) := by
    intro d p J M hp
    have hc:(J+2)^p ≤ 3^d*(2^J)^d:=
      (lambda_count_nat_bound d p J (by omega)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) (by omega)))
    have hJ:=precision_extra_depth_nat_bound d p J hp
    have hJ':(J+2)^p*(d*J) ≤ d*(3^d*(2^J)^d):=by
      simpa only[mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_left d hJ
    have hc':(J+2)^p*(10*d+10) ≤ (10*d+10)*(3^d*(2^J)^d):=by
      simpa only[mul_comm] using Nat.mul_le_mul_left (10*d+10) hc
    have hm:(J+2)^p*(M+1) ≤ (J+2)^(d-1)*(M+1):=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
    nlinarith
  have shifted_precision_depth_budget : (∀ (d p J M:ℕ) (hp:p+1 ≤ d),
    ((J:ℝ)+2)^p*((M:ℝ)+d*J+10*d+11) ≤
      (((11*d+10:ℕ):ℝ)*(3:ℝ)^d)*((2:ℝ)^J)^d + ((J:ℝ)+2)^(d-1)*((M:ℝ)+1)) := by
    intro d p J M hp
    exact_mod_cast shifted_precision_depth_budget_nat d p J M hp
  have source_normalized_component_bounded : (∀ (d n q r B M:ℕ) (hn:1 ≤ n) (hnd:n ≤ d) (hqd:q ≤ d) (hr:1 ≤ r) (hrd:r ≤ d) (hM:1 ≤ M)
    (al:Fin q→ℕ) (hal:∀i,1 ≤ al i) (hsum:∑i,al i=r) (eta:Fin q→Fin 2)
    (S:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hinS:S.dim 0=d) (hwS:∀j,j ≤ S.depth+1→S.dim j ≤ B)
    (Omega:Set (Fin d→ℝ)) (A C:ℝ) (hA:0 < A) (hC:1 ≤ C) (hAC:A ≤ C)
    (bf:Fin (n-1)→ℝ) (bc:Fin q→ℝ) (hbf:∀i,0 < bf i) (hbc:∀i,0 < bc i)
    (hcapf:∀i,A/bf i ≤ 2*C) (hcapc:∀i,A/bc i ≤ 2*C)
    (ix:(Fin (n-1)→Fin 2)→Fin 2→Fin (S.dim (S.depth+1)))
    (iy:Fin (n-1)→Fin 2→Fin (S.dim (S.depth+1)))
    (ir:Fin q→Fin (S.dim (S.depth+1))) (ih:Fin q→Fin 2→Fin (S.dim (S.depth+1)))
    (ie:Fin (d-n)→Fin (S.dim (S.depth+1))) (nu:Fin (d-n)→Fin 2)
    (hxr:∀i b,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (ix i b)∈Set.Icc 0 A)
    (hyr:∀i b,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (iy i b)∈Set.Icc 0 (bf i))
    (hrr:∀i,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (ir i)∈Set.Icc 0 (bc i))
    (hhr:∀i b,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (ih i b)∈Set.Icc 0 (bc i))
    (her:∀i,∀x∈Omega,S.eval (fun t=>x (Fin.cast hinS t)) (ie i)∈Set.Icc (0:ℝ) 1)
    (hd2:2 ≤ d) (hSize:B ≤ 2^d+7*d) (hRead:C ≤ (2:ℝ)^(d-r)) (hCap:C ≤ (2:ℝ)^(d-2))
    (N:ℝ) (hN:0 ≤ N) (hNB:N ≤ (2:ℝ)^d+7*d)
    (hRho:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S ≤ Real.exp (((n:ℝ)-1)/2+((n:ℝ)+1)*C^2)*Real.exp ((d:ℝ)/2)*Real.sqrt 2*N^2)
    (hPrecision:9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r))-1)*(2:ℝ)^(-(2*(M:ℤ))) ≤ 1),
    let sv:(Fin d→ℝ)→Fin (S.dim (S.depth+1))→ℝ:=fun x j=>S.eval (fun t=>x (Fin.cast hinS t)) j
    let X:=fun i b x=>sv x (ix i b)/A
    let Y:=fun i b x=>sv x (iy i b)/bf i
    let R:=fun i x=>sv x (ir i)/bc i
    let H:=fun i b x=>sv x (ih i b)/bc i
    let E:=fun i x=>if (nu i:ℕ)=0 then 1-sv x (ie i) else sv x (ie i)
    ∃(T:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin:T.dim 0=d) (hout:T.dim (T.depth+1)=1),
      T.depth=S.depth+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r)*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd (d+r) M ∧
      (∀j,j ≤ T.depth+1→T.dim j ≤ 20*d*4^d) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ Statlib.Imported.Gd d ∧
      (∀x∈Omega,|T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm 0)| ≤ (4:ℝ)^d) ∧
      ∀x∈Omega,
        |T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm 0)-
          A*(∑xi:Fin (n-1)→Fin 2,(X xi 0 x-X xi 1 x)*∏v,Y v (xi v) x)*
          (∏i,R i x*((H i 1 x)^(al i-1)+(-1:ℝ)^(al i+(eta i:ℕ))*(H i 0 x)^(al i-1))/2)*
          (∏j,E j x)| ≤
            ((2:ℝ)^n*A)*(9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r))-1)*(2:ℝ)^(-(2*(M:ℤ))))) := by
    intro d n q r B M hn hnd hqd hr hrd hM al hal hsum eta S hinS hwS Omega A C hA hC hAC bf bc hbf hbc hcapf hcapc ix iy ir ih ie nu hxr hyr hrr hhr her hd2 hSize hRead hCap N hN hNB hRho hPrecision
    classical
    dsimp only
    obtain ⟨T,hin,hout,hTd,hTw,hTr,hTe⟩:=source_normalized_component d n q r B M hn hnd hqd hr hrd hM al hal hsum eta
      S hinS hwS Omega A C hA hC hAC bf bc hbf hbc hcapf hcapc ix iy ir ih ie nu hxr hyr hrr hhr her
      hd2 hSize hRead hCap N hN hNB hRho
    have hTarget:=normalized_state_target_bound d n q r B M hn hnd hqd hr hrd hM al hal hsum eta
      S hinS hwS Omega A C hA hC hAC bf bc hbf hbc hcapf hcapc ix iy ir ih ie nu hxr hyr hrr hhr her
    have hAcap:A ≤ (2:ℝ)^(d-1):=hAC.trans (hRead.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
    refine ⟨T,hin,hout,hTd,hTw,hTr,?_,hTe⟩
    intro x hx
    exact normalized_addend_sup_bound d n (by omega) hnd A _ _ _ hA.le hAcap hPrecision (hTarget x hx) (hTe x hx)
  exact ⟨source_normalized_component_bounded,product_precision_error_le_one,precision_total_error_zpow,shifted_precision_depth_budget⟩
  /- @proof-region region.native.ArrayNetwork.C end -/
end
end Statlib.Imported
#print axioms Statlib.Imported.native_array_group_c

