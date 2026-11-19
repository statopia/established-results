import Lean
import Mathlib

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))

theorem geometric_scan_product_bound {I:Type} [Fintype I] (K:I→ℕ) (h:I→ℝ)
    (hh:∀i,0 < h i) (hKh:∀i,(K i:ℝ)*h i=1) :
    (∏i:I,(Real.sqrt (1+h i))^(K i)) ≤ Real.exp ((Fintype.card I:ℝ)/2) := by
  classical
  have hi:∀i,(Real.sqrt (1+h i))^(K i) ≤ Real.exp (1/2) := by
    intro i
    have hs:Real.sqrt (1+h i) ≤ Real.exp (h i/2) := by
      have hle:1+h i ≤ Real.exp (h i):=by linarith[Real.add_one_le_exp (h i)]
      exact (Real.sqrt_le_sqrt hle).trans (le_of_eq (Real.exp_half (h i)).symm)
    calc
      _ ≤ (Real.exp (h i/2))^(K i):=pow_le_pow_left₀ (Real.sqrt_nonneg _) hs _
      _=Real.exp ((K i:ℝ)*(h i/2)):=by rw[Real.exp_nat_mul]
      _=Real.exp (1/2):=by congr 1;nlinarith[hKh i]
  calc
    _ ≤ ∏i:I,Real.exp (1/2):=Finset.prod_le_prod (fun i _=>by positivity) (fun i _=>hi i)
    _=Real.exp ((Fintype.card I:ℝ)/2):=by
      rw[Finset.prod_const,Finset.card_univ,←Real.exp_nat_mul]
      congr 1
      ring

theorem source_exponential_reserve (d:ℕ) (hd:2 ≤ d) :
    ((3*(d:ℝ)+1)/2)*((4:ℝ)^(d-2))+((2*(d:ℝ)-1)/2)+9 ≤
      ((d:ℝ)+1)*((4:ℝ)^(d-1))+(5*(d:ℝ)-2)/4 := by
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
theorem source_extra_factor_budget_20 (d:ℕ) (hd:2 ≤ d) :
    ((2:ℝ)^d+7*(d:ℝ))^2*20 ≤
      Real.exp ((((d:ℝ)+1)*((4:ℝ)^(d-1))+(5*(d:ℝ)-2)/4)-
        (((3*(d:ℝ)+1)/2)*((4:ℝ)^(d-2))+((2*(d:ℝ)-1)/2))) := by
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
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.geometric_scan_product_bound
#print axioms LipschitzIntermediateRepair.source_exponential_reserve

#print axioms LipschitzIntermediateRepair.source_extra_factor_budget_20

