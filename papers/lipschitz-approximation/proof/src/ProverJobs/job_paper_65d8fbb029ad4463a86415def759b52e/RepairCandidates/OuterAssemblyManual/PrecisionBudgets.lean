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

theorem level_add_two_le_three_dyadic (J:ℕ) : J+2 ≤ 3*2^J := by
  have hJ:=(Nat.lt_two_pow_self (n:=J))
  have hpow:1 ≤ 2^J:=Nat.one_le_pow J 2 (by norm_num)
  omega

theorem lambda_count_nat_bound (d p J:ℕ) (hp:p ≤ d) :
    (J+2)^p ≤ 3^d*(2^J)^p := by
  calc
    _ ≤ (3*2^J)^p:=Nat.pow_le_pow_left (level_add_two_le_three_dyadic J) p
    _ = 3^p*(2^J)^p:=Nat.mul_pow _ _ _
    _ ≤ 3^d*(2^J)^p:=Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hp)

theorem precision_extra_depth_nat_bound (d p J:ℕ) (hp:p+1 ≤ d) :
    J*(J+2)^p ≤ 3^d*(2^J)^d := by
  have hJ:J ≤ 2^J:=((Nat.lt_two_pow_self (n:=J))).le
  calc
    _ ≤ 2^J*(3^d*(2^J)^p):=Nat.mul_le_mul hJ (lambda_count_nat_bound d p J (by omega))
    _ = 3^d*(2^J)^(p+1):=by rw[pow_succ];ring
    _ ≤ 3^d*(2^J)^d:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) hp)

theorem precision_extra_depth_bound (d p J:ℕ) (hp:p+1 ≤ d) :
    (J:ℝ)*((J:ℝ)+2)^p ≤ (3:ℝ)^d*((2:ℝ)^J)^d := by
  exact_mod_cast precision_extra_depth_nat_bound d p J hp

theorem precision_clog_bound (d k:ℕ) (hk:k ≤ 2*d) : Nat.clog 2 k ≤ 2*d := by
  exact ((Nat.clog_le_iff_le_pow (by norm_num : 1<2)).2 ((Nat.lt_two_pow_self (n:=k))).le).trans hk

theorem precision_product_coefficient_bound (d k:ℕ) (hk:k ≤ 2*d) :
    9*((2.1:ℝ)^(Nat.clog 2 k)-1) ≤ (4:ℝ)^(2*d+2) := by
  have hcl:=precision_clog_bound d k hk
  have h1: (2.1:ℝ)^(Nat.clog 2 k) ≤ 4^(Nat.clog 2 k):=pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h2:(4:ℝ)^(Nat.clog 2 k) ≤ 4^(2*d):=pow_le_pow_right₀ (by norm_num) hcl
  have hp:0 ≤ (4:ℝ)^(2*d):=by positivity
  rw[pow_add]
  norm_num
  nlinarith[h1.trans h2]
theorem lambda_count_four_bound (d p J:ℕ) (hp:p ≤ d) :
    ((J:ℝ)+2)^p ≤ (4:ℝ)^(d*J+d) := by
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

theorem precision_total_error_budget (d p J M k:ℕ) (hp:p ≤ d) (hk:k ≤ 2*d) :
    (((J:ℝ)+2)^p * (4:ℝ)^d * (9*((2.1:ℝ)^(Nat.clog 2 k)-1))) /
      (4:ℝ)^(M+(d*J+10*d+10)) ≤ ((4:ℝ)^M)⁻¹ := by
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

theorem binary_negative_double (D:ℕ) :
    (2:ℝ)^(-(2*(D:ℤ)))=((4:ℝ)^D)⁻¹ := by
  rw[zpow_neg]
  have he:(2:ℝ)^(2*(D:ℤ))=(4:ℝ)^D:=by
    rw[show 2*(D:ℤ)=((2*D:ℕ):ℤ) by omega,zpow_natCast,pow_mul]
    norm_num
  rw[he]

theorem precision_total_error_zpow (d p J M k:ℕ) (hp:p ≤ d) (hk:k ≤ 2*d) :
    (((J:ℝ)+2)^p * (4:ℝ)^d * (9*((2.1:ℝ)^(Nat.clog 2 k)-1))) *
      (2:ℝ)^(-(2*((M+(d*J+10*d+10):ℕ):ℤ))) ≤ (2:ℝ)^(-(2*(M:ℤ))) := by
  simpa only[binary_negative_double,div_eq_mul_inv] using precision_total_error_budget d p J M k hp hk

theorem product_precision_error_le_one (d J M k:ℕ) (hk:k ≤ 2*d) :
    (9*((2.1:ℝ)^(Nat.clog 2 k)-1)) *
      (2:ℝ)^(-(2*((M+(d*J+10*d+10):ℕ):ℤ))) ≤ 1 := by
  rw[binary_negative_double,←div_eq_mul_inv]
  apply (div_le_one (by positivity)).2
  exact (precision_product_coefficient_bound d k hk).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))

theorem normalized_addend_sup_bound (d n:ℕ) (hd:1 ≤ d) (hn:n ≤ d)
    (A f v eps:ℝ) (hA:0 ≤ A) (hAcap:A ≤ (2:ℝ)^(d-1))
    (heps:eps ≤ 1) (hf:|f| ≤ (2:ℝ)^n*A)
    (hv:|v-f| ≤ (2:ℝ)^n*A*eps) : |v| ≤ (4:ℝ)^d := by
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

theorem shifted_precision_depth_budget_nat (d p J M:ℕ) (hp:p+1 ≤ d) :
    (J+2)^p*(M+d*J+10*d+11) ≤
      ((11*d+10)*3^d)*(2^J)^d + (J+2)^(d-1)*(M+1) := by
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

theorem shifted_precision_depth_budget (d p J M:ℕ) (hp:p+1 ≤ d) :
    ((J:ℝ)+2)^p*((M:ℝ)+d*J+10*d+11) ≤
      (((11*d+10:ℕ):ℝ)*(3:ℝ)^d)*((2:ℝ)^J)^d + ((J:ℝ)+2)^(d-1)*((M:ℝ)+1) := by
  exact_mod_cast shifted_precision_depth_budget_nat d p J M hp

end Statlib.Imported
#print axioms Statlib.Imported.precision_extra_depth_bound
#print axioms Statlib.Imported.precision_product_coefficient_bound

#print axioms Statlib.Imported.precision_total_error_budget

#print axioms Statlib.Imported.precision_total_error_zpow
#print axioms Statlib.Imported.normalized_addend_sup_bound

#print axioms Statlib.Imported.shifted_precision_depth_budget

#print axioms Statlib.Imported.precision_total_error_zpow
#print axioms Statlib.Imported.shifted_precision_depth_budget

