import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.ReadoutRhoCollapse
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.ExtraFactorBudget20
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.ProductExtraFactor

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported
set_option maxHeartbeats 1000000

theorem source_component_rho_budget (d n r:ℕ) (hd:2 ≤ d) (hn:n ≤ d) (hr:r ≤ d)
    (C N:ℝ) (hC:0 ≤ C) (hCap:C ≤ (2:ℝ)^(d-2)) (hN:0 ≤ N) (hNB:N ≤ (2:ℝ)^d+7*d) :
    Real.exp (((n:ℝ)-1)/2+((n:ℝ)+1)*C^2) * Real.exp ((d:ℝ)/2) * Real.sqrt 2 * N^2 *
      ((4:ℝ)^d*Real.sqrt (2*d:ℕ))*(6*Real.sqrt (2*Real.exp 1))^(Nat.clog 2 (d+r)) ≤ Gd d := by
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

end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.source_component_rho_budget

