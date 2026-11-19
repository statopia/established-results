import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NormalizerReadoutBudget

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))

theorem normalizer_readout_cancel (d n q r:ℕ) (A C:ℝ) (hA:0 < A) :
    (Real.sqrt (2^(n+q)*(d+r):ℕ)*(2*C/A)) *
      (Real.sqrt (2^(n+q):ℕ)*(A*(1/2:ℝ)^q)) =
      (((2:ℝ)^q)⁻¹*(2:ℝ)^(n+q)*(2*C))*Real.sqrt (d+r:ℕ) := by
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

theorem product_md_budget (d r:ℕ) (hd:1 ≤ d) (hr:r ≤ d) :
    Nat.clog 2 (d+r) ≤ Nat.clog 2 d+1 := by
  apply (Nat.clog_le_iff_le_pow (by norm_num:1<2)).2
  have h:=Nat.le_pow_clog (by norm_num:1<2) d
  rw[pow_succ']
  omega

theorem normalizer_readout_collapsed_budget (d n q r:ℕ) (hd:1 ≤ d) (hr:1 ≤ r) (hrd:r ≤ d)
    (hn:n ≤ d) (A C:ℝ) (hA:0 < A) (hC:0 ≤ C) (hCap:C ≤ (2:ℝ)^(d-r)) :
    (Real.sqrt (2^(n+q)*(d+r):ℕ)*(2*C/A)) *
      (Real.sqrt (2^(n+q):ℕ)*(A*(1/2:ℝ)^q)) ≤ (4:ℝ)^d*Real.sqrt (2*d:ℕ) := by
  rw[normalizer_readout_cancel d n q r A C hA]
  exact normalizer_readout_source_budget d q r n (d+r) hd hr hrd hn (by omega) C hC hCap
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.normalizer_readout_collapsed_budget
#print axioms LipschitzIntermediateRepair.product_md_budget

