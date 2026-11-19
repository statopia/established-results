import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OneDimIntermediateManual.Native.Level
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OneDimIntermediateManual.Native.ScanSum
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_9ca1bdff0467425a8ba0

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators Matrix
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
theorem inter_one_finite_coefficient_scan : ∀ (J : ℕ) (a : ℕ→ℝ)
    (ha : ∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),(a k)^2≤1),
    ∃ (p : ℕ→ℕ) (T : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation (2*Statlib.Imported.OneDimIntermediateManual.Kj J) p)
      (hin : p 0=4) (hout : p (2*Statlib.Imported.OneDimIntermediateManual.Kj J+1)=4),
      PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.width (2*Statlib.Imported.OneDimIntermediateManual.Kj J) p≤10 ∧ PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho T≤Real.exp (1/2) ∧
      ∀x∈Set.Icc (0:ℝ) 1,
        (fun i : Fin 4=>PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun T (fun k=>Statlib.Imported.OneDimIntermediateManual.vec4 0 0 0 x (Fin.cast hin k)) (Fin.cast hout.symm i))=
          Statlib.Imported.OneDimIntermediateManual.vec4 0 (∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),Statlib.Imported.OneDimIntermediateManual.relu (a k)*Statlib.Imported.vTent (Statlib.Imported.OneDimIntermediateManual.hj J) k x)
            (∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),Statlib.Imported.OneDimIntermediateManual.relu (-a k)*Statlib.Imported.vTent (Statlib.Imported.OneDimIntermediateManual.hj J) k x) x := by
  /- @proof-region region.native.InterOne.Finite begin -/
  classical
  have sqrt_product_energy : ∀ (K : ℕ) (a : ℕ→ℝ) (ha : ∑k∈Finset.range K,(a k)^2≤1),
    (∏k∈Finset.range K,Real.sqrt (1+(a k)^2))≤Real.exp (1/2) := by
    intro K a ha
    have each : ∀t : ℝ,Real.sqrt (1+t^2)≤Real.exp (t^2/2) := by
      intro t
      apply (Real.sqrt_le_iff).2
      refine ⟨(Real.exp_pos _).le,?_⟩
      have he := Real.add_one_le_exp (t^2)
      rw [show Real.exp (t^2/2)^2=Real.exp (t^2) by rw [←Real.exp_nat_mul];congr 1;ring]
      linarith
    calc
      (∏k∈Finset.range K,Real.sqrt (1+(a k)^2))≤∏k∈Finset.range K,Real.exp ((a k)^2/2) :=
        Finset.prod_le_prod (fun _ _=>Real.sqrt_nonneg _) (fun k _=>each (a k))
      _ = Real.exp (∑k∈Finset.range K,(a k)^2/2) := (Real.exp_sum ..).symm
      _ ≤ Real.exp (1/2) := Real.exp_le_exp.mpr (by rw [←Finset.sum_div];linarith)
  have positive_scan_weighted_sum : ∀ (J : ℕ) (a : ℕ→ℝ) (x : ℝ),
    Statlib.Imported.OneDimIntermediateManual.dyadicPositiveScan J a x (Statlib.Imported.OneDimIntermediateManual.Kj J)=
      ∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),Statlib.Imported.OneDimIntermediateManual.relu (a k)*Statlib.Imported.vTent (Statlib.Imported.OneDimIntermediateManual.hj J) k x := by
    intro J a x
    rw [inter_one_dyadic_positive_scan_sum]
    apply Finset.sum_congr rfl
    intro k hk
    change max (Statlib.Imported.OneDimIntermediateManual.coeffPlus (a k)*Statlib.Imported.OneDimIntermediateManual.taujk J k x) 0=Statlib.Imported.OneDimIntermediateManual.coeffPlus (a k)*max (Statlib.Imported.OneDimIntermediateManual.taujk J k x) 0
    have hn : 0≤Statlib.Imported.OneDimIntermediateManual.coeffPlus (a k) := le_max_right ..
    simpa only [mul_zero] using (mul_max_of_nonneg (Statlib.Imported.OneDimIntermediateManual.taujk J k x) 0 hn).symm
  intro J a ha
  obtain ⟨D,p,T,hin,hout,hD,hw,hr,hv⟩ := inter_one_dyadic_level_ssnp J a
  subst D
  refine ⟨p,T,hin,hout,hw,hr.trans (sqrt_product_energy (Statlib.Imported.OneDimIntermediateManual.Kj J) a ha),?_⟩
  intro x hx
  simpa only [positive_scan_weighted_sum] using hv 0 x (by norm_num) hx
  /- @proof-region region.native.InterOne.Finite end -/
end
end Statlib.Imported

