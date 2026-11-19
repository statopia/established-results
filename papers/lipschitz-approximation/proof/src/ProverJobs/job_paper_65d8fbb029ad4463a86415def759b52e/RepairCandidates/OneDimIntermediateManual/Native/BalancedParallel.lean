import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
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
theorem inter_one_balanced_parallel_ssnp : ∀ (D m : ℕ) (hD : 1≤ D) (hm : 1≤ m)
    (p : Fin m→ℕ→ℕ) (T : (i : Fin m)→PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation D (p i))
    (W : Fin m→ℕ) (hw : ∀i,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.width D (p i)≤ W i)
    (R : ℝ) (hR : 1≤ R) (hrpos : ∀i,0< PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho (T i)) (hr : ∀i,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho (T i)≤ R),
    ∃ (p' : ℕ→ℕ) (U : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation D p')
      (hin : p' 0=∑i : Fin m,p i 0) (hout : p' (D+1)=∑i : Fin m,p i (D+1)),
      PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.width D p'≤∑i : Fin m,W i ∧ PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho U≤ R ∧
      ∀ (x : (i : Fin m)→Fin (p i 0)→ℝ) (k : Fin (p' (D+1))),
        PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun U (fun j=> PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.flatten x (Fin.cast hin j)) k=
          PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.flatten (fun i=> PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun (T i) (x i)) (Fin.cast hout k) := by
  /- @proof-region region.native.InterOne.BalancedParallel begin -/
  classical
  intro D m hD hm p T W hw R hR hrpos hr
  classical
  have rebalance := PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.paper_33e631f4510547698aa6a79a62f1e3ce.1
  choose S hSf hSn using fun i=> rebalance D (p i) (W i) (T i) hD (hw i) (hrpos i) 1 (by norm_num)
  obtain ⟨p',U,hin,hout,hwidth,hval,hfactor⟩ :=
    PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.paper_33e631f4510547698aa6a79a62f1e3ce.2.2.1 D m hm p W S hw
  have hc : ∀j : Fin (D+1),PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp U j≤ if j.val=D then R else 1 := by
    intro j
    apply (hfactor j).trans
    apply Real.sSup_le
    · rintro v ⟨i,rfl⟩
      rw [hSn i j]
      by_cases h0:j.val=0
      · simp only [h0,ite_true]
        have hn : (0:ℕ)≠D := by omega
        simp [hn]
      · simp only [h0,ite_false,div_one]
        by_cases he:j.val=D
        · simpa only [he,ite_true] using hr i
        · simp [he]
    · split_ifs <;> linarith
  have hnonneg : ∀j : Fin (D+1),0≤ PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp U j := by
    intro j
    unfold PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp
    apply Real.sSup_nonneg
    rintro v ⟨I,_,J,_,rfl⟩
    exact norm_nonneg _
  refine ⟨p',U,hin,hout,hwidth,?_,?_⟩
  · unfold PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho
    apply (Finset.prod_le_prod (fun j _=> hnonneg j) (fun j _=> hc j)).trans
    have hp : (∏j : Fin (D+1),if j.val=D then R else 1)=R := by
      rw [Finset.prod_eq_single (Fin.last D)]
      · simp
      · intro j Statlib.Imported.OneDimIntermediateManual.hj hne
        have hne' : j.val≠D := by intro he;apply hne;exact Fin.ext he
        simp [hne']
      · intro hh
        exact False.elim (hh (Finset.mem_univ _))
    exact hp.le
  · intro x k
    rw [hval]
    simp_rw [hSf]
  /- @proof-region region.native.InterOne.BalancedParallel end -/
end
end Statlib.Imported

