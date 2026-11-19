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
theorem inter_one_zero_fixed_list_compose : ∀ (M W : ℕ)
    (L : List (Σ D : ℕ, Σ p : ℕ → ℕ, PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation D p))
    (hne : L ≠ [])
    (hend : ∀ T ∈ L, T.2.1 0 = M ∧ T.2.1 (T.1+1) = M)
    (hw : ∀ T ∈ L, PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.width T.1 T.2.1 ≤ W),
    let step : (Fin M → ℝ) → (Σ D : ℕ, Σ p : ℕ → ℕ, PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation D p) → (Fin M → ℝ) :=
      fun x T => if h : T.2.1 0 = M ∧ T.2.1 (T.1+1) = M then
        fun i => PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun T.2.2 (fun j => x (Fin.cast h.1 j)) (Fin.cast h.2.symm i)
      else x
    ∃ (D : ℕ) (p : ℕ → ℕ) (Theta : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation D p)
      (hin : p 0 = M) (hout : p (D+1) = M),
      D = (L.map (fun T => T.1)).sum ∧
      PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.width D p ≤ W ∧
      PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho Theta ≤ (L.map (fun T => PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho T.2.2)).prod ∧
      ∀ (x : Fin M → ℝ) (i : Fin M),
        PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun Theta (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm i) = (L.foldl step x) i := by
  /- @proof-region region.native.InterOne.FixedList begin -/
  classical
  intro M W L hne hend hw
  classical
  dsimp only
  let step : (Fin M → ℝ) → (Σ D : ℕ, Σ p : ℕ → ℕ, PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation D p) → (Fin M → ℝ) :=
      fun x T => if h : T.2.1 0 = M ∧ T.2.1 (T.1+1) = M then
        fun i => PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun T.2.2 (fun j => x (Fin.cast h.1 j)) (Fin.cast h.2.symm i)
      else x
  have hrnn : ∀ (D : ℕ) (p : ℕ → ℕ) (T : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation D p), 0 ≤ PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho T := by
    intro D p T
    unfold PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho
    apply Finset.prod_nonneg
    intro j Statlib.Imported.OneDimIntermediateManual.hj
    unfold PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp
    apply Real.sSup_nonneg
    rintro r ⟨I,hI,J,hJ,rfl⟩
    exact norm_nonneg _
  revert hne hend hw
  induction L with
  | nil => intro hn; exact False.elim (hn rfl)
  | cons T L ih =>
    intro hn hend hw
    obtain ⟨hT0,hTo⟩ := hend T (by simp)
    have hwT := hw T (by simp)
    have hstep : ∀ x : Fin M → ℝ, step x T =
        fun i => PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun T.2.2 (fun j => x (Fin.cast hT0 j)) (Fin.cast hTo.symm i) := by
      intro x
      simp only [step, dif_pos (show T.2.1 0 = M ∧ T.2.1 (T.1+1) = M from ⟨hT0,hTo⟩)]
    by_cases hL : L = []
    · subst L
      refine ⟨T.1,T.2.1,T.2.2,hT0,hTo,?_,hwT,?_,?_⟩
      · simp
      · simp
      · intro x i
        simpa only [List.foldl_cons, List.foldl_nil] using (congrFun (hstep x) i).symm
    · obtain ⟨D,p,Theta,hin,hout,hdepth,hwidth,hnorm,hval⟩ := ih hL
        (fun Q hQ => hend Q (by simp [hQ])) (fun Q hQ => hw Q (by simp [hQ]))
      have hcomp : T.2.1 (T.1+1) = p 0 := hTo.trans hin.symm
      obtain ⟨p',Theta',hin',hout',hw',hv',hr'⟩ :=
        (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.paper_33e631f4510547698aa6a79a62f1e3ce).2.1
          T.1 D T.2.1 p W W T.2.2 Theta hwT hwidth hcomp
      let hi : p' 0 = M := hin'.trans hT0
      let ho : p' (T.1+D+1) = M := hout'.trans hout
      refine ⟨T.1+D,p',Theta',hi,ho,?_,?_,?_,?_⟩
      · simp only [List.map_cons,List.sum_cons,hdepth]
      · simpa only [max_self] using hw'
      · simp only [List.map_cons,List.prod_cons]
        exact hr'.trans ((mul_le_mul_of_nonneg_right hnorm (hrnn _ _ T.2.2)).trans_eq (mul_comm _ _))
      · intro x i
        have hc := congrFun (hv' (fun j => x (Fin.cast hi j))) (Fin.cast ho.symm i)
        have ht := hval (step x T) i
        rw [List.foldl_cons]
        rw [← ht]
        convert hc using 1
        apply congrArg₂ (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun Theta)
        · funext j
          rw [hstep]
          apply congrArg₂ (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun T.2.2)
          · funext k; apply congrArg x; exact Fin.ext rfl
          · exact Fin.ext rfl
        · exact Fin.ext rfl
  /- @proof-region region.native.InterOne.FixedList end -/
end
end Statlib.Imported

