import Lean
import ProverJobs.job_paper_32b118b64eef422e8d4461aec6a4f567.Vocabulary
import ProverJobs.job_paper_32b118b64eef422e8d4461aec6a4f567.ProvedNodes
import ProverJobs.job_paper_32b118b64eef422e8d4461aec6a4f567.Base

namespace PaperProofTasks.job_paper_32b118b64eef422e8d4461aec6a4f567

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory
open scoped BigOperators

lemma paper_32b118b64eef422e8d4461aec6a4f567 {n : ℕ}
    (alpha : ℝ) (scores weights : Fin (n + 1) → ℝ)
    (hNonneg : ∀ j : Fin (n + 1), 0 ≤ weights j)
    (hSum : (∑ j : Fin (n + 1), weights j) = 1) :
    let F : Measure EReal :=
      lcpA1EmpiricalLaw weights (fun j => (scores j : EReal))
    let FInfinity : Measure EReal :=
      lcpA1EmpiricalLaw weights
        (fun j => if j = Fin.last n then ⊤ else (scores j : EReal))
    ((scores (Fin.last n) : EReal) ≤ lcpA1Quantile alpha F) ↔
      ((scores (Fin.last n) : EReal) ≤ lcpA1Quantile alpha FInfinity)
:= by
  /- @proof-region region.root.10696de5443d begin -/
  classical
  intro F FInfinity
  let v : EReal := (scores (Fin.last n) : EReal)
  have hSame (t : EReal) (ht : t < v) :
      F.real (Set.Iic t) = FInfinity.real (Set.Iic t) := by
    change (lcpA1EmpiricalLaw weights (fun j => (scores j : EReal))).real (Set.Iic t) =
      (lcpA1EmpiricalLaw weights
        (fun j => if j = Fin.last n then ⊤ else (scores j : EReal))).real (Set.Iic t)
    simp only [Measure.real, lcpA1EmpiricalLaw, Measure.finset_sum_apply]
    apply congrArg ENNReal.toReal
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = Fin.last n
    · subst j
      have hv : ¬ (scores (Fin.last n) : EReal) ≤ t := not_le_of_gt ht
      have htop : ¬ (⊤ : EReal) ≤ t := fun h => hv (le_trans le_top h)
      simp [Measure.smul_apply, Measure.dirac_apply, Set.indicator, Set.mem_Iic, hv, htop]
    · simp [hj]
  have hQuant (G : Measure EReal) : v ≤ lcpA1Quantile alpha G ↔
      ∀ t : EReal, t < v → ¬ alpha ≤ G.real (Set.Iic t) := by
    unfold lcpA1Quantile
    constructor
    · intro h t ht hm
      have hInf : sInf {u : EReal | alpha ≤ G.real (Set.Iic u)} ≤ t := sInf_le hm
      exact (not_le_of_gt ht) (le_trans h hInf)
    · intro h
      apply le_sInf
      intro t hm
      exact le_of_not_gt (fun ht => h t ht hm)
  change v ≤ lcpA1Quantile alpha F ↔ v ≤ lcpA1Quantile alpha FInfinity
  rw [hQuant F, hQuant FInfinity]
  constructor
  · intro h t ht
    rw [← hSame t ht]
    exact h t ht
  · intro h t ht
    rw [hSame t ht]
    exact h t ht
  /- @proof-region region.root.10696de5443d end -/

end Statlib.Imported

