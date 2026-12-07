import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Vocabulary
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_2332931932_aacd5f8b_53264da9

namespace PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib
open _root_.Statlib.Nonparametric.Vocabulary

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib
open _root_.Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_1617437353_ae1b4218 : ∀ {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A B : ι → MeasurableSpace Ω)
    (hsub : ∀ p : ι, A p ⊔ B p ≤ (inferInstance : MeasurableSpace Ω))
    (h0 : iIndep (fun p : ι => A p ⊔ B p) μ)
    (h1 : ∀ p : ι, Indep (A p) (B p) μ),
    Indep (⨆ p : ι, A p) (⨆ p : ι, B p) μ := by
  /- @proof-region region.target-node.session.0bc25f98dffcb638 begin -/
  intro ι Ω _ _ μ _ A B hsub h0 h1
  classical
  have hmixed : iIndep (fun q : ι × Bool => if q.2 then B q.1 else A q.1) μ :=
    statopia_math_node_2332931932_aacd5f8b μ A B h0 h1
  have hle : ∀ q : ι × Bool,
      (if q.2 then B q.1 else A q.1) ≤ (inferInstance : MeasurableSpace Ω) := by
    rintro ⟨p, b⟩
    cases b
    · show A p ≤ (inferInstance : MeasurableSpace Ω)
      exact le_trans le_sup_left (hsub p)
    · show B p ≤ (inferInstance : MeasurableSpace Ω)
      exact le_trans le_sup_right (hsub p)
  have hdisj : Disjoint {q : ι × Bool | q.2 = false} {q : ι × Bool | q.2 = true} := by
    rw [Set.disjoint_left]
    intro q h1 h2
    have h1' : q.2 = false := h1
    have h2' : q.2 = true := h2
    rw [h1'] at h2'
    exact Bool.false_ne_true h2'
  have hblock : Indep (⨆ q ∈ {q : ι × Bool | q.2 = false}, (if q.2 then B q.1 else A q.1))
      (⨆ q ∈ {q : ι × Bool | q.2 = true}, (if q.2 then B q.1 else A q.1)) μ :=
    indep_iSup_of_disjoint hle hmixed hdisj
  have hS : (⨆ q ∈ {q : ι × Bool | q.2 = false}, (if q.2 then B q.1 else A q.1))
      = ⨆ p : ι, A p := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun q => iSup_le fun hq => ?_
      have hq' : q.2 = false := hq
      have hfq : (if q.2 then B q.1 else A q.1) = A q.1 := by simp [hq']
      rw [hfq]
      exact le_iSup (f := A) q.1
    · refine iSup_le fun p => ?_
      refine le_iSup_of_le ((p, false) : ι × Bool) ?_
      refine le_iSup_of_le (show ((p, false) : ι × Bool) ∈ {q : ι × Bool | q.2 = false} from rfl) ?_
      simp
  have hT : (⨆ q ∈ {q : ι × Bool | q.2 = true}, (if q.2 then B q.1 else A q.1))
      = ⨆ p : ι, B p := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun q => iSup_le fun hq => ?_
      have hq' : q.2 = true := hq
      have hfq : (if q.2 then B q.1 else A q.1) = B q.1 := by simp [hq']
      rw [hfq]
      exact le_iSup (f := B) q.1
    · refine iSup_le fun p => ?_
      refine le_iSup_of_le ((p, true) : ι × Bool) ?_
      refine le_iSup_of_le (show ((p, true) : ι × Bool) ∈ {q : ι × Bool | q.2 = true} from rfl) ?_
      simp
  rw [hS, hT] at hblock
  exact hblock
  /- @proof-region region.target-node.session.0bc25f98dffcb638 end -/

end
end Statlib.Imported

