import Lean
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.Vocabulary
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.Base

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno

namespace PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Proposition1 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Proposition1))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1
open Proposition1

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Proposition1 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Proposition1))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1

set_option autoImplicit false in
theorem statopia_math_node_1053059843_7f8586a8 : ∀ (r q : ℕ) (hq : 1 ≤ q)
    (U : Set (Support r)) (I : Set ℝ)
    (T : Support r → ℝ) (g : ℝ → ℝ)
    (hU : IsOpen U) (hI : IsOpen I) (hInterval : I.OrdConnected)
    (hMaps : Set.MapsTo T U I)
    (hT : ContDiffOn ℝ q T U) (hg : ContDiffOn ℝ q g I)
    (x : Support r) (hx : x ∈ U) (z : Fin q → Support r),
    iteratedFDeriv ℝ q (g ∘ T) x z =
      ∑ P : OrderedFinpartition q,
        iteratedDeriv P.length g (T x) *
          (∏ b : Fin P.length,
            iteratedFDeriv ℝ (P.partSize b) T x (fun j => z (P.emb b j))) := by
  /- @proof-region region.external.11722ccbb9962e2f97521b77d4b23d3b begin -/
  intro r q hq U I T g hU hI hInterval hMaps hT hg x hx z
  have hTx := hT.contDiffAt (hU.mem_nhds hx)
  have hgTx := hg.contDiffAt (hI.mem_nhds (hMaps hx))
  rw [iteratedFDeriv_comp hgTx hTx le_rfl]
  unfold FormalMultilinearSeries.taylorComp
  rw [ContinuousMultilinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro P _
  change iteratedFDeriv ℝ P.length g (T x)
    (fun b => iteratedFDeriv ℝ (P.partSize b) T x (fun j => z (P.emb b j))) = _
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, smul_eq_mul, mul_comm]
  /- @proof-region region.external.11722ccbb9962e2f97521b77d4b23d3b end -/

end

end Statlib.Imported

