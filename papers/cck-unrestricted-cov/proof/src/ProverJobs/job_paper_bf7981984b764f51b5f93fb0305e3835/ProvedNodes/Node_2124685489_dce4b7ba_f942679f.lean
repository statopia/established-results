import Lean
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Vocabulary
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Base

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.LogisticMatrix then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.LogisticMatrix))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix
open LogisticMatrix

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
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.LogisticMatrix then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.LogisticMatrix))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix

set_option autoImplicit false in
theorem statopia_math_node_2124685489_dce4b7ba : ∀ {ι : Type*}
    (I : Finset ι) (hI : I.Nonempty) (x y : ι → ℝ)
    (hx : ∀ i ∈ I, 0 < x i) (hy : ∀ i ∈ I, 0 < y i),
    let X : ℝ := ∑ i ∈ I, x i
    let Y : ℝ := ∑ i ∈ I, y i
    X * Real.log (X / Y) ≤ ∑ i ∈ I, x i * Real.log (x i / y i) := by
  /- @proof-region region.external.7c973f3169b15345df4a4dfd2b1a1a71 begin -/
  intro ι I hI x y hx hy X Y
  have hX : 0 < X := Finset.sum_pos hx hI
  have hY : 0 < Y := Finset.sum_pos hy hI
  have hw : ∑ i ∈ I, x i / X = 1 := by
    rw [← Finset.sum_div]
    exact div_self hX.ne'
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := I) (w := fun i => x i / X) (p := fun i => y i / x i)
    (fun i hi => (div_pos (hx i hi) hX).le) hw
    (fun i hi => (show y i / x i ∈ Set.Ioi (0 : ℝ) from div_pos (hy i hi) (hx i hi)))
  simp only [smul_eq_mul] at hj
  have havg : ∑ i ∈ I, (x i / X) * (y i / x i) = Y / X := by
    rw [show Y / X = ∑ i ∈ I, y i / X from Finset.sum_div I y X]
    apply Finset.sum_congr rfl
    intro i hi
    field_simp [(hx i hi).ne', hX.ne'] <;> ring
  rw [havg] at hj
  have hscaled := mul_le_mul_of_nonneg_left hj hX.le
  rw [Finset.mul_sum] at hscaled
  have hlog (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      Real.log (b / a) = -Real.log (a / b) := by
    rw [Real.log_div hb.ne' ha.ne', Real.log_div ha.ne' hb.ne']
    ring
  have hsum : ∑ i ∈ I, X * (x i / X * Real.log (y i / x i)) =
      -(∑ i ∈ I, x i * Real.log (x i / y i)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hlog (x i) (y i) (hx i hi) (hy i hi)]
    field_simp [hX.ne'] <;> ring
  rw [hsum, hlog X Y hX hY] at hscaled
  linarith only [hscaled]
  /- @proof-region region.external.7c973f3169b15345df4a4dfd2b1a1a71 end -/

end

end Statlib.Imported

