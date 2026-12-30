import Lean
import ProverJobs.job_paper_50cde5a216c940e780cdd3ed3b2004e5.Vocabulary
import ProverJobs.job_paper_50cde5a216c940e780cdd3ed3b2004e5.Base

namespace PaperProofTasks.job_paper_50cde5a216c940e780cdd3ed3b2004e5

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_50cde5a216c940e780cdd3ed3b2004e5.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.PermutationSymmetrization then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.PermutationSymmetrization))
open _root_.PaperProofTasks.job_paper_50cde5a216c940e780cdd3ed3b2004e5.Statlib.Imported.PermutationSymmetrization
open PermutationSymmetrization

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.PermutationSymmetrization then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.PermutationSymmetrization))
open _root_.PaperProofTasks.job_paper_50cde5a216c940e780cdd3ed3b2004e5.Statlib.Imported.PermutationSymmetrization

set_option autoImplicit false in
theorem symmetrize_iid_output_law_01afece6 : ∀ {X Z : Type*} [MeasurableSpace X] [Finite X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Z] {n : ℕ}
    (M : Kernel (Fin n → X) Z) (P : ProbabilityMeasure X),
    (Measure.pi (fun _ : Fin n => (P : Measure X))).bind (symmetrize M) =
      (Measure.pi (fun _ : Fin n => (P : Measure X))).bind M := by
  /- @proof-region region.target-node.session.3e1047d8eaa24c24 begin -/
  classical
  intro X Z _ _ _ _ n M P
  let μ := Measure.pi (fun _ : Fin n => (P : Measure X))
  change μ.bind (symmetrize M) = μ.bind M
  have hperm (σ : Equiv.Perm (Fin n)) :
      MeasurePreserving (fun (x : Fin n → X) i => x (σ i)) μ μ := by
    have hcoe : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => X) σ.symm :
        (Fin n → X) → (Fin n → X)) = fun x i => x (σ i) := by
      funext x i
      simpa only [σ.symm_apply_apply] using
        (MeasurableEquiv.piCongrLeft_apply_apply σ.symm
          (β := fun _ : Fin n => X) x (σ i))
    rw [← hcoe]
    exact measurePreserving_piCongrLeft (fun _ : Fin n => (P : Measure X)) σ.symm
  ext s hs
  rw [Measure.bind_apply hs (symmetrize M).measurable.aemeasurable,
    Measure.bind_apply hs M.measurable.aemeasurable]
  let f : (Fin n → X) → ℝ≥0∞ := fun x => M x s
  have hf : Measurable f := Measurable.of_discrete
  let c : ℝ≥0∞ := (n.factorial : ℝ≥0∞)⁻¹
  have heval (x : Fin n → X) :
      symmetrize M x s = c * ∑ σ : Equiv.Perm (Fin n), f (fun i => x (σ i)) := by
    change (c • (∑ σ : Equiv.Perm (Fin n), M (fun i => x (σ i)))) s = _
    rw [Measure.smul_apply, Measure.finset_sum_apply]
    rfl
  simp only [heval]
  rw [lintegral_const_mul c Measurable.of_discrete, lintegral_finset_sum _ (fun _ _ => Measurable.of_discrete)]
  have hInt (σ : Equiv.Perm (Fin n)) :
      (∫⁻ x, f (fun i => x (σ i)) ∂μ) = ∫⁻ x, f x ∂μ :=
    (hperm σ).lintegral_comp hf
  simp only [hInt, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hn : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [nsmul_eq_mul, ← mul_assoc, show c * (n.factorial : ℝ≥0∞) = 1 from
    ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _), one_mul]
  /- @proof-region region.target-node.session.3e1047d8eaa24c24 end -/

end

end Statlib.Imported

