import Lean
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Vocabulary
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Base
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_1015406047_98a00a87_d0c4f858
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_3785314067_9d95a13a_1c39d27b
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_448311010_52d21b0e_4daeafea

namespace PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8



open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem statopia_math_node_1685456425_42639640 : ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [CompleteSpace H]
    {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (m : ℕ) (X : Fin m → Ω → H) (lam : ℝ) (hlam : 0 < lam)
    (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X mu)
    (hint : ∀ i, Integrable (X i) mu)
    (hcenter : ∀ i, ∫ ω, X i ω ∂mu = 0)
    (hexpint : ∀ i, Integrable (fun ω => Real.exp (lam * ‖X i ω‖)) mu)
    (s : Finset (Fin m)),
    ∫⁻ ω, ENNReal.ofReal (Real.cosh (lam * ‖∑ i ∈ s, X i ω‖)) ∂mu
      ≤ ENNReal.ofReal (Real.exp (∑ i ∈ s,
          ∫ ω, (Real.exp (lam * ‖X i ω‖) - 1 - lam * ‖X i ω‖) ∂mu)) := by
  /- @proof-region region.target-node.session.026c71feac7d91f0 begin -/
  intro H i1 i2 i3 i4 i5 Ω i6 mu i7 m X lam hlam hmeas hindep hint hcenter hexpint s

  have key : ∀ (t : Finset (Fin m)),
      Integrable (fun ω => Real.cosh (lam * ‖∑ i ∈ t, X i ω‖)) mu ∧
      ∫ ω, Real.cosh (lam * ‖∑ i ∈ t, X i ω‖) ∂mu ≤
        Real.exp (∑ i ∈ t, ∫ ω, (Real.exp (lam * ‖X i ω‖) - 1 - lam * ‖X i ω‖) ∂mu) := by
    intro t
    induction t using Finset.induction with
    | empty =>
        have hfun : (fun ω => Real.cosh (lam * ‖∑ i ∈ (∅ : Finset (Fin m)), X i ω‖))
            = (fun _ => (1 : ℝ)) := by
          funext ω
          simp
        rw [hfun]
        refine ⟨integrable_const 1, ?_⟩
        simp
    | insert k s hk ih =>
        simp only [Finset.sum_insert hk]
        exact statopia_math_node_448311010_52d21b0e (mu := mu) m X lam hlam hmeas hindep hint hcenter hexpint k s hk ih
  have hconv :
      ∫⁻ ω, ENNReal.ofReal (Real.cosh (lam * ‖∑ i ∈ s, X i ω‖)) ∂mu
        = ENNReal.ofReal (∫ ω, Real.cosh (lam * ‖∑ i ∈ s, X i ω‖) ∂mu) :=
    (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (key s).1
      (Filter.Eventually.of_forall fun ω => (Real.cosh_pos (lam * ‖∑ i ∈ s, X i ω‖)).le)).symm
  rw [hconv]
  exact ENNReal.ofReal_le_ofReal (key s).2
  /- @proof-region region.target-node.session.026c71feac7d91f0 end -/

end Statlib.Imported
end

