import Lean
import ProverJobs.job_paper_2644e03e3d494fbd91d13f36e229fc49.Vocabulary
import ProverJobs.job_paper_2644e03e3d494fbd91d13f36e229fc49.Base

namespace PaperProofTasks.job_paper_2644e03e3d494fbd91d13f36e229fc49

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2644e03e3d494fbd91d13f36e229fc49.Statlib.Imported
open scoped BigOperators ComplexOrder

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators ComplexOrder

set_option autoImplicit false in
theorem observed_arm_born_average_63e1c19f : ∀ {d n : ℕ} {S R : Type*} [Fintype S] [Fintype R] {Outcome : R → Type*}
    [∀ r : R, Fintype (Outcome r)]
    (D : ATEIdentificationDesign d n S R Outcome) (Q : ATEPopulation D)
    (g : ATEArm D.arms) (y : Outcome g.val.2),
    (n : ℝ)⁻¹ * (∑ i : Fin n, Q.observedGivenArm i g y) =
      ATETracePair ((D.povm g.val.2).effect y) (ATEAverageState Q g.val.1) := by
  /- @proof-region region.target-node.session.da3445d54bd199d1 begin -/
  intro d n S R _ _ Outcome _ D Q g y
  classical
  let M := (D.povm g.val.2).effect y
  let rho (i : Fin n) := (Q.potentialState i g.val.1).val
  have hunit (i : Fin n) : Q.observedGivenArm i g y = ATETracePair M (rho i) := by
    unfold ATEPopulation.observedGivenArm
    have hnum :
        (∑ gamma : ATEAllocation n D.arms,
          if hg : gamma i = g then
            (D.assignment gamma).toReal * (Q.observed i g gamma hg y).toReal
          else 0) = ATEArmProbability D.assignment i g * ATETracePair M (rho i) := by
      unfold ATEArmProbability
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro gamma _
      by_cases hg : gamma i = g
      · rw [dif_pos hg, if_pos hg]
        by_cases hp : 0 < (D.assignment gamma).toReal
        · rw [Q.consistency i g gamma hg hp, Q.randomized i g gamma hp y,
            Q.born i g.val.1 g.val.2 y]
        · have hz : (D.assignment gamma).toReal = 0 :=
            le_antisymm (le_of_not_gt hp) ENNReal.toReal_nonneg
          rw [hz, zero_mul, zero_mul]
      · rw [dif_neg hg, if_neg hg, zero_mul]
    rw [hnum, mul_div_cancel_left₀ _ (D.positivity i g).ne']
  simp_rw [hunit]
  change (n : ℝ)⁻¹ * (∑ i : Fin n, ATETracePair M (rho i)) =
    ATETracePair M ((n : ℝ)⁻¹ • (∑ i : Fin n, rho i))
  unfold ATETracePair
  rw [Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, Matrix.mul_sum,
    Matrix.trace_sum, Complex.re_sum]
  rfl
  /- @proof-region region.target-node.session.da3445d54bd199d1 end -/

end Statlib.Imported

