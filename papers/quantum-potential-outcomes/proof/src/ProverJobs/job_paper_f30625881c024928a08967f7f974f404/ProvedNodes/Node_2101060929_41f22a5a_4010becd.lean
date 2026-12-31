import Lean
import ProverJobs.job_paper_f30625881c024928a08967f7f974f404.Vocabulary
import ProverJobs.job_paper_f30625881c024928a08967f7f974f404.Base

namespace PaperProofTasks.job_paper_f30625881c024928a08967f7f974f404

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f30625881c024928a08967f7f974f404.Statlib.Imported
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ExactFinitePopulationVariance then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ExactFinitePopulationVariance))
open _root_.PaperProofTasks.job_paper_f30625881c024928a08967f7f974f404.Statlib.Imported.ExactFinitePopulationVariance
open ExactFinitePopulationVariance

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators ComplexOrder
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ExactFinitePopulationVariance then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ExactFinitePopulationVariance))
open _root_.PaperProofTasks.job_paper_f30625881c024928a08967f7f974f404.Statlib.Imported.ExactFinitePopulationVariance

set_option autoImplicit false in
theorem finite_allocation_total_variance_41f22a5a : ∀ {n : ℕ} {S R A : Type*} [Fintype A]
    (O : R → Type*) [∀ r : R, Fintype (O r)]
    (arm : A ↪ S × R) {size : A → ℕ}
    (P : FiniteLaw (Allocation n size))
    (Q : (gamma : Allocation n size) → FiniteLaw (Observed arm O gamma))
    (X : (gamma : Allocation n size) → Observed arm O gamma → ℝ),
    let D : Allocation n size → ℝ := fun gamma =>
      ∑ z : Observed arm O gamma, (Q gamma).mass z * X gamma z
    let V : Allocation n size → ℝ := fun gamma =>
      ∑ z : Observed arm O gamma, (Q gamma).mass z * (X gamma z - D gamma) ^ (2 : ℕ)
    let m : ℝ := jointMean (arm := arm) P Q X
    jointVariance (arm := arm) P Q X =
      (∑ gamma : Allocation n size, P.mass gamma * (D gamma - m) ^ (2 : ℕ)) +
      (∑ gamma : Allocation n size, P.mass gamma * V gamma) := by
  /- @proof-region region.target-node.session.677a5304602caee0 begin -/
  classical
  intro n S R A _ O _ arm size P Q X D V m
  have hcond (g : Allocation n size) :
      (∑ z : Observed arm O g, (Q g).mass z * (X g z - m) ^ 2) =
        (D g - m) ^ 2 + V g := by
    have hcenter : (∑ z : Observed arm O g, (Q g).mass z * (X g z - D g)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (Q g).total, one_mul]
      change D g - D g = 0
      exact sub_self _
    calc
      (∑ z : Observed arm O g, (Q g).mass z * (X g z - m) ^ 2) =
          ∑ z : Observed arm O g,
            ((Q g).mass z * (D g - m) ^ 2 +
              (Q g).mass z * (X g z - D g) ^ 2 +
              ((Q g).mass z * (X g z - D g)) * (2 * (D g - m))) := by
        apply Finset.sum_congr rfl
        intro z hz
        ring
      _ = (D g - m) ^ 2 + V g := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.sum_mul, (Q g).total, hcenter, one_mul, zero_mul, add_zero]
  change (∑ g : Allocation n size, P.mass g *
    ∑ z : Observed arm O g, (Q g).mass z * (X g z - m) ^ 2) = _
  simp only [hcond, mul_add, Finset.sum_add_distrib]
  /- @proof-region region.target-node.session.677a5304602caee0 end -/

end
end Statlib.Imported

