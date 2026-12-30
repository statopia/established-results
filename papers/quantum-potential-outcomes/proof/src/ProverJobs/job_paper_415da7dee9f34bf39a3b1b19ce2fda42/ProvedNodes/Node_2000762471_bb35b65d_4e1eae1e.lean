import Lean
import ProverJobs.job_paper_415da7dee9f34bf39a3b1b19ce2fda42.Vocabulary
import ProverJobs.job_paper_415da7dee9f34bf39a3b1b19ce2fda42.Base

namespace PaperProofTasks.job_paper_415da7dee9f34bf39a3b1b19ce2fda42

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_415da7dee9f34bf39a3b1b19ce2fda42.Statlib.Imported
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.QuantumATE then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.QuantumATE))
open _root_.PaperProofTasks.job_paper_415da7dee9f34bf39a3b1b19ce2fda42.Statlib.Imported.QuantumATE
open QuantumATE

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.QuantumATE then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.QuantumATE))
open _root_.PaperProofTasks.job_paper_415da7dee9f34bf39a3b1b19ce2fda42.Statlib.Imported.QuantumATE

set_option autoImplicit false in
theorem observed_average_born_bb35b65d : ∀ {n d : ℕ} (hn : 0 < n)
    {T R : Type*} [Fintype T] [Fintype R]
    {O : R → Type*} [∀ r : R, Fintype (O r)]
    (arms : Finset (T × R))
    (effects : (r : R) → O r → QMatrix d)
    (design : PMF (Fin n → Arm arms))
    (hPositivity : ∀ (i : Fin n) (g : Arm arms), 0 < armProb design i g)
    (pop : Population O arms n d)
    (hAdmissible : IsAdmissiblePopulation effects design pop),
    ∀ (g : Arm arms) (y : O g.val.2),
      observedAvg design pop.observed g y =
        tracePair (effects g.val.2 y) (meanState pop.rho g.val.1) := by
  /- @proof-region region.target-node.session.edb3f65aed53f51e begin -/
  intro n d hn T R _ _ O _ arms effects design hPositivity pop hAdmissible g y
  classical
  rcases hAdmissible with ⟨hBorn, hCons, hRand⟩
  let F := effects g.val.2 y
  let q (i : Fin n) := tracePair F (pop.rho i g.val.1)
  have hUnit (i : Fin n) :
      (∑ gamma : Fin n → Arm arms, if gamma i = g then
        (design gamma).toReal * (pop.observed i gamma ⟨g.val.2, y⟩).toReal else 0) /
        armProb design i g = q i := by
    have hNum :
        (∑ gamma : Fin n → Arm arms, if gamma i = g then
          (design gamma).toReal * (pop.observed i gamma ⟨g.val.2, y⟩).toReal else 0) =
          armProb design i g * q i := by
      unfold armProb
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro gamma _
      by_cases hArm : gamma i = g
      · rw [if_pos hArm, if_pos hArm]
        by_cases hW : 0 < (design gamma).toReal
        · rw [hCons i g gamma hW hArm y, hRand i g gamma hW]
          rw [hBorn i g.val.1 g.val.2 y]
        · have hZero : (design gamma).toReal = 0 :=
            le_antisymm (le_of_not_gt hW) ENNReal.toReal_nonneg
          simp [hZero]
      · simp [hArm]
    apply (div_eq_iff (hPositivity i g).ne').2
    rw [hNum, mul_comm]
  unfold observedAvg
  simp only [hUnit]
  change (n : ℝ)⁻¹ * (∑ i : Fin n, q i) = tracePair F (meanState pop.rho g.val.1)
  unfold q tracePair meanState
  rw [Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum]
  change (n : ℝ)⁻¹ * (∑ i : Fin n, Complex.reLm ((F * pop.rho i g.val.1).trace)) =
    Complex.reLm ((n : ℝ)⁻¹ • ∑ i : Fin n, (F * pop.rho i g.val.1).trace)
  rw [map_smul, map_sum]
  rfl
  /- @proof-region region.target-node.session.edb3f65aed53f51e end -/

end Statlib.Imported

