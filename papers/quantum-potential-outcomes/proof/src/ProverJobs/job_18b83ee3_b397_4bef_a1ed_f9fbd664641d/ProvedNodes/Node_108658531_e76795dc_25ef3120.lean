import Lean
import ProverJobs.job_18b83ee3_b397_4bef_a1ed_f9fbd664641d.Vocabulary
import ProverJobs.job_18b83ee3_b397_4bef_a1ed_f9fbd664641d.Base

namespace PaperProofTasks.job_18b83ee3_b397_4bef_a1ed_f9fbd664641d

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_18b83ee3_b397_4bef_a1ed_f9fbd664641d.Statlib.Imported
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.QuantumATE then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.QuantumATE))
open _root_.PaperProofTasks.job_18b83ee3_b397_4bef_a1ed_f9fbd664641d.Statlib.Imported.QuantumATE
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
open _root_.PaperProofTasks.job_18b83ee3_b397_4bef_a1ed_f9fbd664641d.Statlib.Imported.QuantumATE

set_option autoImplicit false in
theorem observed_avg_born_mean_e76795dc : ∀ {n d : ℕ} (hn : 0 < n)
    {T R : Type*} [Fintype T] [Fintype R]
    {O : R → Type*} [∀ r : R, Fintype (O r)]
    (arms : Finset (T × R))
    (effects : (r : R) → O r → QMatrix d)
    (rho : Fin n → T → QMatrix d)
    (design : PMF (Fin n → Arm arms))
    (potential : Fin n → T → (r : R) → PMF (O r))
    (potentialGiven : Fin n → (g : Arm arms) →
      (Fin n → Arm arms) → PMF (O g.val.2))
    (observed : Fin n → (Fin n → Arm arms) → PMF (Σ r : R, O r))
    (hBorn : ∀ (i : Fin n) (t : T) (r : R) (y : O r),
      (potential i t r y).toReal = tracePair (effects r y) (rho i t))
    (hConsistency : ∀ (i : Fin n) (g : Arm arms) (gamma : Fin n → Arm arms),
      0 < (design gamma).toReal → gamma i = g → ∀ y : O g.val.2,
        (observed i gamma ⟨g.val.2, y⟩).toReal = (potentialGiven i g gamma y).toReal)
    (hRandomization : ∀ (i : Fin n) (g : Arm arms) (gamma : Fin n → Arm arms),
      0 < (design gamma).toReal → potentialGiven i g gamma = potential i g.val.1 g.val.2)
    (hPositivity : ∀ (i : Fin n) (g : Arm arms), 0 < armProb design i g),
    ∀ (g : Arm arms) (y : O g.val.2),
      observedAvg design observed g y = tracePair (effects g.val.2 y) (meanState rho g.val.1) := by
  /- @proof-region region.target-node.session.55c157704678d8fc begin -/
  intro n d hn T R _ _ O _ arms effects rho design potential potentialGiven observed
    hBorn hConsistency hRandomization hPositivity g y
  classical
  let F := effects g.val.2 y
  let q : Fin n → ℝ := fun i => tracePair F (rho i g.val.1)
  have hunit (i : Fin n) :
      (∑ gamma : Fin n → Arm arms, if gamma i = g then
        (design gamma).toReal * (observed i gamma ⟨g.val.2, y⟩).toReal else 0) /
        armProb design i g = q i := by
    have hnum :
        (∑ gamma : Fin n → Arm arms, if gamma i = g then
          (design gamma).toReal * (observed i gamma ⟨g.val.2, y⟩).toReal else 0) =
          armProb design i g * q i := by
      unfold armProb
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro gamma _
      by_cases hg : gamma i = g
      · rw [if_pos hg, if_pos hg]
        by_cases hp : 0 < (design gamma).toReal
        · rw [hConsistency i g gamma hp hg y, hRandomization i g gamma hp]
          rw [hBorn i g.val.1 g.val.2 y]
        · have hz : (design gamma).toReal = 0 :=
            le_antisymm (le_of_not_gt hp) ENNReal.toReal_nonneg
          simp [hz]
      · simp [hg]
    rw [hnum, mul_div_cancel_left₀ _ (hPositivity i g).ne']
  unfold observedAvg
  simp_rw [hunit]
  change (n : ℝ)⁻¹ * (∑ i : Fin n, (Matrix.trace (F * rho i g.val.1)).re) =
    (Matrix.trace (F * ((n : ℝ)⁻¹ • ∑ i : Fin n, rho i g.val.1))).re
  rw [Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, Matrix.mul_sum,
    Matrix.trace_sum, Complex.re_sum, smul_eq_mul]
  /- @proof-region region.target-node.session.55c157704678d8fc end -/

end Statlib.Imported

