import Lean
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Vocabulary
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Base

import Statlib.StatFoundation.Concentration.ExponentialType.HilbertBernstein

namespace PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem statopia_math_node_1267813493_e6ceca3f : ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (n : ℕ) (B : Fin n → Ω → ℝ) (b : ℝ),
        0 ≤ b →
        (∀ i : Fin n, Measurable (B i)) →
        iIndepFun B P →
        (∀ i : Fin n, (∫ (ω : Ω), B i ω ∂P) = 0) →
        (∀ i : Fin n, ∀ᵐ ω ∂P, |B i ω| ≤ b) →
        let sigma_sq : ℝ := ∑ i : Fin n, ∫ (ω : Ω), (B i ω) ^ (2 : ℕ) ∂P
        let sigma : ℝ := Real.sqrt sigma_sq
        ∀ u : ℝ, 0 < u →
          P.real {ω : Ω | C * (sigma * Real.sqrt u + b * u) < |∑ i : Fin n, B i ω|} ≤
            2 * Real.exp (-u) := by
  /- @proof-region region.external.a2b2c46b2e247927556d7f177ea2b933 begin -/
  refine ⟨8, by norm_num, ?_⟩
  intro Ω hΩ P hP n B b hb hmeas hind hmean hbound
  let v : ℝ := ∑ i : Fin n, ∫ ω, (B i ω) ^ (2 : ℕ) ∂P
  intro _sigma_sq _sigma u hu
  change P.real {ω | 8 * (Real.sqrt v * Real.sqrt u + b * u) < |∑ i, B i ω|} ≤
    2 * Real.exp (-u)
  have hv : 0 ≤ v := by
    dsimp [v]
    exact Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg (B i ω)
  have hnorm (x : ℝ) : ‖x‖ ^ (2 : ℕ) = x ^ (2 : ℕ) := by
    rw [Real.norm_eq_abs, sq_abs]
  have hmoment : (∑ i : Fin n, ∫ ω, ‖B i ω‖ ^ (2 : ℕ) ∂P) ≤ v := by
    simp only [hnorm, v, le_refl]
  have htail :=
    Statlib.StatFoundation.Concentration.ExponentialType.hilbert_bernstein_bounded_independent_sum
      P n B b v hb hv hmeas hind hmean (by simpa only [Real.norm_eq_abs] using hbound)
      hmoment u hu.le
  rw [Real.sqrt_mul hv] at htail
  simp only [Real.norm_eq_abs] at htail
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
  rwa [ENNReal.toReal_ofReal (by positivity)] at hreal
  /- @proof-region region.external.a2b2c46b2e247927556d7f177ea2b933 end -/

end Statlib.Imported

