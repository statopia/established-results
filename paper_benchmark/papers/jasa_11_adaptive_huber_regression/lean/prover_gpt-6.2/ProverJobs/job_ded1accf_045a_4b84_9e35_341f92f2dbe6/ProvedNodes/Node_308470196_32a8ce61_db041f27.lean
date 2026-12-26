import Lean
import ProverJobs.job_ded1accf_045a_4b84_9e35_341f92f2dbe6.Vocabulary
import ProverJobs.job_ded1accf_045a_4b84_9e35_341f92f2dbe6.Base

namespace PaperProofTasks.job_ded1accf_045a_4b84_9e35_341f92f2dbe6

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_ded1accf_045a_4b84_9e35_341f92f2dbe6.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u

set_option autoImplicit false in
theorem huber_error_laws_32a8ce61 : ∀ {Omega : Type*} [MeasurableSpace Omega] (mu : Measure Omega)
    [IsProbabilityMeasure mu] (n d : ℕ) [NeZero n] [NeZero d]
    (rows : Fin n → Fin d → ℝ) (y eps : Fin n → Omega → ℝ)
    (betaStar : Fin d → ℝ) (delta : ℝ) (hdelta : 0 < delta)
    (hmeas : ∀ i : Fin n, Measurable (y i) ∧ Measurable (eps i))
    (hindep : iIndepFun y mu)
    (hreg : ∀ i : Fin n,
      y i =ᵐ[mu] fun w : Omega => huberDot (rows i) betaStar + eps i w)
    (hcenter : ∀ i : Fin n, condExp (MeasurableSpace.comap
      (fun _ : Omega => rows i) inferInstance) mu (eps i) =ᵐ[mu] (0 : Omega → ℝ))
    (hmoment : ∀ i : Fin n,
      Integrable (fun w : Omega => Real.rpow |eps i w| (1 + delta)) mu),
    iIndepFun eps mu ∧
      (∀ i : Fin n, Integrable (eps i) mu ∧ (∫ w, eps i w ∂mu) = 0) := by
  /- @proof-region region.target-node.session.4b5d2be742cdb653 begin -/
  intro Omega mOmega mu hmu n d hn hd rows y eps betaStar delta hdelta hmeas hindep hreg hcenter hmoment
  constructor
  · let shift : Fin n → ℝ → ℝ := fun i r => r - huberDot (rows i) betaStar
    have hs : ∀ i, Measurable (shift i) := fun i => measurable_id.sub measurable_const
    have heq : ∀ i, (shift i ∘ y i) =ᵐ[mu] eps i := by
      intro i
      filter_upwards [hreg i] with w hw
      change y i w - huberDot (rows i) betaStar = eps i w
      rw [hw]
      ring
    exact iIndepFun.congr heq (hindep.comp shift hs)
  · intro i
    have hdom : Integrable (fun w : Omega => 1 + Real.rpow |eps i w| (1 + delta)) mu :=
      (integrable_const (1 : ℝ)).add (hmoment i)
    have hint : Integrable (eps i) mu := by
      refine hdom.mono' (hmeas i).2.aestronglyMeasurable ?_
      filter_upwards with w
      rw [Real.norm_eq_abs]
      change |eps i w| ≤ 1 + |eps i w| ^ (1 + delta)
      by_cases hw : 1 ≤ |eps i w|
      · have hp := Real.rpow_le_rpow_of_exponent_le hw (show (1 : ℝ) ≤ 1 + delta by linarith)
        rw [Real.rpow_one] at hp
        linarith
      · have hp := Real.rpow_nonneg (abs_nonneg (eps i w)) (1 + delta)
        linarith
    refine ⟨hint, ?_⟩
    have hm : MeasurableSpace.comap (fun _ : Omega => rows i) inferInstance ≤ mOmega :=
      measurable_const.comap_le
    letI := isFiniteMeasure_trim (μ := mu) hm
    calc
      (∫ w, eps i w ∂mu) = ∫ w, condExp _ mu (eps i) w ∂mu := (integral_condExp hm).symm
      _ = ∫ w, (0 : Omega → ℝ) w ∂mu := integral_congr_ae (hcenter i)
      _ = 0 := integral_zero Omega ℝ
  /- @proof-region region.target-node.session.4b5d2be742cdb653 end -/

end Statlib.Imported

