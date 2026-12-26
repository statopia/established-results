import Lean
import ProverJobs.job_paper_9c2acaa86e3f4b24990017db7b499aa6.Vocabulary
import ProverJobs.job_paper_9c2acaa86e3f4b24990017db7b499aa6.Base

namespace PaperProofTasks.job_paper_9c2acaa86e3f4b24990017db7b499aa6

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9c2acaa86e3f4b24990017db7b499aa6.Statlib.Imported
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section

set_option autoImplicit false in
theorem generalized_posterior_mass_24a266e4 : ∀ (d n : ℕ)
    (F : Set ((Fin d → ℝ) → ℝ))
    (prior : Measure ↥F) [IsProbabilityMeasure prior]
    (sigma : ℝ) (hsigma : 0 < sigma)
    (w : ℝ → ℝ) (hw_nonneg : ∀ y : ℝ, 0 ≤ w y)
    (z : SampleSpace d n)
    (S : Set ↥F) (hS : MeasurableSet S),
    let h : ↥F → ℝ := fun f =>
      Real.exp (- weightedSubLoss w sigma z Finset.univ (f : (Fin d → ℝ) → ℝ))
    Measurable h ∧
      (∀ f : ↥F, 0 < h f ∧ h f ≤ 1) ∧
      (0 < ∫ f, h f ∂prior) ∧
      IsProbabilityMeasure (generalizedPosteriorW F prior w sigma z) ∧
      (generalizedPosteriorW F prior w sigma z S =
          ENNReal.ofReal ((∫ f in S, h f ∂prior) / (∫ f, h f ∂prior)) ∧
        generalizedPosteriorW F prior w sigma z S ≤ 1) := by
  /- @proof-region region.target-node.session.6bfe5f3617433522 begin -/
  classical
  intro d n F prior _ sigma hsigma w hw_nonneg z S hS
  dsimp only
  let h : ↥F → ℝ := fun f =>
    Real.exp (- weightedSubLoss w sigma z Finset.univ (f : (Fin d → ℝ) → ℝ))
  have h_loss_nonneg : ∀ f : ↥F,
      0 ≤ weightedSubLoss w sigma z Finset.univ (f : (Fin d → ℝ) → ℝ) := by
    intro f
    unfold weightedSubLoss
    refine mul_nonneg ?_ ?_
    · positivity
    · exact Finset.sum_nonneg (fun i _ =>
        mul_nonneg (hw_nonneg (z i).2) (sq_nonneg _))
  have h_pos : ∀ f : ↥F, 0 < h f := fun f => Real.exp_pos _
  have h_le_one : ∀ f : ↥F, h f ≤ 1 := by
    intro f
    dsimp [h]
    simpa using Real.exp_le_exp.mpr
      (neg_nonpos.mpr (h_loss_nonneg f))
  have heval : ∀ i : Fin n, Measurable
      (fun f : ↥F => (f : (Fin d → ℝ) → ℝ) (z i).1) :=
    fun i => (measurable_pi_apply (z i).1).comp measurable_subtype_coe
  have h_loss_meas : Measurable (fun f : ↥F =>
      weightedSubLoss w sigma z Finset.univ (f : (Fin d → ℝ) → ℝ)) := by
    unfold weightedSubLoss
    refine measurable_const.mul (Finset.measurable_sum Finset.univ ?_)
    intro i _
    have hsub : Measurable (fun f : ↥F =>
        (f : (Fin d → ℝ) → ℝ) (z i).1 - (z i).2) :=
      (heval i).sub measurable_const
    have hsq : Measurable (fun f : ↥F =>
        ((f : (Fin d → ℝ) → ℝ) (z i).1 - (z i).2) ^ 2) := by
      simpa [pow_two] using hsub.mul hsub
    exact measurable_const.mul hsq
  have h_meas : Measurable h := by
    dsimp [h]
    exact Real.continuous_exp.measurable.comp h_loss_meas.neg
  have h_integrable : Integrable h prior := by
    refine MeasureTheory.Integrable.of_bound h_meas.aestronglyMeasurable 1 ?_
    filter_upwards with f
    rw [Real.norm_eq_abs, abs_of_nonneg (h_pos f).le]
    exact h_le_one f
  have h_int_pos : 0 < ∫ f, h f ∂prior := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg
      (fun f => (h_pos f).le) h_integrable]
    have hsupp : Function.support h = Set.univ := by
      ext f
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact ne_of_gt (h_pos f)
    rw [hsupp, measure_univ]
    simp
  let ZR : ℝ := ∫ f, h f ∂prior
  let Z : ℝ≥0∞ := ∫⁻ f, ENNReal.ofReal (h f) ∂prior
  have hZ_eq : ENNReal.ofReal ZR = Z := by
    dsimp [ZR, Z]
    exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal h_integrable
      (Filter.Eventually.of_forall (fun f => (h_pos f).le))
  have hZ_ne_zero : Z ≠ 0 := by
    rw [← hZ_eq]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr h_int_pos)
  have hZ_ne_top : Z ≠ ⊤ := by
    rw [← hZ_eq]
    exact ENNReal.ofReal_ne_top
  let density : ↥F → ℝ≥0∞ := fun f => ENNReal.ofReal (h f)
  have hdensity_meas : Measurable density := h_meas.ennreal_ofReal
  let posterior : Measure ↥F := generalizedPosteriorW F prior w sigma z
  have hposterior_def : posterior = prior.withDensity
      (fun f => Z⁻¹ * density f) := by
    rfl
  have hposterior_univ : posterior Set.univ = 1 := by
    rw [hposterior_def, withDensity_apply _ MeasurableSet.univ]
    simp only [Measure.restrict_univ]
    rw [MeasureTheory.lintegral_const_mul Z⁻¹ hdensity_meas]
    change Z⁻¹ * Z = 1
    exact ENNReal.inv_mul_cancel hZ_ne_zero hZ_ne_top
  have hposterior_prob : IsProbabilityMeasure posterior := ⟨hposterior_univ⟩
  have hS_lintegral : ∫⁻ f in S, ENNReal.ofReal (h f) ∂prior =
      ENNReal.ofReal (∫ f in S, h f ∂prior) := by
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal h_integrable.integrableOn
      (Filter.Eventually.of_forall (fun f => (h_pos f).le))).symm
  have hposterior_S : posterior S =
      ENNReal.ofReal ((∫ f in S, h f ∂prior) / ZR) := by
    rw [hposterior_def, withDensity_apply _ hS]
    rw [MeasureTheory.lintegral_const_mul Z⁻¹ hdensity_meas]
    have hdS : ∫⁻ f in S, density f ∂prior =
        ENNReal.ofReal (∫ f in S, h f ∂prior) := by
      simpa [density] using hS_lintegral
    rw [hdS]
    rw [show Z = ENNReal.ofReal ZR from hZ_eq.symm]
    rw [ENNReal.ofReal_div_of_pos (show 0 < ZR from h_int_pos)]
    exact mul_comm _ _
  have hposterior_le_one : posterior S ≤ 1 := by
    rw [← hposterior_univ]
    exact measure_mono (Set.subset_univ S)
  refine ⟨h_meas, ?_, h_int_pos, ?_, ?_⟩
  · intro f
    exact ⟨h_pos f, h_le_one f⟩
  · change IsProbabilityMeasure posterior
    exact hposterior_prob
  · constructor
    · simpa [posterior, ZR] using hposterior_S
    · simpa [posterior] using hposterior_le_one
  /- @proof-region region.target-node.session.6bfe5f3617433522 end -/

end

end Statlib.Imported
-- Main formalization revision f7f16f0fd9ffb4ba4c12e90f

