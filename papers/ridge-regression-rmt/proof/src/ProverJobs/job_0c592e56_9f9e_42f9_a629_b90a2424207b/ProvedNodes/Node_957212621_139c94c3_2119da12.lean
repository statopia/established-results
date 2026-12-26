import Lean
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Vocabulary
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Base

namespace PaperProofTasks.job_0c592e56_9f9e_42f9_a629_b90a2424207b

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem ridge_stieltjes_offcut_derivative_139c94c3 : ∀ (G : ProbabilityMeasure ℝ) (hG : (G : Measure ℝ) (Set.Iio (0 : ℝ)) = 0)
    (z : ℂ) (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)),
    HasDerivAt (ridgeStieltjes (G : Measure ℝ))
      (ridgeStieltjesDeriv (G : Measure ℝ) z) z := by
  /- @proof-region region.target-node.session.e940818e66db5052 begin -/
  intro G _ z hz
  let μ := (G : Measure ℝ).restrict (Set.Ici 0)
  let F (w : ℂ) (t : ℝ) : ℂ := ((t : ℂ) - w)⁻¹
  let D (w : ℂ) (t : ℝ) : ℂ := (((t : ℂ) - w) ^ (2 : ℕ))⁻¹
  change HasDerivAt (fun w => ∫ t, F w t ∂μ) (∫ t, D z t ∂μ) z
  have hclosed : IsClosed (Complex.ofReal '' Set.Ici (0 : ℝ)) :=
    Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl z hz
  have hsep (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ)) : r ≤ ‖(t : ℂ) - z‖ := by
    by_contra! h
    have hb : (t : ℂ) ∈ Metric.ball z r := Metric.mem_ball.mpr (by rwa [dist_eq_norm])
    exact (hball hb) ⟨t, ht, rfl⟩
  have hlocal (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ)) (w : ℂ)
      (hw : w ∈ Metric.ball z (r / 2)) : r / 2 ≤ ‖(t : ℂ) - w‖ := by
    have hd := Metric.mem_ball.mp hw
    rw [dist_eq_norm] at hd
    have htri : ‖(t : ℂ) - z‖ ≤ ‖(t : ℂ) - w‖ + ‖w - z‖ := by
      calc
        ‖(t : ℂ) - z‖ = ‖((t : ℂ) - w) + (w - z)‖ := by congr 1 <;> ring
        _ ≤ _ := norm_add_le _ _
    linarith [hsep t ht]
  have hae : ∀ᵐ t ∂μ, t ∈ Set.Ici (0 : ℝ) := ae_restrict_mem measurableSet_Ici
  have hm (w : ℂ) : AEStronglyMeasurable (F w) μ := by
    exact (show Measurable (F w) by unfold F; fun_prop).aestronglyMeasurable
  have hDm (w : ℂ) : AEStronglyMeasurable (D w) μ := by
    exact (show Measurable (D w) by unfold D; fun_prop).aestronglyMeasurable
  have hFi : Integrable (F z) μ := by
    apply Integrable.of_bound (hm z) r⁻¹
    filter_upwards [hae] with t ht
    have hs := hsep t ht
    change ‖((t : ℂ) - z)⁻¹‖ ≤ r⁻¹
    rw [norm_inv]
    exact (inv_le_inv₀ (hr.trans_le hs) hr).2 hs
  have hbound : ∀ᵐ t ∂μ, ∀ w ∈ Metric.ball z (r / 2), ‖D w t‖ ≤ ((r / 2) ^ 2)⁻¹ := by
    filter_upwards [hae] with t ht w hw
    have hb := hlocal t ht w hw
    have hp : 0 < r / 2 := by positivity
    have hsq : (r / 2) ^ 2 ≤ ‖(t : ℂ) - w‖ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ ‖(t : ℂ) - w‖ + r / 2 by positivity)]
    change ‖(((t : ℂ) - w) ^ (2 : ℕ))⁻¹‖ ≤ _
    rw [norm_inv, norm_pow]
    exact (inv_le_inv₀ ((pow_pos hp 2).trans_le hsq) (pow_pos hp 2)).2 hsq
  have hd : ∀ᵐ t ∂μ, ∀ w ∈ Metric.ball z (r / 2),
      HasDerivAt (fun w => F w t) (D w t) w := by
    filter_upwards [hae] with t ht w hw
    have hn : (t : ℂ) - w ≠ 0 := by
      intro he
      have hb := hlocal t ht w hw
      rw [he, norm_zero] at hb
      linarith
    simpa [F, D, id, Pi.inv_def, one_div] using
      (((hasDerivAt_id w).const_sub (t : ℂ)).inv hn)
  have hi : Integrable (fun _ : ℝ => ((r / 2) ^ 2)⁻¹) μ := by
    fun_prop
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z (by positivity : 0 < r / 2))
    (Filter.Eventually.of_forall hm) hFi (hDm z) hbound hi hd
  exact h.2
  /- @proof-region region.target-node.session.e940818e66db5052 end -/

end Statlib.Imported

