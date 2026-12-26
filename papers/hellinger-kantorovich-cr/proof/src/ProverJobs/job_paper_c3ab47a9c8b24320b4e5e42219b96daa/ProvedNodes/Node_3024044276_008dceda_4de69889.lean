import Lean
import ProverJobs.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Vocabulary
import ProverJobs.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Base

import Mathlib.MeasureTheory.Covering.Besicovitch

namespace PaperProofTasks.job_paper_c3ab47a9c8b24320b4e5e42219b96daa
open MeasureTheory
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Statlib.Imported

open MeasureTheory
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_3024044276_008dceda : ∀ (d : ℕ) (hd : 1 ≤ d) (E : Set (HKSpace d))
    (hE : NullMeasurableSet E (volume : Measure (HKSpace d))),
    let vol : Measure (HKSpace d) := volume
    let IsDensityPoint : HKSpace d → Prop := fun x =>
      Filter.Tendsto
        (fun r : ℝ => vol.real (E ∩ Metric.ball x r) / vol.real (Metric.ball x r))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (1 : ℝ))
    (∀ᵐ x : HKSpace d ∂(vol.restrict E), IsDensityPoint x) ∧
      (∀ᵐ x : HKSpace d ∂(vol.restrict Eᶜ), ¬ IsDensityPoint x) := by
  /- @proof-region region.external.b4f64e8e9b93e3ba0c85b38a3666c926 begin -/
  intro d hd E hE
  dsimp only
  let μ : Measure (HKSpace d) := volume
  change NullMeasurableSet E μ at hE
  letI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hballs (x : HKSpace d) (r : ℝ) :
      Metric.closedBall x r =ᶠ[ae μ] Metric.ball x r := by
    have hs : ∀ᵐ y ∂μ, y ∉ Metric.sphere x r := by
      rw [ae_iff]
      simpa using μ.addHaar_sphere x r
    filter_upwards [hs] with y hy
    change (y ∈ Metric.closedBall x r) = (y ∈ Metric.ball x r)
    apply propext
    refine ⟨fun hc => ?_, fun hb => Metric.ball_subset_closedBall hb⟩
    by_contra hb
    apply hy
    rw [← Metric.closedBall_diff_ball]
    exact ⟨hc, hb⟩
  obtain ⟨A, -, hA, hAE⟩ := hE.exists_measurable_superset_ae_eq
  have hratio (x : HKSpace d) (r : ℝ) :
      (μ (A ∩ Metric.closedBall x r) / μ (Metric.closedBall x r)).toReal =
        μ.real (E ∩ Metric.ball x r) / μ.real (Metric.ball x r) := by
    rw [ENNReal.toReal_div, measure_congr (hAE.inter (hballs x r)),
      measure_congr (hballs x r)]
    rfl
  have hlim : ∀ᵐ x ∂μ, Filter.Tendsto
      (fun r : ℝ => μ.real (E ∩ Metric.ball x r) / μ.real (Metric.ball x r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((A.indicator (1 : HKSpace d → ℝ≥0∞) x).toReal)) := by
    filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet μ hA] with x hx
    have hfin : A.indicator (1 : HKSpace d → ℝ≥0∞) x ≠ ⊤ := by
      by_cases h : x ∈ A <;> simp [Set.indicator, h]
    simpa only [Function.comp_def, hratio] using (ENNReal.continuousAt_toReal hfin).tendsto.comp hx
  constructor
  · filter_upwards [ae_restrict_le hlim, ae_restrict_le hAE, ae_restrict_mem₀ hE] with x hx he hm
    change (x ∈ A) = (x ∈ E) at he
    have ha : x ∈ A := he.symm ▸ hm
    simpa [Set.indicator, ha] using hx
  · letI : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    filter_upwards [ae_restrict_le hlim, ae_restrict_le hAE, ae_restrict_mem₀ hE.compl] with x hx he hm
    change (x ∈ A) = (x ∈ E) at he
    have ha : x ∉ A := fun h => hm (he ▸ h)
    intro hdens
    have hzero : Filter.Tendsto
        (fun r : ℝ => μ.real (E ∩ Metric.ball x r) / μ.real (Metric.ball x r))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : ℝ)) := by
      simpa [Set.indicator, ha] using hx
    exact zero_ne_one (tendsto_nhds_unique hzero hdens)
  /- @proof-region region.external.b4f64e8e9b93e3ba0c85b38a3666c926 end -/

end

end Statlib.Imported

