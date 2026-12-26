import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3002713589_ce547110_484e58d3
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3065769862_96fbaac3_781a4336

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem time_change_inverse_cumulative_derivative_f420745d : ∀ (s t η : ℝ) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) (hη : 0 < η)
    (h : ℝ → ℝ)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hh_nonneg : ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), 0 ≤ h u)
    (hh_sq : Integrable (fun u => (h u) ^ 2) (volume.restrict (Set.Icc (0 : ℝ) 1))),
    let L : ℝ := ∫ u in s..t, (h u + η);
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1);
    0 < L ∧ IntervalIntegrable (fun u => h u + η) volume s t ∧
      ∃ τ c : ℝ → ℝ,
        τ 0 = s ∧ τ 1 = t ∧
        τ '' Set.Icc (0 : ℝ) 1 = Set.Icc s t ∧
        ContinuousOn τ (Set.Icc (0 : ℝ) 1) ∧
        (∀ r₁ ∈ Set.Icc (0 : ℝ) 1, ∀ r₂ ∈ Set.Icc (0 : ℝ) 1,
          r₁ < r₂ → τ r₁ < τ r₂) ∧
        (∀ r₁ ∈ Set.Icc (0 : ℝ) 1, ∀ r₂ ∈ Set.Icc (0 : ℝ) 1,
          |τ r₁ - τ r₂| ≤ (L / η) * |r₁ - r₂|) ∧
        (∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < c r) ∧
        AEMeasurable c μ ∧
        (∀ᵐ r ∂μ, c r = L / (h (τ r) + η)) ∧
        (∀ᵐ r ∂μ, 0 ≤ h (τ r)) ∧
        (∀ᵐ r ∂μ, HasDerivAt τ (c r) r) ∧
        (∀ N : Set ℝ, volume N = 0 →
          volume {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ τ r ∈ N} = 0) ∧
        (∫⁻ r in Set.Icc (0 : ℝ) 1,
            ENNReal.ofReal ((c r) ^ 2 * (h (τ r)) ^ 2))
          = ENNReal.ofReal (L * ∫ u in s..t, (h u) ^ 2 / (h u + η)) ∧
        (∫⁻ r in Set.Icc (0 : ℝ) 1,
            ENNReal.ofReal ((c r) ^ 2 * (h (τ r)) ^ 2))
          ≤ ENNReal.ofReal
              (((∫ u in s..t, h u) + η * (t - s)) * (∫ u in s..t, h u)) := by
  /- @proof-region region.target-node.session.55fddeaf0bbf8bb0 begin -/
  intro s t η hs hst ht hη h hh_meas hh_nonneg hh_sq
  dsimp only
  set L : ℝ := ∫ u in s..t, (h u + η) with hLdef
  set μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1) with hμdef
  have hAEMeas : AEMeasurable h μ := hh_meas.aemeasurable
  have hMemLp : MemLp h 2 μ := by
    exact (MeasureTheory.memLp_two_iff_integrable_sq hh_meas).2 hh_sq
  have hInt_h : Integrable h μ := by
    have hdom : Integrable (fun u : ℝ => (1 / 2 : ℝ) * (1 + (h u) ^ 2)) μ := by
      have h1 : Integrable (fun _u : ℝ => (1 : ℝ)) μ := integrable_const (1 : ℝ)
      have hsum : Integrable (fun u : ℝ => (1 : ℝ) + (h u) ^ 2) μ := h1.add hh_sq
      exact hsum.const_mul (1 / 2 : ℝ)
    apply MeasureTheory.Integrable.mono' hdom hh_meas
    filter_upwards [hh_nonneg] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg hu]
    nlinarith [sq_nonneg (h u - 1)]
  have hsubset : Set.Icc s t ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨le_trans hs hx.1, le_trans hx.2 ht⟩
  have hInt_h_Icc : Integrable h (volume.restrict (Set.Icc s t)) := by
    have hOn : Integrable h (μ.restrict (Set.Icc s t)) := hInt_h.integrableOn
    rw [hμdef, MeasureTheory.Measure.restrict_restrict_of_subset hsubset] at hOn
    exact hOn
  have hq_intOn : Integrable (fun u => h u + η) (volume.restrict (Set.Icc s t)) := by
    have hc : Integrable (fun _u : ℝ => η) (volume.restrict (Set.Icc s t)) :=
      integrable_const η
    exact hInt_h_Icc.add hc
  have hq_int : IntervalIntegrable (fun u => h u + η) volume s t := by
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) (le_of_lt hst)).2 hq_intOn
  have hle : s ≤ t := le_of_lt hst
  have hh_int : IntervalIntegrable h volume s t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) hle).2 hInt_h_Icc
  have hconst_intOn : Integrable (fun _u : ℝ => η) (volume.restrict (Set.Icc s t)) :=
    integrable_const η
  have hconst_int : IntervalIntegrable (fun _u : ℝ => η) volume s t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) hle).2 hconst_intOn
  have hh_nonneg' : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), 0 ≤ h x := by
    simpa only [hμdef] using hh_nonneg
  have hh_nonneg_global : ∀ᵐ x ∂volume, x ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ h x :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Icc).1 hh_nonneg'
  have hInt_h_nonneg_Ioc : 0 ≤ ∫ x in Set.Ioc s t, h x := by
    apply MeasureTheory.setIntegral_nonneg_ae measurableSet_Ioc
    filter_upwards [hh_nonneg_global] with x hx hxin
    exact hx (hsubset ⟨le_of_lt hxin.1, hxin.2⟩)
  have hInt_h_nonneg : 0 ≤ ∫ u in s..t, h u := by
    rw [← intervalIntegral.integral_of_le hle] at hInt_h_nonneg_Ioc
    exact hInt_h_nonneg_Ioc
  have hL_decomp : L = (∫ u in s..t, h u) + η * (t - s) := by
    rw [hLdef, intervalIntegral.integral_add hh_int hconst_int]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hLpos : 0 < L := by
    rw [hL_decomp]
    have hηpos : 0 < η * (t - s) := mul_pos hη (sub_pos.mpr hst)
    linarith
  have hh_meas_raw : AEMeasurable h (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    simpa only [hμdef] using hAEMeas
  have hh_nonneg_raw : ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), 0 ≤ h u := by
    simpa only [hμdef] using hh_nonneg
  have hMemLp_raw : MemLp h 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    simpa only [hμdef] using hMemLp
  have hh_sq_raw : Integrable (fun u : ℝ => (h u) ^ 2) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    simpa only [hμdef] using hh_sq
  have hLpos_raw : 0 < ∫ v in s..t, (h v + η) := by
    rwa [hLdef] at hLpos
  obtain ⟨τ, c, hτ0, hτ1, hτmaps, hτcont, hτstrict, hτlip,
      hcpos, hcmeas, hcae, hhnn, hτnull, hτinv⟩ :=
    cumulative_inverse_exact_characterization_96fbaac3 s t η hs hst ht hη h
      hh_meas_raw hh_nonneg_raw hMemLp_raw hq_int hLpos_raw
  have hτlipL : ∀ r₁ ∈ Set.Icc (0 : ℝ) 1, ∀ r₂ ∈ Set.Icc (0 : ℝ) 1,
      |τ r₁ - τ r₂| ≤ (L / η) * |r₁ - r₂| := by
    intro r₁ hr₁ r₂ hr₂
    simpa only [← hLdef] using hτlip r₁ hr₁ r₂ hr₂
  have hcaeL : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      c r = L / (h (τ r) + η) := by
    simpa only [← hLdef] using hcae
  have hc_ae_pair : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      c r = L / (h (τ r) + η) ∧ 0 ≤ h (τ r) := by
    filter_upwards [hcaeL, hhnn] with r hr1 hr2
    exact ⟨hr1, hr2⟩
  have hτinvL : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      (1 / L) * ∫ v in s..(τ r), (h v + η) = r := by
    intro r hr
    have hr' := hτinv r hr
    rw [← hLdef] at hr'
    simpa [one_div, div_eq_mul_inv, mul_comm] using hr'
  obtain ⟨hderiv, hint_eq, hint_bound⟩ :=
    inverse_cumulative_derivative_and_action_bound_ce547110 s t η hs hst ht hη h
      hh_meas_raw hh_nonneg_raw hh_sq_raw L hLdef hq_intOn hLpos τ c
      hτ0 hτ1 hτmaps hτcont hτstrict hτlipL hcmeas hc_ae_pair hτnull hτinvL
  rw [hμdef]
  refine ⟨hLpos, hq_int, ?_⟩
  refine ⟨τ, c, hτ0, hτ1, hτmaps, hτcont, hτstrict, hτlipL, hcpos, hcmeas,
    hcaeL, hhnn, hderiv, hτnull, hint_eq, hint_bound⟩
  /- @proof-region region.target-node.session.55fddeaf0bbf8bb0 end -/

end Statlib.Imported

