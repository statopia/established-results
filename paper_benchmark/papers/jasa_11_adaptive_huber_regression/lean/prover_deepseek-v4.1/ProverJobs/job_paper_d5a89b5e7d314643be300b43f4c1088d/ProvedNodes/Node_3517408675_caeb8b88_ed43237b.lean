import Lean
import ProverJobs.job_paper_d5a89b5e7d314643be300b43f4c1088d.Vocabulary
import ProverJobs.job_paper_d5a89b5e7d314643be300b43f4c1088d.Base

namespace PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem averaged_markov_threshold_probability_caeb8b88 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (Y : Fin n → Ω → ℝ) (X : Fin n → Ω → Fin d → ℝ) (betaStar : Fin d → ℝ)
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i))
    (tau delta : ℝ) (htau : 0 < tau) (hdelta : 0 < delta)
    (hmoment : avgErrMoment μ Y X betaStar (1 + delta) < ⊤),
    (n : ℝ)⁻¹ *
        ∑ i : Fin n, μ.real {ω | |resid (Y i ω) (X i ω) betaStar| > tau / 2}
      ≤ (2 / tau) ^ (1 + delta) * vDelta μ Y X betaStar delta := by
  /- @proof-region region.target-node.session.33dc6290ff51eda4 begin -/
  intro Ω _ μ _ n d hn hd Y X betaStar hY hX tau delta htau hdelta hmoment
  let A : Fin n → Set Ω := fun i =>
    {ω | |resid (Y i ω) (X i ω) betaStar| > tau / 2}
  let c : ℝ := (2 / tau) ^ (1 + delta)
  have ha_pos : 0 < 1 + delta := by linarith
  have hbase_pos : 0 < tau / 2 := by positivity
  have htwo_tau_pos : 0 < 2 / tau := div_pos zero_lt_two htau
  have hc_nonneg : 0 ≤ c := Real.rpow_nonneg (le_of_lt htwo_tau_pos) _
  have h_i : ∀ i : Fin n,
      μ (A i) ≤ ENNReal.ofReal c * errMoment μ Y X betaStar i (1 + delta) := by
    intro i
    have hdot : Measurable fun ω => dotProduct (X i ω) betaStar :=
      (Continuous.dotProduct continuous_id continuous_const).measurable.comp (hX i)
    have hres : Measurable fun ω => resid (Y i ω) (X i ω) betaStar := by
      simpa [resid] using (hY i).sub hdot
    have habs : Measurable fun ω => |resid (Y i ω) (X i ω) betaStar| := hres.abs
    have hpow_meas : Measurable fun ω =>
        |resid (Y i ω) (X i ω) betaStar| ^ (1 + delta) :=
      (Real.continuous_rpow_const ha_pos.le).measurable.comp habs
    have hF : Measurable fun ω =>
        ENNReal.ofReal c *
          ENNReal.ofReal (|resid (Y i ω) (X i ω) betaStar| ^ (1 + delta)) :=
      measurable_const.mul hpow_meas.ennreal_ofReal
    have hincl : A i ⊆ {ω | (1 : ℝ≥0∞) ≤
        ENNReal.ofReal c *
          ENNReal.ofReal (|resid (Y i ω) (X i ω) betaStar| ^ (1 + delta))} := by
      intro ω hω
      have hpow : (tau / 2) ^ (1 + delta) ≤
          |resid (Y i ω) (X i ω) betaStar| ^ (1 + delta) :=
        Real.rpow_le_rpow (le_of_lt hbase_pos) (le_of_lt hω) (le_of_lt ha_pos)
      have hmul_eq : c * (tau / 2) ^ (1 + delta) = 1 := by
        change ((2 / tau) ^ (1 + delta)) * (tau / 2) ^ (1 + delta) = 1
        calc
          ((2 / tau) ^ (1 + delta)) * (tau / 2) ^ (1 + delta)
              = ((2 / tau) * (tau / 2)) ^ (1 + delta) := by
                  rw [Real.mul_rpow (le_of_lt htwo_tau_pos) (le_of_lt hbase_pos)]
          _ = 1 ^ (1 + delta) := by
                  have h2tau : (2 / tau) * (tau / 2) = 1 := by
                    field_simp [ne_of_gt htau]
                  rw [h2tau]
          _ = 1 := by simp
      have hreal : 1 ≤ c * |resid (Y i ω) (X i ω) betaStar| ^ (1 + delta) := by
        calc
          1 = c * (tau / 2) ^ (1 + delta) := hmul_eq.symm
          _ ≤ c * |resid (Y i ω) (X i ω) betaStar| ^ (1 + delta) :=
            mul_le_mul_of_nonneg_left hpow hc_nonneg
      change (1 : ℝ≥0∞) ≤ ENNReal.ofReal c *
        ENNReal.ofReal (|resid (Y i ω) (X i ω) betaStar| ^ (1 + delta))
      rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
      rw [← ENNReal.ofReal_mul hc_nonneg]
      exact ENNReal.ofReal_le_ofReal hreal
    have hmarkov := MeasureTheory.mul_meas_ge_le_lintegral (μ := μ) hF (1 : ℝ≥0∞)
    have hint : (∫⁻ ω, (ENNReal.ofReal c *
          ENNReal.ofReal (|resid (Y i ω) (X i ω) betaStar| ^ (1 + delta))) ∂μ)
        = ENNReal.ofReal c * errMoment μ Y X betaStar i (1 + delta) := by
      rw [lintegral_const_mul]
      · rfl
      · exact hpow_meas.ennreal_ofReal
    have hmarkov_le : μ {ω | (1 : ℝ≥0∞) ≤
        ENNReal.ofReal c *
          ENNReal.ofReal (|resid (Y i ω) (X i ω) betaStar| ^ (1 + delta))}
        ≤ ENNReal.ofReal c * errMoment μ Y X betaStar i (1 + delta) := by
      simpa [hint, one_mul] using hmarkov
    exact (measure_mono hincl).trans hmarkov_le
  have hsum : (∑ i : Fin n, μ (A i)) ≤
      ∑ i : Fin n, ENNReal.ofReal c * errMoment μ Y X betaStar i (1 + delta) :=
    Finset.sum_le_sum (fun i _ => h_i i)
  have havg_le : (n : ℝ≥0∞)⁻¹ * (∑ i : Fin n, μ (A i)) ≤
      (n : ℝ≥0∞)⁻¹ * (∑ i : Fin n,
        ENNReal.ofReal c * errMoment μ Y X betaStar i (1 + delta)) :=
    mul_le_mul_left' hsum _
  have havg_eq : (n : ℝ≥0∞)⁻¹ * (∑ i : Fin n,
        ENNReal.ofReal c * errMoment μ Y X betaStar i (1 + delta))
      = ENNReal.ofReal c * avgErrMoment μ Y X betaStar (1 + delta) := by
    rw [← Finset.mul_sum, mul_left_comm]
    simp [avgErrMoment]
  have hAvgENN : (n : ℝ≥0∞)⁻¹ * (∑ i : Fin n, μ (A i)) ≤
      ENNReal.ofReal c * avgErrMoment μ Y X betaStar (1 + delta) := by
    simpa [havg_eq] using havg_le
  have hRHS_ne_top : ENNReal.ofReal c *
      avgErrMoment μ Y X betaStar (1 + delta) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt hmoment)
  have hfinite_A : ∀ i : Fin n, μ (A i) ≠ ⊤ := by
    intro i
    have hle : μ (A i) ≤ 1 := by
      calc
        μ (A i) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := by simp
    exact ne_of_lt (lt_of_le_of_lt hle (by simp))
  have hleft_toReal : ((n : ℝ≥0∞)⁻¹ * (∑ i : Fin n, μ (A i))).toReal
      = (n : ℝ)⁻¹ * ∑ i : Fin n, μ.real (A i) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_sum (fun i _ => hfinite_A i)]
    simp [Measure.real]
  have hright_toReal : (ENNReal.ofReal c *
        avgErrMoment μ Y X betaStar (1 + delta)).toReal
      = (2 / tau) ^ (1 + delta) * vDelta μ Y X betaStar delta := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nonneg]
    simp [c, vDelta]
  have hreal_ineq := ENNReal.toReal_mono hRHS_ne_top hAvgENN
  rw [hleft_toReal, hright_toReal] at hreal_ineq
  simpa [A] using hreal_ineq
  /- @proof-region region.target-node.session.33dc6290ff51eda4 end -/

end Statlib.Imported

