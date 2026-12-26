import Lean
import ProverJobs.job_a2d8ec86_ab95_49ff_b8ef_508ec3d40329.Vocabulary
import ProverJobs.job_a2d8ec86_ab95_49ff_b8ef_508ec3d40329.Base

import Statlib.StatFoundation.Concentration.ExponentialType.hoeffding_bounded_sum_meas_ge_le_exp

namespace PaperProofTasks.job_a2d8ec86_ab95_49ff_b8ef_508ec3d40329
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_a2d8ec86_ab95_49ff_b8ef_508ec3d40329.Statlib.Imported
open MeasureTheory
open ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory

set_option autoImplicit false in
theorem statopia_math_node_3110934389_3ff144bf : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 0 < n) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (Y : Fin n → Ω → ℝ)
    (hY_indep : iIndepFun Y μ)
    (hY_ident : ∀ i : Fin n, IdentDistrib (Y i) (Y ⟨0, hn⟩) μ μ)
    (hY_meas : ∀ i : Fin n, Measurable (Y i))
    (hY_bern : ∀ i : Fin n, ∀ᵐ ω ∂μ, Y i ω = 0 ∨ Y i ω = 1)
    (hY_mean : ∀ i : Fin n, ∫ ω, Y i ω ∂μ = p),
    μ.real {ω : Ω | ∑ i : Fin n, Y i ω < (n : ℝ) * p / 2} ≤
      Real.exp (-(n : ℝ) * p ^ 2 / 2) := by
  /- @proof-region region.external.80d29b13f4f4150f26f397df601b8b7b begin -/
  intro Ω mΩ μ hμ n hn p hp0 hp1 Y hY_indep hY_ident hY_meas hY_bern hY_mean
  have hY_int : ∀ i : Fin n, Integrable (Y i) μ := by
    intro i
    exact Integrable.of_bound (hY_meas i).aestronglyMeasurable 1 (by
      filter_upwards [hY_bern i] with ω hω
      rcases hω with h | h <;> simp [h])
  have hX_indep : iIndepFun (fun i : Fin n => fun ω => p - Y i ω) μ := by
    have hcomp := hY_indep.comp (fun (_ : Fin n) (y : ℝ) => p - y)
      (fun _ => measurable_const.sub measurable_id)
    simpa only [Function.comp_def] using hcomp
  have hX_meas : ∀ i : Fin n, Measurable (fun ω => p - Y i ω) :=
    fun i => measurable_const.sub (hY_meas i)
  have hX_bound : ∀ i : Fin n,
      ∀ᵐ ω ∂μ, p - 1 ≤ p - Y i ω ∧ p - Y i ω ≤ p := by
    intro i
    filter_upwards [hY_bern i] with ω hω
    rcases hω with h | h <;> rw [h] <;> constructor <;> linarith
  have hX_mean : ∀ i : Fin n, ∫ ω, (p - Y i ω) ∂μ = 0 := by
    intro i
    rw [integral_sub (integrable_const p) (hY_int i), hY_mean i]
    simp [MeasureTheory.measureReal_def]
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht : 0 < (n : ℝ) * p / 2 := by
    have hp := mul_pos hnR hp0
    linarith
  have hH :=
    Statlib.StatFoundation.Concentration.ExponentialType.hoeffding_bounded_sum_meas_ge_le_exp
      μ n (fun i ω => p - Y i ω) (fun _ => p - 1) (fun _ => p)
      ((n : ℝ) * p / 2) hX_indep hX_meas hX_bound hX_mean ht
  have hden : (∑ i : Fin n, (p - (p - 1)) ^ 2) = (n : ℝ) := by
    have h_one : p - (p - 1) = 1 := by ring
    simp [h_one]
  have hexp : -(2 * (((n : ℝ) * p / 2) ^ 2)) / (n : ℝ) =
      -(n : ℝ) * p ^ 2 / 2 := by
    field_simp [ne_of_gt hnR]
  have hH' : μ {ω : Ω | (n : ℝ) * p / 2 ≤ ∑ i : Fin n, (p - Y i ω)} ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ) * p ^ 2 / 2)) := by
    simpa [hden, hexp] using hH
  have hsum : ∀ ω : Ω,
      (∑ i : Fin n, (p - Y i ω)) = (n : ℝ) * p - ∑ i : Fin n, Y i ω := by
    intro ω
    rw [Finset.sum_sub_distrib, Fin.sum_const]
    simp [nsmul_eq_mul]
  have hsub : {ω : Ω | ∑ i : Fin n, Y i ω < (n : ℝ) * p / 2} ⊆
      {ω : Ω | (n : ℝ) * p / 2 ≤ ∑ i : Fin n, (p - Y i ω)} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    rw [hsum ω]
    linarith
  have hrealF : μ.real {ω : Ω | (n : ℝ) * p / 2 ≤ ∑ i : Fin n, (p - Y i ω)} ≤
      Real.exp (-(n : ℝ) * p ^ 2 / 2) := by
    rw [MeasureTheory.measureReal_def]
    calc
      (μ {ω : Ω | (n : ℝ) * p / 2 ≤ ∑ i : Fin n, (p - Y i ω)}).toReal ≤
          (ENNReal.ofReal (Real.exp (-(n : ℝ) * p ^ 2 / 2))).toReal :=
        ENNReal.toReal_mono (by simp) hH'
      _ = Real.exp (-(n : ℝ) * p ^ 2 / 2) := by
        rw [ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))]
  exact le_trans
    (measureReal_mono hsub (measure_ne_top μ
      {ω : Ω | (n : ℝ) * p / 2 ≤ ∑ i : Fin n, (p - Y i ω)})) hrealF
  /- @proof-region region.external.80d29b13f4f4150f26f397df601b8b7b end -/

end Statlib.Imported

