import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_2160935062_5b8e9786_03335a3b
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_837372976_5525057f_0c131ea9

namespace PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Statlib.Imported
open MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem local_kernel_moment_estimates_b3082e74 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : ℕ) (hp : 1 ≤ p)
    (s : ℕ) (hs : s ≤ 2 * p)
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (h_support_smooth : ∃ δ : ℝ, 0 < δ ∧
      Set.OrdConnected (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)) ∧
      ContDiffOn ℝ (p + 1)
        (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)))
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hf_pos : 0 < densityAt ν x)
    (K : ℝ → ℝ)
    (hK_cont : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hK_support : closure (Function.support K) = Set.Icc (-1 : ℝ) 1)
    (h : ℕ → ℝ)
    (hh_pos : ∀ n, 0 < h n)
    (hh_zero : Filter.Tendsto h Filter.atTop (nhds (0 : ℝ))),
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧ ∃ n0 : ℕ, 1 ≤ n0 ∧
      ∀ n : ℕ, n0 ≤ n →
        Integrable (fun t : ℝ =>
          (((t - x) / h n) ^ s) * K ((t - x) / h n)) ν ∧
        Integrable (fun t : ℝ =>
          ((((t - x) / h n) ^ s) * K ((t - x) / h n)) ^ 2) ν ∧
        |(∫ t : ℝ, (((t - x) / h n) ^ s) * K ((t - x) / h n) ∂ν) -
          (h n) * (densityAt ν x *
            (∫ u in scaledSupport ν x (h n), (u ^ s) * K u))| ≤
          C1 * (h n) ^ 2 ∧
        (∫ t : ℝ, ((((t - x) / h n) ^ s) * K ((t - x) / h n)) ^ 2 ∂ν) ≤
          C2 * h n := by
  /- @proof-region region.target-node.session.d58f306f5770743e begin -/
  classical
  intro ν _ p hp s hs x hx_support h_support_smooth hF_cont hf_pos K hK_cont hK_support h hh_pos hh_zero
  have hcdf : Statlib.StatFoundation.Convergence.populationCDF ν =
      fun t => (ν (Set.Iic t)).toReal := by
    rfl
  have hK_subset : Function.support K ⊆ Set.Icc (-1 : ℝ) 1 := by
    intro u hu
    rw [← hK_support]
    exact subset_closure hu
  have hK_zero : ∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 → K u = 0 := by
    intro u hu
    by_contra hne
    exact hu (hK_subset hne)
  have hK_meas : Measurable K := by
    have hpiece : Measurable ((Set.Icc (-1 : ℝ) 1).piecewise K (fun _ : ℝ => (0 : ℝ))) := by
      refine hK_cont.measurable_piecewise ?_ measurableSet_Icc
      exact continuousOn_const
    have hpiece_eq : (Set.Icc (-1 : ℝ) 1).piecewise K (fun _ : ℝ => (0 : ℝ)) = K := by
      funext u
      by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
      · simp [Set.piecewise, hu]
      · simp [Set.piecewise, hu, hK_zero u hu]
    rwa [hpiece_eq] at hpiece
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1)).exists_bound_of_continuousOn hK_cont
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hK_bound_Icc : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |K u| ≤ M := by
    intro u hu
    have h1 : ‖K u‖ ≤ M₀ := hM₀ u hu
    have h2 : ‖K u‖ ≤ M := le_trans h1 (le_max_left _ _)
    simpa [Real.norm_eq_abs] using h2
  have hK_bound_all : ∀ u : ℝ, |u ^ s * K u| ≤ M := by
    intro u
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · have habs_u : |u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hu_pow : |u ^ s| ≤ 1 := by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg u) habs_u
      calc
        |u ^ s * K u| = |u ^ s| * |K u| := abs_mul _ _
        _ ≤ 1 * M := mul_le_mul hu_pow (hK_bound_Icc u hu) (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    · have hzero : K u = 0 := hK_zero u hu
      simp [hzero, hM_nonneg]
  have hg_meas : ∀ n : ℕ, Measurable
      (fun t : ℝ => ((t - x) / h n) ^ s * K ((t - x) / h n)) := by
    intro n
    have hlin : Continuous (fun t : ℝ => (t - x) / h n) :=
      (continuous_id.sub continuous_const).div_const (h n)
    exact ((hlin.pow s).measurable).mul (hK_meas.comp hlin.measurable)
  have hg_integrable : ∀ n : ℕ, Integrable
      (fun t : ℝ => ((t - x) / h n) ^ s * K ((t - x) / h n)) ν := by
    intro n
    refine MeasureTheory.Integrable.of_bound (hg_meas n).aestronglyMeasurable M ?_
    refine Filter.Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs]
    exact hK_bound_all ((t - x) / h n)
  have hg_sq_integrable : ∀ n : ℕ, Integrable
      (fun t : ℝ => (((t - x) / h n) ^ s * K ((t - x) / h n)) ^ 2) ν := by
    intro n
    refine MeasureTheory.Integrable.of_bound ((hg_meas n).pow_const 2).aestronglyMeasurable (M ^ 2) ?_
    refine Filter.Eventually.of_forall fun t => ?_
    have hb := hK_bound_all ((t - x) / h n)
    have hsq : |(((t - x) / h n) ^ s * K ((t - x) / h n)) ^ 2| ≤ M ^ 2 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [Real.norm_eq_abs]
    exact hsq
  obtain ⟨C1, hC1_nonneg, n1, hn1_ge1, hmean⟩ :=
    local_kernel_mean_estimate_5b8e9786 ν p hp s hs x hx_support h_support_smooth hF_cont hf_pos
      K hK_cont hK_support h hh_pos hh_zero
  obtain ⟨C2, hC2_nonneg, n2, hn2_ge1, hsq⟩ :=
    single_observation_second_moment_bound_5525057f ν p s hp hs x hx_support hF_cont
      h_support_smooth hf_pos K hK_cont hK_support h hh_pos hh_zero
  refine ⟨C1, C2, hC1_nonneg, hC2_nonneg, max (max n1 n2) 1, le_max_right _ _, ?_⟩
  intro n hn
  have hn1 : n1 ≤ n :=
    le_trans (le_trans (le_max_left n1 n2) (le_max_left _ _)) hn
  have hn2 : n2 ≤ n :=
    le_trans (le_trans (le_max_right n1 n2) (le_max_left _ _)) hn
  refine ⟨hg_integrable n, hg_sq_integrable n, ?_, ?_⟩
  · simpa [mul_assoc] using (hmean n hn1).2.2
  · exact (hsq n hn2).2
  /- @proof-region region.target-node.session.d58f306f5770743e end -/

end Statlib.Imported

