import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_1667830031_af838b5e_87b516bb
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_1679526510_2af9d90c_505efd22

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
theorem support_design_matrix_limit_eba17da5 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hF_smooth : ContDiffWithinAt ℝ (p + 1)
      (Statlib.StatFoundation.Convergence.populationCDF ν)
      (MeasureTheory.Measure.support ν) x)
    (hf_pos : 0 < densityAt ν x)
    (K : ℝ → ℝ)
    (hK_nonneg : ∀ u : ℝ, 0 ≤ K u)
    (hK_cont : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hK_support : closure (Function.support K) = Set.Icc (-1 : ℝ) 1)
    (h : ℕ → ℝ)
    (hh_pos : ∀ n : ℕ, 0 < h n)
    (hh_zero : Filter.Tendsto h Filter.atTop (nhds (0 : ℝ))),
    ∃ I : Set ℝ,
      (I = Set.Icc (-1 : ℝ) 1 ∨ I = Set.Icc (0 : ℝ) 1 ∨
        I = Set.Icc (-1 : ℝ) 0) ∧
      MeasurableSet I ∧
      Filter.Tendsto
        (fun n : ℕ =>
          volume (((scaledSupport ν x (h n) ∩ Set.Icc (-1 : ℝ) 1) \ I) ∪
            (I \ (scaledSupport ν x (h n) ∩ Set.Icc (-1 : ℝ) 1))))
        Filter.atTop (nhds (0 : ENNReal)) ∧
      (let A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := fun i j =>
          densityAt ν x *
            ∫ u in I, polyBasis p u i * polyBasis p u j * K u;
        Filter.Tendsto (fun n : ℕ => asymptoticA ν p K x (h n))
          Filter.atTop (nhds A) ∧
        A.PosDef ∧
        (∃ M_A : ℝ, ∃ n_0 : ℕ, ∀ n : ℕ, n_0 ≤ n →
          Matrix.det (asymptoticA ν p K x (h n)) ≠ 0 ∧
          ‖(asymptoticA ν p K x (h n))⁻¹‖ ≤ M_A)) ∧
      (((∀ ε : ℝ, 0 < ε → ∃ y : ℝ,
          y ∈ MeasureTheory.Measure.support ν ∧ x - ε < y ∧ y < x) ∧
        (∀ ε : ℝ, 0 < ε → ∃ y : ℝ,
          y ∈ MeasureTheory.Measure.support ν ∧ x < y ∧ y < x + ε)) →
        I = Set.Icc (-1 : ℝ) 1) ∧
      (((∀ ε : ℝ, 0 < ε → ∃ y : ℝ,
          y ∈ MeasureTheory.Measure.support ν ∧ x < y ∧ y < x + ε) ∧
        ¬ (∀ ε : ℝ, 0 < ε → ∃ y : ℝ,
          y ∈ MeasureTheory.Measure.support ν ∧ x - ε < y ∧ y < x)) →
        I = Set.Icc (0 : ℝ) 1) ∧
      ((¬ (∀ ε : ℝ, 0 < ε → ∃ y : ℝ,
          y ∈ MeasureTheory.Measure.support ν ∧ x < y ∧ y < x + ε) ∧
        (∀ ε : ℝ, 0 < ε → ∃ y : ℝ,
          y ∈ MeasureTheory.Measure.support ν ∧ x - ε < y ∧ y < x)) →
        I = Set.Icc (-1 : ℝ) 0) := by
  /- @proof-region region.target-node.session.be2509e9fcfa57c5 begin -/
  intro ν _inst p hp x hx_support hF_cont hF_smooth hf_pos
    K hK_nonneg hK_cont hK_support h hh_pos hh_zero
  classical
  rcases support_scaled_symm_diff_tendsto_zero_af838b5e ν p hp x hx_support
      hF_cont hF_smooth hf_pos h hh_pos hh_zero with
    ⟨I, hI_mem, hI_meas, hI_vol, hImp_both, hImp_right, hImp_left⟩
  have hmat := gram_limit_convergence_and_posdef_2af9d90c ν p hp x K h I hI_mem
    hf_pos hK_nonneg hK_cont hK_support hI_vol
  dsimp only at hmat
  rcases hmat with ⟨hA_entry, hA_conv, hA_pos⟩
  have hA_bound : ∃ M_A : ℝ, ∃ n_0 : ℕ, ∀ n : ℕ, n_0 ≤ n →
      (asymptoticA ν p K x (h n)).det ≠ 0 ∧
        ‖(asymptoticA ν p K x (h n))⁻¹‖ ≤ M_A := by
    let A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
      fun i j => densityAt ν x *
        ∫ u in I, polyBasis p u i * polyBasis p u j * K u
    have hA_conv' : Filter.Tendsto
        (fun n : ℕ => asymptoticA ν p K x (h n)) Filter.atTop (nhds A) := hA_conv
    have hA_pos' : Matrix.PosDef A := hA_pos
    have hdetA_pos : 0 < A.det := hA_pos'.det_pos
    have hdetA_ne : A.det ≠ 0 := ne_of_gt hdetA_pos
    have hdet_tendsto : Filter.Tendsto
        (fun n : ℕ => (asymptoticA ν p K x (h n)).det)
        Filter.atTop (nhds A.det) :=
      (Continuous.matrix_det continuous_id).tendsto A |>.comp hA_conv'
    have hring_cont : ContinuousAt Ring.inverse A.det := by
      have h := (NormedField.continuousAt_inv (x := A.det)).2 hdetA_ne
      simpa [Ring.inverse] using h
    have hinv_cont : ContinuousAt Inv.inv A := continuousAt_matrix_inv A hring_cont
    have hinv_tendsto : Filter.Tendsto
        (fun n : ℕ => (asymptoticA ν p K x (h n))⁻¹)
        Filter.atTop (nhds A⁻¹) :=
      hinv_cont.tendsto.comp hA_conv'
    have hnorm_tendsto : Filter.Tendsto
        (fun n : ℕ => ‖(asymptoticA ν p K x (h n))⁻¹‖)
        Filter.atTop (nhds ‖A⁻¹‖) := hinv_tendsto.norm
    have hdet_ev : ∀ᶠ n : ℕ in Filter.atTop,
        (asymptoticA ν p K x (h n)).det ≠ 0 := by
      have hdist := (Metric.tendsto_nhds.mp hdet_tendsto) A.det hdetA_pos
      filter_upwards [hdist] with n hn
      have h_abs : |(asymptoticA ν p K x (h n)).det - A.det| < A.det := by
        simpa [Real.dist_eq] using hn
      have hpos : 0 < (asymptoticA ν p K x (h n)).det := by
        have := (abs_lt.mp h_abs).1
        linarith
      exact ne_of_gt hpos
    have hnorm_ev : ∀ᶠ n : ℕ in Filter.atTop,
        ‖(asymptoticA ν p K x (h n))⁻¹‖ ≤ ‖A⁻¹‖ + 1 := by
      have hdist := (Metric.tendsto_nhds.mp hnorm_tendsto) (1 : ℝ) (by norm_num)
      filter_upwards [hdist] with n hn
      have h_abs : |‖(asymptoticA ν p K x (h n))⁻¹‖ - ‖A⁻¹‖| < 1 := by
        simpa [Real.dist_eq] using hn
      have := (abs_lt.mp h_abs).2
      linarith
    have hall := hdet_ev.and hnorm_ev
    rcases (Filter.eventually_atTop.mp hall) with ⟨n0, hn0⟩
    exact ⟨‖A⁻¹‖ + 1, n0, fun n hn => hn0 n hn⟩
  refine ⟨I, hI_mem, hI_meas, hI_vol, ?_, hImp_both, hImp_right, hImp_left⟩
  dsimp only
  exact ⟨hA_conv, hA_pos, hA_bound⟩
  /- @proof-region region.target-node.session.be2509e9fcfa57c5 end -/

end Statlib.Imported

