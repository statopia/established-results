import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_1099336968_0f8a793e_509404f5
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_2015605516_ceb21ae5_8adf25b0
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_2700139959_ed18f1a6_8be50b99
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ExternalNodes.Node_6541b493aae199e08410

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
theorem support_mass_design_invertibility_variance_f04cb9e0 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (h_support_smooth : ∃ δ : ℝ, 0 < δ ∧
      Set.OrdConnected (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)) ∧
      ContDiffOn ℝ (p + 1)
        (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)))
    (K : ℝ → ℝ)
    (h : ℕ → ℝ)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hf_pos : 0 < densityAt ν x)
    (hK_nonneg : ∀ u, 0 ≤ K u)
    (hK_symm : ∀ u, K (-u) = K u)
    (hK_cont : ContinuousOn K (Set.Icc (-1) 1))
    (hK_support : closure (Function.support K) = Set.Icc (-1) 1)
    (hh_pos : ∀ n, 0 < h n)
    (hh_zero : Filter.Tendsto h Filter.atTop (nhds (0 : ℝ)))
    (hh_bal : Filter.Tendsto (fun n : ℕ => (n : ℝ) * (h n) ^ 2) Filter.atTop Filter.atTop)
    (hh_rate : Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (n : ℝ) * (h n) ^ (2 * p + 1))
      (fun _ : ℕ => (1 : ℝ))),
    (∃ C_H : ℝ, 0 ≤ C_H ∧
      ∀ᶠ n : ℕ in Filter.atTop, ∀ z : ℝ,
        ‖(fun i : Fin (p + 1) =>
          ∫ y : ℝ,
            ((if z ≤ y then (1 : ℝ) else 0) -
                Statlib.StatFoundation.Convergence.populationCDF ν y) *
              K ((y - x) / h n) *
              ((y - x) / h n) ^ (i : ℕ) ∂ν)‖ ≤ C_H * h n) ∧
    (∃ M_A : ℝ, 0 ≤ M_A ∧ ∃ n_A : ℕ,
      (∀ n : ℕ, n_A ≤ n →
        IsUnit (asymptoticA ν p K x (h n)) ∧
        ‖(asymptoticA ν p K x (h n))⁻¹‖ ≤ M_A) ∧
      ∃ c_V : ℝ, ∃ C_V : ℝ, 0 < c_V ∧ c_V ≤ C_V ∧
        ∃ n_V : ℕ, n_A ≤ n_V ∧ ∀ n : ℕ, n_V ≤ n →
          c_V ≤ ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
            (((asymptoticA ν p K x (h n))⁻¹).mulVec (slopeSelector p)) i *
              asymptoticB ν p K x (h n) i j *
            (((asymptoticA ν p K x (h n))⁻¹).mulVec (slopeSelector p)) j ∧
          (∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
            (((asymptoticA ν p K x (h n))⁻¹).mulVec (slopeSelector p)) i *
              asymptoticB ν p K x (h n) i j *
            (((asymptoticA ν p K x (h n))⁻¹).mulVec (slopeSelector p)) j) ≤ C_V) := by
  /- @proof-region region.target-node.session.045b826c53af4b6a begin -/
  intro ν _ p hp x hx_support h_support_smooth K h hF_cont hf_pos
    hK_nonneg hK_symm hK_cont hK_support hh_pos hh_zero hh_bal hh_rate
  constructor
  · obtain ⟨C_H, hC_H, hH⟩ :=
      cdf_projection_vector_bound_0f8a793e ν p hp x hx_support hF_cont
        h_support_smooth K hK_cont hK_support h hh_pos hh_zero
        (fun v => ‖v‖) (fun v => norm_nonneg v) (fun v => norm_eq_zero)
        (fun c v => norm_smul c v) (fun v w => norm_add_le v w)
    refine ⟨C_H, hC_H, ?_⟩
    filter_upwards [hH] with n hn z
    exact (hn z).2
  · obtain ⟨M_A, hMA, n_A, hA, c_V, C_V, n_V, hnV, hcVpos, hcVle, hV⟩ :=
      asymptotic_design_and_variance_bounds_ed18f1a6 ν p hp x hx_support
        h_support_smooth hF_cont hf_pos K hK_nonneg hK_symm hK_cont hK_support
        h hh_pos hh_zero hh_bal hh_rate
    refine ⟨M_A, hMA, n_A, ?_, c_V, C_V, hcVpos, hcVle, n_V, hnV, ?_⟩
    · intro n hn
      refine ⟨?_, (hA n hn).2⟩
      exact (Matrix.isUnit_iff_isUnit_det (asymptoticA ν p K x (h n))).mpr
        (isUnit_iff_ne_zero.mpr (hA n hn).1)
    · intro n hn
      have hdot :
          dotProduct
              (((asymptoticA ν p K x (h n))⁻¹).mulVec (slopeSelector p))
              ((asymptoticB ν p K x (h n)).mulVec
                (((asymptoticA ν p K x (h n))⁻¹).mulVec (slopeSelector p))) =
            ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
              (((asymptoticA ν p K x (h n))⁻¹).mulVec (slopeSelector p)) i *
                asymptoticB ν p K x (h n) i j *
              (((asymptoticA ν p K x (h n))⁻¹).mulVec (slopeSelector p)) j := by
        simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      have hVn := hV n hn
      dsimp only at hVn
      rw [hdot] at hVn
      exact hVn
  /- @proof-region region.target-node.session.045b826c53af4b6a end -/

end Statlib.Imported

