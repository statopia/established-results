import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_1237586204_0f91f55c_ca52a76f
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_178945728_0b289603_450476be
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_3871931237_5b86be91_86b8f759

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379
open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem truncated_bayes_risk_comparison_with_tail_37a3893d : ∀ (d : ℕ) (H : Matrix (Fin d) (Fin d) ℝ)
    (hH_symm : H.transpose = H) (hH_psd : H.PosSemidef),
    ∃ C_H : ℝ, 0 ≤ C_H ∧
      (∀ v : Vec d, eucDot v (H.mulVec v) ≤ C_H * (eucNorm v) ^ 2) ∧
      (∀ Sigma : Matrix (Fin d) (Fin d) ℝ,
        IsProbabilityMeasure
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) Sigma) →
        ∀ nu : Measure (Vec d),
          IsProbabilityMeasure nu →
          Integrable (fun t : Vec d => (eucNorm t) ^ 2) nu →
          ∀ M : ℝ, 0 < M → 0 < nu (localBall M) →
            (0 ≤ BayesRisk M Sigma H) ∧
            (posteriorRisk Sigma H nu ≤
              BayesRisk M Sigma H +
                4 * C_H * ∫ t : Vec d,
                  (if M < eucNorm t then (eucNorm t) ^ 2 else (0 : ℝ)) ∂nu)) := by
  /- @proof-region region.target-node.session.5e7314920f8ae149 begin -/
  intro d H hH_symm hH_psd
  let C_H : ℝ := ∑ i : Fin d, ∑ j : Fin d, |H i j|
  have hC_nonneg : 0 ≤ C_H := by
    dsimp [C_H]
    exact Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => abs_nonneg (H i j)))
  have hC_bound : ∀ v : Vec d, eucDot v (H.mulVec v) ≤ C_H * (eucNorm v) ^ 2 := by
    intro v
    have hvi_abs_le : ∀ i : Fin d, |v i| ≤ eucNorm v := by
      intro i
      have hle_sq : (v i) ^ 2 ≤ eucDot v v := by
        unfold eucDot
        have hnonneg : ∀ k ∈ Finset.univ, (0 : ℝ) ≤ v k * v k := by
          intro k _
          simpa [sq] using sq_nonneg (v k)
        have hsingle := Finset.single_le_sum (s := Finset.univ)
          (f := fun k : Fin d => v k * v k) hnonneg (Finset.mem_univ i)
        simpa [pow_two] using hsingle
      have hsqrt := Real.sqrt_le_sqrt hle_sq
      rw [Real.sqrt_sq_eq_abs] at hsqrt
      simpa [eucNorm] using hsqrt
    have hsum_abs : |eucDot v (H.mulVec v)| ≤
        ∑ i : Fin d, ∑ j : Fin d, |H i j| * (eucNorm v) ^ 2 := by
      unfold eucDot
      calc |∑ i : Fin d, v i * H.mulVec v i|
          ≤ ∑ i : Fin d, |v i * H.mulVec v i| :=
            Finset.abs_sum_le_sum_abs (fun i : Fin d => v i * H.mulVec v i) Finset.univ
        _ ≤ ∑ i : Fin d, ∑ j : Fin d, |H i j| * (eucNorm v) ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            have hmul : H.mulVec v i = ∑ j : Fin d, H i j * v j := by
              simp [Matrix.mulVec, dotProduct]
            rw [hmul]
            calc |v i * ∑ j : Fin d, H i j * v j|
                = |∑ j : Fin d, v i * (H i j * v j)| := by
                  congr 1
                  rw [Finset.mul_sum]
              _ ≤ ∑ j : Fin d, |v i * (H i j * v j)| :=
                  Finset.abs_sum_le_sum_abs (fun j : Fin d => v i * (H i j * v j)) Finset.univ
              _ ≤ ∑ j : Fin d, |H i j| * (eucNorm v) ^ 2 := by
                  apply Finset.sum_le_sum
                  intro j _
                  calc |v i * (H i j * v j)|
                      = |v i| * (|H i j| * |v j|) := by
                          rw [abs_mul, abs_mul]
                    _ = |v i| * |H i j| * |v j| := by ring
                    _ ≤ eucNorm v * |H i j| * eucNorm v := by
                          gcongr
                          · exact mul_nonneg (by dsimp [eucNorm]; exact Real.sqrt_nonneg _) (abs_nonneg _)
                          · exact hvi_abs_le i
                          · exact hvi_abs_le j
                    _ = |H i j| * (eucNorm v) ^ 2 := by ring
    have hsum_eq : (∑ i : Fin d, ∑ j : Fin d, |H i j| * (eucNorm v) ^ 2) =
        C_H * (eucNorm v) ^ 2 := by
      dsimp [C_H]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
    exact (le_abs_self _).trans (hsum_abs.trans (le_of_eq hsum_eq))
  refine ⟨C_H, hC_nonneg, hC_bound, ?_⟩
  intro Sigma hSigma nu hnu hnu_sq M hM hball
  let piM : Measure (Vec d) := (nu (localBall M))⁻¹ • nu.restrict (localBall M)
  have hpiM : piM = (nu (localBall M))⁻¹ • nu.restrict (localBall M) := rfl
  let m : Vec d × Vec d → Vec d :=
    condExp (posteriorSigma d) (jointMeasure Sigma piM) (fun p : Vec d × Vec d => p.1)
  have hm_meas : @Measurable (Vec d × Vec d) (Vec d) (posteriorSigma d)
      (inferInstance : MeasurableSpace (Vec d)) m := by
    simpa [m] using
      (MeasureTheory.stronglyMeasurable_condExp
        (m := posteriorSigma d) (μ := jointMeasure Sigma piM)
        (f := fun p : Vec d × Vec d => p.1)).measurable
  have hm_cond : ∀ᵐ p ∂(jointMeasure Sigma piM), m p =
      condExp (posteriorSigma d) (jointMeasure Sigma piM)
        (fun q : Vec d × Vec d => q.1) p := by
    exact Filter.EventuallyEq.rfl
  let g : Vec d × Vec d → Vec d := fun p =>
    if eucNorm (m p) ≤ M then m p else (M / eucNorm (m p)) • m p
  have hg : ∀ p : Vec d × Vec d, g p =
      if eucNorm (m p) ≤ M then m p else (M / eucNorm (m p)) • m p := by
    intro p
    rfl
  have hC1 := truncated_prior_clipped_conditional_mean_0f91f55c d H Sigma hH_symm hH_psd
    hSigma C_H hC_nonneg hC_bound nu hnu hnu_sq M hM hball piM hpiM m hm_meas hm_cond g hg
  rcases hC1 with
    ⟨_, _, _, hpost_nonneg, hbayes_nonneg, hpost_le_bayes, _, hg_meas, hg_bound, hg_eq⟩
  have hC2 := full_prior_clipped_tail_comparison_0b289603 d H Sigma hH_symm hH_psd
    hSigma C_H hC_nonneg hC_bound nu hnu hnu_sq M hM hball piM hpiM m hm_cond
    g hg_meas hg_bound hg_eq hpost_nonneg hpost_le_bayes
  refine ⟨hbayes_nonneg, ?_⟩
  have hset_meas : MeasurableSet {t : Vec d | M < eucNorm t} := by
    have hcont : Continuous (fun t : Vec d => eucNorm t) := by
      unfold eucNorm eucDot
      exact Real.continuous_sqrt.comp (by continuity)
    exact measurableSet_lt measurable_const hcont.measurable
  have hindicator : (fun t : Vec d => if M < eucNorm t then (eucNorm t) ^ 2 else (0 : ℝ)) =
      Set.indicator {t : Vec d | M < eucNorm t} (fun t : Vec d => (eucNorm t) ^ 2) := by
    funext t
    by_cases h : M < eucNorm t <;> simp [Set.indicator, h]
  rw [hindicator, MeasureTheory.integral_indicator hset_meas]
  exact hC2
  /- @proof-region region.target-node.session.5e7314920f8ae149 end -/

end Statlib.Imported

