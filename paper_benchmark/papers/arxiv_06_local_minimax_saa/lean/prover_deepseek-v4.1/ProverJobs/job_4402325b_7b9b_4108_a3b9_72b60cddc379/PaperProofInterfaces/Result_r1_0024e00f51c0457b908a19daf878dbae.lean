import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem Theorem_3_2
    (d : ℕ) (Omega : Set (Vec d))
    (hOmega_compact : IsCompact Omega)
    (hOmega_convex : Convex ℝ Omega)
    (hOmega_zero : (0 : Vec d) ∈ Omega)
    (wstar : Vec d → Vec d)
    (hwstar_meas : Measurable wstar)
    (hwstar_argmax : ∀ z : Vec d, wstar z ∈ Omega ∧
      ∀ w ∈ Omega, eucDot w z ≤ eucDot (wstar z) z)
    (mu : Vec d) (hmu : mu ≠ 0)
    (hf : ContDiffAt ℝ (2 : WithTop ℕ∞) (supportFunction Omega) mu)
    (lamUnder lamOver : ℝ)
    (hlam_pos : 0 < lamUnder)
    (hlam_le : lamUnder ≤ lamOver) :
    (∀ M : ℝ, 0 < M → ∀ Sigma : Matrix (Fin d) (Fin d) ℝ,
      CovClass lamUnder lamOver Sigma →
        Tendsto (fun n : ℕ => (n : ℝ) * R n M Sigma mu Omega) atTop
          (𝓝 ((1 / 2 : ℝ) * BayesRisk M Sigma (hessian Omega mu)))) ∧
    (∀ Sigma : Matrix (Fin d) (Fin d) ℝ,
      CovClass lamUnder lamOver Sigma →
        Tendsto (fun M : ℝ =>
          limUnder atTop (fun n : ℕ => (n : ℝ) * R n M Sigma mu Omega))
          atTop
          (𝓝 ((1 / 2 : ℝ) * Matrix.trace (Sigma * hessian Omega mu)))) ∧
    (∀ M : ℝ, 0 < M →
      Filter.limsup
        (fun n : ℕ =>
          sSup { y : ℝ | ∃ Sigma : Matrix (Fin d) (Fin d) ℝ, ∃ t : Vec d,
            CovClass lamUnder lamOver Sigma ∧
              t ∈ localBall M ∧
              y = |(n : ℝ) *
                    (∫ x : Fin n → Vec d,
                      (supportFunction Omega (localMean n mu t) -
                        eucDot (wstar (sampleMean n x)) (localMean n mu t))
                      ∂(sampleMeasure n (localMean n mu t) Sigma)) -
                  (1 / 2 : ℝ) * Matrix.trace (Sigma * hessian Omega mu)| })
        atTop = 0)
:= by
  /- @proof-region region.root.7393b5cea7ff begin -/
  rcases support_hessian_local_regularity_a01de52b d Omega hOmega_compact hOmega_convex hOmega_zero mu hf with
    ⟨r, hr, C_r, hC_r, U, hUopen, hballU, hC2On, hHess, hHsymm, hHpsd⟩
  have hfirst :
      (∀ M : ℝ, 0 < M → ∀ Sigma : Matrix (Fin d) (Fin d) ℝ,
        CovClass lamUnder lamOver Sigma →
          Tendsto (fun n : ℕ => (n : ℝ) * R n M Sigma mu Omega) atTop
            (𝓝 ((1 / 2 : ℝ) * BayesRisk M Sigma (hessian Omega mu)))) := by
    intro M hM Sigma hSigma
    have hε := local_taylor_remainder_limit_615c097a d Omega hOmega_compact hOmega_convex hOmega_zero wstar hwstar_meas hwstar_argmax mu hf M hM
    have h2ε : Tendsto
        (fun n : ℕ => (2 : ℝ) *
          sSup { y : ℝ | ∃ t : Vec d, eucNorm t ≤ M ∧
            y = |(n : ℝ) *
                  (supportFunction Omega (mu + (Real.sqrt (n : ℝ))⁻¹ • t) -
                    supportFunction Omega mu -
                    eucDot (wstar mu) ((Real.sqrt (n : ℝ))⁻¹ • t)) -
                (1 / 2 : ℝ) * eucDot t ((hessian Omega mu).mulVec t)| })
        atTop (𝓝 0) := by
      have h := hε.const_mul (2 : ℝ)
      simpa using h
    have hbound : ∀ᶠ n : ℕ in atTop,
        |(n : ℝ) * R n M Sigma mu Omega -
            (1 / 2 : ℝ) * BayesRisk M Sigma (hessian Omega mu)| ≤
          (2 : ℝ) *
            sSup { y : ℝ | ∃ t : Vec d, eucNorm t ≤ M ∧
              y = |(n : ℝ) *
                    (supportFunction Omega (mu + (Real.sqrt (n : ℝ))⁻¹ • t) -
                      supportFunction Omega mu -
                      eucDot (wstar mu) ((Real.sqrt (n : ℝ))⁻¹ • t)) -
                  (1 / 2 : ℝ) * eucDot t ((hessian Omega mu).mulVec t)| } := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      exact quadratic_risk_sandwich_db240054 d Omega hOmega_compact hOmega_convex
        hOmega_zero wstar hwstar_meas hwstar_argmax mu hf M hM Sigma hSigma.1 n hn
    have hAbs : Tendsto
        (fun n : ℕ => |(n : ℝ) * R n M Sigma mu Omega -
          (1 / 2 : ℝ) * BayesRisk M Sigma (hessian Omega mu)|) atTop (𝓝 0) := by
      apply squeeze_zero'
      · filter_upwards with n
        exact abs_nonneg _
      · exact hbound
      · exact h2ε
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.norm_eq_abs] using hAbs
  refine ⟨hfirst, ?_, ?_⟩
  · intro Sigma hSigma
    have hOne : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := Matrix.PosDef.one
    have hI : (lamUnder • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
      hOne.smul hlam_pos
    have hSum : ((Sigma - lamUnder • (1 : Matrix (Fin d) (Fin d) ℝ)) +
        lamUnder • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
      Matrix.PosDef.posSemidef_add hSigma.2.1 hI
    have hSigma_pd : Sigma.PosDef := by
      simpa using hSum
    have hBayes := truncated_bayes_risk_limit_4878f064 d (hessian Omega mu) Sigma
      hHsymm hHpsd hSigma.1 hSigma_pd
    have hScaled := hBayes.const_mul (1 / 2 : ℝ)
    have heq :
        (fun M : ℝ => (1 / 2 : ℝ) * BayesRisk M Sigma (hessian Omega mu)) =ᶠ[atTop]
          (fun M : ℝ =>
            limUnder atTop (fun n : ℕ => (n : ℝ) * R n M Sigma mu Omega)) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with M hM
      have hM0 : 0 < M := by linarith
      exact (hfirst M hM0 Sigma hSigma).limUnder_eq.symm
    exact Filter.Tendsto.congr' heq hScaled
  · intro M hM
    have hC2 : ∃ U : Set (Vec d), IsOpen U ∧
        (∀ z : Vec d, eucNorm (z - mu) ≤ r → z ∈ U) ∧
        (∀ z : Vec d, z ∈ U →
          ContDiffAt ℝ (2 : WithTop ℕ∞) (supportFunction Omega) z) :=
      ⟨U, hUopen, hballU, fun z hz => hC2On.contDiffAt (hUopen.mem_nhds hz)⟩
    have huniform := uniform_sample_regret_limit_ce0f28b5 d Omega hOmega_compact
      hOmega_convex hOmega_zero wstar hwstar_meas hwstar_argmax mu r hr C_r hC_r
      hC2 hHess lamUnder lamOver hlam_pos hlam_le M hM
    have pd_of_cov : ∀ Sigma : Matrix (Fin d) (Fin d) ℝ,
        CovClass lamUnder lamOver Sigma → Sigma.PosDef := by
      intro Sigma hCov
      have hOne : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := Matrix.PosDef.one
      have hI : (lamUnder • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
        hOne.smul hlam_pos
      have hSum : ((Sigma - lamUnder • (1 : Matrix (Fin d) (Fin d) ℝ)) +
          lamUnder • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
        Matrix.PosDef.posSemidef_add hCov.2.1 hI
      simpa using hSum
    have hEq :
        (fun n : ℕ =>
          sSup { y : ℝ | ∃ Sigma : Matrix (Fin d) (Fin d) ℝ, ∃ t : Vec d,
            CovClass lamUnder lamOver Sigma ∧
              t ∈ localBall M ∧
              y = |(n : ℝ) *
                    (∫ x : Fin n → Vec d,
                      (supportFunction Omega (localMean n mu t) -
                        eucDot (wstar (sampleMean n x)) (localMean n mu t))
                      ∂(sampleMeasure n (localMean n mu t) Sigma)) -
                  (1 / 2 : ℝ) * Matrix.trace (Sigma * hessian Omega mu)| }) =ᶠ[atTop]
        (fun n : ℕ =>
          sSup { y : ℝ | ∃ Sigma : Matrix (Fin d) (Fin d) ℝ, ∃ t : Vec d,
            CovClass lamUnder lamOver Sigma ∧
              t ∈ localBall M ∧
              y = |(∫ z : Vec d,
                      (n : ℝ) * (supportFunction Omega (localMean n mu t) -
                        eucDot (wstar (localMean n mu (t + z)))
                          (localMean n mu t))
                    ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                        (0 : Vec d) Sigma)) -
                  (1 / 2 : ℝ) * Matrix.trace (Sigma * hessian Omega mu)| }) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      apply congrArg sSup
      ext y
      constructor
      · rintro ⟨Sigma, t, hCov, ht, rfl⟩
        have hPd : Sigma.PosDef := pd_of_cov Sigma hCov
        have hint := (sample_mean_gaussian_pushforward_integral_77af6a79 d n hn
          Omega hOmega_compact hOmega_zero wstar hwstar_meas
          (fun z => (hwstar_argmax z).1) mu t Sigma hCov.1 hPd).2.2
        refine ⟨Sigma, t, hCov, ht, ?_⟩
        have hIntScalar :
            (n : ℝ) *
                (∫ x : Fin n → Vec d,
                  (supportFunction Omega (localMean n mu t) -
                    eucDot (wstar (sampleMean n x)) (localMean n mu t))
                  ∂(sampleMeasure n (localMean n mu t) Sigma)) =
              ∫ z : Vec d,
                (n : ℝ) * (supportFunction Omega (localMean n mu t) -
                  eucDot (wstar (localMean n mu (t + z)))
                    (localMean n mu t))
                ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                    (0 : Vec d) Sigma) := by
          rw [hint, MeasureTheory.integral_const_mul]
        rw [hIntScalar]
      · rintro ⟨Sigma, t, hCov, ht, rfl⟩
        have hPd : Sigma.PosDef := pd_of_cov Sigma hCov
        have hint := (sample_mean_gaussian_pushforward_integral_77af6a79 d n hn
          Omega hOmega_compact hOmega_zero wstar hwstar_meas
          (fun z => (hwstar_argmax z).1) mu t Sigma hCov.1 hPd).2.2
        refine ⟨Sigma, t, hCov, ht, ?_⟩
        have hIntScalar :
            (n : ℝ) *
                (∫ x : Fin n → Vec d,
                  (supportFunction Omega (localMean n mu t) -
                    eucDot (wstar (sampleMean n x)) (localMean n mu t))
                  ∂(sampleMeasure n (localMean n mu t) Sigma)) =
              ∫ z : Vec d,
                (n : ℝ) * (supportFunction Omega (localMean n mu t) -
                  eucDot (wstar (localMean n mu (t + z)))
                    (localMean n mu t))
                ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                    (0 : Vec d) Sigma) := by
          rw [hint, MeasureTheory.integral_const_mul]
        rw [hIntScalar]
    exact (Filter.limsup_congr hEq).trans huniform.limsup_eq
  /- @proof-region region.root.7393b5cea7ff end -/

end Statlib.Imported

