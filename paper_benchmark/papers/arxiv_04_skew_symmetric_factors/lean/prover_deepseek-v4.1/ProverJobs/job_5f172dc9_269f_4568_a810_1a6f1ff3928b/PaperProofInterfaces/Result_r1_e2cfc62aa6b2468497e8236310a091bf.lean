import Lean
import ProverJobs.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.ExternalNodes.Node_4e38c0b212aeaf238af1
import ProverJobs.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.ExternalNodes.Node_db4d645b77957b8d955d
import ProverJobs.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Vocabulary
import ProverJobs.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.ProvedNodes
import ProverJobs.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Base

namespace PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory

theorem paper_50cb5d4118fe442f8b084f6b51bd5c0b
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν_mean : (∫ x : ℝ, x ∂ν) = 0)
    (hν_var : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (hν_moments : ∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k) ν)
    (ε : ℕ → ℕ → Ω → ℝ)
    (hε_meas : ∀ p : UpperTriIndex, Measurable (upperTriX ε p))
    (hε_indep : ProbabilityTheory.iIndepFun
      (fun p : UpperTriIndex => upperTriX ε p) μ)
    (hε_law : ∀ p : UpperTriIndex, Measure.map (upperTriX ε p) μ = ν) :
    (∀ᵐ ω ∂μ,
      Statlib.StatFoundation.Convergence.WeakConvergence
        (fun n : ℕ => wignerESM ε n ω) semicircleProbMeasure) ∧
    (∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => noiseEigenvalueProcess ε n 1 ω) atTop (𝓝 (2 : ℝ))) ∧
    (∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => noiseEigenvalueProcess ε n n ω) atTop (𝓝 (-2 : ℝ))) ∧
    (∀ x : ℂ, x ∉ realSegmentInComplex (-2) 2 →
      ∀ᵐ ω ∂μ,
        Tendsto (fun n : ℕ => wignerStieltjesTransform ε n ω x) atTop
          (𝓝 (semicircleStieltjesTransform x))) ∧
    (∀ (r : ℕ) (θ : Fin r → ℝ) (u v : (n : ℕ) → Fin r → Fin n → ℝ),
      (∀ j : Fin r, 0 < θ j) → Antitone θ →
      (∀ n : ℕ, 2 * r ≤ n → IsOrthonormalPair (u n) (v n)) →
      ∀ᵐ ω ∂μ,
        Statlib.StatFoundation.Convergence.WeakConvergence
          (fun n : ℕ => observedESM θ u v ε n ω) semicircleProbMeasure)
:= by
  /- @proof-region region.root.cdb63c4018da begin -/
  have hν_moments_real : ∀ q : ℝ, 0 < q →
      Integrable (fun x : ℝ => |x| ^ q) ν := by
    intro q hq
    obtain ⟨k, hk⟩ := exists_nat_gt q
    have hkq : q ≤ (k : ℝ) := le_of_lt hk
    have hpt : ∀ x : ℝ, ‖|x| ^ q‖ ≤ |x| ^ k + 1 := by
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) q)]
      by_cases hx : |x| ≤ 1
      · calc
          |x| ^ q ≤ (1 : ℝ) ^ q := Real.rpow_le_rpow (abs_nonneg x) hx hq.le
          _ = 1 := Real.one_rpow q
          _ ≤ |x| ^ k + 1 := by
              linarith [pow_nonneg (abs_nonneg x) k]
      · have hx1 : 1 ≤ |x| := le_of_not_ge hx
        calc
          |x| ^ q ≤ |x| ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hkq
          _ = |x| ^ k := Real.rpow_natCast |x| k
          _ ≤ |x| ^ k + 1 := le_add_of_nonneg_right zero_le_one
    have hcont : Continuous (fun x : ℝ => |x| ^ q) :=
      continuous_abs.rpow_const (fun _ => Or.inr hq.le)
    have hbound : Integrable (fun x : ℝ => |x| ^ k + 1) ν :=
      (hν_moments k).add (integrable_const (1 : ℝ))
    exact hbound.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall hpt)
  have h1 : ∀ᵐ ω ∂μ,
      Statlib.StatFoundation.Convergence.WeakConvergence
        (fun n : ℕ => wignerESM ε n ω) semicircleProbMeasure :=
    ext_bai_and_silverstein_2010_theorem_2_5_4e38c0b2 ν hν_mean hν_var
      hν_moments_real ε hε_meas hε_indep hε_law
  have h23 := ext_bai_and_silverstein_2010_theorem_5_2_db4d645b ν hν_mean hν_var
    hν_moments ε hε_meas hε_indep hε_law
  have h2 : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => noiseEigenvalueProcess ε n 1 ω) atTop (𝓝 (2 : ℝ)) :=
    h23.1.mono fun _ hω => hω.1
  have h3 : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => noiseEigenvalueProcess ε n n ω) atTop (𝓝 (-2 : ℝ)) :=
    h23.1.mono fun _ hω => hω.2
  have h4 : ∀ x : ℂ, x ∉ realSegmentInComplex (-2) 2 →
      ∀ᵐ ω ∂μ,
        Tendsto (fun n : ℕ => wignerStieltjesTransform ε n ω x) atTop
          (𝓝 (semicircleStieltjesTransform x)) := by
    intro x hx
    exact stieltjes_convergence_from_confinement_5520effb ν hν_mean hν_var
      hν_moments ε hε_meas hε_indep hε_law x hx
  have h5 : ∀ (r : ℕ) (θ : Fin r → ℝ) (u v : (n : ℕ) → Fin r → Fin n → ℝ),
      (∀ j : Fin r, 0 < θ j) → Antitone θ →
      (∀ n : ℕ, 2 * r ≤ n → IsOrthonormalPair (u n) (v n)) →
      ∀ᵐ ω ∂μ,
        Statlib.StatFoundation.Convergence.WeakConvergence
          (fun n : ℕ => observedESM θ u v ε n ω) semicircleProbMeasure := by
    intro r θ u v hθ hanti hortho
    exact finite_rank_semicircle_convergence_31398c81 ν hν_mean hν_var
      hν_moments ε hε_meas hε_indep hε_law r θ u v hθ hanti hortho
  exact ⟨h1, h2, h3, h4, h5⟩
  /- @proof-region region.root.cdb63c4018da end -/

end Statlib.Imported

