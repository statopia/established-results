import Lean
import ProverJobs.job_paper_9c2acaa86e3f4b24990017db7b499aa6.Vocabulary
import ProverJobs.job_paper_9c2acaa86e3f4b24990017db7b499aa6.ProvedNodes
import ProverJobs.job_paper_9c2acaa86e3f4b24990017db7b499aa6.Base

namespace PaperProofTasks.job_paper_9c2acaa86e3f4b24990017db7b499aa6

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section

theorem paper_9c2acaa86e3f4b24990017db7b499aa6
    (d : ℕ) (P_X : Measure (Fin d → ℝ)) [IsProbabilityMeasure P_X]
    (sigma : ℝ) (hsigma : 0 < sigma)
    (F : Set ((Fin d → ℝ) → ℝ))
    (hF : ∀ f ∈ F, Continuous f ∧ MemLp f 2 P_X)
    (f0 : ↥F)
    (F0 : ℝ) (hF0_pos : 0 < F0)
    (hF0 : supNorm (f0 : (Fin d → ℝ) → ℝ) ≤ ENNReal.ofReal F0)
    (lam : ℝ) (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    (eta : ℝ) (heta_nonneg : 0 ≤ eta) (heta_lt : eta < 1)
    (tau : ℕ → ℝ) (htau_pos : ∀ n : ℕ, 1 ≤ n → 0 < tau n)
    (w : ℕ → ℝ → ℝ) (hw_meas : ∀ n : ℕ, 1 ≤ n → Measurable (w n))
    (hw_nonneg : ∀ n : ℕ, 1 ≤ n → ∀ y : ℝ, 0 ≤ w n y)
    (hw_le : ∀ n : ℕ, 1 ≤ n → ∀ y : ℝ, w n y ≤ lam)
    (hw_sq : ∀ n : ℕ, 1 ≤ n → ∀ y : ℝ, y ^ 2 * w n y ≤ lam * (tau n) ^ 2)
    (eps : ℕ → ℝ) (heps_nonneg : ∀ n : ℕ, 0 ≤ eps n)
    (heps_tendsto : Tendsto eps atTop (𝓝 0))
    (prior : Measure ↥F) [IsProbabilityMeasure prior]
    (m : ℕ → ℕ) (hm : ∀ n : ℕ, 1 ≤ n → (m n : ℝ) / (n : ℝ) ≤ eta) :
    ∀ᶠ n in atTop,
      ∀ (ΩU : Type*) [MeasurableSpace ΩU] (nu : Measure ΩU) [IsProbabilityMeasure nu]
        (T : Adversary d n (m n) ΩU)
        (S : Set ↥F), MeasurableSet S →
        ∀ (A : Set (SampleSpace d n)), MeasurableSet A →
        (∫⁻ data, generalizedPosteriorW F prior (w n) sigma data S
            ∂ contaminatedLaw (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n) nu T.1)
          ≤ ENNReal.ofReal (Real.exp ((m n : ℝ) * lam / sigma ^ 2 *
                ((tau n) ^ 2 + 4 * F0 ^ 2))) *
              (∫⁻ data in A,
                  posteriorRatio
                    (maxPosteriorIntegral prior (w n) sigma data f0 (m n) S)
                    (minPosteriorIntegral prior (w n) sigma data f0 (m n)
                       (ballAround F f0 (eps n)))
                ∂ cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n)
            + cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n (Aᶜ)
:= by
  /- @proof-region region.root.6a25b9408329 begin -/
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    heps_tendsto.eventually (Iio_mem_nhds hF0_pos)] with n hn heps_lt
  have heps_le : eps n ≤ F0 := heps_lt.le
  intro ΩU _ nu _ T S hS A hA
  classical
  let μ : Measure (SampleSpace d n) :=
    cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n
  let C : ℝ≥0∞ :=
    ENNReal.ofReal (Real.exp ((m n : ℝ) * lam / sigma ^ 2 *
      ((tau n) ^ 2 + 4 * F0 ^ 2)))
  let Nmax : SampleSpace d n → ℝ := fun data =>
    maxPosteriorIntegral prior (w n) sigma data f0 (m n) S
  let Dmin : SampleSpace d n → ℝ := fun data =>
    minPosteriorIntegral prior (w n) sigma data f0 (m n)
      (ballAround F f0 (eps n))
  let R : SampleSpace d n → ℝ≥0∞ := fun data =>
    C * posteriorRatio (Nmax data) (Dmin data)
  let G : SampleSpace d n → ℝ≥0∞ := fun data =>
    generalizedPosteriorW F prior (w n) sigma data S
  have hG_le_one : ∀ data : SampleSpace d n, G data ≤ 1 := by
    intro data
    let density : ↥F → ℝ≥0∞ := fun f =>
      ENNReal.ofReal
        (Real.exp (- weightedSubLoss (w n) sigma data Finset.univ
          (f : (Fin d → ℝ) → ℝ)))
    let Z : ℝ≥0∞ := ∫⁻ f, density f ∂prior
    have heval : ∀ i : Fin n, Measurable (fun f : ↥F =>
        (f : (Fin d → ℝ) → ℝ) (data i).1) := by
      intro i
      exact (measurable_pi_apply (data i).1).comp measurable_subtype_coe
    have hterm : ∀ i : Fin n, Measurable (fun f : ↥F =>
        w n (data i).2 *
          ((f : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2) := by
      intro i
      have h1 : Measurable (fun f : ↥F =>
          (f : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) :=
        (heval i).sub measurable_const
      have h2 : Measurable (fun f : ↥F =>
          ((f : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2) := by
        simpa [pow_two] using h1.mul h1
      exact (measurable_const : Measurable fun _ : ↥F => w n (data i).2).mul h2
    have hsum : Measurable (fun f : ↥F =>
        ∑ i : Fin n, w n (data i).2 *
          ((f : (Fin d → ℝ) → ℝ) (data i).1 - (data i).2) ^ 2) :=
      Finset.measurable_sum Finset.univ (fun i _ => hterm i)
    have hweighted_meas : Measurable (fun f : ↥F =>
        weightedSubLoss (w n) sigma data Finset.univ
          (f : (Fin d → ℝ) → ℝ)) := by
      have hcoeff : Measurable (fun _ : ↥F => (1 / (2 * sigma ^ 2) : ℝ)) :=
        measurable_const
      simpa only [weightedSubLoss] using hcoeff.mul hsum
    have hdensity_meas : Measurable density := by
      dsimp only [density]
      exact ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp hweighted_meas.neg)
    have hdensity_ne_zero : ∀ f : ↥F, density f ≠ 0 := by
      intro f
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hsupp : Function.support density = Set.univ := by
      ext f
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact hdensity_ne_zero f
    have hZpos : 0 < Z := by
      dsimp only [Z]
      rw [MeasureTheory.lintegral_pos_iff_support hdensity_meas, hsupp]
      simpa using (show (0 : ℝ≥0∞) < 1 by norm_num)
    have hweighted_nonneg : ∀ f : ↥F,
        0 ≤ weightedSubLoss (w n) sigma data Finset.univ
          (f : (Fin d → ℝ) → ℝ) := by
      intro f
      rw [weightedSubLoss]
      refine mul_nonneg (by positivity) ?_
      refine Finset.sum_nonneg ?_
      intro i _
      exact mul_nonneg (hw_nonneg n hn (data i).2) (sq_nonneg _)
    have hdensity_le_one : ∀ f : ↥F, density f ≤ 1 := by
      intro f
      dsimp only [density]
      have hneg :
          -weightedSubLoss (w n) sigma data Finset.univ
              (f : (Fin d → ℝ) → ℝ) ≤ 0 :=
        neg_nonpos.mpr (hweighted_nonneg f)
      have hexp :
          Real.exp (-weightedSubLoss (w n) sigma data Finset.univ
              (f : (Fin d → ℝ) → ℝ)) ≤ 1 := by
        simpa using Real.exp_le_exp.mpr hneg
      exact (ENNReal.ofReal_le_one).mpr hexp
    have hZ_le_one : Z ≤ 1 := by
      dsimp only [Z]
      calc
        ∫⁻ f, density f ∂prior ≤ ∫⁻ f, (1 : ℝ≥0∞) ∂prior :=
          MeasureTheory.lintegral_mono hdensity_le_one
        _ = 1 := by
          rw [MeasureTheory.lintegral_const]
          simp
    have hZ_ne_top : Z ≠ ⊤ := by
      intro htop
      rw [htop] at hZ_le_one
      simpa using hZ_le_one
    have hmeasure :
        (prior.withDensity (fun f => Z⁻¹ * density f)) S ≤ 1 := by
      rw [MeasureTheory.withDensity_apply (fun f => Z⁻¹ * density f) hS]
      calc
        ∫⁻ f in S, Z⁻¹ * density f ∂prior
            ≤ ∫⁻ f, Z⁻¹ * density f ∂prior :=
          MeasureTheory.setLIntegral_le_lintegral S _
        _ = Z⁻¹ * Z :=
          MeasureTheory.lintegral_const_mul' Z⁻¹ density
            (ENNReal.inv_ne_top.mpr hZpos.ne')
        _ = 1 := ENNReal.inv_mul_cancel hZpos.ne' hZ_ne_top
    simpa only [G, generalizedPosteriorW, density, Z] using hmeasure
  have hpoint : ∀ (dd : SampleSpace d n) (u : ΩU),
      G (T.1 dd u) ≤ if dd ∈ A then R dd else 1 := by
    intro dd u
    by_cases hdd : dd ∈ A
    · rw [if_pos hdd]
      simpa only [G, R, Nmax, Dmin, C] using
        fixed_sample_posterior_bound_8f79585e d n hn (m n) sigma hsigma
          (w n) lam hlam_pos.le (tau n) F0 hF0_pos (eps n) (heps_nonneg n)
          heps_le (hw_nonneg n hn) (hw_le n hn) (hw_sq n hn) F
          (fun f hf => (hF f hf).1) f0 hF0 prior dd (T.1 dd u)
          (T.2.2 dd u) S hS
    · rw [if_neg hdd]
      exact hG_le_one (T.1 dd u)
  have hpull : ∫⁻ dd in A, R dd ∂μ =
      C * ∫⁻ dd in A,
        posteriorRatio (Nmax dd) (Dmin dd) ∂μ := by
    dsimp only [R]
    calc
      ∫⁻ dd in A, C * posteriorRatio (Nmax dd) (Dmin dd) ∂μ
          = ∫⁻ dd, A.indicator
              (fun dd => C * posteriorRatio (Nmax dd) (Dmin dd)) dd ∂μ :=
            (MeasureTheory.lintegral_indicator hA _).symm
      _ = ∫⁻ dd, C * A.indicator
              (fun dd => posteriorRatio (Nmax dd) (Dmin dd)) dd ∂μ := by
            apply MeasureTheory.lintegral_congr
            intro dd
            by_cases hdd : dd ∈ A <;> simp [Set.indicator, hdd]
      _ = C * ∫⁻ dd, A.indicator
              (fun dd => posteriorRatio (Nmax dd) (Dmin dd)) dd ∂μ := by
            rw [MeasureTheory.lintegral_const_mul' C _ ENNReal.ofReal_ne_top]
      _ = C * ∫⁻ dd in A,
              posteriorRatio (Nmax dd) (Dmin dd) ∂μ := by
            rw [MeasureTheory.lintegral_indicator hA]
  have hAint : ∫⁻ dd in A, (if dd ∈ A then R dd else 1) ∂μ =
      ∫⁻ dd in A, R dd ∂μ := by
    apply MeasureTheory.setLIntegral_congr_fun hA
    intro dd hdd
    simp [hdd]
  have hAcomp : ∫⁻ dd in Aᶜ, (if dd ∈ A then R dd else 1) ∂μ =
      ∫⁻ dd in Aᶜ, (1 : ℝ≥0∞) ∂μ := by
    apply MeasureTheory.setLIntegral_congr_fun hA.compl
    intro dd hdd
    have hnot : dd ∉ A := hdd
    simp [hnot]
  have hmain :
      ∫⁻ data, G data ∂ contaminatedLaw μ nu T.1 ≤
        C * ∫⁻ data in A,
              posteriorRatio (Nmax data) (Dmin data) ∂μ + μ Aᶜ := by
    calc
      ∫⁻ data, G data ∂ contaminatedLaw μ nu T.1
          ≤ ∫⁻ p : SampleSpace d n × ΩU, G (T.1 p.1 p.2) ∂ μ.prod nu :=
            MeasureTheory.lintegral_map_le G
              (fun p : SampleSpace d n × ΩU => T.1 p.1 p.2)
      _ ≤ ∫⁻ p : SampleSpace d n × ΩU,
              (if p.1 ∈ A then R p.1 else 1) ∂ μ.prod nu := by
            apply MeasureTheory.lintegral_mono
            intro p
            exact hpoint p.1 p.2
      _ ≤ ∫⁻ dd, ∫⁻ u : ΩU,
              (if (dd, u).1 ∈ A then R (dd, u).1 else 1) ∂nu ∂μ :=
            MeasureTheory.lintegral_prod_le _
      _ = ∫⁻ dd, (if dd ∈ A then R dd else 1) ∂μ := by
            apply MeasureTheory.lintegral_congr
            intro dd
            have hconst : (fun u : ΩU =>
                if (dd, u).1 ∈ A then R (dd, u).1 else 1) =
                fun _ => (if dd ∈ A then R dd else 1) := rfl
            rw [hconst, MeasureTheory.lintegral_const]
            simp
      _ = (∫⁻ dd in A, R dd ∂μ) + μ Aᶜ := by
            rw [← MeasureTheory.lintegral_add_compl
              (fun dd => if dd ∈ A then R dd else 1) hA]
            rw [hAint, hAcomp, MeasureTheory.setLIntegral_one]
      _ = C * ∫⁻ dd in A,
              posteriorRatio (Nmax dd) (Dmin dd) ∂μ + μ Aᶜ := by
            rw [hpull]
  simpa only [G, C, Nmax, Dmin, μ] using hmain
  /- @proof-region region.root.6a25b9408329 end -/

end

end Statlib.Imported
-- Main formalization revision f7f16f0fd9ffb4ba4c12e90f

-- Main formalization revision f7f16f0fd9ffb4ba4c12e90fc19ff531ee0f78d6ac10a336cf4b958af5f10a3a

