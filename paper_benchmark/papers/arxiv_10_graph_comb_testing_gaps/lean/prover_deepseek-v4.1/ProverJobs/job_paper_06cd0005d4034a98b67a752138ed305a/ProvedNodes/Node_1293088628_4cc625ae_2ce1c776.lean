import Lean
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.Vocabulary
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.Base
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.ProvedNodes.Node_2938126789_ceb39b98_f1f44e57
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.ProvedNodes.Node_3739440067_53adf4cc_bd85dde7
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.ExternalNodes.Node_db4d645b77957b8d955d
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.ExternalNodes.Node_6515c10a3b2a6920f75d
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.ExternalNodes.Node_4e38c0b212aeaf238af1

namespace PaperProofTasks.job_paper_06cd0005d4034a98b67a752138ed305a




run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_06cd0005d4034a98b67a752138ed305a.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option autoImplicit false in
theorem squared_norm_overlap_binomial_bound_4cc625ae : ∀ (m : ℕ) (hm : 2 ≤ m) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ m)
    (μ : ℝ) (hμ : 0 < μ) (D : ℕ) (g : (Edge m → ℝ) → ℝ)
    (hg : IsOrthogonalPolynomialProjection m k μ D g),
    ∫ y : Edge m → ℝ, (g y) ^ 2 ∂(nullMeasure m) ≤
      1 + ∑ d ∈ Finset.Icc 1 D,
        ((2 : ℝ) ^ d * μ ^ (2 * d) / (Nat.factorial d : ℝ)) *
          ((d : ℝ) / Real.log (1 + (2 * (d : ℝ) * (m : ℝ)) / (k : ℝ) ^ 2)) ^ (2 * d) := by
  /- @proof-region region.target-node.session.c67bde913f632fb5 begin -/
  intro m hm k hk1 hk2 μ hμ D g hg
  classical
  let ν : Measure (Set (Edge m)) :=
    (Fintype.card (Equiv.Perm (Fin m)) : ENNReal)⁻¹ •
      ∑ π : Equiv.Perm (Fin m), Measure.dirac (cliqueEdges m k π)
  have hspace : (Set.instMeasurableSpace : MeasurableSpace (Set (Edge m))) = ⊤ := by
    apply MeasurableSpace.ext
    intro s
    constructor
    · intro _
      trivial
    · intro _
      exact (Set.finite_univ.subset (Set.subset_univ s)).countable.measurableSet
  have hν_data :=
    uniform_clique_overlap_moment_bound_ceb39b98 m k D μ hm hk1 hk2 hμ
  rw [← hspace] at hν_data
  have hν_prob : IsProbabilityMeasure ν := hν_data.1
  have hν_bound := hν_data.2
  have hsource : ∀ A : Set (Edge m → ℝ), MeasurableSet A →
      mixtureMeasure m k μ A =
        ∫⁻ S : Set (Edge m),
          Measure.pi (fun e : Edge m => by
            classical
            exact if e ∈ S then gaussianReal μ (1 : NNReal)
              else gaussianReal 0 (1 : NNReal)) A ∂ν := by
    intro A hA
    simp [ν, mixtureMeasure, conditionalMeasure, lintegral_smul_measure,
      lintegral_finset_sum_measure, lintegral_dirac]
  have hrnd : MemLp (Measure.rnDeriv (mixtureMeasure m k μ) (nullMeasure m))
      (2 : ENNReal) (nullMeasure m) := by
    have hcond_univ (π : Equiv.Perm (Fin m)) :
        conditionalMeasure m k μ π Set.univ = 1 := by
      rw [conditionalMeasure]
      classical
      simp
    haveI : IsFiniteMeasure (mixtureMeasure m k μ) := by
      constructor
      rw [mixtureMeasure, Measure.smul_apply, Measure.finset_sum_apply]
      simp [hcond_univ]
      exact lt_of_le_of_lt (ENNReal.inv_mul_le_one _) (by simp)
    have hfin : ∀ᵐ y : Edge m → ℝ ∂(nullMeasure m),
        Measure.rnDeriv (mixtureMeasure m k μ) (nullMeasure m) y < ⊤ :=
      Measure.rnDeriv_lt_top (mixtureMeasure m k μ) (nullMeasure m)
    have hnonneg : ∀ᵐ y : Edge m → ℝ ∂(nullMeasure m),
        0 ≤ likelihoodRatio m k μ y :=
      Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)
    have heLp :
        eLpNorm (fun y => ENNReal.ofReal (likelihoodRatio m k μ y))
            (2 : ENNReal) (nullMeasure m) =
          eLpNorm (likelihoodRatio m k μ) (2 : ENNReal) (nullMeasure m) := by
      simpa [Function.comp] using
        MeasureTheory.eLpNorm_ofReal (likelihoodRatio m k μ) hnonneg
    have hmemof : MemLp (fun y => ENNReal.ofReal (likelihoodRatio m k μ y))
        (2 : ENNReal) (nullMeasure m) := by
      rw [MeasureTheory.MemLp]
      constructor
      · exact ENNReal.continuous_ofReal.comp_aestronglyMeasurable
          hg.2.2.1.aestronglyMeasurable
      · rw [heLp]
        exact hg.2.2.1.eLpNorm_lt_top
    have hae := MeasureTheory.ofReal_toReal_ae_eq
      (μ := nullMeasure m)
      (f := Measure.rnDeriv (mixtureMeasure m k μ) (nullMeasure m)) hfin
    exact (MeasureTheory.memLp_congr_ae hae).mp (by
      simpa [likelihoodRatio] using hmemof)
  have horth : ∀ h : (Edge m → ℝ) → ℝ,
      IsPolynomialDegreeLE m D h →
      MemLp h (2 : ENNReal) (nullMeasure m) →
        ∫ y : Edge m → ℝ,
          ((Measure.rnDeriv (mixtureMeasure m k μ) (nullMeasure m) y).toReal - g y) * h y
            ∂(nullMeasure m) = 0 := by
    intro h hpoly hmem
    simpa [likelihoodRatio] using hg.2.2.2.2 h hpoly hmem
  have heq :=
    ext_proposition_1_low_degree_likelihood_ratio_second_6515c10a m μ D ν hμ
      hν_prob g (mixtureMeasure m k μ) hsource
      ⟨hg.1, hg.2.1, hrnd, horth⟩
  exact heq.trans_le hν_bound
  /- @proof-region region.target-node.session.c67bde913f632fb5 end -/

end Statlib.Imported

