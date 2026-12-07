import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Vocabulary
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_568977205_9904abdd_4f06005a

namespace PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib
open _root_.Statlib.Nonparametric.Vocabulary

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib
open _root_.Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_4221259829_ccea972b : ∃ K1 K2 K3 : ℝ,
    0 < K1 ∧ 0 < K2 ∧ 0 < K3 ∧
      ∀ {𝒳 : Type*} [MeasurableSpace 𝒳],
      ∀ (Px : Measure 𝒳), IsProbabilityMeasure Px →
      ∀ {Ωp : Type*} [MeasurableSpace Ωp],
      ∀ (μ : Measure Ωp), IsProbabilityMeasure μ →
      ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m →
      ∀ (X : Ωp → Fin n → Fin m → 𝒳) (ε : Ωp → Fin n → Fin m → ℝ)
        (f0 : 𝒳 → ℝ) (𝓕 : FunctionClass 𝒳) (b1 b3 rstar : ℝ) (φ : ℝ → ℝ),

        Measurable f0 →
        (∀ (i : Fin n) (j : Fin m), Measurable (fun ω => X ω i j)) →
        (∀ (i : Fin n) (j : Fin m), Measurable (fun ω => ε ω i j)) →

        IsMeasurableClass 𝓕 →

        SupNormBoundAssumption 𝓕 f0 b1 →
        0 ≤ b3 → 0 < rstar → IsSubRootFrom φ rstar → φ rstar ≤ rstar →

        iIndepFun (fun (p : Fin n × Fin m) => fun ω =>
            (X ω p.1 p.2, ε ω p.1 p.2)) μ →

        (∀ p : Fin n × Fin m, μ.map (fun ω => X ω p.1 p.2) = Px) →

        (∀ p : Fin n × Fin m,
          IndepFun (fun ω => ε ω p.1 p.2) (fun ω => X ω p.1 p.2) μ) →

        (∀ ρ : ℝ, rstar ≤ ρ → ∀ G' : Finset (𝒳 → ℝ),
          (∀ f ∈ G', f ∈ 𝓕) →
          (∀ f ∈ G', integratedSquaredError Px f f0 ≤ b1 ^ 2 * ρ) →
          ∫ ω, finiteSubclassRademacherSup f0 (X ω) G' ∂μ ≤ b1 * φ ρ) →

        (∀ p : Fin n × Fin m,
          (0 < b3 → Integrable (fun ω => Real.exp (|ε ω p.1 p.2| / b3)) μ ∧
            ∫ ω, Real.exp (|ε ω p.1 p.2| / b3) ∂μ ≤ 2) ∧
          (b3 = 0 → ∀ᵐ ω ∂μ, ε ω p.1 p.2 = 0)) →

        (∀ f ∈ 𝓕, ∀ p : Fin n × Fin m,
          ∫ ω, (f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) ^ 2 ∂μ
            = integratedSquaredError Px f f0) →

        HasCountablePointwiseDenseSubclass 𝓕 →

        ∀ (betaE r t : ℝ), 0 ≤ betaE → b1 ^ 2 * rstar ≤ r → 0 ≤ t →
          1 - Real.exp (-t) ≤
            μ.real {ω | ∀ (G : Finset (𝒳 → ℝ)), (∀ f ∈ G, f ∈ 𝓕) →
              ∀ f ∈ G,
              |noiseErrorCorrelationStatistic μ betaE ε X (fun _ => f) f0 ω /
                (integratedSquaredError Px f f0 + r)| ≤
              K1 * betaE * b1 * φ (r / b1 ^ 2) / r +
                K2 * Real.sqrt (b3 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r)) +
                K3 * betaE * b1 * t / ((n : ℝ) * (m : ℝ) * r)} := by
  /- @proof-region region.target-node.session.bafc0e8ff6a0f394 begin -/
  obtain ⟨K1, K2, K3, hK1, hK2, hK3, hmain⟩ := statopia_math_node_568977205_9904abdd
  refine ⟨K1, K2, K3, hK1, hK2, hK3, ?_⟩
  intro 𝒳 h𝒳 Px hPx Ωp hΩ μ hμ n m hn hm X ε f0 𝓕 b1 b3 rstar φ hf0 hXm hεm hcls hsup hb3 hrstar hsub hφr hInd hlaw hind hrad hexp hsq hDense betaE r t hbeta hr ht
  classical
  unfold IsMeasurableClass at hcls
  have hmeasF : ∀ f ∈ 𝓕, Measurable f := hcls
  set B : ℝ := K1 * betaE * b1 * φ (r / b1 ^ 2) / r +
      K2 * Real.sqrt (b3 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r)) +
      K3 * betaE * b1 * t / ((n : ℝ) * (m : ℝ) * r) with hBdef
  have hG : ∀ (G : Finset (𝒳 → ℝ)), (∀ f ∈ G, f ∈ 𝓕) →
      1 - Real.exp (-t) ≤
        μ.real {ω | ∀ f ∈ G,
          |noiseErrorCorrelationStatistic μ betaE ε X (fun _ => f) f0 ω /
              (integratedSquaredError Px f f0 + r)| ≤ B} := by
    intro G hGmem
    have hGmeas : ∀ f ∈ G, Measurable f := fun f hf => hmeasF f (hGmem f hf)
    exact hmain Px hPx μ hμ n m hn hm X ε f0 𝓕 b1 b3 rstar φ hf0 hXm hεm hsup hb3 hrstar
      hsub hφr hInd hlaw hind hrad hexp hsq G hGmem hGmeas betaE r t hbeta hr ht
  have hST : {ω : Ωp | ∀ (G : Finset (𝒳 → ℝ)), (∀ f ∈ G, f ∈ 𝓕) → ∀ f ∈ G,
        |noiseErrorCorrelationStatistic μ betaE ε X (fun _ => f) f0 ω /
          (integratedSquaredError Px f f0 + r)| ≤ B}
      = {ω : Ωp | ∀ f ∈ 𝓕,
        |noiseErrorCorrelationStatistic μ betaE ε X (fun _ => f) f0 ω /
          (integratedSquaredError Px f f0 + r)| ≤ B} := by
    ext ω
    constructor
    · intro h f hf
      exact h {f} (by intro g hg; rw [Finset.mem_singleton] at hg; rw [hg]; exact hf) f
        (Finset.mem_singleton_self f)
    · intro h G hGmem f hf
      exact h f (hGmem f hf)
  have htrunc : Measurable (fun y : ℝ => truncateNoise betaE y) := by
    have hfun : (fun y : ℝ => truncateNoise betaE y)
        = fun y : ℝ => max (-betaE) (min y betaE) := by
      funext y
      unfold truncateNoise
      by_cases h : |y| ≤ betaE
      · rw [if_pos h, if_neg (not_lt.mpr h), mul_one, mul_zero, add_zero,
          min_eq_left (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]
      · have hb : betaE < |y| := lt_of_not_ge h
        rw [if_neg h, if_pos (lt_of_not_ge h), mul_zero, zero_add, mul_one]
        rcases lt_trichotomy y 0 with hy | hy | hy
        · have hyb : y < -betaE := by
            have h' : |y| = -y := abs_of_neg hy
            linarith
          rw [Real.sign_of_neg hy, neg_one_mul, min_eq_left (by linarith),
            max_eq_left (le_of_lt hyb)]
        · rw [hy] at hb
          simp at hb
          linarith
        · have hyb : betaE < y := by
            have h' : |y| = y := abs_of_pos hy
            linarith
          rw [Real.sign_of_pos hy, one_mul, min_eq_right (le_of_lt hyb),
            max_eq_right (by linarith)]
    rw [hfun]
    have hc : Continuous (fun y : ℝ => max (-betaE) (min y betaE)) :=
      (continuous_const : Continuous fun _ : ℝ => (-betaE)).max
        ((continuous_id : Continuous fun y : ℝ => y).min
          (continuous_const : Continuous fun _ : ℝ => betaE))
    exact hc.measurable
  have hstat_meas : ∀ f ∈ 𝓕, Measurable (fun ω : Ωp =>
      noiseErrorCorrelationStatistic μ betaE ε X (fun (_ : Ωp) => f) f0 ω) := by
    intro f hf
    have h1 : ∀ (i : Fin n) (j : Fin m), Measurable (fun ω : Ωp =>
        (truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
          (f (X ω i j) - f0 (X ω i j))) := by
      intro i j
      apply Measurable.mul
      · exact (htrunc.comp (hεm i j)).sub measurable_const
      · exact ((hmeasF f hf).comp (hXm i j)).sub (hf0.comp (hXm i j))
    have h2 : Measurable (fun ω : Ωp => ∑ i : Fin n, ∑ j : Fin m,
        (truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
          (f (X ω i j) - f0 (X ω i j))) := by
      apply Finset.measurable_sum
      intro i _
      apply Finset.measurable_sum
      intro j _
      exact h1 i j
    have h3 : Measurable (fun ω : Ωp => ((n : ℝ) * (m : ℝ))⁻¹ *
        ∑ i : Fin n, ∑ j : Fin m,
          (truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
            (f (X ω i j) - f0 (X ω i j))) := h2.const_mul ((n : ℝ) * (m : ℝ))⁻¹
    simpa only [noiseErrorCorrelationStatistic] using h3
  obtain ⟨𝒢, h𝒢cnt, h𝒢sub, h𝒢approx⟩ := hDense
  have huniv : μ.real (Set.univ : Set Ωp) = 1 := by
    simp [Measure.real]
  by_cases h𝒢ne : 𝒢.Nonempty
  · obtain ⟨e, heq⟩ := h𝒢cnt.exists_eq_range h𝒢ne
    have he_mem : ∀ k : ℕ, e k ∈ 𝒢 := by
      intro k
      rw [heq]
      exact Set.mem_range_self k
    let Gs : ℕ → Finset (𝒳 → ℝ) := fun k => (Finset.range (k + 1)).image e
    have hGs_sub : ∀ (k : ℕ) (f : 𝒳 → ℝ), f ∈ Gs k → f ∈ 𝓕 := by
      intro k f hf
      simp only [Gs, Finset.mem_image, Finset.mem_range] at hf
      obtain ⟨j, -, rfl⟩ := hf
      exact h𝒢sub (he_mem j)
    have hGs_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → ∀ f ∈ Gs i, f ∈ Gs j := by
      intro i j hij f hf
      simp only [Gs, Finset.mem_image, Finset.mem_range] at hf ⊢
      obtain ⟨t, ht, rfl⟩ := hf
      exact ⟨t, by omega, rfl⟩
    let Good : (𝒳 → ℝ) → Set Ωp := fun f => {ω : Ωp |
      |noiseErrorCorrelationStatistic μ betaE ε X (fun (_ : Ωp) => f) f0 ω /
        (integratedSquaredError Px f f0 + r)| ≤ B}
    have hGood : ∀ f ∈ 𝓕, MeasurableSet (Good f) := by
      intro f hf
      exact measurableSet_le (((hstat_meas f hf).div_const _).abs) measurable_const
    let A : ℕ → Set Ωp := fun k => ⋂ f ∈ Gs k, Good f
    have hAmeas : ∀ k, MeasurableSet (A k) := fun k =>
      Finset.measurableSet_biInter (Gs k) (fun f hf => hGood f (hGs_sub k f hf))
    have hAbound : ∀ k, 1 - Real.exp (-t) ≤ μ.real (A k) := by
      intro k
      have hset : {ω : Ωp | ∀ f ∈ Gs k,
          |noiseErrorCorrelationStatistic μ betaE ε X (fun (_ : Ωp) => f) f0 ω /
            (integratedSquaredError Px f f0 + r)| ≤ B} = A k := by
        ext ω
        simp only [A, Good, Set.mem_iInter, Set.mem_setOf_eq]
      rw [← hset]
      exact hG (Gs k) (fun f hf => hGs_sub k f hf)
    have hanti : Antitone A := by
      intro i j hij ω hω
      simp only [A, Set.mem_iInter] at hω ⊢
      intro f hf
      exact hω f (hGs_mono hij f hf)
    have hne : ∀ k, μ (A k) ≠ ⊤ := fun k => measure_ne_top μ (A k)
    have hinter : μ (⋂ k, A k) = ⨅ k, μ (A k) :=
      Antitone.measure_iInter hanti (fun k => (hAmeas k).nullMeasurableSet) ⟨0, hne 0⟩
    have henv : ENNReal.ofReal (1 - Real.exp (-t)) ≤ μ (⋂ k, A k) := by
      rw [hinter]
      refine le_iInf fun k => ?_
      rw [ENNReal.ofReal_le_iff_le_toReal (hne k)]
      simpa only [Measure.real] using hAbound k
    have hcover : ⋂ k, A k ⊆ {ω : Ωp | ∀ f ∈ 𝓕,
        |noiseErrorCorrelationStatistic μ betaE ε X (fun (_ : Ωp) => f) f0 ω /
          (integratedSquaredError Px f f0 + r)| ≤ B} := by
      intro ω hω f hf
      simp only [Set.mem_iInter] at hω
      obtain ⟨g, hgmem, hgconv⟩ := h𝒢approx f hf
      have hrpos : 0 < r := lt_of_lt_of_le (mul_pos (pow_pos hsup.1 2) hrstar) hr
      have hstat_tend : Filter.Tendsto (fun k : ℕ =>
          noiseErrorCorrelationStatistic μ betaE ε X (fun (_ : Ωp) => g k) f0 ω) Filter.atTop
          (nhds (noiseErrorCorrelationStatistic μ betaE ε X (fun (_ : Ωp) => f) f0 ω)) := by
        have hterm : ∀ (i : Fin n) (j : Fin m), Filter.Tendsto (fun k : ℕ =>
            (truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
              (g k (X ω i j) - f0 (X ω i j))) Filter.atTop
            (nhds ((truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
              (f (X ω i j) - f0 (X ω i j)))) := by
          intro i j
          exact tendsto_const_nhds.mul ((hgconv (X ω i j)).sub tendsto_const_nhds)
        have hsum : Filter.Tendsto (fun k : ℕ => ∑ i : Fin n, ∑ j : Fin m,
            (truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
              (g k (X ω i j) - f0 (X ω i j))) Filter.atTop
            (nhds (∑ i : Fin n, ∑ j : Fin m,
              (truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
                (f (X ω i j) - f0 (X ω i j)))) := by
          apply tendsto_finset_sum
          intro i _
          apply tendsto_finset_sum
          intro j _
          exact hterm i j
        have hfin : Filter.Tendsto (fun k : ℕ => ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            (truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
              (g k (X ω i j) - f0 (X ω i j))) Filter.atTop
            (nhds (((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              (truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
                (f (X ω i j) - f0 (X ω i j)))) := hsum.const_mul _
        simpa only [noiseErrorCorrelationStatistic] using hfin
      have hise : Filter.Tendsto (fun k : ℕ => integratedSquaredError Px (g k) f0) Filter.atTop
          (nhds (integratedSquaredError Px f f0)) := by
        let i0 : Fin n := ⟨0, by omega⟩
        let j0 : Fin m := ⟨0, by omega⟩
        have hmeas_k : ∀ k : ℕ, AEStronglyMeasurable (fun ω : Ωp =>
            (g k (X ω i0 j0) - f0 (X ω i0 j0)) ^ 2) μ := by
          intro k
          have hm : Measurable fun ω : Ωp => g k (X ω i0 j0) - f0 (X ω i0 j0) :=
            ((hmeasF (g k) (h𝒢sub (hgmem k))).comp (hXm i0 j0)).sub (hf0.comp (hXm i0 j0))
          have hm2 : Measurable fun ω : Ωp => (g k (X ω i0 j0) - f0 (X ω i0 j0)) ^ 2 := by
            simpa only [pow_two] using hm.mul hm
          exact hm2.aestronglyMeasurable
        have hbound_k : ∀ k : ℕ, ∀ᵐ ω ∂μ,
            ‖(g k (X ω i0 j0) - f0 (X ω i0 j0)) ^ 2‖ ≤ (2 * b1) ^ 2 := by
          refine fun k => Filter.Eventually.of_forall (fun ω => ?_)
          have h1 : |g k (X ω i0 j0)| ≤ b1 := hsup.2.2 (g k) (h𝒢sub (hgmem k)) (X ω i0 j0)
          have h2 : |f0 (X ω i0 j0)| ≤ b1 := hsup.2.1 (X ω i0 j0)
          have h3 : |g k (X ω i0 j0) - f0 (X ω i0 j0)| ≤ 2 * b1 := by
            calc |g k (X ω i0 j0) - f0 (X ω i0 j0)|
                ≤ |g k (X ω i0 j0)| + |f0 (X ω i0 j0)| := abs_sub _ _
              _ ≤ 2 * b1 := by linarith
          have hb1 : 0 < b1 := hsup.1
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_le_sq,
            abs_of_pos (by linarith : (0 : ℝ) < 2 * b1)]
          exact h3
        have hconv_k : ∀ᵐ ω ∂μ, Filter.Tendsto (fun k : ℕ =>
            (g k (X ω i0 j0) - f0 (X ω i0 j0)) ^ 2) Filter.atTop
            (nhds ((f (X ω i0 j0) - f0 (X ω i0 j0)) ^ 2)) := by
          refine Filter.Eventually.of_forall (fun ω => ?_)
          have ht : Filter.Tendsto (fun k : ℕ => g k (X ω i0 j0) - f0 (X ω i0 j0))
              Filter.atTop (nhds (f (X ω i0 j0) - f0 (X ω i0 j0))) :=
            (hgconv (X ω i0 j0)).sub tendsto_const_nhds
          have hsq_t := ht.mul ht
          simpa only [pow_two] using hsq_t
        have hdom : Integrable (fun _ : Ωp => (2 * b1) ^ 2) μ := integrable_const _
        have key : Filter.Tendsto (fun k : ℕ =>
            ∫ ω, (g k (X ω i0 j0) - f0 (X ω i0 j0)) ^ 2 ∂μ) Filter.atTop
            (nhds (∫ ω, (f (X ω i0 j0) - f0 (X ω i0 j0)) ^ 2 ∂μ)) :=
          MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ : Ωp => (2 * b1) ^ 2)
            hmeas_k hdom hbound_k hconv_k
        have hgoal : (fun k : ℕ => integratedSquaredError Px (g k) f0)
            = fun k : ℕ => ∫ ω, (g k (X ω i0 j0) - f0 (X ω i0 j0)) ^ 2 ∂μ := by
          funext k
          exact (hsq (g k) (h𝒢sub (hgmem k)) (i0, j0)).symm
        have hlim : integratedSquaredError Px f f0
            = ∫ ω, (f (X ω i0 j0) - f0 (X ω i0 j0)) ^ 2 ∂μ :=
          (hsq f hf (i0, j0)).symm
        rw [hgoal, hlim]
        exact key
      have hINE : ∀ (h : 𝒳 → ℝ), h ∈ 𝓕 → 0 ≤ integratedSquaredError Px h f0 := by
        intro h hh
        have hp := hsq h hh (⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩ : Fin n × Fin m)
        rw [← hp]
        exact integral_nonneg fun _ => sq_nonneg _
      have hineq : ∀ k : ℕ,
          |noiseErrorCorrelationStatistic μ betaE ε X (fun (_ : Ωp) => g k) f0 ω| ≤
            B * (integratedSquaredError Px (g k) f0 + r) := by
        intro k
        have hex : ∃ m : ℕ, e m = g k := by
          have hgk : g k ∈ 𝒢 := hgmem k
          rwa [heq] at hgk
        obtain ⟨m, hm⟩ := hex
        have hmemG : g k ∈ Gs m := by
          rw [← hm]
          simp only [Gs, Finset.mem_image, Finset.mem_range]
          exact ⟨m, by omega, rfl⟩
        have h3 : ω ∈ A m := hω m
        simp only [A, Set.mem_iInter] at h3
        have h2 : ω ∈ Good (g k) := h3 (g k) hmemG
        have hpos : 0 < integratedSquaredError Px (g k) f0 + r :=
          lt_of_lt_of_le hrpos (le_add_of_nonneg_left (hINE (g k) (h𝒢sub (hgmem k))))
        have h2' : |noiseErrorCorrelationStatistic μ betaE ε X (fun (_ : Ωp) => g k) f0 ω| /
            (integratedSquaredError Px (g k) f0 + r) ≤ B := by
          simpa only [Good, abs_div, abs_of_pos hpos] using h2
        exact (div_le_iff₀ hpos).mp h2'
      have hbound : |noiseErrorCorrelationStatistic μ betaE ε X (fun (_ : Ωp) => f) f0 ω| ≤
          B * (integratedSquaredError Px f f0 + r) := by
        have hlim1 : Filter.Tendsto (fun k : ℕ =>
            |noiseErrorCorrelationStatistic μ betaE ε X (fun (_ : Ωp) => g k) f0 ω|) Filter.atTop
            (nhds |noiseErrorCorrelationStatistic μ betaE ε X (fun (_ : Ωp) => f) f0 ω|) :=
          hstat_tend.abs
        have hlim2 : Filter.Tendsto (fun k : ℕ => B * (integratedSquaredError Px (g k) f0 + r))
            Filter.atTop (nhds (B * (integratedSquaredError Px f f0 + r))) := by
          have hc : Filter.Tendsto (fun _ : ℕ => B * r) Filter.atTop (nhds (B * r)) :=
            tendsto_const_nhds
          have h := (hise.const_mul B).add hc
          simpa only [mul_add] using h
        exact le_of_tendsto_of_tendsto hlim1 hlim2 (Filter.Eventually.of_forall hineq)
      have hpos2 : 0 < integratedSquaredError Px f f0 + r :=
        lt_of_lt_of_le hrpos (le_add_of_nonneg_left (hINE f hf))
      rw [abs_div, abs_of_pos hpos2, div_le_iff₀ hpos2]
      exact hbound
    have hnonneg : 0 ≤ 1 - Real.exp (-t) := by
      have hone : Real.exp (-t) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith)
      linarith
    have hfinal : 1 - Real.exp (-t) ≤ μ.real {ω : Ωp | ∀ f ∈ 𝓕,
        |noiseErrorCorrelationStatistic μ betaE ε X (fun (_ : Ωp) => f) f0 ω /
          (integratedSquaredError Px f f0 + r)| ≤ B} := by
      rw [show (1 : ℝ) - Real.exp (-t) = (ENNReal.ofReal (1 - Real.exp (-t))).toReal from by
        rw [ENNReal.toReal_ofReal hnonneg]]
      refine le_trans (ENNReal.toReal_mono (measure_ne_top μ (⋂ k, A k)) henv) ?_
      exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hcover)
    rw [hST]
    exact hfinal
  · have h𝓕 : 𝓕 = ∅ := by
      ext f
      constructor
      · intro hf
        obtain ⟨g, hgmem, -⟩ := h𝒢approx f hf
        exact h𝒢ne ⟨g 0, hgmem 0⟩
      · intro hf
        simp at hf
    have htarget : {ω : Ωp | ∀ (G : Finset (𝒳 → ℝ)), (∀ f ∈ G, f ∈ 𝓕) →
        ∀ f ∈ G, |noiseErrorCorrelationStatistic μ betaE ε X (fun (_ : Ωp) => f) f0 ω /
          (integratedSquaredError Px f f0 + r)| ≤ B} = Set.univ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      intro G hGmem f hf
      exact absurd (hGmem f hf) (by simp [h𝓕])
    rw [htarget, huniv]
    linarith [Real.exp_pos (-t)]
  /- @proof-region region.target-node.session.bafc0e8ff6a0f394 end -/

end
end Statlib.Imported

