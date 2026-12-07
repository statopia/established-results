import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Vocabulary
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_1418987098_4c6d064c_cf533aad
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_143161106_e82222d5_49199125
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_1493640170_60b3e6e2_745680dd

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
theorem statopia_math_node_1171935665_b7696a4f : ∃ C : ℝ, 0 < C ∧
      ∀ (𝒳 : Type*) [MeasurableSpace 𝒳] (Px : Measure 𝒳), IsProbabilityMeasure Px →
        ∀ (Ωp : Type*) [MeasurableSpace Ωp] (μ : Measure Ωp), IsProbabilityMeasure μ →
          ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m →
            ∀ (X : Ωp → Fin n → Fin m → 𝒳) (ε : Ωp → Fin n → Fin m → ℝ)
              (f0 : 𝒳 → ℝ) (𝓕 : FunctionClass 𝒳) (b1 b3 rstar : ℝ) (φ : ℝ → ℝ),
              Measurable f0 →
              (∀ (i : Fin n) (j : Fin m), Measurable (fun ω => X ω i j)) →
              (∀ (i : Fin n) (j : Fin m), Measurable (fun ω => ε ω i j)) →
              SupNormBoundAssumption 𝓕 f0 b1 →
              0 ≤ b3 →
              0 < rstar →
              IsSubRootFrom φ rstar →
              φ rstar ≤ rstar →
              iIndepFun (fun p : Fin n × Fin m => fun ω =>
                (X ω p.1 p.2, ε ω p.1 p.2)) μ →
              (∀ p : Fin n × Fin m, μ.map (fun ω => X ω p.1 p.2) = Px) →
              (∀ p : Fin n × Fin m,
                IndepFun (fun ω => ε ω p.1 p.2) (fun ω => X ω p.1 p.2) μ) →
              (∀ ρ : ℝ, rstar ≤ ρ → ∀ G' : Finset (𝒳 → ℝ), (∀ f ∈ G', f ∈ 𝓕) →
                (∀ f ∈ G', integratedSquaredError Px f f0 ≤ b1 ^ 2 * ρ) →
                ∫ ω, finiteSubclassRademacherSup f0 (X ω) G' ∂μ ≤ b1 * φ ρ) →
              (∀ p : Fin n × Fin m,
                (0 < b3 →
                    Integrable (fun ω => Real.exp (|ε ω p.1 p.2| / b3)) μ ∧
                      ∫ ω, Real.exp (|ε ω p.1 p.2| / b3) ∂μ ≤ 2) ∧
                  (b3 = 0 → ∀ᵐ ω ∂μ, ε ω p.1 p.2 = 0)) →
              (∀ f ∈ 𝓕, ∀ p : Fin n × Fin m,
                ∫ ω, (f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) ^ 2 ∂μ =
                  integratedSquaredError Px f f0) →
              ∀ (G : Finset (𝒳 → ℝ)) (hG : G.Nonempty),
                (∀ f ∈ G, f ∈ 𝓕) →
                (∀ f ∈ G, Measurable f) →
                ∀ (betaE r : ℝ), 0 ≤ betaE → b1 ^ 2 * rstar ≤ r →
                  ∫ ω, G.sup' hG (fun f =>
                      |noiseErrorCorrelationStatistic μ betaE ε X (fun _ => f) f0 ω /
                        (integratedSquaredError Px f f0 + r)|) ∂μ ≤
                    C * betaE * b1 * φ (r / b1 ^ 2) / r := by
  /- @proof-region region.target-node.session.d213f24f7429974d begin -/
  refine ⟨40, by norm_num, ?_⟩
  intro 𝒳 _ Px hPx Ωp _ μ hμ n m hn hm X ε f0 𝓕 b1 b3 rstar φ
    hf0 hXmeas hεmeas hSup hb3 hrstar hsub hφr hiind hmap hindep hA6 hA7 hA8
    G hG hGsub hGmeas betaE r hbeta hr
  obtain ⟨hb1, hf0bd, hFbd⟩ := hSup
  have hb1sq : 0 < b1 ^ 2 := pow_pos hb1 2
  have hrpos : 0 < r := lt_of_lt_of_le (mul_pos hb1sq hrstar) hr
  have hratio : rstar ≤ r / b1 ^ 2 := by
    rw [le_div_iff₀ hb1sq]
    calc rstar * b1 ^ 2 = b1 ^ 2 * rstar := by ring
      _ ≤ r := hr
  have hFb : ∀ f ∈ G, ∀ x, |f x| ≤ b1 := fun f hf => hFbd f (hGsub f hf)
  have hf0b : ∀ x, |f0 x| ≤ b1 := hf0bd
  have hCnn : ∀ f : 𝒳 → ℝ, 0 ≤ integratedSquaredError Px f f0 := by
    intro f
    simp only [integratedSquaredError]
    exact integral_nonneg (fun x => sq_nonneg _)
  have hDpos : ∀ f ∈ G, 0 < integratedSquaredError Px f f0 + r := by
    intro f _
    have := hCnn f
    linarith
  have hsqrtpos : 0 < Real.sqrt (r / b1 ^ 2) := Real.sqrt_pos.2 (lt_of_lt_of_le hrstar hratio)
  have hφnn : 0 ≤ φ (r / b1 ^ 2) := by
    have h := hsub.1 (r / b1 ^ 2) hratio
    rw [div_eq_mul_inv, mul_comm] at h
    exact nonneg_of_mul_nonneg_right h (inv_pos.2 hsqrtpos)
  haveI hJfin : Fintype {f : 𝒳 → ℝ // f ∈ G} := (G.finite_toSet).fintype
  haveI hJne : Nonempty {f : 𝒳 → ℝ // f ∈ G} := ⟨⟨hG.choose, hG.choose_spec⟩⟩
  have hKnn : 0 ≤ ((n : ℝ) * (m : ℝ))⁻¹ * (2 * b1) / r := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h1 : (0 : ℝ) < ((n : ℝ) * (m : ℝ))⁻¹ :=
      inv_pos.2 (mul_pos (by linarith) (by linarith))
    have h2 : (0 : ℝ) < 2 * b1 := by linarith
    exact le_of_lt (div_pos (mul_pos h1 h2) hrpos)
  have hsup_eq : ∀ H : (𝒳 → ℝ) → ℝ,
      Finset.univ.sup' (Finset.univ_nonempty (α := {f : 𝒳 → ℝ // f ∈ G}))
        (fun j : {f : 𝒳 → ℝ // f ∈ G} => H j.1) = G.sup' hG H := by
    intro H
    refine le_antisymm ?_ ?_
    · apply Finset.sup'_le
      intro j _
      exact Finset.le_sup' (f := H) j.2
    · apply Finset.sup'_le
      intro f hf
      exact Finset.le_sup' (f := fun j : {f : 𝒳 → ℝ // f ∈ G} => H j.1)
        (Finset.mem_univ ⟨f, hf⟩)
  have hterm : ∀ (ω : Ωp) (j : {f : 𝒳 → ℝ // f ∈ G}),
      noiseErrorCorrelationStatistic μ betaE ε X (fun _ => j.1) f0 ω /
          (integratedSquaredError Px j.1 f0 + r)
        = ∑ p : Fin n × Fin m,
            (truncateNoise betaE (ε ω p.1 p.2) - truncatedNoiseExpectation μ betaE ε p.1 p.2) *
            (((n : ℝ) * (m : ℝ))⁻¹ * ((j.1 (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
              (integratedSquaredError Px j.1 f0 + r))) := by
    intro ω j
    have hpt : ∀ p : Fin n × Fin m,
        (truncateNoise betaE (ε ω p.1 p.2) - truncatedNoiseExpectation μ betaE ε p.1 p.2) *
          (((n : ℝ) * (m : ℝ))⁻¹ * ((j.1 (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
            (integratedSquaredError Px j.1 f0 + r)))
          = ((n : ℝ) * (m : ℝ))⁻¹ *
              (((truncateNoise betaE (ε ω p.1 p.2) - truncatedNoiseExpectation μ betaE ε p.1 p.2) *
                (j.1 (X ω p.1 p.2) - f0 (X ω p.1 p.2))) /
                  (integratedSquaredError Px j.1 f0 + r)) := by
      intro p
      ring
    have hsum : (∑ p : Fin n × Fin m,
        (truncateNoise betaE (ε ω p.1 p.2) - truncatedNoiseExpectation μ betaE ε p.1 p.2) *
          (j.1 (X ω p.1 p.2) - f0 (X ω p.1 p.2)))
        = ∑ i : Fin n, ∑ j' : Fin m,
            (truncateNoise betaE (ε ω i j') - truncatedNoiseExpectation μ betaE ε i j') *
              (j.1 (X ω i j') - f0 (X ω i j')) := by
      rw [← Finset.univ_product_univ, Finset.sum_product]
    rw [Finset.sum_congr rfl (fun p _ => hpt p), ← Finset.mul_sum, ← Finset.sum_div, hsum,
      noiseErrorCorrelationStatistic]
    rw [div_eq_mul_inv]
    ring
  have hm1 : ∫ (ω : Ωp), G.sup' hG (fun f =>
        |noiseErrorCorrelationStatistic μ betaE ε X (fun _ => f) f0 ω /
          (integratedSquaredError Px f f0 + r)|) ∂μ
      = ∫ (ω : Ωp), Finset.univ.sup' (Finset.univ_nonempty (α := {f : 𝒳 → ℝ // f ∈ G}))
          (fun j : {f : 𝒳 → ℝ // f ∈ G} => |∑ p : Fin n × Fin m,
            (truncateNoise betaE (ε ω p.1 p.2) - truncatedNoiseExpectation μ betaE ε p.1 p.2) *
            (((n : ℝ) * (m : ℝ))⁻¹ * ((j.1 (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
              (integratedSquaredError Px j.1 f0 + r)))|) ∂μ := by
    congr 1
    funext ω
    have hfun : (fun j : {f : 𝒳 → ℝ // f ∈ G} =>
          |noiseErrorCorrelationStatistic μ betaE ε X (fun _ => j.1) f0 ω /
            (integratedSquaredError Px j.1 f0 + r)|)
        = (fun j : {f : 𝒳 → ℝ // f ∈ G} => |∑ p : Fin n × Fin m,
            (truncateNoise betaE (ε ω p.1 p.2) - truncatedNoiseExpectation μ betaE ε p.1 p.2) *
            (((n : ℝ) * (m : ℝ))⁻¹ * ((j.1 (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
              (integratedSquaredError Px j.1 f0 + r)))|) := by
      funext j
      rw [hterm ω j]
    rw [← hsup_eq (fun f => |noiseErrorCorrelationStatistic μ betaE ε X (fun _ => f) f0 ω /
          (integratedSquaredError Px f f0 + r)|), hfun]
  have hm2 : ∫ (ω : Ωp), ((Fintype.card (Fin n × Fin m → Bool) : ℝ)⁻¹ *
        ∑ σ : Fin n × Fin m → Bool, Finset.univ.sup'
          (Finset.univ_nonempty (α := {f : 𝒳 → ℝ // f ∈ G}))
          (fun j : {f : 𝒳 → ℝ // f ∈ G} => |∑ p : Fin n × Fin m,
            repeatedMeasuresRademacherSign (σ p) *
            (((n : ℝ) * (m : ℝ))⁻¹ * ((j.1 (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
              (integratedSquaredError Px j.1 f0 + r)))|)) ∂μ
      = ∫ (ω : Ωp), ((Fintype.card (Fin n × Fin m → Bool) : ℝ)⁻¹ *
        ∑ σ : Fin n × Fin m → Bool, G.sup' hG (fun f => |∑ p : Fin n × Fin m,
            repeatedMeasuresRademacherSign (σ p) *
            (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
              (integratedSquaredError Px f f0 + r)))|)) ∂μ := by
    congr 1
    funext ω
    congr 1
    refine Finset.sum_congr rfl ?_
    intro σ _
    exact hsup_eq (fun f => |∑ p : Fin n × Fin m,
      repeatedMeasuresRademacherSign (σ p) *
      (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
        (integratedSquaredError Px f f0 + r)))|)
  have hsign_meas : Measurable (fun y : ℝ => Real.sign y) := by
    have h : (fun y : ℝ => Real.sign y)
        = fun y => if y < 0 then (-1 : ℝ) else if y = 0 then 0 else 1 := by
      funext y
      rcases lt_trichotomy y 0 with hlt | heq | hgt
      · rw [Real.sign_of_neg hlt, if_pos hlt]
      · subst heq
        rw [Real.sign_zero]
        simp
      · rw [Real.sign_of_pos hgt, if_neg (by linarith), if_neg (by linarith)]
    rw [h]
    have hlt : MeasurableSet {y : ℝ | y < 0} :=
      (isOpen_lt continuous_id continuous_const).measurableSet
    have heq : MeasurableSet {y : ℝ | y = 0} :=
      (isClosed_eq continuous_id continuous_const).measurableSet
    refine Measurable.ite hlt (measurable_const : Measurable fun _ : ℝ => (-1 : ℝ)) ?_
    exact Measurable.ite heq (measurable_const : Measurable fun _ : ℝ => (0 : ℝ))
      (measurable_const : Measurable fun _ : ℝ => (1 : ℝ))
  have htrunc_meas : Measurable (fun y : ℝ => truncateNoise betaE y) := by
    have h2 : Measurable (fun y : ℝ => if |y| ≤ betaE then (1 : ℝ) else 0) := by
      have hs : MeasurableSet {y : ℝ | |y| ≤ betaE} :=
        (isClosed_le continuous_abs continuous_const).measurableSet
      exact Measurable.ite hs (measurable_const : Measurable fun _ : ℝ => (1 : ℝ)) measurable_const
    have h4 : Measurable (fun y : ℝ => if |y| > betaE then (1 : ℝ) else 0) := by
      have hs : MeasurableSet {y : ℝ | betaE < |y|} :=
        (isOpen_lt continuous_const continuous_abs).measurableSet
      exact Measurable.ite hs (measurable_const : Measurable fun _ : ℝ => (1 : ℝ)) measurable_const
    unfold truncateNoise
    exact (measurable_id.mul h2).add ((hsign_meas.mul measurable_const).mul h4)
  have htrunc_le : ∀ y : ℝ, |truncateNoise betaE y| ≤ betaE := by
    intro y
    unfold truncateNoise
    by_cases h : |y| ≤ betaE
    · rw [if_pos h, if_neg (by linarith : ¬ |y| > betaE)]
      ring_nf
      simpa using h
    · have hgt : betaE < |y| := lt_of_not_ge h
      have hy : y ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at hgt
        linarith
      rw [if_neg h, if_pos hgt]
      obtain hs | hs0 | hs1 := Real.sign_apply_eq y
      · rw [hs]
        have hz : y * 0 + (-1 : ℝ) * betaE * 1 = -betaE := by ring
        rw [hz, abs_neg, abs_of_nonneg hbeta]
      · exact absurd (Real.sign_eq_zero_iff.mp hs0) hy
      · rw [hs1]
        have hz : y * 0 + (1 : ℝ) * betaE * 1 = betaE := by ring
        rw [hz, abs_of_nonneg hbeta]
  have htne_le : ∀ (i : Fin n) (j : Fin m),
      |truncatedNoiseExpectation μ betaE ε i j| ≤ betaE := by
    intro i j
    have hFint : Integrable (fun ω => truncateNoise betaE (ε ω i j)) μ := by
      refine Integrable.of_bound ((htrunc_meas.comp (hεmeas i j)).aestronglyMeasurable) betaE ?_
      filter_upwards with ω
      simpa [Real.norm_eq_abs] using htrunc_le (ε ω i j)
    rw [truncatedNoiseExpectation]
    have habsint : Integrable (fun ω => |truncateNoise betaE (ε ω i j)|) μ := hFint.abs
    have hstep : ∫ ω, |truncateNoise betaE (ε ω i j)| ∂μ ≤ betaE := by
      have h1 : ∫ ω, (betaE - |truncateNoise betaE (ε ω i j)|) ∂μ
          = betaE - ∫ ω, |truncateNoise betaE (ε ω i j)| ∂μ := by
        rw [integral_sub (integrable_const betaE) habsint]
        simp
      have hnonneg : ∀ ω : Ωp, 0 ≤ betaE - |truncateNoise betaE (ε ω i j)| := by
        intro ω
        have hle := htrunc_le (ε ω i j)
        linarith
      have h2 : 0 ≤ ∫ ω, (betaE - |truncateNoise betaE (ε ω i j)|) ∂μ :=
        integral_nonneg hnonneg
      linarith
    calc |∫ ω, truncateNoise betaE (ε ω i j) ∂μ|
        ≤ ∫ ω, |truncateNoise betaE (ε ω i j)| ∂μ := abs_integral_le_integral_abs
      _ ≤ betaE := hstep
  have ha0 : ∀ p : Fin n × Fin m, Measurable (fun ω =>
      truncateNoise betaE (ε ω p.1 p.2) - truncatedNoiseExpectation μ betaE ε p.1 p.2) := by
    intro p
    exact (htrunc_meas.comp (hεmeas p.1 p.2)).sub measurable_const
  have ha1 : iIndepFun (fun p : Fin n × Fin m => fun ω =>
      truncateNoise betaE (ε ω p.1 p.2) - truncatedNoiseExpectation μ betaE ε p.1 p.2) μ := by
    have hcomp := hiind.comp
      (fun p : Fin n × Fin m => fun q : 𝒳 × ℝ =>
        truncateNoise betaE q.2 - truncatedNoiseExpectation μ betaE ε p.1 p.2)
      (fun p => (htrunc_meas.comp measurable_snd).sub measurable_const)
    simpa only [Function.comp_apply] using hcomp
  have ha2 : IndepFun (fun ω => fun p : Fin n × Fin m =>
        truncateNoise betaE (ε ω p.1 p.2) - truncatedNoiseExpectation μ betaE ε p.1 p.2)
      (fun ω => fun p : Fin n × Fin m => fun j : {f : 𝒳 → ℝ // f ∈ G} =>
        ((n : ℝ) * (m : ℝ))⁻¹ * ((j.1 (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
          (integratedSquaredError Px j.1 f0 + r))) μ := by
    have hmeasZ : ∀ p : Fin n × Fin m, Measurable (fun ω => fun j : {f : 𝒳 → ℝ // f ∈ G} =>
        ((n : ℝ) * (m : ℝ))⁻¹ * ((j.1 (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
          (integratedSquaredError Px j.1 f0 + r))) := by
      intro p
      exact measurable_pi_iff.mpr (fun j =>
        ((((hGmeas j.1 j.2).comp (hXmeas p.1 p.2)).sub
          (hf0.comp (hXmeas p.1 p.2))).div_const _).const_mul _)
    refine statopia_math_node_143161106_e82222d5 (ι := Fin n × Fin m) (α := ℝ)
      (β := {f : 𝒳 → ℝ // f ∈ G} → ℝ) (Ω := Ωp) μ
      (fun p ω => truncateNoise betaE (ε ω p.1 p.2) -
        truncatedNoiseExpectation μ betaE ε p.1 p.2)
      (fun p ω j => ((n : ℝ) * (m : ℝ))⁻¹ * ((j.1 (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
        (integratedSquaredError Px j.1 f0 + r))) ?_ ?_ ?_
    · intro p
      have hY : Measurable (fun ω : Ωp => truncateNoise betaE (ε ω p.1 p.2) -
          truncatedNoiseExpectation μ betaE ε p.1 p.2) := ha0 p
      have hZ : Measurable (fun ω : Ωp => fun j : {f : 𝒳 → ℝ // f ∈ G} =>
          ((n : ℝ) * (m : ℝ))⁻¹ * ((j.1 (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
            (integratedSquaredError Px j.1 f0 + r))) := hmeasZ p
      have hpair : Measurable (fun ω : Ωp =>
          ((fun ω : Ωp => truncateNoise betaE (ε ω p.1 p.2) -
              truncatedNoiseExpectation μ betaE ε p.1 p.2) ω,
            (fun ω : Ωp => fun j : {f : 𝒳 → ℝ // f ∈ G} =>
              ((n : ℝ) * (m : ℝ))⁻¹ * ((j.1 (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
                (integratedSquaredError Px j.1 f0 + r))) ω)) := hY.prod hZ
      exact hpair.aemeasurable
    · have hcomp := hiind.comp
        (fun p : Fin n × Fin m => fun q : 𝒳 × ℝ =>
          (truncateNoise betaE q.2 - truncatedNoiseExpectation μ betaE ε p.1 p.2,
           fun j : {f : 𝒳 → ℝ // f ∈ G} =>
            ((n : ℝ) * (m : ℝ))⁻¹ * ((j.1 q.1 - f0 q.1) /
              (integratedSquaredError Px j.1 f0 + r))))
        (fun p => ((htrunc_meas.comp measurable_snd).sub measurable_const).prod
          (measurable_pi_iff.mpr (fun j =>
            ((((hGmeas j.1 j.2).comp measurable_fst).sub
              (hf0.comp measurable_fst)).div_const _).const_mul _)))
      simpa only [Function.comp_apply] using hcomp
    · intro p
      refine (hindep p).comp
        (φ := fun e : ℝ =>
          truncateNoise betaE e - truncatedNoiseExpectation μ betaE ε p.1 p.2)
        (ψ := fun x : 𝒳 => fun j : {f : 𝒳 → ℝ // f ∈ G} =>
          ((n : ℝ) * (m : ℝ))⁻¹ * ((j.1 x - f0 x) /
            (integratedSquaredError Px j.1 f0 + r))) ?_ ?_
      · exact htrunc_meas.sub measurable_const
      · exact measurable_pi_iff.mpr (fun j =>
          (((hGmeas j.1 j.2).sub hf0).div_const _).const_mul _)
  have ha3 : ∀ p : Fin n × Fin m,
      ∫ ω, (truncateNoise betaE (ε ω p.1 p.2) -
        truncatedNoiseExpectation μ betaE ε p.1 p.2) ∂μ = 0 := by
    intro p
    have hFint : Integrable (fun ω => truncateNoise betaE (ε ω p.1 p.2)) μ := by
      refine Integrable.of_bound ((htrunc_meas.comp (hεmeas p.1 p.2)).aestronglyMeasurable) betaE ?_
      filter_upwards with ω
      simpa [Real.norm_eq_abs] using htrunc_le (ε ω p.1 p.2)
    rw [truncatedNoiseExpectation,
      integral_sub hFint (integrable_const (∫ ω, truncateNoise betaE (ε ω p.1 p.2) ∂μ))]
    have hc : (∫ _ : Ωp, (∫ ω, truncateNoise betaE (ε ω p.1 p.2) ∂μ) ∂μ)
        = ∫ ω, truncateNoise betaE (ε ω p.1 p.2) ∂μ := by simp
    rw [hc, sub_self]
  have ha4 : ∀ p : Fin n × Fin m, ∀ ω,
      |truncateNoise betaE (ε ω p.1 p.2) -
        truncatedNoiseExpectation μ betaE ε p.1 p.2| ≤ 2 * betaE := by
    intro p ω
    have h1 := htrunc_le (ε ω p.1 p.2)
    have h2 := htne_le p.1 p.2
    have h3 := abs_sub (truncateNoise betaE (ε ω p.1 p.2))
      (truncatedNoiseExpectation μ betaE ε p.1 p.2)
    linarith
  have ha5 : ∀ (p : Fin n × Fin m) (j : {f : 𝒳 → ℝ // f ∈ G}), Measurable (fun ω =>
      ((n : ℝ) * (m : ℝ))⁻¹ * ((j.1 (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
        (integratedSquaredError Px j.1 f0 + r))) := by
    intro p j
    have hXj : Measurable (fun ω => j.1 (X ω p.1 p.2)) :=
      Measurable.comp (hGmeas j.1 j.2) (hXmeas p.1 p.2)
    have hf0X : Measurable (fun ω => f0 (X ω p.1 p.2)) := hf0.comp (hXmeas p.1 p.2)
    have h1 : Measurable (fun ω => j.1 (X ω p.1 p.2) - f0 (X ω p.1 p.2)) := hXj.sub hf0X
    have h2 : Measurable (fun ω => (j.1 (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
        (integratedSquaredError Px j.1 f0 + r)) := h1.div_const _
    exact h2.const_mul _
  have ha6 : ∀ (p : Fin n × Fin m) (j : {f : 𝒳 → ℝ // f ∈ G}), ∀ ω,
      |((n : ℝ) * (m : ℝ))⁻¹ * ((j.1 (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
        (integratedSquaredError Px j.1 f0 + r))| ≤ ((n : ℝ) * (m : ℝ))⁻¹ * (2 * b1) / r := by
    intro p j ω
    have hD : 0 < integratedSquaredError Px j.1 f0 + r := hDpos j.1 j.2
    have hN : (0 : ℝ) ≤ ((n : ℝ) * (m : ℝ))⁻¹ := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      exact le_of_lt (inv_pos.2 (mul_pos (by linarith) (by linarith)))
    have hh : |j.1 (X ω p.1 p.2) - f0 (X ω p.1 p.2)| ≤ 2 * b1 := by
      have h1 := hFb j.1 j.2 (X ω p.1 p.2)
      have h2 := hf0b (X ω p.1 p.2)
      have h3 := abs_sub (j.1 (X ω p.1 p.2)) (f0 (X ω p.1 p.2))
      linarith
    have hratio : |j.1 (X ω p.1 p.2) - f0 (X ω p.1 p.2)| /
        (integratedSquaredError Px j.1 f0 + r) ≤ (2 * b1) / r := by
      have hq : (0 : ℝ) ≤ (2 * b1) / r := div_nonneg (by linarith) (le_of_lt hrpos)
      have hDr : r ≤ integratedSquaredError Px j.1 f0 + r := by linarith [hCnn j.1]
      have hkey : ((2 * b1) / r) * r = 2 * b1 := by
        rw [div_mul_cancel₀]
        linarith
      have hmono : ((2 * b1) / r) * r ≤ ((2 * b1) / r) *
          (integratedSquaredError Px j.1 f0 + r) := mul_le_mul_of_nonneg_left hDr hq
      rw [div_le_iff₀ hD]
      linarith
    calc |((n : ℝ) * (m : ℝ))⁻¹ * ((j.1 (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
          (integratedSquaredError Px j.1 f0 + r))|
        = ((n : ℝ) * (m : ℝ))⁻¹ * (|j.1 (X ω p.1 p.2) - f0 (X ω p.1 p.2)| /
            (integratedSquaredError Px j.1 f0 + r)) := by
          rw [abs_mul, abs_div, abs_of_nonneg hN, abs_of_pos hD]
      _ ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ((2 * b1) / r) :=
          mul_le_mul_of_nonneg_left hratio hN
      _ = ((n : ℝ) * (m : ℝ))⁻¹ * (2 * b1) / r := by ring
  have hsym := statopia_math_node_1418987098_4c6d064c (ι := Fin n × Fin m)
    (J := {f : 𝒳 → ℝ // f ∈ G}) (Ω := Ωp) μ (2 * betaE)
    (((n : ℝ) * (m : ℝ))⁻¹ * (2 * b1) / r) (mul_nonneg (by norm_num) hbeta) hKnn
    (fun ω p => truncateNoise betaE (ε ω p.1 p.2) - truncatedNoiseExpectation μ betaE ε p.1 p.2)
    (fun ω p j => ((n : ℝ) * (m : ℝ))⁻¹ * ((j.1 (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
      (integratedSquaredError Px j.1 f0 + r))) ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have hL : ∀ ρ : ℝ, rstar ≤ ρ → ∀ G' : Finset (𝒳 → ℝ), (∀ f ∈ G', f ∈ G) →
      (∀ f ∈ G', integratedSquaredError Px f f0 ≤ b1 ^ 2 * ρ) →
      ∫ ω, finiteSubclassRademacherSup f0 (X ω) G' ∂μ ≤ b1 * φ ρ := by
    intro ρ hρ G' hsub hC
    exact hA6 ρ hρ G' (fun f hf => hGsub f (hsub f hf)) hC
  have hloc := statopia_math_node_1493640170_60b3e6e2 (𝒳 := 𝒳) (Ωp := Ωp)
    Px hPx μ hμ n m hn hm X f0 b1 rstar r φ G hG hf0 hXmeas hGmeas hf0b hFb
    hb1 hrstar hsub hr hL
  calc ∫ (ω : Ωp), G.sup' hG (fun f =>
        |noiseErrorCorrelationStatistic μ betaE ε X (fun _ => f) f0 ω /
          (integratedSquaredError Px f f0 + r)|) ∂μ
      = ∫ (ω : Ωp), Finset.univ.sup' (Finset.univ_nonempty (α := {f : 𝒳 → ℝ // f ∈ G}))
          (fun j : {f : 𝒳 → ℝ // f ∈ G} => |∑ p : Fin n × Fin m,
            (truncateNoise betaE (ε ω p.1 p.2) - truncatedNoiseExpectation μ betaE ε p.1 p.2) *
            (((n : ℝ) * (m : ℝ))⁻¹ * ((j.1 (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
              (integratedSquaredError Px j.1 f0 + r)))|) ∂μ := hm1
    _ ≤ 4 * (2 * betaE) * ∫ (ω : Ωp), ((Fintype.card (Fin n × Fin m → Bool) : ℝ)⁻¹ *
        ∑ σ : Fin n × Fin m → Bool, Finset.univ.sup'
          (Finset.univ_nonempty (α := {f : 𝒳 → ℝ // f ∈ G}))
          (fun j : {f : 𝒳 → ℝ // f ∈ G} => |∑ p : Fin n × Fin m,
            repeatedMeasuresRademacherSign (σ p) *
            (((n : ℝ) * (m : ℝ))⁻¹ * ((j.1 (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
              (integratedSquaredError Px j.1 f0 + r)))|)) ∂μ := hsym
    _ = 4 * (2 * betaE) * ∫ (ω : Ωp), ((Fintype.card (Fin n × Fin m → Bool) : ℝ)⁻¹ *
        ∑ σ : Fin n × Fin m → Bool, G.sup' hG (fun f => |∑ p : Fin n × Fin m,
            repeatedMeasuresRademacherSign (σ p) *
            (((n : ℝ) * (m : ℝ))⁻¹ * ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) /
              (integratedSquaredError Px f f0 + r)))|)) ∂μ := by rw [hm2]
    _ ≤ 4 * (2 * betaE) * (5 * b1 * φ (r / b1 ^ 2) / r) :=
        mul_le_mul_of_nonneg_left hloc (by linarith)
    _ = 40 * betaE * b1 * φ (r / b1 ^ 2) / r := by ring
  /- @proof-region region.target-node.session.d213f24f7429974d end -/

end
end Statlib.Imported

