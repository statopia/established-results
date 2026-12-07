import Statlib.Nonparametric.Approximation.Metric
import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Vocabulary
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_1171935665_b7696a4f_7e6c75b3
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ExternalNodes.Node_4e38c0b212aeaf238af1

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
theorem statopia_math_node_568977205_9904abdd : ∃ K1 K2 K3 : ℝ, 0 < K1 ∧ 0 < K2 ∧ 0 < K3 ∧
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
        
        ∀ (G : Finset (𝒳 → ℝ)), (∀ f ∈ G, f ∈ 𝓕) → (∀ f ∈ G, Measurable f) →
        ∀ (betaE r t : ℝ), 0 ≤ betaE → b1 ^ 2 * rstar ≤ r → 0 ≤ t →
          1 - Real.exp (-t) ≤
            μ.real {ω | ∀ f ∈ G,
              |noiseErrorCorrelationStatistic μ betaE ε X (fun _ => f) f0 ω /
                (integratedSquaredError Px f f0 + r)| ≤
              K1 * betaE * b1 * φ (r / b1 ^ 2) / r +
                K2 * Real.sqrt (b3 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r)) +
                K3 * betaE * b1 * t / ((n : ℝ) * (m : ℝ) * r)} := by
  /- @proof-region region.target-node.session.7ae138fd2a3eec59 begin -/
  classical
  obtain ⟨C1, hC1pos, hC1⟩ := statopia_math_node_1171935665_b7696a4f.{u_1, u_2}
  refine ⟨2 * C1 + 1, 6, 141, by positivity, by norm_num, by norm_num, ?_⟩
  intro 𝒳 m𝒳 Px hPx Ωp mΩp μ hμ n m hn hm X ε f0 𝓕 b1 b3 rstar φ
    hf0 hX hε hsup hb3 hrstar hsub hφr hidp hlaw hind hfix hexp hL2 G hG𝓕 hGmeas
    betaE r t hbetaE hr ht
  have hb1 : 0 < b1 := hsup.1
  have hr_pos : 0 < r := lt_of_lt_of_le (mul_pos (pow_pos hb1 2) hrstar) hr
  haveI : IsProbabilityMeasure μ := hμ
  haveI : IsProbabilityMeasure μ := hμ
  let A : (𝒳 → ℝ) → Ωp → ℝ := fun f ω =>
    noiseErrorCorrelationStatistic μ betaE ε X (fun _ => f) f0 ω
      / (integratedSquaredError Px f f0 + r)
  let B : ℝ := (2 * C1 + 1) * betaE * b1 * φ (r / b1 ^ 2) / r
      + 6 * Real.sqrt (b3 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r))
      + 141 * betaE * b1 * t / ((n : ℝ) * (m : ℝ) * r)
  change 1 - Real.exp (-t) ≤ μ.real {ω : Ωp | ∀ f ∈ G, |A f ω| ≤ B}
  have hsign : ∀ y : ℝ, y.sign * betaE
      = if 0 < y then betaE else if y = 0 then 0 else -betaE := by
    intro y
    rcases lt_trichotomy y 0 with h | h | h
    · rw [Real.sign_of_neg h, if_neg (not_lt.mpr h.le), if_neg h.ne]
      ring
    · rw [h, Real.sign_zero, if_neg (lt_irrefl (0 : ℝ)), if_pos rfl]
      ring
    · rw [Real.sign_of_pos h, if_pos h]
      ring
  have htruncId : ∀ y : ℝ, truncateNoise betaE y
      = if |y| ≤ betaE then y
          else if 0 < y then betaE else if y = 0 then 0 else -betaE := by
    intro y
    by_cases h : |y| ≤ betaE
    · have h'' : ¬ betaE < |y| := not_lt.mpr h
      simp only [truncateNoise, if_pos h, if_neg h'', mul_one, mul_zero, add_zero]
    · have h' : betaE < |y| := not_le.mp h
      simp only [truncateNoise, if_neg h, if_pos h', mul_zero, zero_add, mul_one]
      exact hsign y
  have htrunc : Measurable (fun y : ℝ => truncateNoise betaE y) := by
    have heq : (fun y : ℝ => truncateNoise betaE y)
        = fun y : ℝ => if |y| ≤ betaE then y
            else if 0 < y then betaE else if y = 0 then 0 else -betaE := by
      funext y
      exact htruncId y
    rw [heq]
    exact Measurable.ite (measurableSet_le measurable_id.abs measurable_const) measurable_id
      (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        (Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const measurable_const))
  have htrunc_abs : ∀ y : ℝ, |truncateNoise betaE y| ≤ betaE := by
    intro y
    rw [htruncId y]
    by_cases h : |y| ≤ betaE
    · rw [if_pos h]
      exact h
    · rw [if_neg h]
      by_cases h2 : 0 < y
      · rw [if_pos h2]
        exact le_of_eq (abs_of_nonneg hbetaE)
      · rw [if_neg h2]
        by_cases h3 : y = 0
        · rw [if_pos h3]
          simpa using hbetaE
        · rw [if_neg h3, abs_neg]
          exact le_of_eq (abs_of_nonneg hbetaE)
  have htrunc_le : ∀ y : ℝ, |truncateNoise betaE y| ≤ |y| := by
    intro y
    rw [htruncId y]
    by_cases h : |y| ≤ betaE
    · rw [if_pos h]
    · rw [if_neg h]
      by_cases h2 : 0 < y
      · rw [if_pos h2, abs_of_nonneg hbetaE]
        exact le_of_lt (not_le.mp h)
      · rw [if_neg h2]
        by_cases h3 : y = 0
        · rw [if_pos h3]
          simpa using abs_nonneg y
        · rw [if_neg h3, abs_neg, abs_of_nonneg hbetaE]
          exact le_of_lt (not_le.mp h)
  have hone : μ.real (Set.univ : Set Ωp) = 1 := by simp
  have hintg : ∀ (i : Fin n) (j : Fin m),
      Integrable (fun ω => truncateNoise betaE (ε ω i j)) μ := by
    intro i j
    exact Integrable.mono' (integrable_const betaE) (htrunc.comp (hε i j)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun ω => by
        simpa [Real.norm_eq_abs, abs_of_nonneg hbetaE] using htrunc_abs (ε ω i j)))
  have hcent : ∀ (i : Fin n) (j : Fin m),
      |truncatedNoiseExpectation μ betaE ε i j| ≤ betaE := by
    intro i j
    have hmeas : Measurable (fun ω => truncateNoise betaE (ε ω i j)) := htrunc.comp (hε i j)
    have hint : Integrable (fun ω => truncateNoise betaE (ε ω i j)) μ := hintg i j
    have h2 : ∫ ω, |truncateNoise betaE (ε ω i j)| ∂μ ≤ ∫ ω, betaE ∂μ :=
      integral_mono (f := fun ω => |truncateNoise betaE (ε ω i j)|) (g := fun _ => betaE)
        hint.abs (integrable_const betaE) (fun ω => htrunc_abs (ε ω i j))
    have h3 : (∫ ω, betaE ∂μ) = betaE := by
      rw [integral_const, hone, one_smul]
    unfold truncatedNoiseExpectation
    calc |∫ ω, truncateNoise betaE (ε ω i j) ∂μ|
        ≤ ∫ ω, |truncateNoise betaE (ε ω i j)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, betaE ∂μ := h2
      _ = betaE := h3
  have hmeanZ : ∀ (i : Fin n) (j : Fin m),
      ∫ ω, (truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) ∂μ = 0 := by
    intro i j
    have hc : (∫ _ω : Ωp, truncatedNoiseExpectation μ betaE ε i j ∂μ)
        = truncatedNoiseExpectation μ betaE ε i j := by
      rw [integral_const, hone, one_smul]
    rw [integral_sub (hintg i j)
      (integrable_const (truncatedNoiseExpectation μ betaE ε i j)), hc]
    unfold truncatedNoiseExpectation
    ring
  have hWmean : ∀ (f : 𝒳 → ℝ), f ∈ G → ∀ p : Fin n × Fin m,
      ∫ ω, (truncateNoise betaE (ε ω p.1 p.2)
              - truncatedNoiseExpectation μ betaE ε p.1 p.2)
            * (f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) ∂μ = 0 := by
    intro f hf p
    have hfm : Measurable f := hGmeas f hf
    have hcop : IndepFun (fun ω => truncateNoise betaE (ε ω p.1 p.2)
          - truncatedNoiseExpectation μ betaE ε p.1 p.2)
        (fun ω => f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) μ :=
      (hind p).comp (htrunc.sub measurable_const) (hfm.sub hf0)
    have h1 : AEStronglyMeasurable (fun ω => truncateNoise betaE (ε ω p.1 p.2)
        - truncatedNoiseExpectation μ betaE ε p.1 p.2) μ :=
      ((htrunc.comp (hε p.1 p.2)).sub measurable_const).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun ω => f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) μ :=
      ((hfm.comp (hX p.1 p.2)).sub (hf0.comp (hX p.1 p.2))).aestronglyMeasurable
    have h3 := IndepFun.integral_fun_mul_eq_mul_integral hcop h1 h2
    rw [h3, hmeanZ p.1 p.2]
    ring
  have hWindep : ∀ (f : 𝒳 → ℝ), f ∈ G → iIndepFun (fun p : Fin n × Fin m => fun ω =>
      (truncateNoise betaE (ε ω p.1 p.2) - truncatedNoiseExpectation μ betaE ε p.1 p.2)
        * (f (X ω p.1 p.2) - f0 (X ω p.1 p.2))) μ := by
    intro f hf
    have hfm : Measurable f := hGmeas f hf
    refine hidp.comp (fun p (z : 𝒳 × ℝ) =>
      (truncateNoise betaE z.2 - truncatedNoiseExpectation μ betaE ε p.1 p.2)
        * (f z.1 - f0 z.1)) (fun p => ?_)
    have h1 : Measurable (fun z : 𝒳 × ℝ => truncateNoise betaE z.2) :=
      htrunc.comp measurable_snd
    have h2 : Measurable (fun z : 𝒳 × ℝ => f z.1) := hfm.comp measurable_fst
    have h3 : Measurable (fun z : 𝒳 × ℝ => f0 z.1) := hf0.comp measurable_fst
    exact (h1.sub measurable_const).mul (h2.sub h3)
  have hDpos : ∀ f : 𝒳 → ℝ, 0 < integratedSquaredError Px f f0 + r := fun f =>
    lt_of_lt_of_le hr_pos (le_add_of_nonneg_left
      (_root_.Statlib.Nonparametric.Approximation.Metric.integratedSquaredError_nonneg Px f f0))
  have hnm : (0 : ℝ) < (n : ℝ) * (m : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hAf : ∀ f ∈ G, ∀ ω, |A f ω| ≤ 4 * betaE * b1 / r := by
    intro f hf ω
    have hbnd : ∀ x : 𝒳, |f x| ≤ b1 := fun x => hsup.2.2 f (hG𝓕 f hf) x
    have hD : 0 < integratedSquaredError Px f f0 + r := hDpos f
    have hterm : ∀ (i : Fin n) (j : Fin m),
        |(truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
          (f (X ω i j) - f0 (X ω i j))| ≤ 4 * betaE * b1 := by
      intro i j
      have hp : |truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j|
          ≤ 2 * betaE := by
        have h1 := htrunc_abs (ε ω i j)
        have h2 := hcent i j
        calc |truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j|
            ≤ |truncateNoise betaE (ε ω i j)|
                + |truncatedNoiseExpectation μ betaE ε i j| := abs_sub _ _
          _ ≤ betaE + betaE := by linarith
          _ = 2 * betaE := by ring
      have hq : |f (X ω i j) - f0 (X ω i j)| ≤ 2 * b1 := by
        have h1 := hbnd (X ω i j)
        have h2 := hsup.2.1 (X ω i j)
        calc |f (X ω i j) - f0 (X ω i j)|
            ≤ |f (X ω i j)| + |f0 (X ω i j)| := abs_sub _ _
          _ ≤ b1 + b1 := by linarith
          _ = 2 * b1 := by ring
      rw [abs_mul]
      calc |truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j|
            * |f (X ω i j) - f0 (X ω i j)|
          ≤ (2 * betaE) * (2 * b1) :=
            mul_le_mul hp hq (abs_nonneg _) (by linarith)
        _ = 4 * betaE * b1 := by ring
    have habs : |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        (truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
          (f (X ω i j) - f0 (X ω i j))| ≤ 4 * betaE * b1 := by
      have hpartial : |∑ i : Fin n, ∑ j : Fin m,
          (truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
            (f (X ω i j) - f0 (X ω i j))|
          ≤ (n : ℝ) * (m : ℝ) * (4 * betaE * b1) := by
        calc |∑ i : Fin n, ∑ j : Fin m,
              (truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
                (f (X ω i j) - f0 (X ω i j))|
            ≤ ∑ i : Fin n, |∑ j : Fin m,
                (truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
                  (f (X ω i j) - f0 (X ω i j))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n, ∑ _j : Fin m, 4 * betaE * b1 := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              calc |∑ j : Fin m,
                    (truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
                      (f (X ω i j) - f0 (X ω i j))|
                  ≤ ∑ j : Fin m,
                      |(truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
                        (f (X ω i j) - f0 (X ω i j))| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _j : Fin m, 4 * betaE * b1 := Finset.sum_le_sum (fun j _ => hterm i j)
          _ = (n : ℝ) * (m : ℝ) * (4 * betaE * b1) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      rw [abs_mul, abs_of_pos (inv_pos.mpr hnm)]
      calc ((n : ℝ) * (m : ℝ))⁻¹ * |∑ i : Fin n, ∑ j : Fin m,
            (truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
              (f (X ω i j) - f0 (X ω i j))|
          ≤ ((n : ℝ) * (m : ℝ))⁻¹ * ((n : ℝ) * (m : ℝ) * (4 * betaE * b1)) :=
            mul_le_mul_of_nonneg_left hpartial (le_of_lt (inv_pos.mpr hnm))
        _ = 4 * betaE * b1 := by
            have hc : ((n : ℝ) * (m : ℝ)) ≠ 0 := ne_of_gt hnm
            field_simp
    show |noiseErrorCorrelationStatistic μ betaE ε X (fun _ => f) f0 ω
      / (integratedSquaredError Px f f0 + r)| ≤ 4 * betaE * b1 / r
    unfold noiseErrorCorrelationStatistic
    rw [abs_div, abs_of_pos hD]
    have hnum : |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        (truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
          (f (X ω i j) - f0 (X ω i j))| ≤ 4 * betaE * b1 := habs
    have hstep : |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        (truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
          (f (X ω i j) - f0 (X ω i j))| / (integratedSquaredError Px f f0 + r)
        ≤ 4 * betaE * b1 / (integratedSquaredError Px f f0 + r) := by
      exact div_le_div_of_nonneg_right hnum hD.le
    have hstep2 : 4 * betaE * b1 / (integratedSquaredError Px f f0 + r)
        ≤ 4 * betaE * b1 / r := by
      refine div_le_div_of_nonneg_left ?_ hr_pos ?_
      · nlinarith [hbetaE, hb1]
      · exact le_add_of_nonneg_left
          (_root_.Statlib.Nonparametric.Approximation.Metric.integratedSquaredError_nonneg Px f f0)
    exact hstep.trans hstep2
  have hA : ∀ f ∈ G, Measurable (A f) := by
    intro f hf
    have hfm : Measurable f := hGmeas f hf
    show Measurable (fun ω => noiseErrorCorrelationStatistic μ betaE ε X (fun _ => f) f0 ω
      / (integratedSquaredError Px f f0 + r))
    unfold noiseErrorCorrelationStatistic
    have hprod : ∀ (i : Fin n) (j : Fin m), Measurable (fun ω =>
        (truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
          (f (X ω i j) - f0 (X ω i j))) := by
      intro i j
      have h1 : Measurable (fun ω => truncateNoise betaE (ε ω i j)) := htrunc.comp (hε i j)
      exact (h1.sub measurable_const).mul ((hfm.comp (hX i j)).sub (hf0.comp (hX i j)))
    have hsum : Measurable (fun ω => ∑ i : Fin n, ∑ j : Fin m,
        (truncateNoise betaE (ε ω i j) - truncatedNoiseExpectation μ betaE ε i j) *
          (f (X ω i j) - f0 (X ω i j))) :=
      Finset.measurable_sum Finset.univ (fun i _ =>
        Finset.measurable_sum Finset.univ (fun j _ => hprod i j))
    exact Measurable.div (measurable_const.mul hsum) measurable_const
  have key : ∀ (B' : ℝ) (G' : Finset (𝒳 → ℝ)), (∀ f ∈ G', Measurable (A f)) →
      MeasurableSet {ω : Ωp | ∀ f ∈ G', |A f ω| ≤ B'} := by
    intro B' G'
    induction G' using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hG'
      have hEq : {ω : Ωp | ∀ f ∈ insert a s, |A f ω| ≤ B'}
          = {ω : Ωp | |A a ω| ≤ B'} ∩ {ω : Ωp | ∀ f ∈ s, |A f ω| ≤ B'} := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Finset.forall_mem_insert]
      rw [hEq]
      exact (measurableSet_le (hG' a (Finset.mem_insert_self a s)).abs measurable_const).inter
        (ih (fun f hf => hG' f (Finset.mem_insert_of_mem hf)))
  have hSmeas : MeasurableSet {ω : Ωp | ∀ f ∈ G, |A f ω| ≤ B} := key B G hA
  have hcore : μ.real ({ω : Ωp | ∀ f ∈ G, |A f ω| ≤ B})ᶜ ≤ Real.exp (-t) := by
    by_cases hG : G = ∅
    · rw [hG]
      have hzero : μ.real ({ω : Ωp | ∀ f ∈ (∅ : Finset (𝒳 → ℝ)), |A f ω| ≤ B})ᶜ = 0 := by simp
      rw [hzero]
      exact (Real.exp_pos (-t)).le
    · by_cases hB : 4 * betaE * b1 / r ≤ B
      · have hcomp : {ω : Ωp | ∀ f ∈ G, |A f ω| ≤ B} = Set.univ := by
          ext ω
          simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
          intro f hf
          exact le_trans (hAf f hf ω) hB
        have hzero : μ.real ({ω : Ωp | ∀ f ∈ G, |A f ω| ≤ B})ᶜ = 0 := by
          rw [hcomp]
          simp
        rw [hzero]
        exact (Real.exp_pos (-t)).le
      · have hGne : G.Nonempty := Finset.nonempty_iff_ne_empty.mpr hG
        have hmain : μ.real ({ω : Ωp | G.sup' hGne (fun f => |A f ω|) ≤ B})ᶜ
            ≤ Real.exp (-t) := by
          have hφ0 : 0 ≤ φ (r / b1 ^ 2) := by
            have hrρ : rstar ≤ r / b1 ^ 2 := by
              rw [le_div_iff₀ (pow_pos hb1 2)]
              linarith [hr]
            have h1 : 0 ≤ φ (r / b1 ^ 2) / Real.sqrt (r / b1 ^ 2) := hsub.1 _ hrρ
            have h2 : 0 < Real.sqrt (r / b1 ^ 2) :=
              Real.sqrt_pos.mpr (div_pos hr_pos (pow_pos hb1 2))
            have heq : φ (r / b1 ^ 2)
                = (φ (r / b1 ^ 2) / Real.sqrt (r / b1 ^ 2)) * Real.sqrt (r / b1 ^ 2) := by
              field_simp
            rw [heq]
            exact mul_nonneg h1 h2.le
          have hBunfold : B = (2 * C1 + 1) * betaE * b1 * φ (r / b1 ^ 2) / r
              + 6 * Real.sqrt (b3 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r))
              + 141 * betaE * b1 * t / ((n : ℝ) * (m : ℝ) * r) := rfl
          have hB0 : 0 ≤ B := by
            rw [hBunfold]
            have h1 : 0 ≤ (2 * C1 + 1) * betaE * b1 * φ (r / b1 ^ 2) / r :=
              div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 2 * C1 + 1) hbetaE)
                hb1.le) hφ0) hr_pos.le
            have h2 : 0 ≤ Real.sqrt (b3 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r)) :=
              Real.sqrt_nonneg _
            have h3 : 0 ≤ 141 * betaE * b1 * t / ((n : ℝ) * (m : ℝ) * r) :=
              div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 141) hbetaE)
                hb1.le) ht)
                (le_of_lt (mul_pos hnm hr_pos))
            linarith
          by_cases hb0 : b3 = 0
          · have htrunc_zero : truncateNoise betaE (0 : ℝ) = 0 := by
              rw [htruncId]
              simp
            have hεall : ∀ᵐ ω ∂μ, ∀ p : Fin n × Fin m, ε ω p.1 p.2 = 0 :=
              MeasureTheory.ae_all_iff.mpr (fun p => (hexp p).2 hb0)
            have hstat0 : ∀ (i : Fin n) (j : Fin m),
                truncatedNoiseExpectation μ betaE ε i j = 0 := by
              intro i j
              have h2 : (fun ω => truncateNoise betaE (ε ω i j)) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
                filter_upwards [hεall] with ω hω
                rw [hω ⟨i, j⟩, htrunc_zero]
              unfold truncatedNoiseExpectation
              rw [integral_congr_ae h2]
              simp
            have hAzero : ∀ᵐ ω ∂μ, ∀ f ∈ G, A f ω = 0 := by
              filter_upwards [hεall] with ω hω f hf
              have hstat : ∀ (i : Fin n) (j : Fin m),
                  (truncateNoise betaE (ε ω i j)
                    - truncatedNoiseExpectation μ betaE ε i j)
                    * (f (X ω i j) - f0 (X ω i j)) = 0 := by
                intro i j
                rw [hω ⟨i, j⟩, htrunc_zero, hstat0 i j]
                ring
              show noiseErrorCorrelationStatistic μ betaE ε X (fun _ => f) f0 ω
                / (integratedSquaredError Px f f0 + r) = 0
              unfold noiseErrorCorrelationStatistic
              simp [hstat]
            have hN : μ {ω : Ωp | ¬ (∀ f ∈ G, A f ω = 0)} = 0 :=
              MeasureTheory.ae_iff.mp hAzero
            have hNreal : μ.real {ω : Ωp | ¬ (∀ f ∈ G, A f ω = 0)} = 0 := by
              rw [MeasureTheory.measureReal_eq_zero_iff]
              exact hN
            have hzero : μ.real ({ω : Ωp | G.sup' hGne (fun f => |A f ω|) ≤ B})ᶜ = 0 := by
              refine MeasureTheory.measureReal_mono_null ?_ hNreal
              intro ω hω
              simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at hω ⊢
              intro hall
              have h0le : 0 ≤ G.sup' hGne (fun f => |A f ω|) := by
                obtain ⟨f₀, hf₀⟩ := hGne
                have hb := Finset.le_sup' (fun f => |A f ω|) hf₀
                rw [hall f₀ hf₀] at hb
                simpa using hb
              have hsup0 : G.sup' hGne (fun f => |A f ω|) = 0 := by
                refine le_antisymm ?_ h0le
                exact Finset.sup'_le hGne _ (fun f hf => by rw [hall f hf]; simp)
              rw [hsup0] at hω
              exact hω hB0
            rw [hzero]
            exact (Real.exp_pos (-t)).le
          · by_cases ht0 : t = 0
            · have hle : μ.real ({ω : Ωp | G.sup' hGne (fun f => |A f ω|) ≤ B})ᶜ
                  ≤ μ.real (Set.univ : Set Ωp) :=
                MeasureTheory.measureReal_mono (Set.subset_univ _)
              rw [hone] at hle
              have hexp1 : Real.exp (-t) = 1 := by rw [ht0, neg_zero, Real.exp_zero]
              rw [hexp1]
              exact hle
            · by_cases hβ0 : betaE = 0
              · have htz : ∀ y : ℝ, truncateNoise betaE y = 0 := by
                  intro y
                  rw [hβ0, truncateNoise]
                  simp only [mul_zero, zero_mul, add_zero]
                  by_cases h : |y| ≤ (0 : ℝ)
                  · rw [if_pos h]
                    have h' : |y| = 0 := le_antisymm h (abs_nonneg y)
                    have hy : y = 0 := abs_eq_zero.mp h'
                    rw [hy]
                    ring
                  · rw [if_neg h]
                    ring
                have hstatβ : ∀ (i : Fin n) (j : Fin m),
                    truncatedNoiseExpectation μ betaE ε i j = 0 := by
                  intro i j
                  unfold truncatedNoiseExpectation
                  simp [htz]
                have hAzeroβ : ∀ ω : Ωp, ∀ f ∈ G, A f ω = 0 := by
                  intro ω f hf
                  have hstat : ∀ (i : Fin n) (j : Fin m),
                      (truncateNoise betaE (ε ω i j)
                        - truncatedNoiseExpectation μ betaE ε i j)
                        * (f (X ω i j) - f0 (X ω i j)) = 0 := by
                    intro i j
                    rw [htz (ε ω i j), hstatβ i j]
                    ring
                  show noiseErrorCorrelationStatistic μ betaE ε X (fun _ => f) f0 ω
                    / (integratedSquaredError Px f f0 + r) = 0
                  unfold noiseErrorCorrelationStatistic
                  simp [hstat]
                have hzeroβ : μ.real ({ω : Ωp | G.sup' hGne (fun f => |A f ω|) ≤ B})ᶜ = 0 := by
                  have huniv : {ω : Ωp | G.sup' hGne (fun f => |A f ω|) ≤ B} = Set.univ := by
                    ext ω
                    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
                    have h0 : G.sup' hGne (fun f => |A f ω|) = 0 := by
                      refine le_antisymm ?_ ?_
                      · exact Finset.sup'_le hGne _ (fun f hf => by rw [hAzeroβ ω f hf]; simp)
                      · obtain ⟨f₀, hf₀⟩ := hGne
                        have hb := Finset.le_sup' (fun f => |A f ω|) hf₀
                        rw [hAzeroβ ω f₀ hf₀] at hb
                        simpa using hb
                    rw [h0]
                    exact hB0
                  rw [huniv]
                  simp
                rw [hzeroβ]
                exact (Real.exp_pos (-t)).le
              · have hb3pos : 0 < b3 := lt_of_le_of_ne hb3 (Ne.symm hb0)
                have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
                set e : Fin n × Fin m ≃ Fin (n * m) :=
                  (Equiv.prodComm (Fin n) (Fin m)).trans
                    (finProdFinEquiv.trans (finCongr (Nat.mul_comm m n))) with hedef
                let S : Ωp → Fin n × Fin m → (𝒳 → ℝ) → ℝ := fun ω p f =>
                  (truncateNoise betaE (ε ω p.1 p.2)
                      - truncatedNoiseExpectation μ betaE ε p.1 p.2)
                    * (f (X ω p.1 p.2) - f0 (X ω p.1 p.2))
                let wf : Ωp → Fin n × Fin m → (𝒳 → ℝ) → ℝ := fun ω p f =>
                  S ω p f / (integratedSquaredError Px f f0 + r)
                let W : Ωp → Fin (n * m) → (𝒳 → ℝ) → ℝ := fun ω k f => wf ω (e.symm k) f
                let Fs : Set (𝒳 → ℝ) := {f | f ∈ G}
                have hWsum : ∀ (ω : Ωp) (f : 𝒳 → ℝ),
                    (∑ k : Fin (n * m), W ω k f)
                      = (∑ p : Fin n × Fin m, S ω p f) / (integratedSquaredError Px f f0 + r) := by
                  intro ω f
                  have hsumeq : (∑ k : Fin (n * m), W ω k f)
                      = ∑ p : Fin n × Fin m,
                          (S ω p f / (integratedSquaredError Px f f0 + r)) :=
                    (Fintype.sum_equiv e
                      (fun p : Fin n × Fin m =>
                        S ω p f / (integratedSquaredError Px f f0 + r))
                      (fun k : Fin (n * m) => W ω k f)
                      (fun p => by simp only [W, wf, Equiv.symm_apply_apply])).symm
                  rw [hsumeq, Finset.sum_div]
                have hpair : ∀ (ω : Ωp) (f : 𝒳 → ℝ),
                    (∑ i : Fin n, ∑ j : Fin m, S ω (i, j) f)
                      = ∑ p : Fin n × Fin m, S ω p f := by
                  intro ω f
                  exact (Fintype.sum_prod_type (fun p : Fin n × Fin m => S ω p f)).symm
                have havg : ∀ (ω : Ωp) (f : 𝒳 → ℝ),
                    ((↑(n * m) : ℝ))⁻¹ * ∑ k : Fin (n * m), W ω k f = A f ω := by
                  intro ω f
                  rw [hWsum ω f, ← hpair ω f, Nat.cast_mul]
                  show ((↑n : ℝ) * ↑m)⁻¹ * ((∑ i : Fin n, ∑ j : Fin m, S ω (i, j) f)
                      / (integratedSquaredError Px f f0 + r)) = A f ω
                  show ((↑n : ℝ) * ↑m)⁻¹ * ((∑ i : Fin n, ∑ j : Fin m, S ω (i, j) f)
                      / (integratedSquaredError Px f f0 + r))
                    = ((↑n : ℝ) * ↑m)⁻¹ * (∑ i : Fin n, ∑ j : Fin m, S ω (i, j) f)
                      / (integratedSquaredError Px f f0 + r)
                  ring
                have hWunfold : ∀ (p : Fin n × Fin m) (f : 𝒳 → ℝ) (ω : Ωp),
                    W ω (e p) f = S ω p f / (integratedSquaredError Px f f0 + r) := by
                  intro p f ω
                  simp only [W, wf, Equiv.symm_apply_apply]
                have hSb : ∀ (ω : Ωp) (p : Fin n × Fin m) (f : 𝒳 → ℝ), f ∈ G →
                    |S ω p f| ≤ 4 * betaE * b1 := by
                  intro ω p f hf
                  have hbnd : ∀ x : 𝒳, |f x| ≤ b1 := fun x => hsup.2.2 f (hG𝓕 f hf) x
                  have hp1 : |truncateNoise betaE (ε ω p.1 p.2)
                      - truncatedNoiseExpectation μ betaE ε p.1 p.2| ≤ 2 * betaE := by
                    have h1 := htrunc_abs (ε ω p.1 p.2)
                    have h2 := hcent p.1 p.2
                    calc |truncateNoise betaE (ε ω p.1 p.2)
                          - truncatedNoiseExpectation μ betaE ε p.1 p.2|
                        ≤ |truncateNoise betaE (ε ω p.1 p.2)|
                            + |truncatedNoiseExpectation μ betaE ε p.1 p.2| := abs_sub _ _
                      _ ≤ betaE + betaE := by linarith
                      _ = 2 * betaE := by ring
                  have hq : |f (X ω p.1 p.2) - f0 (X ω p.1 p.2)| ≤ 2 * b1 := by
                    have h1 := hbnd (X ω p.1 p.2)
                    have h2 := hsup.2.1 (X ω p.1 p.2)
                    calc |f (X ω p.1 p.2) - f0 (X ω p.1 p.2)|
                        ≤ |f (X ω p.1 p.2)| + |f0 (X ω p.1 p.2)| := abs_sub _ _
                      _ ≤ b1 + b1 := by linarith
                      _ = 2 * b1 := by ring
                  show |(truncateNoise betaE (ε ω p.1 p.2)
                      - truncatedNoiseExpectation μ betaE ε p.1 p.2)
                      * (f (X ω p.1 p.2) - f0 (X ω p.1 p.2))| ≤ 4 * betaE * b1
                  rw [abs_mul]
                  calc |truncateNoise betaE (ε ω p.1 p.2)
                        - truncatedNoiseExpectation μ betaE ε p.1 p.2|
                        * |f (X ω p.1 p.2) - f0 (X ω p.1 p.2)|
                      ≤ (2 * betaE) * (2 * b1) := mul_le_mul hp1 hq (abs_nonneg _) (by linarith)
                    _ = 4 * betaE * b1 := by ring
                have hCb : 0 ≤ 4 * betaE * b1 / r :=
                  div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hbetaE) hb1.le) hr_pos.le
                have hWbound : ∀ (i : Fin (n * m)) (f : 𝒳 → ℝ), f ∈ Fs → ∀ ω,
                    |W ω i f| ≤ 4 * betaE * b1 / r := by
                  intro i f hf ω
                  obtain ⟨p, hp⟩ : ∃ p : Fin n × Fin m, e p = i :=
                    ⟨e.symm i, e.apply_symm_apply i⟩
                  rw [← hp, hWunfold p f ω, abs_div, abs_of_pos (hDpos f)]
                  calc |S ω p f| / (integratedSquaredError Px f f0 + r)
                      ≤ (4 * betaE * b1) / (integratedSquaredError Px f f0 + r) :=
                        div_le_div_of_nonneg_right (hSb ω p f hf) (hDpos f).le
                    _ ≤ 4 * betaE * b1 / r := by
                        refine div_le_div_of_nonneg_left ?_ hr_pos ?_
                        · nlinarith [hbetaE, hb1]
                        · exact le_add_of_nonneg_left
                            (_root_.Statlib.Nonparametric.Approximation.Metric.integratedSquaredError_nonneg
                              Px f f0)
                have hWmeas : ∀ (i : Fin (n * m)) (f : 𝒳 → ℝ), f ∈ Fs →
                    Measurable (fun ω => W ω i f) := by
                  intro i f hf
                  obtain ⟨p, hp⟩ : ∃ p : Fin n × Fin m, e p = i :=
                    ⟨e.symm i, e.apply_symm_apply i⟩
                  have hfm : Measurable f := hGmeas f hf
                  have h1 : Measurable (fun ω : Ωp => truncateNoise betaE (ε ω p.1 p.2)) :=
                    htrunc.comp (hε p.1 p.2)
                  have h2 : Measurable (fun ω : Ωp =>
                      (truncateNoise betaE (ε ω p.1 p.2)
                          - truncatedNoiseExpectation μ betaE ε p.1 p.2)
                        * (f (X ω p.1 p.2) - f0 (X ω p.1 p.2))) :=
                    (h1.sub measurable_const).mul
                      ((hfm.comp (hX p.1 p.2)).sub (hf0.comp (hX p.1 p.2)))
                  have heq : (fun ω : Ωp => W ω i f)
                      = fun ω : Ωp => S ω p f / (integratedSquaredError Px f f0 + r) := by
                    funext ω
                    rw [← hp]
                    exact hWunfold p f ω
                  rw [heq]
                  exact h2.div measurable_const
                have hWint : ∀ (i : Fin (n * m)) (f : 𝒳 → ℝ), f ∈ Fs →
                    Integrable (fun ω => W ω i f) μ := by
                  intro i f hf
                  refine Integrable.mono' (integrable_const (4 * betaE * b1 / r))
                    ((hWmeas i f hf).aestronglyMeasurable)
                    (Filter.Eventually.of_forall (fun ω => ?_))
                  simpa [Real.norm_eq_abs] using hWbound i f hf ω
                have hWmeanG : ∀ (i : Fin (n * m)) (f : 𝒳 → ℝ), f ∈ Fs →
                    ∫ ω, W ω i f ∂μ = 0 := by
                  intro i f hf
                  obtain ⟨p, hp⟩ : ∃ p : Fin n × Fin m, e p = i :=
                    ⟨e.symm i, e.apply_symm_apply i⟩
                  have heq : (fun ω : Ωp => W ω i f)
                      = fun ω : Ωp => S ω p f / (integratedSquaredError Px f f0 + r) := by
                    funext ω
                    rw [← hp]
                    exact hWunfold p f ω
                  rw [heq, MeasureTheory.integral_div, hWmean f hf p]
                  simp
                have hWint2 : ∀ (i : Fin (n * m)) (f : 𝒳 → ℝ), f ∈ Fs →
                    Integrable (fun ω => W ω i f ^ 2) μ := by
                  intro i f hf
                  have hsq : Measurable (fun ω : Ωp => W ω i f ^ 2) := by
                    simpa [pow_two] using (hWmeas i f hf).mul (hWmeas i f hf)
                  refine Integrable.mono' (integrable_const ((4 * betaE * b1 / r) ^ 2))
                    hsq.aestronglyMeasurable
                    (Filter.Eventually.of_forall (fun ω => ?_))
                  have h := hWbound i f hf ω
                  rw [Real.norm_eq_abs, abs_pow]
                  nlinarith [abs_nonneg (W ω i f), hCb]
                have hfam0 : iIndepFun (fun p : Fin n × Fin m => fun ω : Ωp => fun f : ↥Fs =>
                    wf ω p f.1) μ := by
                  refine hidp.comp (fun p (z : 𝒳 × ℝ) => fun (f : ↥Fs) =>
                    (truncateNoise betaE z.2 - truncatedNoiseExpectation μ betaE ε p.1 p.2)
                      * (f.1 z.1 - f0 z.1) / (integratedSquaredError Px f.1 f0 + r))
                    (fun p => ?_)
                  rw [measurable_pi_iff]
                  intro f
                  have h1 : Measurable (fun z : 𝒳 × ℝ => truncateNoise betaE z.2) :=
                    htrunc.comp measurable_snd
                  have h2 : Measurable (fun z : 𝒳 × ℝ => f.1 z.1) :=
                    (hGmeas f.1 f.2).comp measurable_fst
                  have h3 : Measurable (fun z : 𝒳 × ℝ => f0 z.1) := hf0.comp measurable_fst
                  exact ((h1.sub measurable_const).mul (h2.sub h3)).div measurable_const
                have hWind : iIndepFun (fun i : Fin (n * m) => fun ω : Ωp => fun f : ↥Fs =>
                    W ω i f.1) μ :=
                  (iIndepFun_precomp_of_bijective e.symm.bijective
                    (f := fun p : Fin n × Fin m => fun ω : Ωp => fun f : ↥Fs =>
                      wf ω p f.1)).mpr hfam0
                have hWsec : ∀ (i : Fin (n * m)) (f : 𝒳 → ℝ), f ∈ Fs →
                    ∫ ω, W ω i f ^ 2 ∂μ ≤ 4 * b3 ^ 2 / r := by
                  intro i f hf
                  obtain ⟨p, hp⟩ : ∃ p : Fin n × Fin m, e p = i :=
                    ⟨e.symm i, e.apply_symm_apply i⟩
                  have hfm : Measurable f := hGmeas f hf
                  let T : Ωp → ℝ := fun ω => truncateNoise betaE (ε ω p.1 p.2)
                  let c : ℝ := truncatedNoiseExpectation μ betaE ε p.1 p.2
                  let hh : Ωp → ℝ := fun ω => f (X ω p.1 p.2) - f0 (X ω p.1 p.2)
                  have hTmeas : Measurable T := htrunc.comp (hε p.1 p.2)
                  have hhmeas : Measurable hh :=
                    (hfm.comp (hX p.1 p.2)).sub (hf0.comp (hX p.1 p.2))
                  have hsqexp : ∀ u : ℝ, 0 ≤ u → u ^ 2 ≤ 2 * Real.exp u := by
                    intro u hu
                    have h2 : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
                      have h3 := Real.sum_le_exp_of_nonneg hu 3
                      simpa [Finset.sum_range_succ] using h3
                    nlinarith [h2, hu]
                  have hpt : ∀ y : ℝ, (truncateNoise betaE y) ^ 2
                      ≤ 2 * b3 ^ 2 * Real.exp (|y| / b3) := by
                    intro y
                    have h3 : (|y| / b3) ^ 2 ≤ 2 * Real.exp (|y| / b3) :=
                      hsqexp _ (div_nonneg (abs_nonneg y) hb3pos.le)
                    have hy : |y| = b3 * (|y| / b3) := by field_simp
                    have hry : y ^ 2 = b3 ^ 2 * (|y| / b3) ^ 2 := by
                      conv_lhs => rw [← sq_abs y, hy]
                      ring
                    have hle : (truncateNoise betaE y) ^ 2 ≤ y ^ 2 := by
                      have h4 : |truncateNoise betaE y| ≤ |y| := htrunc_le y
                      have e1 : |truncateNoise betaE y| ^ 2
                          = (truncateNoise betaE y) ^ 2 := sq_abs _
                      have e2 : |y| ^ 2 = y ^ 2 := sq_abs y
                      nlinarith [h4, abs_nonneg (truncateNoise betaE y), abs_nonneg y, e1, e2]
                    rw [hry] at hle
                    calc (truncateNoise betaE y) ^ 2
                        ≤ b3 ^ 2 * (|y| / b3) ^ 2 := hle
                      _ ≤ b3 ^ 2 * (2 * Real.exp (|y| / b3)) :=
                          mul_le_mul_of_nonneg_left h3 (by positivity)
                      _ = 2 * b3 ^ 2 * Real.exp (|y| / b3) := by ring
                  have hT2int : Integrable (fun ω => (T ω) ^ 2) μ := by
                    have hT2 : (fun ω : Ωp => (T ω) ^ 2) = fun ω => T ω * T ω := by
                      funext ω; ring
                    rw [hT2]
                    refine Integrable.mono' (integrable_const (betaE ^ 2))
                      ((hTmeas.mul hTmeas).aestronglyMeasurable) ?_
                    refine Filter.Eventually.of_forall (fun ω => ?_)
                    have h1 : |T ω| ≤ betaE := htrunc_abs (ε ω p.1 p.2)
                    have h3 : |T ω| ^ 2 = (T ω) ^ 2 := sq_abs (T ω)
                    rw [Real.norm_eq_abs,
                      abs_of_nonneg (by nlinarith [sq_nonneg (T ω)] : (0:ℝ) ≤ T ω * T ω)]
                    nlinarith [h1, abs_nonneg (T ω), hbetaE, h3]
                  have hB1 : ∫ ω, (T ω) ^ 2 ∂μ ≤ 4 * b3 ^ 2 := by
                    have hb3i : Integrable (fun ω => Real.exp (|ε ω p.1 p.2| / b3)) μ :=
                      ((hexp p).1 hb3pos).1
                    have hexpB : ∫ ω, Real.exp (|ε ω p.1 p.2| / b3) ∂μ ≤ 2 :=
                      ((hexp p).1 hb3pos).2
                    have hmono : ∫ ω, (T ω) ^ 2 ∂μ
                        ≤ ∫ ω, 2 * b3 ^ 2 * Real.exp (|ε ω p.1 p.2| / b3) ∂μ :=
                      integral_mono hT2int (hb3i.const_mul (2 * b3 ^ 2))
                        (fun ω => hpt (ε ω p.1 p.2))
                    have hcalc : ∫ ω, 2 * b3 ^ 2 * Real.exp (|ε ω p.1 p.2| / b3) ∂μ
                        = 2 * b3 ^ 2 * (∫ ω, Real.exp (|ε ω p.1 p.2| / b3) ∂μ) :=
                      MeasureTheory.integral_const_mul _ _
                    rw [hcalc] at hmono
                    nlinarith [hmono, hexpB, sq_nonneg b3]
                  have hcent2 : ∫ ω, (T ω - c) ^ 2 ∂μ ≤ 4 * b3 ^ 2 := by
                    have hident : ∫ ω, (T ω - c) ^ 2 ∂μ = (∫ ω, (T ω) ^ 2 ∂μ) - c ^ 2 := by
                      have hcval : (∫ ω, T ω ∂μ) = c := rfl
                      have hcongr : (fun ω : Ωp => (T ω - c) ^ 2)
                          = fun ω => ((T ω) ^ 2 - 2 * c * T ω + c ^ 2) := by
                        funext ω; ring
                      have hI1 : Integrable (fun ω : Ωp => 2 * c * T ω) μ :=
                        (hintg p.1 p.2).const_mul (2 * c)
                      have hI2 : Integrable (fun ω : Ωp => (T ω) ^ 2 - 2 * c * T ω) μ :=
                        hT2int.sub hI1
                      have hI3 : Integrable (fun ω : Ωp => c ^ 2) μ := integrable_const _
                      rw [hcongr, integral_add hI2 hI3, integral_sub hT2int hI1,
                        MeasureTheory.integral_const_mul, integral_const, hone, one_smul, hcval]
                      ring
                    have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
                    linarith [hident, hB1, hc2]
                  have hcop : IndepFun (fun ω => (T ω - c) * (T ω - c))
                      (fun ω => hh ω * hh ω) μ := by
                    have hcop1 : IndepFun (fun ω => truncateNoise betaE (ε ω p.1 p.2) - c)
                        (fun ω => f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) μ :=
                      (hind p).comp (htrunc.sub measurable_const) (hfm.sub hf0)
                    have hbase := hcop1.comp (measurable_id.mul measurable_id)
                      (measurable_id.mul measurable_id)
                    simpa [Function.comp_def] using hbase
                  have hm1 : AEStronglyMeasurable (fun ω => (T ω - c) * (T ω - c)) μ :=
                    ((hTmeas.sub measurable_const).mul (hTmeas.sub measurable_const)).aestronglyMeasurable
                  have hm2 : AEStronglyMeasurable (fun ω => hh ω * hh ω) μ :=
                    (hhmeas.mul hhmeas).aestronglyMeasurable
                  have hfact : ∫ ω, ((T ω - c) * (T ω - c)) * (hh ω * hh ω) ∂μ
                      = (∫ ω, (T ω - c) * (T ω - c) ∂μ) * (∫ ω, hh ω * hh ω ∂μ) :=
                    IndepFun.integral_fun_mul_eq_mul_integral hcop hm1 hm2
                  have hh2 : ∫ ω, hh ω * hh ω ∂μ = integratedSquaredError Px f f0 := by
                    rw [← hL2 f (hG𝓕 f hf) p]
                    refine integral_congr_ae (Filter.Eventually.of_forall (fun ω => ?_))
                    show hh ω * hh ω = (f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) ^ 2
                    ring
                  have hcent2' : ∫ ω, (T ω - c) * (T ω - c) ∂μ ≤ 4 * b3 ^ 2 := by
                    have h4 : (fun ω : Ωp => (T ω - c) * (T ω - c))
                        = fun ω => (T ω - c) ^ 2 := by
                      funext ω; ring
                    rw [h4]
                    exact hcent2
                  have hprod : ∫ ω, ((T ω - c) * hh ω) ^ 2 ∂μ
                      ≤ 4 * b3 ^ 2 * integratedSquaredError Px f f0 := by
                    have hstep : ∫ ω, ((T ω - c) * hh ω) ^ 2 ∂μ
                        = ∫ ω, ((T ω - c) * (T ω - c)) * (hh ω * hh ω) ∂μ := by
                      refine integral_congr_ae (Filter.Eventually.of_forall (fun ω => ?_))
                      ring
                    rw [hstep, hfact, hh2]
                    exact mul_le_mul_of_nonneg_right hcent2'
                      (_root_.Statlib.Nonparametric.Approximation.Metric.integratedSquaredError_nonneg
                        Px f f0)
                  have hW2eq : (fun ω : Ωp => W ω i f ^ 2)
                      = fun ω => (S ω p f) ^ 2
                          / (integratedSquaredError Px f f0 + r) ^ 2 := by
                    funext ω
                    rw [← hp]
                    simp only [W, wf, Equiv.symm_apply_apply, div_pow]
                  have hint1 : ∫ ω, W ω i f ^ 2 ∂μ
                      = (∫ ω, (S ω p f) ^ 2 ∂μ)
                          / (integratedSquaredError Px f f0 + r) ^ 2 := by
                    rw [hW2eq, MeasureTheory.integral_div]
                  rw [hint1]
                  refine le_trans (div_le_div_of_nonneg_right hprod (by positivity)) ?_
                  have hD2 : 0 < (integratedSquaredError Px f f0 + r) ^ 2 := pow_pos (hDpos f) 2
                  have hC : 0 ≤ integratedSquaredError Px f f0 :=
                    _root_.Statlib.Nonparametric.Approximation.Metric.integratedSquaredError_nonneg
                      Px f f0
                  have hCr : integratedSquaredError Px f f0 * r
                      ≤ (integratedSquaredError Px f f0 + r) ^ 2 := by
                    nlinarith [hC, hr_pos, sq_nonneg (integratedSquaredError Px f f0), sq_nonneg r]
                  rw [div_le_div_iff₀ hD2 hr_pos]
                  nlinarith [hCr, sq_nonneg b3, hC, hr_pos.le]
                have havgfun : ∀ (ω : Ωp), (fun f : 𝒳 → ℝ =>
                    |((↑(n * m) : ℝ))⁻¹ * ∑ i : Fin (n * m), W ω i f|) = fun f => |A f ω| := by
                  intro ω
                  funext g
                  rw [havg ω g]
                have hN1 : 1 ≤ n * m :=
                  Nat.succ_le_of_lt (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
                    (Nat.lt_of_lt_of_le Nat.zero_lt_one hm))
                let sf : (Finset (𝒳 → ℝ)) → Ωp → ℝ := fun s ω =>
                  if h : s.Nonempty then
                    s.sup' h (fun f => |((↑(n * m) : ℝ))⁻¹ * ∑ i : Fin (n * m), W ω i f|)
                  else 0
                let SE : ℝ := ⨆ (Fs' : {Fs' : Finset (𝒳 → ℝ) // ∀ f ∈ Fs', f ∈ Fs}),
                  ∫ ω', sf Fs'.1 ω' ∂μ
                let SFam : Ωp → ℝ := fun ω =>
                  ⨆ (Fs' : {Fs' : Finset (𝒳 → ℝ) // ∀ f ∈ Fs', f ∈ Fs}), sf Fs'.1 ω
                let RR : ℝ := 2 * SE
                  + Real.sqrt (8 * (4 * b3 ^ 2 / r) * t / ((↑(n * m)) : ℝ))
                  + 35 * (4 * betaE * b1 / r) * t / ((↑(n * m)) : ℝ)
                have hconc := ext_model_2 (n * m) hN1 𝒳 Fs G.countable_toSet Ωp μ hμ W (4 * betaE * b1 / r)
                  (4 * b3 ^ 2 / r) (by positivity) (by positivity)
                  hWmeas hWind hWbound hWint hWmeanG hWint2 hWsec t ht
                have hRnn : 0 ≤ C1 * betaE * b1 * φ (r / b1 ^ 2) / r :=
                  div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC1pos.le hbetaE) hb1.le) hφ0)
                    hr_pos.le
                have hcls : ∀ (s : Finset (𝒳 → ℝ)) (hs : s.Nonempty), (∀ f ∈ s, f ∈ Fs) →
                    ∫ ω, s.sup' hs (fun f => |((↑(n * m) : ℝ))⁻¹
                        * ∑ i : Fin (n * m), W ω i f|) ∂μ
                      ≤ C1 * betaE * b1 * φ (r / b1 ^ 2) / r := by
                  intro s hs hsubs
                  have heqfun : (fun ω : Ωp => s.sup' hs (fun f => |((↑(n * m) : ℝ))⁻¹
                        * ∑ i : Fin (n * m), W ω i f|))
                      = fun ω => s.sup' hs (fun f => |A f ω|) := by
                    funext ω
                    rw [havgfun ω]
                  rw [heqfun]
                  exact hC1 𝒳 Px hPx Ωp μ hμ n m hn hm X ε f0 Fs b1 b3 rstar φ
                    hf0 hX hε ⟨hsup.1, hsup.2.1, fun f hf => hsup.2.2 f (hG𝓕 f hf)⟩ hb3
                    hrstar hsub hφr hidp hlaw hind
                    (fun ρ hρ G' h1 h2 => hfix ρ hρ G' (fun f hf => hG𝓕 f (h1 f hf)) h2)
                    hexp (fun f hf p => hL2 f (hG𝓕 f hf) p) s hs hsubs
                    (fun f hf => hGmeas f (hsubs f hf)) betaE r hbetaE hr
                have hExpB : SE ≤ C1 * betaE * b1 * φ (r / b1 ^ 2) / r := by
                  refine Real.iSup_le (fun Fs' => ?_) hRnn
                  by_cases hne : Fs'.1.Nonempty
                  · simp only [sf, dif_pos hne]
                    exact hcls Fs'.1 hne Fs'.2
                  · simp only [sf, dif_neg hne, integral_zero]
                    exact hRnn
                have hU0 : ∀ ω : Ωp, 0 ≤ G.sup' hGne (fun f => |A f ω|) := by
                  intro ω
                  obtain ⟨f₀, hf₀⟩ := hGne
                  exact le_trans (abs_nonneg (A f₀ ω))
                    (Finset.le_sup' (fun f => |A f ω|) hf₀)
                have hGeq : ∀ ω : Ωp, sf G ω
                    = G.sup' hGne (fun f => |A f ω|) := by
                  intro ω
                  have h1 : sf G ω
                      = G.sup' hGne (fun f => |((↑(n * m) : ℝ))⁻¹
                          * ∑ i : Fin (n * m), W ω i f|) := by
                    simp only [sf]
                    exact dif_pos hGne
                  rw [h1, havgfun ω]
                have hSupEq : ∀ ω : Ωp, SFam ω = G.sup' hGne (fun f => |A f ω|) := by
                  intro ω
                  refine le_antisymm (Real.iSup_le (fun Fs' => ?_) (hU0 ω)) ?_
                  · by_cases hne : Fs'.1.Nonempty
                    · simp only [sf, dif_pos hne]
                      rw [havgfun ω]
                      exact Finset.sup'_le hne (fun g => |A g ω|) (fun f hf =>
                        Finset.le_sup' (fun g => |A g ω|) (Fs'.2 f hf))
                    · simp only [sf, dif_neg hne]
                      exact hU0 ω
                  · have hbdd : BddAbove (Set.range (fun Fs' :
                        {Fs' : Finset (𝒳 → ℝ) // ∀ f ∈ Fs', f ∈ Fs} => sf Fs'.1 ω)) := by
                      refine ⟨4 * betaE * b1 / r, ?_⟩
                      rintro _ ⟨Fs', rfl⟩
                      by_cases hne : Fs'.1.Nonempty
                      · simp only [sf, dif_pos hne]
                        rw [havgfun ω]
                        exact Finset.sup'_le hne (fun g => |A g ω|) (fun f hf =>
                          hAf f (Fs'.2 f hf) ω)
                      · simp only [sf, dif_neg hne]
                        exact hCb
                    calc G.sup' hGne (fun f => |A f ω|)
                        = sf G ω := (hGeq ω).symm
                      _ ≤ ⨆ (Fs' : {Fs' : Finset (𝒳 → ℝ) // ∀ f ∈ Fs', f ∈ Fs}),
                            sf Fs'.1 ω := le_ciSup hbdd ⟨G, fun f hf => hf⟩
                      _ = SFam ω := rfl
                have hdev1 : Real.sqrt (8 * (4 * b3 ^ 2 / r) * t / ((↑(n * m)) : ℝ))
                    ≤ 6 * Real.sqrt (b3 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r)) := by
                  have hy : 0 ≤ b3 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r) :=
                    div_nonneg (mul_nonneg (sq_nonneg b3) ht) (by positivity)
                  have harg : 8 * (4 * b3 ^ 2 / r) * t / ((↑(n * m)) : ℝ)
                      = 32 * (b3 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r)) := by
                    rw [Nat.cast_mul]
                    field_simp
                    ring
                  rw [harg]
                  calc Real.sqrt (32 * (b3 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r)))
                      ≤ Real.sqrt (36 * (b3 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r))) := by
                        refine Real.sqrt_le_sqrt ?_
                        nlinarith [hy]
                    _ = Real.sqrt 36 * Real.sqrt (b3 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r)) :=
                        Real.sqrt_mul (by norm_num) _
                    _ = 6 * Real.sqrt (b3 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r)) := by
                        rw [show Real.sqrt (36 : ℝ) = 6 by
                          rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
                have hdev2 : 35 * (4 * betaE * b1 / r) * t / ((↑(n * m)) : ℝ)
                    ≤ 141 * betaE * b1 * t / ((n : ℝ) * (m : ℝ) * r) := by
                  rw [Nat.cast_mul]
                  have heq : 35 * (4 * betaE * b1 / r) * t / ((n : ℝ) * (m : ℝ))
                      = 140 * (betaE * b1 * t) / ((n : ℝ) * (m : ℝ) * r) := by
                    field_simp
                    ring
                  rw [heq]
                  refine div_le_div_of_nonneg_right ?_ (by positivity)
                  nlinarith [hbetaE, hb1.le, ht, mul_nonneg (mul_nonneg hbetaE hb1.le) ht]
                have hdevle : RR ≤ B := by
                  have h1 : 2 * SE ≤ (2 * C1 + 1) * betaE * b1 * φ (r / b1 ^ 2) / r := by
                    have hx : 0 ≤ betaE * b1 * φ (r / b1 ^ 2) / r :=
                      div_nonneg (mul_nonneg (mul_nonneg hbetaE hb1.le) hφ0) hr_pos.le
                    have h2 : 2 * SE ≤ 2 * (C1 * betaE * b1 * φ (r / b1 ^ 2) / r) :=
                      mul_le_mul_of_nonneg_left hExpB (by norm_num)
                    have h3 : 2 * (C1 * betaE * b1 * φ (r / b1 ^ 2) / r)
                        ≤ (2 * C1 + 1) * betaE * b1 * φ (r / b1 ^ 2) / r := by
                      calc 2 * (C1 * betaE * b1 * φ (r / b1 ^ 2) / r)
                          = (2 * C1) * (betaE * b1 * φ (r / b1 ^ 2) / r) := by ring
                        _ ≤ (2 * C1 + 1) * (betaE * b1 * φ (r / b1 ^ 2) / r) :=
                            mul_le_mul_of_nonneg_right (by linarith) hx
                        _ = (2 * C1 + 1) * betaE * b1 * φ (r / b1 ^ 2) / r := by ring
                    linarith [h2, h3]
                  calc RR = 2 * SE
                        + Real.sqrt (8 * (4 * b3 ^ 2 / r) * t / ((↑(n * m)) : ℝ))
                        + 35 * (4 * betaE * b1 / r) * t / ((↑(n * m)) : ℝ) := rfl
                    _ ≤ (2 * C1 + 1) * betaE * b1 * φ (r / b1 ^ 2) / r
                        + 6 * Real.sqrt (b3 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r))
                        + 141 * betaE * b1 * t / ((n : ℝ) * (m : ℝ) * r) := by
                        linarith [h1, hdev1, hdev2]
                    _ = B := hBunfold.symm
                have hmeasU : ∀ (c : ℝ),
                    MeasurableSet {ω : Ωp | G.sup' hGne (fun f => |A f ω|) ≤ c} := fun c => by
                  have hset : {ω : Ωp | G.sup' hGne (fun f => |A f ω|) ≤ c}
                      = {ω : Ωp | ∀ f ∈ G, |A f ω| ≤ c} := by
                    ext ω
                    simp only [Set.mem_setOf_eq]
                    exact ⟨fun h f hf => le_trans (Finset.le_sup' (fun f => |A f ω|) hf) h,
                      fun h => Finset.sup'_le hGne _ h⟩
                  rw [hset]
                  exact key c G hA
                have hsum' := MeasureTheory.measureReal_add_measureReal_compl (μ := μ) (hmeasU RR)
                rw [hone] at hsum'
                have hge : 1 - Real.exp (-t)
                    ≤ μ.real {ω : Ωp | G.sup' hGne (fun f => |A f ω|) ≤ RR} := by
                  have hset : {ω : Ωp | SFam ω ≤ RR}
                      = {ω : Ωp | G.sup' hGne (fun f => |A f ω|) ≤ RR} := by
                    ext ω
                    simp only [Set.mem_setOf_eq, hSupEq ω]
                  rw [← hset]
                  exact hconc
                have hincl : ({ω : Ωp | G.sup' hGne (fun f => |A f ω|) ≤ B})ᶜ
                    ⊆ ({ω : Ωp | G.sup' hGne (fun f => |A f ω|) ≤ RR})ᶜ := by
                  intro ω hω
                  simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at hω ⊢
                  exact fun h => hω (le_trans h hdevle)
                refine le_trans (MeasureTheory.measureReal_mono hincl) ?_
                linarith [hsum', hge]
        have hcomp : ({ω : Ωp | ∀ f ∈ G, |A f ω| ≤ B})ᶜ
            ⊆ ({ω : Ωp | G.sup' hGne (fun f => |A f ω|) ≤ B})ᶜ := by
          intro ω hω
          simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at hω ⊢
          intro hsup
          exact hω (fun f hf => le_trans (Finset.le_sup' (fun f => |A f ω|) hf) hsup)
        exact le_trans (MeasureTheory.measureReal_mono hcomp) hmain
  have hsum := MeasureTheory.measureReal_add_measureReal_compl (μ := μ) hSmeas
  rw [hone] at hsum
  linarith
  /- @proof-region region.target-node.session.7ae138fd2a3eec59 end -/

end
end Statlib.Imported

