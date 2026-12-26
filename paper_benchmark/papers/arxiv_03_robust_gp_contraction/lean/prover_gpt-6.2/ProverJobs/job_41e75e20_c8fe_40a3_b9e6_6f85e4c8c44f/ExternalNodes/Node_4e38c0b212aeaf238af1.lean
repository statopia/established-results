import ProverJobs.job_41e75e20_c8fe_40a3_b9e6_6f85e4c8c44f.Base

-- External DAG node: ext_model_2 (AXIOM)
example : Prop := (open Statlib.Imported MeasureTheory in (open scoped ENNReal in (∀ (d : ℕ) (PX : ProbabilityMeasure (Theorem1Design d))
    (sigma : ℝ) (hsigma : 0 < sigma)
    (F : Set (Theorem1Regression d))
    (hF : ∀ g : F, MemLp (g.1 : Theorem1Design d → ℝ) 2
      (PX : Measure (Theorem1Design d)))
    (f f0 : F) (F0 : ℝ) (hF0 : 0 < F0)
    (hf0 : ∀ x : Theorem1Design d, |f0.1 x| ≤ F0),
    let mu : Measure (Theorem1Design d) := PX
    let Pf := theorem1ObservationLaw mu sigma f.1
    let Pf0 := theorem1ObservationLaw mu sigma f0.1
    let supDiff : ℝ≥0∞ := ⨆ x : Theorem1Design d, ENNReal.ofReal |f.1 x - f0.1 x|
    (∀ lam : ℝ, 0 < lam →
      (if (∫⁻ z, (Pf0.rnDeriv Pf z).rpow (1 + lam) ∂Pf) = ⊤ then (⊤ : ℝ≥0∞)
       else ENNReal.ofReal (theorem1Renyi (1 + lam) Pf0 Pf)) ≤
        ENNReal.ofReal ((1 + lam) / (2 * sigma ^ 2)) * supDiff ^ 2) ∧
    (∀ bound : ℝ, 0 < bound →
      (∀ x : Theorem1Design d, max |f.1 x| |f0.1 x| ≤ bound) →
      ∀ lam : ℝ, lam ∈ Set.Ioo (0 : ℝ) 1 →
        (lam / 2) * Real.exp (-2 * bound ^ 2 * lam * (1 - lam)) *
          (∫ x, (f.1 x - f0.1 x) ^ 2 ∂mu) ≤ theorem1Renyi lam Pf Pf0))))
axiom ext_lemma_20_linking_renyi_to_l2_and_l_norms_with_4e38c0b2 : (open Statlib.Imported MeasureTheory in (open scoped ENNReal in (∀ (d : ℕ) (PX : ProbabilityMeasure (Theorem1Design d))
    (sigma : ℝ) (hsigma : 0 < sigma)
    (F : Set (Theorem1Regression d))
    (hF : ∀ g : F, MemLp (g.1 : Theorem1Design d → ℝ) 2
      (PX : Measure (Theorem1Design d)))
    (f f0 : F) (F0 : ℝ) (hF0 : 0 < F0)
    (hf0 : ∀ x : Theorem1Design d, |f0.1 x| ≤ F0),
    let mu : Measure (Theorem1Design d) := PX
    let Pf := theorem1ObservationLaw mu sigma f.1
    let Pf0 := theorem1ObservationLaw mu sigma f0.1
    let supDiff : ℝ≥0∞ := ⨆ x : Theorem1Design d, ENNReal.ofReal |f.1 x - f0.1 x|
    (∀ lam : ℝ, 0 < lam →
      (if (∫⁻ z, (Pf0.rnDeriv Pf z).rpow (1 + lam) ∂Pf) = ⊤ then (⊤ : ℝ≥0∞)
       else ENNReal.ofReal (theorem1Renyi (1 + lam) Pf0 Pf)) ≤
        ENNReal.ofReal ((1 + lam) / (2 * sigma ^ 2)) * supDiff ^ 2) ∧
    (∀ bound : ℝ, 0 < bound →
      (∀ x : Theorem1Design d, max |f.1 x| |f0.1 x| ≤ bound) →
      ∀ lam : ℝ, lam ∈ Set.Ioo (0 : ℝ) 1 →
        (lam / 2) * Real.exp (-2 * bound ^ 2 * lam * (1 - lam)) *
          (∫ x, (f.1 x - f0.1 x) ^ 2 ∂mu) ≤ theorem1Renyi lam Pf Pf0))))
