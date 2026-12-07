import Statlib.Nonparametric.Vocabulary.FunctionClasses
import Statlib.Nonparametric.Vocabulary.Risk
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_2087767098_7695330e_460d7da6
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_614886114_352f1d3e_4f07b354
import ProverJobs.e2e_r6_drep1_20261207.ExternalNodes.Node_db4d645b77957b8d955d

namespace PaperProofTasks.e2e_r6_drep1_20261207


open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.e2e_r6_drep1_20261207.Statlib.Imported
open Statlib.Nonparametric.Vocabulary

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_1692328963_d4d34168 : ∀ {𝒳 : Type*} [MeasurableSpace 𝒳]
    (Px : Measure 𝒳) (hPx : IsProbabilityMeasure Px)
    (𝓕 : FunctionClass 𝒳) (f0 : 𝒳 → ℝ) (b1 : ℝ)
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp) (hμ : IsProbabilityMeasure μ)
    (X : Ωp → Fin n → Fin m → 𝒳) (φ : ℝ → ℝ) (rstar : ℝ)
    (h𝓕 : IsMeasurableClass 𝓕) (hf0 : Measurable f0)
    (hb1_pos : 0 < b1) (hb1_f0 : ∀ x, |f0 x| ≤ b1)
    (hb1_class : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ b1)
    (hX_meas : ∀ p : Fin n × Fin m, Measurable (fun ω => X ω p.1 p.2))
    (hX_indep : iIndepFun (fun p : Fin n × Fin m => fun ω => X ω p.1 p.2) μ)
    (hX_law : ∀ p : Fin n × Fin m, μ.map (fun ω => X ω p.1 p.2) = Px)
    (hrstar : 0 < rstar)
    (hfix : ∀ (ρ' : ℝ), b1 ^ 2 * rstar ≤ ρ' →
      ∀ t : Finset {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ'},
        ∫ ω, localizedRademacherFiniteAverage Px 𝓕 f0 ρ' (X ω) t ∂μ
          ≤ b1 * φ (ρ' / b1 ^ 2))
    (ρ : ℝ) (hρ : b1 ^ 2 * rstar ≤ ρ)
    (β : ℝ) (hβ : 0 ≤ β)
    (u : Fin n → 𝒳 → ℝ) (hu : ∀ i, Measurable (u i))
    (s : Finset {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ}),
    ∫ ω, (if h : s.Nonempty then
        s.sup' h (fun f =>
          |((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ i : Fin n, ∑ j : Fin m,
                (SignType.sign (u i (X ω i j)) * min |u i (X ω i j)| β) *
                  (f.1 (X ω i j) - f0 (X ω i j))
            - (n : ℝ)⁻¹ * ∑ i : Fin n,
                ∫ x, (SignType.sign (u i x) * min |u i x| β) * (f.1 x - f0 x) ∂Px|)
      else 0) ∂μ
      ≤ 4 * β * b1 * φ (ρ / b1 ^ 2) := by
  /- @proof-region region.target-node.session.7eeb6ed817f4e1dc begin -/
  intro 𝒳 hms𝒳 Px hPx 𝓕 f0 b1 n m hn hm Ωp hmsΩ μ hμ X φ rstar h𝓕 hf0 hb1_pos hb1_f0
    hb1_class hX_meas hX_indep hX_law hrstar hfix ρ hρ β hβ u hu s
  classical
  have hA :
      (∫ ω, (if h : s.Nonempty then
          s.sup' h (fun f =>
            |((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ i : Fin n, ∑ j : Fin m,
                  (SignType.sign (u i (X ω i j)) * min |u i (X ω i j)| β) *
                    (f.1 (X ω i j) - f0 (X ω i j))
              - (n : ℝ)⁻¹ *
                  ∑ i : Fin n,
                    ∫ x, (SignType.sign (u i x) * min |u i x| β) * (f.1 x - f0 x) ∂Px|)
        else 0) ∂μ)
      ≤ 2 * (∫ ω, ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
          ∑ σ : Fin n → Fin m → Bool,
            (if h : s.Nonempty then
              s.sup' h (fun f =>
                |((n : ℝ) * (m : ℝ))⁻¹ *
                    ∑ i : Fin n, ∑ j : Fin m,
                      repeatedMeasuresRademacherSign (σ i j) *
                        (SignType.sign (u i (X ω i j)) * min |u i (X ω i j)| β) *
                          (f.1 (X ω i j) - f0 (X ω i j))|)
            else 0) ∂μ) :=
    statopia_math_node_2087767098_7695330e Px hPx 𝓕 f0 b1 n m hn hm μ hμ X β u ρ s h𝓕 hf0
      hb1_pos hb1_f0 hb1_class hX_meas hX_indep hX_law hβ hu
  have hB1 :
      (∫ ω, ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
          ∑ σ : Fin n → Fin m → Bool,
            (if h : s.Nonempty then
              s.sup' h (fun f =>
                |((n : ℝ) * (m : ℝ))⁻¹ *
                    ∑ i : Fin n, ∑ j : Fin m,
                      repeatedMeasuresRademacherSign (σ i j) *
                        (SignType.sign (u i (X ω i j)) * min |u i (X ω i j)| β) *
                          (f.1 (X ω i j) - f0 (X ω i j))|)
            else 0) ∂μ)
      ≤ 2 * β * (∫ ω, localizedRademacherFiniteAverage Px 𝓕 f0 ρ (X ω) s ∂μ) :=
    (statopia_math_node_614886114_352f1d3e Px hPx 𝓕 h𝓕 f0 hf0 b1 hb1_pos hb1_f0 hb1_class
      n m hn hm μ hμ X hX_meas β hβ u hu ρ s).2
  have hB2 :
      (∫ ω, localizedRademacherFiniteAverage Px 𝓕 f0 ρ (X ω) s ∂μ)
        ≤ b1 * φ (ρ / b1 ^ 2) :=
    hfix ρ hρ s
  calc
    (∫ ω, (if h : s.Nonempty then
        s.sup' h (fun f =>
          |((n : ℝ) * (m : ℝ))⁻¹ *
              ∑ i : Fin n, ∑ j : Fin m,
                (SignType.sign (u i (X ω i j)) * min |u i (X ω i j)| β) *
                  (f.1 (X ω i j) - f0 (X ω i j))
            - (n : ℝ)⁻¹ *
                ∑ i : Fin n,
                  ∫ x, (SignType.sign (u i x) * min |u i x| β) * (f.1 x - f0 x) ∂Px|)
      else 0) ∂μ)
        ≤ 2 * (∫ ω, ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
            ∑ σ : Fin n → Fin m → Bool,
              (if h : s.Nonempty then
                s.sup' h (fun f =>
                  |((n : ℝ) * (m : ℝ))⁻¹ *
                      ∑ i : Fin n, ∑ j : Fin m,
                        repeatedMeasuresRademacherSign (σ i j) *
                          (SignType.sign (u i (X ω i j)) * min |u i (X ω i j)| β) *
                            (f.1 (X ω i j) - f0 (X ω i j))|)
              else 0) ∂μ) := hA
    _ ≤ 2 * (2 * β * (∫ ω, localizedRademacherFiniteAverage Px 𝓕 f0 ρ (X ω) s ∂μ)) :=
        mul_le_mul_of_nonneg_left hB1 (by norm_num : (0 : ℝ) ≤ 2)
    _ ≤ 2 * (2 * β * (b1 * φ (ρ / b1 ^ 2))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
        exact mul_le_mul_of_nonneg_left hB2 (by linarith [hβ] : (0 : ℝ) ≤ 2 * β)
    _ = 4 * β * b1 * φ (ρ / b1 ^ 2) := by ring
  /- @proof-region region.target-node.session.7eeb6ed817f4e1dc end -/

end

end Statlib.Imported

