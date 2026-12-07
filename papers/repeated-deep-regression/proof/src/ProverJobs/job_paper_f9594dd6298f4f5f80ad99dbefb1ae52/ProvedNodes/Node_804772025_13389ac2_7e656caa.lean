import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Vocabulary
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_3259072478_b50e312f_5881ae95
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_435110320_3712a3eb_2e909349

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
theorem statopia_math_node_804772025_13389ac2 : ∀ (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    (Px : Measure 𝒳) (hPx : IsProbabilityMeasure Px)
    (𝓕 : FunctionClass 𝒳) (f0 : 𝒳 → ℝ) (b1 beta rstar r : ℝ)
    (h𝓕meas : IsMeasurableClass 𝓕) (hf0meas : Measurable f0)
    (hb1 : 0 < b1)
    (hf0bound : ∀ x : 𝒳, |f0 x| ≤ b1)
    (h𝓕bound : IsUniformlyBoundedClass 𝓕 b1)
    (hbeta : 0 ≤ beta) (hrstar : 0 < rstar) (hr : b1 ^ 2 * rstar ≤ r)
    (φ : ℝ → ℝ) (hφsubroot : IsSubRootFrom φ rstar) (hφfix : φ rstar ≤ rstar)
    {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp) (hμ : IsProbabilityMeasure μ)
    (X : Ωp → Fin n → Fin m → 𝒳) (a : Ωp → Fin n → Fin m → ℝ)
    (hXmeas : ∀ p : Fin n × Fin m, Measurable (fun ω => X ω p.1 p.2))
    (hameas : ∀ p : Fin n × Fin m, Measurable (fun ω => a ω p.1 p.2))
    (haintegrable : ∀ p : Fin n × Fin m, Integrable (fun ω => a ω p.1 p.2) μ)
    (hamean : ∀ p : Fin n × Fin m, ∫ ω, a ω p.1 p.2 ∂μ = 0)
    (habound : ∀ p : Fin n × Fin m, ∀ᵐ ω ∂μ, |a ω p.1 p.2| ≤ 2 * beta)
    (hpairindep : iIndepFun
      (fun p : Fin n × Fin m => fun ω => (a ω p.1 p.2, X ω p.1 p.2)) μ)
    (haindep : Indep
      (MeasurableSpace.comap (fun ω => fun p : Fin n × Fin m => a ω p.1 p.2)
        (inferInstance : MeasurableSpace (Fin n × Fin m → ℝ)))
      (designBlock X) μ)
    (hfix : ∀ (ρ : ℝ), rstar ≤ ρ → ∀ G : Finset (𝒳 → ℝ), (∀ f ∈ G, f ∈ 𝓕) →
      (∀ f ∈ G, integratedSquaredError Px f f0 ≤ b1 ^ 2 * ρ) →
      ∫ ω, (if hne : G.Nonempty then
          ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
            ∑ σ : Fin n → Fin m → Bool,
              G.sup' hne (fun f =>
                |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                  repeatedMeasuresRademacherSign (σ i j) *
                    (f (X ω i j) - f0 (X ω i j))|)
        else 0) ∂μ ≤ b1 * φ ρ)
    (G : Finset (𝒳 → ℝ)) (hG : ∀ f ∈ G, f ∈ 𝓕),
    ∫ ω, (if hne : G.Nonempty then
        G.sup' hne (fun f =>
          |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            a ω i j * (f (X ω i j) - f0 (X ω i j)) /
              (integratedSquaredError Px f f0 + r)|)
      else 0) ∂μ
      ≤ 64 * beta * b1 * φ (r / b1 ^ 2) / r := by
  /- @proof-region region.target-node.session.6ba43197fb44671b begin -/
  intro n m hn hm 𝒳 inst𝒳 Px hPx 𝓕 f0 b1 beta rstar r h𝓕meas hf0meas hb1 hf0bound h𝓕bound
    hbeta hrstar hr φ hφsubroot hφfix Ωp instΩp μ hμ X a hXmeas hameas haintegrable hamean
    habound hpairindep haindep hfix G hG
  have hrpos : 0 < r := lt_of_lt_of_le (mul_pos (pow_pos hb1 2) hrstar) hr
  have hρ0 : rstar ≤ r / b1 ^ 2 := by
    rw [le_div_iff₀ (pow_pos hb1 2), mul_comm]
    exact hr
  have hφnn : 0 ≤ φ (r / b1 ^ 2) := by
    have hs : 0 < Real.sqrt (r / b1 ^ 2) := Real.sqrt_pos.2 (lt_of_lt_of_le hrstar hρ0)
    have h0 : 0 ≤ φ (r / b1 ^ 2) / Real.sqrt (r / b1 ^ 2) := hφsubroot.1 _ hρ0
    rcases div_nonneg_iff.mp h0 with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · exact absurd h (not_le.mpr hs)
  have hSymm := statopia_math_node_3259072478_b50e312f n m hn hm Px 𝓕 f0 b1 beta r
    h𝓕meas hf0meas hb1 hf0bound h𝓕bound hbeta hrpos μ hμ X a hXmeas hameas
    haintegrable hamean habound hpairindep haindep G hG
  have hpeel : ∫ ω, (if hne : G.Nonempty then
      ((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ *
        ∑ σ : Fin n → Fin m → Bool,
          G.sup' hne (fun f =>
            |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) *
                ((f (X ω i j) - f0 (X ω i j)) /
                  (integratedSquaredError Px f f0 + r))|)
    else 0) ∂μ ≤ 8 * b1 * φ (r / b1 ^ 2) / r :=
    statopia_math_node_435110320_3712a3eb Px hPx 𝓕 h𝓕meas f0 hf0meas b1 hb1 hf0bound h𝓕bound
      n m hn hm μ hμ X (fun i j => hXmeas ⟨i, j⟩) rstar hrstar φ hφsubroot hφfix r hr hfix G hG
  refine le_trans hSymm ?_
  refine le_trans (mul_le_mul_of_nonneg_left hpeel (by linarith : (0:ℝ) ≤ 4 * beta)) ?_
  have hX : 0 ≤ beta * b1 * φ (r / b1 ^ 2) / r :=
    div_nonneg (mul_nonneg (mul_nonneg hbeta hb1.le) hφnn) hrpos.le
  calc 4 * beta * (8 * b1 * φ (r / b1 ^ 2) / r)
      = 32 * (beta * b1 * φ (r / b1 ^ 2) / r) := by ring
    _ ≤ 64 * (beta * b1 * φ (r / b1 ^ 2) / r) := by linarith
    _ = 64 * beta * b1 * φ (r / b1 ^ 2) / r := by ring
  /- @proof-region region.target-node.session.6ba43197fb44671b end -/

end
end Statlib.Imported

