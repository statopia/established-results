import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Vocabulary
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_3619813609_0502b41d_d862fe07
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_4132921974_a3a12156_80ef8cde
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ExternalNodes.Node_6515c10a3b2a6920f75d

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
theorem statopia_math_node_1211320015_71339aca : ∀ {𝒳 : Type*} [MeasurableSpace 𝒳]
    {Ωp : Type*} [MeasurableSpace Ωp]
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (μ : Measure Ωp) (hμ : IsProbabilityMeasure μ)
    (Px : Measure 𝒳) (hPx : IsProbabilityMeasure Px)
    (𝓕 : FunctionClass 𝒳) (f0 : 𝒳 → ℝ)
    (b1 beta r : ℝ) (hb1 : 0 < b1) (hbeta : 0 ≤ beta) (hr : 0 < r)
    (hf0_meas : Measurable f0)
    (hF_meas : IsMeasurableClass 𝓕)
    (hf0_bound : ∀ x, |f0 x| ≤ b1)
    (hF_bound : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ b1)
    (X : Ωp → Fin n → Fin m → 𝒳)
    (a : Ωp → Fin n → Fin m → ℝ)
    (σ : Ωp → Fin n → Fin m → ℝ)
    (hX_meas : ∀ i j, Measurable (fun ω => X ω i j))
    (hX_ind : iIndepFun (fun p : Fin n × Fin m => fun ω => X ω p.1 p.2) μ)
    (hX_law : ∀ p : Fin n × Fin m, μ.map (fun ω => X ω p.1 p.2) = Px)
    (ha_meas : ∀ i j, Measurable (fun ω => a ω i j))
    (ha_int : ∀ i j, Integrable (fun ω => a ω i j) μ)
    (ha_mean : ∀ i j, ∫ ω, a ω i j ∂μ = 0)
    (ha_ind : iIndepFun (fun p : Fin n × Fin m => fun ω => a ω p.1 p.2) μ)
    (ha_bound : ∀ i j, ∀ᵐ ω ∂μ, |a ω i j| ≤ 2 * beta)
    (haX_ind : Indep (noiseBlock a) (designBlock X) μ)
    (hsig_meas : ∀ i j, Measurable (fun ω => σ ω i j))
    (hsig_rad : ∀ i j ω, σ ω i j = 1 ∨ σ ω i j = -1)
    (hsig_law : ∀ i j, μ.real {ω | σ ω i j = 1} = (1 / 2 : ℝ))
    (hsig_ind : iIndepFun (fun p : Fin n × Fin m => fun ω => σ ω p.1 p.2) μ)
    (hsig_aX_ind : Indep (noiseBlock σ)
      (MeasurableSpace.comap
        (fun ω => fun p : Fin n × Fin m => (a ω p.1 p.2, X ω p.1 p.2))
        (inferInstance : MeasurableSpace (Fin n × Fin m → ℝ × 𝒳))) μ)
    (G : Finset (𝒳 → ℝ)) (hG : ∀ f ∈ G, f ∈ 𝓕),
    ∫ ω, (⨆ f ∈ G, |((n : ℝ) * (m : ℝ))⁻¹ *
        ∑ i : Fin n, ∑ j : Fin m,
          a ω i j * (f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)|) ∂μ
      ≤ 8 * beta * ∫ ω, (⨆ f ∈ G, |((n : ℝ) * (m : ℝ))⁻¹ *
        ∑ i : Fin n, ∑ j : Fin m,
          σ ω i j * (f (X ω i j) - f0 (X ω i j)) /
            (integratedSquaredError Px f f0 + r)|) ∂μ := by
  /- @proof-region region.target-node.session.63abf2a598d40db9 begin -/
  intro 𝒳 h𝒳 Ωp hΩp n m hn hm μ hμ Px hPx 𝓕 f0 b1 beta r hb1 hbeta hr hf0_meas hF_meas hf0_bound hF_bound X a σ hX_meas hX_ind hX_law ha_meas ha_int ha_mean ha_ind ha_bound haX_ind hsig_meas hsig_rad hsig_law hsig_ind hsig_aX_ind G hG
  set A := ∫ ω, (⨆ f ∈ G, |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, a ω i j * (f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)|) ∂μ with hA
  set M := ∫ ω, (⨆ f ∈ G, |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, σ ω i j * a ω i j * (f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)|) ∂μ with hM
  set S := ∫ ω, (⨆ f ∈ G, |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, σ ω i j * (f (X ω i j) - f0 (X ω i j)) / (integratedSquaredError Px f f0 + r)|) ∂μ with hS
  have h1 : A ≤ 2 * M := by
    rw [hA, hM]
    exact statopia_math_node_3619813609_0502b41d n m hn hm Px 𝓕 f0 b1 beta r hb1 hbeta hr hf0_meas hF_meas hf0_bound hF_bound μ hμ X a σ hX_meas hX_ind hX_law ha_meas ha_int ha_mean ha_ind ha_bound haX_ind hsig_meas hsig_rad hsig_aX_ind G hG
  have h2 : M ≤ 4 * beta * S := by
    rw [hM, hS]
    exact statopia_math_node_4132921974_a3a12156 n m hn hm μ hμ Px hPx 𝓕 f0 b1 beta r hb1 hbeta hr hf0_meas hF_meas hf0_bound hF_bound X a σ hX_meas hX_ind hX_law ha_meas ha_int ha_mean ha_ind ha_bound haX_ind hsig_meas hsig_rad hsig_law hsig_ind hsig_aX_ind G hG
  nlinarith [h1, h2]
  /- @proof-region region.target-node.session.63abf2a598d40db9 end -/

end
end Statlib.Imported

