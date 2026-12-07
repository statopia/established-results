import Statlib.Nonparametric.Vocabulary.Loss
import Lean
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Vocabulary
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Base
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.ProvedNodes.Node_3151990935_ee482c0e_c67e727c
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.ProvedNodes.Node_916710997_cdd72b3e_fefaed6c

namespace PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open Statlib.Nonparametric.Vocabulary

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_1960230693_571483dc : ∀ {Ωs : Type*} [MeasurableSpace Ωs]
    {Ωp : Type*} [MeasurableSpace Ωp]
    (μ : Measure Ωp) (hμ : IsProbabilityMeasure μ)
    (Px : Measure Ωs) (hPx : IsProbabilityMeasure Px)
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (X : Ωp → Fin n → Fin m → Ωs)
    (hX_meas : ∀ i j, Measurable (fun ω => X ω i j))
    (hX_indep : iIndepFun (fun p : Fin n × Fin m => fun ω => X ω p.1 p.2) μ)
    (hX_law : ∀ p : Fin n × Fin m, μ.map (fun ω => X ω p.1 p.2) = Px)
    (f0 : Ωs → ℝ) (hf0_meas : Measurable f0)
    (b1 : ℝ) (hb1 : 0 < b1) (hf0_bound : ∀ x, |f0 x| ≤ b1)
    (S : Finset (Ωs → ℝ)) (hS_meas : ∀ f ∈ S, Measurable f)
    (hS_bound : ∀ f ∈ S, ∀ x, |f x| ≤ b1),
    ∫ ω, ((S.sup (fun f : Ωs → ℝ => Real.nnabs ((∫ x, (f x - f0 x) ^ 2 ∂Px)
            - ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                (f (X ω i j) - f0 (X ω i j)) ^ 2)) : ℝ≥0) : ℝ) ∂μ
      ≤ 2 * ∫ ω, (((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹) *
            ∑ σ : Fin n → Fin m → Bool, ((S.sup (fun f : Ωs → ℝ => Real.nnabs
              (((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
                repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j)) ^ 2)) : ℝ≥0) : ℝ)) ∂μ := by
  /- @proof-region region.target-node.session.202ce4dc343a88bc begin -/
  intro Ωs hΩs Ωp hΩp μ hμ Px hPx n m hn hm X hX_meas hX_indep hX_law f0 hf0_meas b1 hb1 hf0_bound S hS_meas hS_bound
  have hJ : ∫ (ω : Ωp), ((S.sup (fun f : Ωs → ℝ => Real.nnabs ((∫ (x : Ωs), (f x - f0 x) ^ 2 ∂Px) - ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j)) ^ 2)) : ℝ≥0) : ℝ) ∂μ
      ≤ ∫ (ω : Ωp), ∫ (ω' : Ωp), ((S.sup (fun f : Ωs → ℝ => Real.nnabs (((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, ((f (X ω' i j) - f0 (X ω' i j)) ^ 2 - (f (X ω i j) - f0 (X ω i j)) ^ 2))) : ℝ≥0) : ℝ) ∂μ ∂μ := by
    exact statopia_math_node_916710997_cdd72b3e μ hμ Px hPx n m hn hm X hX_meas hX_indep hX_law f0 hf0_meas b1 hb1 hf0_bound S hS_meas hS_bound
  have hS : ∫ (ω : Ωp), ∫ (ω' : Ωp), ((S.sup (fun f : Ωs → ℝ => Real.nnabs (((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, ((f (X ω' i j) - f0 (X ω' i j)) ^ 2 - (f (X ω i j) - f0 (X ω i j)) ^ 2))) : ℝ≥0) : ℝ) ∂μ ∂μ
      ≤ 2 * ∫ (ω : Ωp), (((Fintype.card (Fin n → Fin m → Bool) : ℝ))⁻¹ * ∑ σ : Fin n → Fin m → Bool, ((S.sup (fun f : Ωs → ℝ => Real.nnabs (((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j)) ^ 2)) : ℝ≥0) : ℝ)) ∂μ := by
    exact statopia_math_node_3151990935_ee482c0e μ hμ Px hPx n m hn hm X hX_meas hX_indep hX_law f0 hf0_meas b1 hb1 hf0_bound S hS_meas hS_bound
  exact le_trans hJ hS
  /- @proof-region region.target-node.session.202ce4dc343a88bc end -/

end
end Statlib.Imported

