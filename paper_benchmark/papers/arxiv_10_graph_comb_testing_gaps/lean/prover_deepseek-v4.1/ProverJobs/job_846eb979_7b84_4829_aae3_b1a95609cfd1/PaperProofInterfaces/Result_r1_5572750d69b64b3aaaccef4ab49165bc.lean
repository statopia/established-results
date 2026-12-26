import Lean
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.Vocabulary
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.ProvedNodes
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.Base

namespace PaperProofTasks.job_paper_06cd0005d4034a98b67a752138ed305a

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem paper_06cd0005d4034a98b67a752138ed305a :
    ∀ δ : ℝ, 0 < δ → δ < (0.1 : ℝ) →
    ∀ ε : ℝ, 0 < ε → ε < δ →
      (∃ C : ℝ, 0 < C ∧
        ∀ (k : ℕ → ℕ) (μ : ℕ → ℝ),
          (∀ᶠ m : ℕ in atTop, 0 < μ m) →
          (∀ᶠ m : ℕ in atTop,
            (k m : ℝ) ^ 2 / (m : ℝ) ≤ (m : ℝ) ^ (-δ)) →
          (∀ᶠ m : ℕ in atTop,
            μ m ≤ C * (Real.log (m : ℝ)) ^ ((1 - ε) / 2)) →
          ∃ B : ℝ, 0 < B ∧
            ∀ᶠ m : ℕ in atTop,
              LowDegreeSecondMomentBoundedAt m (k m) (μ m)
                (lowDegree ε m) B) ∧
      (∀ (k : ℕ → ℕ) (μ : ℕ → ℝ),
          (∀ᶠ m : ℕ in atTop, 0 < μ m) →
          (∀ᶠ m : ℕ in atTop,
            (Real.log (m : ℝ)) ^ (1 + δ) ≤ (k m : ℝ) ^ 2 / (m : ℝ)) →
          (∃ C : ℝ, 0 < C ∧
            ∀ᶠ m : ℕ in atTop, μ m ≤ C * (m : ℝ) / (k m : ℝ) ^ 2) →
          ∃ B : ℝ, 0 < B ∧
            ∀ᶠ m : ℕ in atTop,
              LowDegreeSecondMomentBoundedAt m (k m) (μ m)
                (lowDegree ε m) B)
:= by
  /- @proof-region region.root.8545948f8999 begin -/
  intro δ hδ _hδ_lt ε hε hε_lt
  constructor
  · obtain ⟨C, hC, H⟩ := regime_one_uniform_bound_12032fc9 δ hδ
    refine ⟨C, hC, ?_⟩
    intro k μ hμ hsparse hμ_bound
    exact H ε hε hε_lt k μ hμ hsparse hμ_bound
  · intro k μ hμ hlower hC
    obtain ⟨C0, hC0, hμ_bound⟩ := hC
    obtain ⟨B, hBpos, _hBeq, hBbound⟩ :=
      regime_two_eventual_bound_9d9515db δ hδ ε hε hε_lt C0 hC0 k μ hμ hlower hμ_bound
    exact ⟨B, hBpos, hBbound⟩
  /- @proof-region region.root.8545948f8999 end -/

end Statlib.Imported

