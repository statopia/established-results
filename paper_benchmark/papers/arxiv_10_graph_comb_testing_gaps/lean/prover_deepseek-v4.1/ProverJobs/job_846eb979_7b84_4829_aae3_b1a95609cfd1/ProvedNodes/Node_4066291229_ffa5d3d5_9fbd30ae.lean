import Lean
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Vocabulary
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Base
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ProvedNodes.Node_4129945489_01d5b028_c6506b2c
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ProvedNodes.Node_791034694_146f2b35_f0d14e85
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ProvedNodes.Node_854192481_6e006167_1a949eff

namespace PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem hermite_projection_norm_identity_ffa5d3d5 : ∀ (m k : ℕ) (hkm : k ≤ m) (μ : ℝ) (D : ℕ),
    ∃ g : (Edge m → ℝ) → ℝ,
      IsOrthogonalPolynomialProjection m k μ D g ∧
        ∫ y : Edge m → ℝ, (g y) ^ 2 ∂(nullMeasure m) =
          ∑ d ∈ Finset.range (D + 1),
            μ ^ (2 * d) / (Nat.factorial d : ℝ) *
              (((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
                ∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
                  ((cliqueEdges m k π ∩ cliqueEdges m k π').ncard : ℝ) ^ d) := by
  /- @proof-region region.target-node.session.49babd51ae2afced begin -/
  intro m k hkm μ D
  obtain ⟨g, hg⟩ := exists_orthogonal_polynomial_projection_01d5b028 m k hkm μ D
  refine ⟨g, hg, ?_⟩
  simpa only [mul_assoc] using
    orthogonal_projection_norm_formula_6e006167 m k hkm μ D g hg
  /- @proof-region region.target-node.session.49babd51ae2afced end -/

end Statlib.Imported

