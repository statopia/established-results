import Lean
import Mathlib

namespace PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41

-- Shared append-only definitions for the root theorem and every Math node.
-- Node Formalize may add def/abbrev/structure/class/inductive declarations here.

namespace LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))

/-- The triangular hat function `ψ(t) = max(0, 1 - |t|)` (i.e. `σ(1 - |t|)` for the ReLU `σ`)
underlying the grid partition of unity. -/
noncomputable def psi (t : ℝ) : ℝ := max 0 (1 - |t|)

/-- The grid weight `Ψ_{τ,K}(x) = ∏_j ψ(K·x_j - τ_j)`, localized around the vertex `x_{τ,K} = τ/K`
of the grid `{0, …, K}^d`. -/
noncomputable def gridWeight (d K : ℕ) (τ : Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ j, psi ((K : ℝ) * x j - (τ j : ℝ))

/-- The grid vertex `x_{τ,K} = τ / K`. -/
noncomputable def gridVertex (d K : ℕ) (τ : Fin d → ℕ) : Fin d → ℝ :=
  fun j => (τ j : ℝ) / (K : ℝ)

/-- The half-open grid cell `Q_{k,K} = ∏_j I_j`, where `I_j = [k_j/K, (k_j+1)/K)` if `k_j < K-1`
and `I_j = [(K-1)/K, 1]` if `k_j = K-1` (the right endpoint `1` being included in that case). -/
noncomputable def gridCell (d K : ℕ) (k : Fin d → ℕ) : Set (Fin d → ℝ) :=
  {x | ∀ j : Fin d, (k j : ℝ) / (K : ℝ) ≤ x j ∧
    (x j < ((k j : ℝ) + 1) / (K : ℝ) ∨ (k j = K - 1 ∧ x j ≤ 1))}

end LNN

