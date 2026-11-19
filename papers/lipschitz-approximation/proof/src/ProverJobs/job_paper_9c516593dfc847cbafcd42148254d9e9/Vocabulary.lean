import Lean
import Mathlib

namespace PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9

-- Shared append-only definitions for the root theorem and every Math node.
-- Node Formalize may add def/abbrev/structure/class/inductive declarations here.

/-- The centered second-difference operator along the coordinate `k`,
`Δ_{k,h_k} g x = g x - (1/2) g (x - (h k / 2) e_k) - (1/2) g (x + (h k / 2) e_k)`,
where `e_k = Pi.single k 1`. -/
noncomputable def holderDelta {d : ℕ} (h : Fin d → ℝ) (k : Fin d)
    (g : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  fun x => g x - (1 / 2) * g (x - (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ))
    - (1 / 2) * g (x + (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ))

/-- The iterated product `∏_{j ∈ l} Δ_{j,h_j}` of centered second-difference operators,
with the empty list acting as the identity. -/
noncomputable def iterHolderDelta {d : ℕ} (h : Fin d → ℝ) (l : List (Fin d))
    (g : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  l.foldr (fun k u => holderDelta h k u) g

/-- The classical (two-sided, ambient) partial derivative of `g` along the coordinate `j`:
`∂_j g x = (fderiv ℝ g x) e_j`, with `e_j = Pi.single j 1`. -/
noncomputable def partialDeriv {d : ℕ} (g : (Fin d → ℝ) → ℝ) (j : Fin d) :
    (Fin d → ℝ) → ℝ :=
  fun x => fderiv ℝ g x (Pi.single j (1 : ℝ))

/-- The classical (two-sided, ambient) mixed partial derivative `∂^m g` attached to the
multi-index `m : ℕ₀^d`, obtained by folding `partialDeriv` along the coordinate list of `m`
(the coordinates in increasing order, each repeated according to its multiplicity). -/
noncomputable def mixedPartial {d : ℕ} (g : (Fin d → ℝ) → ℝ) (m : Fin d → ℕ) :
    (Fin d → ℝ) → ℝ :=
  ((List.finRange d).flatMap (fun k => List.replicate (m k) k)).foldr
    (fun j u => partialDeriv u j) g

