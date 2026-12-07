import Lean
import Mathlib

namespace PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab

-- Shared append-only definitions for the root theorem and every Math node.
-- Node Formalize may add def/abbrev/structure/class/inductive declarations here.

/-- Supremum of a real-valued function over a finite index set, with the empty-supremum
convention `sup ∅ = 0` (needed because `ℝ` has no bottom element, so `Finset.sup` is not
available). For a nonempty `I` this is the maximum of `F` over `I`. -/
noncomputable def finsetSupZero {ι : Type*} (I : Finset ι) (F : ι → ℝ) : ℝ :=
  if h : I.Nonempty then I.sup' h F else 0

