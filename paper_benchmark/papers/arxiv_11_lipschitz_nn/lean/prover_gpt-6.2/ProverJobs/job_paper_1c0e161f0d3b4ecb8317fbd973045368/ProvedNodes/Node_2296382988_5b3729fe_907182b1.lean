import ProverJobs.job_paper_1c0e161f0d3b4ecb8317fbd973045368.Vocabulary
import ProverJobs.job_paper_1c0e161f0d3b4ecb8317fbd973045368.Base

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.MultivariateReset
open Statlib.Imported.MultivariateReset.ReLUNet
open MultivariateReset

namespace Statlib.Imported
open scoped BigOperators
noncomputable section
open MultivariateReset

set_option autoImplicit false in
theorem ssnp_layer_maximum_5b3729fe : ∀ (din dout D : ℕ) (N : ReLUNet din dout D) (k : Fin (D + 1)),
    ∃ (I : Finset (Fin (N.p (k.val + 1)))) (J : Finset (Fin (N.p k.val))),
      N.admissible (k.val + 1) I ∧
      N.admissible k.val J ∧
      N.layerSSNP k = N.submatrixNorm k I J ∧
      (∀ (I' : Finset (Fin (N.p (k.val + 1)))) (J' : Finset (Fin (N.p k.val))),
        N.admissible (k.val + 1) I' → N.admissible k.val J' →
          N.submatrixNorm k I' J' ≤ N.layerSSNP k) := by
  /- @proof-region region.target-node.session.951c46753b5913e9 begin -/
  intro din dout D N k
  classical
  have admissible_exists (l : ℕ) : ∃ I, N.admissible l I := by
    cases l with
    | zero => exact ⟨Finset.univ, rfl⟩
    | succ l =>
      by_cases h : l < D
      · refine ⟨∅, ?_⟩
        simp only [ReLUNet.admissible, dif_pos h]
        intro i j hi
        exact (Finset.notMem_empty i hi).elim
      · exact ⟨Finset.univ, by simp [ReLUNet.admissible, h]⟩
  let S : Set ℝ := {a | ∃ (I : Finset (Fin (N.p (k.val + 1))))
      (J : Finset (Fin (N.p k.val))),
      N.admissible (k.val + 1) I ∧ N.admissible k.val J ∧ a = N.submatrixNorm k I J}
  let f : Finset (Fin (N.p (k.val + 1))) × Finset (Fin (N.p k.val)) → ℝ :=
    fun p => N.submatrixNorm k p.1 p.2
  have hfin : S.Finite := by
    apply (Set.finite_range f).subset
    rintro a ⟨I, J, _, _, rfl⟩
    exact Set.mem_range.mpr ⟨(I, J), rfl⟩
  have hne : S.Nonempty := by
    obtain ⟨I, hI⟩ := admissible_exists (k.val + 1)
    obtain ⟨J, hJ⟩ := admissible_exists k.val
    exact ⟨N.submatrixNorm k I J, I, J, hI, hJ, rfl⟩
  have hmem : sSup S ∈ S := hne.csSup_mem hfin
  obtain ⟨I, J, hI, hJ, hEq⟩ := hmem
  refine ⟨I, J, hI, hJ, hEq, ?_⟩
  intro I' J' hI' hJ'
  exact le_csSup hfin.bddAbove (show N.submatrixNorm k I' J' ∈ S from ⟨I', J', hI', hJ', rfl⟩)
  /- @proof-region region.target-node.session.951c46753b5913e9 end -/

end

end Statlib.Imported
