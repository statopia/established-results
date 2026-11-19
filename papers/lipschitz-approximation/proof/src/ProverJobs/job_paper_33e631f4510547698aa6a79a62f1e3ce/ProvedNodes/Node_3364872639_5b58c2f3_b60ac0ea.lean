import Lean
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Vocabulary
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Base

namespace PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNP then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNP))
open _root_.PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_3364872639_5b58c2f3 : ∀ (m : ℕ) (hm : 1 ≤ m) (v : Fin m → ℝ),
    (Set.Finite {x : ℝ | ∃ j : Fin m, x = v j} ∧
      Set.Nonempty {x : ℝ | ∃ j : Fin m, x = v j} ∧
      BddAbove {x : ℝ | ∃ j : Fin m, x = v j} ∧
      sSup {x : ℝ | ∃ j : Fin m, x = v j} =
        Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ v) ∧
    (∀ (ι : Type) [Fintype ι] [Nonempty ι] (u : ι → ℝ),
      sSup {x : ℝ | ∃ i : ι, x = u i} = Finset.univ.sup' Finset.univ_nonempty u) ∧
    (∀ (ι : Type) [Fintype ι] [Nonempty ι] (c : ℝ),
      sSup {x : ℝ | ∃ i : ι, x = c} = c) ∧
    (∀ c : ℝ, sSup {x : ℝ | ∃ j : Fin m, x = c} = c) := by
  /- @proof-region region.target-node.session.cba6b0b0a81903e4 begin -/
  intro m hm v
  have huniv_ne : ∀ (ι : Type) [Fintype ι], Nonempty ι → (Finset.univ : Finset ι).Nonempty := by
    intro ι hf hn
    obtain ⟨i⟩ := hn
    exact ⟨i, Finset.mem_univ i⟩
  have hfin : ∀ (ι : Type) [Fintype ι] (u : ι → ℝ),
      Set.Finite {x : ℝ | ∃ i : ι, x = u i} := by
    intro ι hf u
    refine Set.Finite.ofFinset (Finset.univ.image u) ?_
    intro x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  have hnonempty : ∀ (ι : Type) [Fintype ι], Nonempty ι → ∀ u : ι → ℝ,
      Set.Nonempty {x : ℝ | ∃ i : ι, x = u i} := by
    intro ι hf hn u
    obtain ⟨i⟩ := hn
    exact ⟨u i, i, rfl⟩
  have hbdd : ∀ (ι : Type) [Fintype ι] (u : ι → ℝ) (H : (Finset.univ : Finset ι).Nonempty),
      BddAbove {x : ℝ | ∃ i : ι, x = u i} := by
    intro ι hf u H
    refine ⟨Finset.univ.sup' H u, ?_⟩
    rintro x ⟨i, rfl⟩
    exact (Finset.le_sup'_iff H).2 ⟨i, Finset.mem_univ i, le_rfl⟩
  have hsup : ∀ (ι : Type) [Fintype ι] (u : ι → ℝ) (H : (Finset.univ : Finset ι).Nonempty),
      sSup {x : ℝ | ∃ i : ι, x = u i} = Finset.univ.sup' H u := by
    intro ι hf u H
    refine le_antisymm ?_ ?_
    · refine csSup_le ?_ ?_
      · obtain ⟨i, _⟩ := H
        exact ⟨u i, i, rfl⟩
      · rintro x ⟨i, rfl⟩
        exact (Finset.le_sup'_iff H).2 ⟨i, Finset.mem_univ i, le_rfl⟩
    · exact (Finset.sup'_le_iff H u).2 (fun i _ => le_csSup (hbdd ι u H) ⟨i, rfl⟩)
  have hsup_ne : ∀ (ι : Type) [Fintype ι] (u : ι → ℝ)
      (H1 H2 : (Finset.univ : Finset ι).Nonempty),
      Finset.univ.sup' H1 u = Finset.univ.sup' H2 u := by
    intro ι hf u H1 H2
    refine le_antisymm ?_ ?_
    · exact (Finset.sup'_le_iff H1 u).2
        (fun i _ => (Finset.le_sup'_iff H2).2 ⟨i, Finset.mem_univ i, le_rfl⟩)
    · exact (Finset.sup'_le_iff H2 u).2
        (fun i _ => (Finset.le_sup'_iff H1).2 ⟨i, Finset.mem_univ i, le_rfl⟩)
  have hconst : ∀ (ι : Type) [Fintype ι] (H : (Finset.univ : Finset ι).Nonempty) (c : ℝ),
      Finset.univ.sup' H (fun _ => c) = c := by
    intro ι hf H c
    refine le_antisymm ?_ ?_
    · exact (Finset.sup'_le_iff H (fun _ => c)).2 (fun _ _ => le_rfl)
    · refine (Finset.le_sup'_iff H).2 ?_
      obtain ⟨i, _⟩ := H
      exact ⟨i, Finset.mem_univ i, le_rfl⟩
  have H0 : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨⟨hfin (Fin m) v, hnonempty (Fin m) ⟨⟨0, by omega⟩⟩ v, hbdd (Fin m) v H0,
    hsup (Fin m) v H0⟩, ?_, ?_, ?_⟩
  · intro ι hf hn u
    exact (hsup ι u (huniv_ne ι hn)).trans (hsup_ne ι u (huniv_ne ι hn) Finset.univ_nonempty)
  · intro ι hf hn c
    exact (hsup ι (fun _ => c) (huniv_ne ι hn)).trans (hconst ι (huniv_ne ι hn) c)
  · intro c
    exact (hsup (Fin m) (fun _ => c) H0).trans (hconst (Fin m) H0 c)
  /- @proof-region region.target-node.session.cba6b0b0a81903e4 end -/

end Statlib.Imported

