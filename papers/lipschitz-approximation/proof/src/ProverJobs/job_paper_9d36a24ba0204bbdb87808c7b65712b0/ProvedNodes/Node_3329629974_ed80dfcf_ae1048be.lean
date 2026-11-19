import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base

namespace PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36

set_option autoImplicit false in
theorem statopia_math_node_3329629974_ed80dfcf : (∀ (nrows ncols : ℕ) (I I' : Finset (Finset (Fin nrows)))
        (J J' : Finset (Finset (Fin ncols))) (W : Matrix (Fin nrows) (Fin ncols) ℝ),
        0 ≤ ssnpNorm I J W ∧
          (I ⊆ I' → ssnpNorm I J W ≤ ssnpNorm I' J W) ∧
          (J ⊆ J' → ssnpNorm I J W ≤ ssnpNorm I J' W)) ∧
      (∀ (d D : ℕ) (N : Net d D) (I0 : Finset (Finset (Fin d))),
        0 ≤ Net.rhoAux N I0) := by
  /- @proof-region region.target-node.session.f514c47f5de4f646 begin -/
  classical
  have ssnp_nonneg : ∀ {nrows ncols : ℕ} (I : Finset (Finset (Fin nrows)))
      (J : Finset (Finset (Fin ncols))) (W : Matrix (Fin nrows) (Fin ncols) ℝ),
      0 ≤ ssnpNorm I J W := by
    intro nrows ncols I J W
    unfold ssnpNorm
    refine Real.sSup_nonneg ?_
    rintro c ⟨I', _hI', J', _hJ', rfl⟩
    unfold opNormSpectral
    refine Real.sSup_nonneg ?_
    rintro c ⟨x, _hx, rfl⟩
    exact Real.sqrt_nonneg _
  have hbdd : ∀ {nrows ncols : ℕ} (I : Finset (Finset (Fin nrows)))
      (J : Finset (Finset (Fin ncols))) (W : Matrix (Fin nrows) (Fin ncols) ℝ),
      BddAbove {c : ℝ | ∃ I' ∈ I, ∃ J' ∈ J,
        c = opNormSpectral (W.submatrix (fun i : ↥I' => (i : Fin nrows))
          (fun j : ↥J' => (j : Fin ncols)))} := by
    intro nrows ncols I J W
    have hfin : {c : ℝ | ∃ I' ∈ I, ∃ J' ∈ J,
        c = opNormSpectral (W.submatrix (fun i : ↥I' => (i : Fin nrows))
          (fun j : ↥J' => (j : Fin ncols)))}.Finite :=
      (Set.finite_range (fun p : ↥I × ↥J =>
        opNormSpectral (W.submatrix (fun i : ↥(p.1 : Finset (Fin nrows)) => (i : Fin nrows))
          (fun j : ↥(p.2 : Finset (Fin ncols)) => (j : Fin ncols))))).subset (by
            rintro c ⟨I', hI', J', hJ', rfl⟩
            exact ⟨(⟨I', hI'⟩, ⟨J', hJ'⟩), rfl⟩)
    exact hfin.bddAbove
  have csSup_le_of_subset : ∀ {s t : Set ℝ}, 0 ≤ sSup t → BddAbove t → s ⊆ t → sSup s ≤ sSup t := by
    intro s t ht0 hb hst
    by_cases hne : s.Nonempty
    · exact csSup_le_csSup hb hne hst
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      refine Real.sSup_le (by simp) ht0
  refine ⟨?_, ?_⟩
  · intro nrows ncols I I' J J' W
    refine ⟨ssnp_nonneg I J W, ?_, ?_⟩
    · intro hsub
      have hsub' : {c : ℝ | ∃ K ∈ I, ∃ L ∈ J,
          c = opNormSpectral (W.submatrix (fun i : ↥K => (i : Fin nrows))
            (fun j : ↥L => (j : Fin ncols)))} ⊆
          {c : ℝ | ∃ K ∈ I', ∃ L ∈ J,
            c = opNormSpectral (W.submatrix (fun i : ↥K => (i : Fin nrows))
              (fun j : ↥L => (j : Fin ncols)))} := by
        rintro c ⟨K, hK, L, hL, rfl⟩
        exact ⟨K, hsub hK, L, hL, rfl⟩
      exact csSup_le_of_subset (ssnp_nonneg I' J W) (hbdd I' J W) hsub'
    · intro hsub
      have hsub' : {c : ℝ | ∃ K ∈ I, ∃ L ∈ J,
          c = opNormSpectral (W.submatrix (fun i : ↥K => (i : Fin nrows))
            (fun j : ↥L => (j : Fin ncols)))} ⊆
          {c : ℝ | ∃ K ∈ I, ∃ L ∈ J',
            c = opNormSpectral (W.submatrix (fun i : ↥K => (i : Fin nrows))
              (fun j : ↥L => (j : Fin ncols)))} := by
        rintro c ⟨K, hK, L, hL, rfl⟩
        exact ⟨K, hK, L, hsub hL, rfl⟩
      exact csSup_le_of_subset (ssnp_nonneg I J' W) (hbdd I J' W) hsub'
  · intro d D N
    induction N with
    | base d W b =>
      intro I0
      show 0 ≤ ssnpNorm {(Finset.univ : Finset (Fin 1))} I0 W
      exact ssnp_nonneg _ I0 W
    | step m W b rest ih =>
      intro I0
      show 0 ≤ ssnpNorm (admissibleIdx W b) I0 W * Net.rhoAux rest (admissibleIdx W b)
      exact mul_nonneg (ssnp_nonneg _ I0 W) (ih (admissibleIdx W b))
  /- @proof-region region.target-node.session.f514c47f5de4f646 end -/

end Statlib.Imported

