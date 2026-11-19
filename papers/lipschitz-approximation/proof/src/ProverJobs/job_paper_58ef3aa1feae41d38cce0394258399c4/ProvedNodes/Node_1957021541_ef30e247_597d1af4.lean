import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_1957021541_ef30e247 : ∀ {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin b) (Fin c) ℝ)
    (I : Finset (Fin a)) (J : Finset (Fin c)),
    submatrixNorm (A * B) I J ≤
      submatrixNorm A I Finset.univ * submatrixNorm B Finset.univ J := by
  /- @proof-region region.target-node.session.b6d2ef2e2cd7adea begin -/
  intro a b c A B I J
  classical
  have hsub : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (I : Finset (Fin p))
      (J : Finset (Fin q)), I.Nonempty → J.Nonempty →
      submatrixNorm W I J = matOpNorm (fun (i : ↥I) (j : ↥J) => W i j) := by
    intro p q W I J hI hJ
    unfold submatrixNorm
    split_ifs with h
    · rfl
    · exact absurd ⟨hI, hJ⟩ h
  have hzero : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (I : Finset (Fin p))
      (J : Finset (Fin q)), ¬(I.Nonempty ∧ J.Nonempty) → submatrixNorm W I J = 0 := by
    intro p q W I J h
    unfold submatrixNorm
    exact if_neg h
  have hnn : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (I : Finset (Fin p))
      (J : Finset (Fin q)), 0 ≤ submatrixNorm W I J := by
    intro p q W I J
    unfold submatrixNorm
    split_ifs with h
    · exact norm_nonneg _
    · exact le_rfl
  have hmul : ∀ {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq β]
      [Fintype γ] [DecidableEq γ] (M : Matrix α β ℝ) (N : Matrix β γ ℝ),
      matOpNorm (M * N) ≤ matOpNorm M * matOpNorm N := by
    intro α β γ _ _ _ _ _ M N
    have h := Matrix.l2_opNorm_mul M N
    rw [Matrix.l2_opNorm_def] at h
    unfold matOpNorm
    exact h
  have hmul' : ∀ {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq β]
      [Fintype γ] [DecidableEq γ] (M : Matrix α β ℝ) (N : Matrix β γ ℝ)
      (P : Matrix α γ ℝ), P = M * N → matOpNorm P ≤ matOpNorm M * matOpNorm N := by
    intro α β γ _ _ _ _ _ M N P hP
    rw [hP]
    exact hmul M N
  by_cases hIJ : I.Nonempty ∧ J.Nonempty
  · by_cases hb : (Finset.univ : Finset (Fin b)).Nonempty
    · rw [hsub (A * B) I J hIJ.1 hIJ.2, hsub A I Finset.univ hIJ.1 hb,
        hsub B Finset.univ J hb hIJ.2]
      refine hmul'
        (fun (i : ↥I) (k : ↥(Finset.univ : Finset (Fin b))) => A i k)
        (fun (k : ↥(Finset.univ : Finset (Fin b))) (j : ↥J) => B k j)
        (fun (i : ↥I) (j : ↥J) => (A * B) i j) ?_
      ext i j
      simp only [Matrix.mul_apply, Finset.univ_eq_attach, Finset.sum_attach_univ]
    · have hb0 : b = 0 := by
        by_contra h
        haveI : Nonempty (Fin b) := ⟨⟨0, Nat.pos_of_ne_zero h⟩⟩
        exact hb Finset.univ_nonempty
      subst hb0
      have hA0 : submatrixNorm A I Finset.univ = 0 :=
        hzero A I Finset.univ (fun h => hb h.2)
      have hB0 : submatrixNorm B Finset.univ J = 0 :=
        hzero B Finset.univ J (fun h => hb h.1)
      have hC0 : (fun (i : ↥I) (j : ↥J) => (A * B) i j) = (0 : Matrix ↥I ↥J ℝ) := by
        ext i j
        simp [Matrix.mul_apply]
      rw [hsub (A * B) I J hIJ.1 hIJ.2, hC0, hA0, hB0]
      simp [matOpNorm]
  · rw [hzero (A * B) I J hIJ]
    exact mul_nonneg (hnn A I Finset.univ) (hnn B Finset.univ J)
  /- @proof-region region.target-node.session.b6d2ef2e2cd7adea end -/

end
end Statlib.Imported

