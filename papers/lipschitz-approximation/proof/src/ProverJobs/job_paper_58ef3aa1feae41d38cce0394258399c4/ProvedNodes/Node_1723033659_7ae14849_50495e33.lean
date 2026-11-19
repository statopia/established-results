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
theorem statopia_math_node_1723033659_7ae14849 : ∀ (D l : ℕ) (Θ : SSNN)
    (hdepth : Θ.depth = D) (hl : l ≤ D) (hfactor : SSNN.ssnpFactor Θ l = 0),
    Θ.weight l = 0 ∧ ∀ x y : Fin (Θ.dim 0) → ℝ, Θ.eval x = Θ.eval y := by
  /- @proof-region region.target-node.session.4262fed1035d34f6 begin -/
  intro D l Θ hdepth hl hfactor
  have hzerosub : ∀ (I : Finset (Fin (Θ.dim (l + 1)))) (J : Finset (Fin (Θ.dim l))),
      I ∈ admSet Θ (l + 1) → J ∈ admSet Θ l → submatrixNorm (Θ.weight l) I J = 0 := by
    have hbd : BddAbove {c : ℝ | ∃ (I : Finset (Fin (Θ.dim (l + 1)))) (J : Finset (Fin (Θ.dim l))),
        I ∈ admSet Θ (l + 1) ∧ J ∈ admSet Θ l ∧ c = submatrixNorm (Θ.weight l) I J} := by
      apply Set.Finite.bddAbove
      refine Set.Finite.subset (Set.finite_range
        (fun p : Finset (Fin (Θ.dim (l + 1))) × Finset (Fin (Θ.dim l)) =>
          submatrixNorm (Θ.weight l) p.1 p.2)) ?_
      rintro c ⟨I, J, hI, hJ, rfl⟩
      exact ⟨(I, J), rfl⟩
    intro I J hI hJ
    have hmem : submatrixNorm (Θ.weight l) I J ∈
        {c : ℝ | ∃ (I : Finset (Fin (Θ.dim (l + 1)))) (J : Finset (Fin (Θ.dim l))),
          I ∈ admSet Θ (l + 1) ∧ J ∈ admSet Θ l ∧ c = submatrixNorm (Θ.weight l) I J} :=
      ⟨I, J, hI, hJ, rfl⟩
    have hnn : 0 ≤ submatrixNorm (Θ.weight l) I J := by
      unfold submatrixNorm
      split_ifs with h
      · unfold matOpNorm
        exact norm_nonneg _
      · exact le_refl 0
    have hle : submatrixNorm (Θ.weight l) I J ≤ 0 := by
      have h := le_csSup hbd hmem
      have hsup : sSup {c : ℝ | ∃ (I : Finset (Fin (Θ.dim (l + 1)))) (J : Finset (Fin (Θ.dim l))),
          I ∈ admSet Θ (l + 1) ∧ J ∈ admSet Θ l ∧ c = submatrixNorm (Θ.weight l) I J} =
          ssnpFactor Θ l := rfl
      rwa [hsup, hfactor] at h
    linarith
  have hadm : ∀ (n : ℕ) (i : Fin (Θ.dim n)), ∃ I ∈ admSet Θ n, i ∈ I := by
    intro n
    cases n with
    | zero =>
        intro i
        exact ⟨Finset.univ, by simp [admSet], Finset.mem_univ i⟩
    | succ m =>
        intro i
        by_cases h : m = Θ.depth
        · exact ⟨Finset.univ, by simp [admSet, h], Finset.mem_univ i⟩
        · refine ⟨{i}, ?_, Finset.mem_singleton_self i⟩
          simp only [admSet, if_neg h, Set.mem_setOf_eq]
          intro a ha b hb hab
          simp only [Finset.mem_singleton] at ha hb
          exact absurd (by rw [ha, hb]) hab
  have hweight : Θ.weight l = 0 := by
    funext i q
    obtain ⟨I, hI, hiI⟩ := hadm (l + 1) i
    obtain ⟨J, hJ, hqJ⟩ := hadm l q
    have hsub := hzerosub I J hI hJ
    have hne : I.Nonempty ∧ J.Nonempty := ⟨⟨i, hiI⟩, ⟨q, hqJ⟩⟩
    have hN : matOpNorm (fun (a : ↥I) (b : ↥J) => Θ.weight l ↑a ↑b) = 0 := by
      unfold submatrixNorm at hsub
      rwa [if_pos hne] at hsub
    have hnorm : ‖LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin (fun (a : ↥I) (b : ↥J) => Θ.weight l ↑a ↑b))‖ = 0 := by
      unfold matOpNorm at hN
      exact hN
    have hL0 : LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin (fun (a : ↥I) (b : ↥J) => Θ.weight l ↑a ↑b)) = 0 :=
      norm_eq_zero.mp hnorm
    have hf : Matrix.toEuclideanLin (fun (a : ↥I) (b : ↥J) => Θ.weight l ↑a ↑b) = 0 := by
      refine LinearMap.ext fun x => ?_
      have hx : (LinearMap.toContinuousLinearMap
          (Matrix.toEuclideanLin (fun (a : ↥I) (b : ↥J) => Θ.weight l ↑a ↑b))) x = 0 := by
        rw [hL0]
        simp
      have h2 : (LinearMap.toContinuousLinearMap
          (Matrix.toEuclideanLin (fun (a : ↥I) (b : ↥J) => Θ.weight l ↑a ↑b))) x
          = (Matrix.toEuclideanLin (fun (a : ↥I) (b : ↥J) => Θ.weight l ↑a ↑b)) x := rfl
      have h3 : (0 : EuclideanSpace ℝ ↥J →ₗ[ℝ] EuclideanSpace ℝ ↥I) x = 0 := by simp
      rw [h2] at hx
      rw [h3]
      exact hx
    have hA0 : (fun (a : ↥I) (b : ↥J) => Θ.weight l ↑a ↑b : Matrix ↥I ↥J ℝ) = 0 :=
      (Matrix.toEuclideanLin (𝕜 := ℝ) (m := ↥I) (n := ↥J)).injective (by simpa using hf)
    have hfin := congrFun (congrFun hA0 (⟨i, hiI⟩ : ↥I)) (⟨q, hqJ⟩ : ↥J)
    simpa using hfin
  refine ⟨hweight, ?_⟩
  intro x y
  have hconst : ∀ k : ℕ, Θ.evalAux (l + 1 + k) x = Θ.evalAux (l + 1 + k) y := by
    intro k
    induction k with
    | zero =>
        funext i
        simp only [evalAux]
        rw [hweight]
        simp
    | succ k ih =>
        have hk' : l + 1 + (k + 1) = (l + 1 + k) + 1 := by omega
        rw [hk']
        funext i
        simp only [evalAux]
        rw [ih]
  obtain ⟨k, hk⟩ : ∃ k, Θ.depth + 1 = l + 1 + k := ⟨Θ.depth - l, by omega⟩
  have hfin : Θ.evalAux (Θ.depth + 1) x = Θ.evalAux (Θ.depth + 1) y := by
    rw [hk]
    exact hconst k
  simpa [eval] using hfin

  /- @proof-region region.target-node.session.4262fed1035d34f6 end -/

end
end Statlib.Imported

