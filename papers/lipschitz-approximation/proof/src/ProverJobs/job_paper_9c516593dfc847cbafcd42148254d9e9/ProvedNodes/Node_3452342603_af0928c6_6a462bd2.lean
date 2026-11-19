import Lean
import ProverJobs.job_paper_9c516593dfc847cbafcd42148254d9e9.Vocabulary
import ProverJobs.job_paper_9c516593dfc847cbafcd42148254d9e9.Base
import ProverJobs.job_paper_9c516593dfc847cbafcd42148254d9e9.ProvedNodes.Node_122440281_50420bf5_5089a6ea
import ProverJobs.job_paper_9c516593dfc847cbafcd42148254d9e9.ProvedNodes.Node_1237128876_3c52fe89_0675690b
import ProverJobs.job_paper_9c516593dfc847cbafcd42148254d9e9.ProvedNodes.Node_1350523777_4d19f358_25b46032
import ProverJobs.job_paper_9c516593dfc847cbafcd42148254d9e9.ProvedNodes.Node_967210377_f5633a64_1384d9b5

namespace PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9




open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9.Statlib.Imported

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_3452342603_af0928c6 : ∀ (d : ℕ) (hd : 1 ≤ d) (h : Fin d → ℝ)
    (R : Set (Fin d → ℝ)) (S J : Finset (Fin d)) (hSJ : Disjoint S J) (M : ℝ) (hM : 0 ≤ M)
    (N : ℕ) (hN : 2 * S.card ≤ N) (f : (Fin d → ℝ) → ℝ)
    (hf : ContDiffOn ℝ (((N : ℕ) : ℕ∞) : WithTop ℕ∞) f (unitCube d))
    (hg1 : ∀ x ∈ R, ∀ y : Fin d → ℝ,
      (∀ k : Fin d, k ∈ S ∪ J → |y k - x k| ≤ |h k| / 2) →
        (∀ k : Fin d, k ∉ S ∪ J → y k = x k) → y ∈ unitCube d)
    (hg2 : ∀ x ∈ R, ∀ y : Fin d → ℝ,
      (∀ k : Fin d, k ∈ S → |y k - x k| ≤ |h k| / 2) →
        (∀ k : Fin d, k ∉ S → y k = x k) →
          |iterHolderDelta h J.toList
            (fun z : Fin d → ℝ =>
              mixedPartialWithin d (fun k : Fin d => if k ∈ S then (2 : ℕ) else 0) f z) y| ≤ M),
    (∀ x ∈ R,
        |iterHolderDelta h S.toList (iterHolderDelta h J.toList f) x| ≤
          ((∏ k ∈ S, (h k) ^ 2) / (8 : ℝ) ^ S.card) * M) ∧
      (∀ x ∈ R,
        |iterHolderDelta h S.toList (iterHolderDelta h J.toList f) x| ≤
          (∏ k ∈ S, ((h k) ^ 2 / 4)) * M) ∧
      (S ∪ J = Finset.univ →
        ∀ x ∈ R,
          |iterHolderDelta h S.toList (iterHolderDelta h J.toList f) x| =
            |mixedCenteredDiff f h x|) := by
  /- @proof-region region.target-node.session.91b685e622166bb8 begin -/
  intro d hd h R S J hSJ M hM N hN f hf hg1 hg2
  obtain ⟨-, -, -, -, -, hprod, -, -, -, -⟩ := statopia_math_node_122440281_50420bf5 d hd h
  have hsharp : ∀ x ∈ R,
      |iterHolderDelta h S.toList (iterHolderDelta h J.toList f) x|
        ≤ ((∏ k ∈ S, (h k) ^ 2) / (8 : ℝ) ^ S.card) * M :=
    statopia_math_node_1237128876_3c52fe89 d hd h R S J hSJ M hM N hN f hf hg1 hg2
  refine ⟨hsharp, ?_⟩
  refine ⟨?_, ?_⟩
  · intro x hx
    refine le_trans (hsharp x hx) ?_
    have hP : (0 : ℝ) ≤ ∏ k ∈ S, (h k) ^ 2 := Finset.prod_nonneg (fun k _ => sq_nonneg (h k))
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ S.card := pow_pos (by norm_num) _
    have h8pos : (0 : ℝ) < (8 : ℝ) ^ S.card := pow_pos (by norm_num) _
    have hpow : (4 : ℝ) ^ S.card ≤ (8 : ℝ) ^ S.card := by
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ S.card := one_le_pow₀ (by norm_num)
      calc (4 : ℝ) ^ S.card = (4 : ℝ) ^ S.card * 1 := (mul_one _).symm
        _ ≤ (4 : ℝ) ^ S.card * (2 : ℝ) ^ S.card :=
            mul_le_mul_of_nonneg_left h2 (le_of_lt h4pos)
        _ = (8 : ℝ) ^ S.card := by rw [← mul_pow]; norm_num
    have hfrac : (∏ k ∈ S, (h k) ^ 2) / (8 : ℝ) ^ S.card
        ≤ (∏ k ∈ S, (h k) ^ 2) / (4 : ℝ) ^ S.card := by
      gcongr
      all_goals first
        | exact hP | exact hpow | exact h4pos | exact h8pos | positivity
    have hprod : (∏ k ∈ S, (h k) ^ 2 / 4) = (∏ k ∈ S, (h k) ^ 2) / (4 : ℝ) ^ S.card := by
      rw [Finset.prod_div_distrib, Finset.prod_const]
    rw [hprod]
    exact mul_le_mul_of_nonneg_right hfrac hM
  · intro hUJ x hx
    have hnod : (S.toList ++ J.toList).Nodup := by
      rw [List.nodup_append]
      refine ⟨S.nodup_toList, J.nodup_toList, ?_⟩
      intro a ha b hb hab
      subst hab
      exact (Finset.disjoint_left.mp hSJ) (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb)
    have hcov : ∀ k : Fin d, k ∈ S.toList ++ J.toList := by
      intro k
      rw [List.mem_append, Finset.mem_toList, Finset.mem_toList]
      have hk : k ∈ S ∪ J := by
        rw [hUJ]
        exact Finset.mem_univ k
      exact Finset.mem_union.mp hk
    have hmain := hprod (S.toList ++ J.toList) hnod hcov f x
    rw [hmain]
    simp only [iterHolderDelta, List.foldr_append]
  /- @proof-region region.target-node.session.91b685e622166bb8 end -/

end Statlib.Imported

