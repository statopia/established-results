import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_1517503582_c9f86add_0f61a6f2
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_3032003639_d84ac981_252a0dd1
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_3157769449_9f10c8f4_160b18fa
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_3353083403_2932e544_476602db

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e




open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open scoped BigOperators
open Finset
noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_160751472_efab9295 : ∀ (d : ℕ) (hd : 1 ≤ d) (h : Fin d → ℝ)
    (R : Set (Fin d → ℝ)) (S J : Finset (Fin d)) (hSJ : Disjoint S J) (M : ℝ) (hM : 0 ≤ M)
    (N : ℕ) (hN : 2 * S.card ≤ N) (f : (Fin d → ℝ) → ℝ)
    (hf : ContDiffOn ℝ (((N : ℕ) : ℕ∞) : WithTop ℕ∞) f (Statlib.Imported.IntermediateMixed.unitCube d))
    (hg1 : ∀ x ∈ R, ∀ y : Fin d → ℝ,
      (∀ k : Fin d, k ∈ S ∪ J → |y k - x k| ≤ |h k| / 2) →
        (∀ k : Fin d, k ∉ S ∪ J → y k = x k) → y ∈ Statlib.Imported.IntermediateMixed.unitCube d)
    (hg2 : ∀ x ∈ R, ∀ y : Fin d → ℝ,
      (∀ k : Fin d, k ∈ S → |y k - x k| ≤ |h k| / 2) →
        (∀ k : Fin d, k ∉ S → y k = x k) →
          |Statlib.Imported.IntermediateMixed.iterHolderDelta h J.toList
            (fun z : Fin d → ℝ =>
              Statlib.Imported.IntermediateMixed.mixedPartialWithin d (fun k : Fin d => if k ∈ S then (2 : ℕ) else 0) f z) y| ≤ M),
    (∀ x ∈ R,
        |Statlib.Imported.IntermediateMixed.iterHolderDelta h S.toList (Statlib.Imported.IntermediateMixed.iterHolderDelta h J.toList f) x| ≤
          ((∏ k ∈ S, (h k) ^ 2) / (8 : ℝ) ^ S.card) * M) ∧
      (∀ x ∈ R,
        |Statlib.Imported.IntermediateMixed.iterHolderDelta h S.toList (Statlib.Imported.IntermediateMixed.iterHolderDelta h J.toList f) x| ≤
          (∏ k ∈ S, ((h k) ^ 2 / 4)) * M) ∧
      (S ∪ J = Finset.univ →
        ∀ x ∈ R,
          |Statlib.Imported.IntermediateMixed.iterHolderDelta h S.toList (Statlib.Imported.IntermediateMixed.iterHolderDelta h J.toList f) x| =
            |Statlib.Imported.IntermediateMixed.mixedCenteredDiff f h x|) := by
  /- @proof-region region.target-node.session.47eab0c0be6f1de8 begin -/
  intro d hd h R S J hSJ M hM N hN f hf hg1 hg2
  obtain ⟨-, -, -, -, -, hprod, -, -, -, -⟩ := statopia_math_node_3032003639_d84ac981 d hd h
  have hsharp : ∀ x ∈ R,
      |Statlib.Imported.IntermediateMixed.iterHolderDelta h S.toList (Statlib.Imported.IntermediateMixed.iterHolderDelta h J.toList f) x|
        ≤ ((∏ k ∈ S, (h k) ^ 2) / (8 : ℝ) ^ S.card) * M :=
    statopia_math_node_3157769449_9f10c8f4 d hd h R S J hSJ M hM N hN f hf hg1 hg2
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
    simp only [Statlib.Imported.IntermediateMixed.iterHolderDelta, List.foldr_append]
  /- @proof-region region.target-node.session.47eab0c0be6f1de8 end -/

end Statlib.Imported
end

