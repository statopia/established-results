import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroUnivariate then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroUnivariate))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroUnivariate
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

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
theorem statopia_math_node_1944175759_bbbc8ae0 : (∀ (a : ℕ→ℕ→ℝ) (delta : ℕ→ℝ) (j : ℕ),
0≤dyadicLevelCost a delta j) ∧
(∀ (a : ℕ→ℕ→ℝ) (delta : ℕ→ℝ) (j : ℕ) (x : ℝ),
|dyadicLevelValue a delta j x|≤dyadicLevelCost a delta j) ∧
(∀ (b slope : ℝ) (a : ℕ→ℕ→ℝ) (delta : ℕ→ℝ)
    (J n : ℕ) (hn : n≤J) (x : ℝ) (hx : x∈Set.Icc (0:ℝ) 1),
0≤dyadicChainValue b slope (dyadicChainShift b slope a delta J) a delta n x) := by
  /- @proof-region region.target-node.session.41e5b27953e143e6 begin -/
    let ssnpFixedEval {D : ℕ} {p : ℕ→ℕ} (T : SSNP.Representation D p)
        {m n : ℕ} (hi : p 0=m) (ho : p (D+1)=n) (x : Fin m→ℝ) : Fin n→ℝ :=
      fun i=>SSNP.netFun T (fun j=>x (Fin.cast hi j)) (Fin.cast ho.symm i)
    have dyadic_level_cost_nonnegative : ∀ (a : ℕ→ℕ→ℝ) (delta : ℕ→ℝ) (j : ℕ),
  0≤dyadicLevelCost a delta j := by
      intro a delta j
      unfold dyadicLevelCost hj Kj
      positivity
    have dyadic_level_value_bound : ∀ (a : ℕ→ℕ→ℝ) (delta : ℕ→ℝ) (j : ℕ) (x : ℝ),
  |dyadicLevelValue a delta j x|≤dyadicLevelCost a delta j := by
      intro a delta j x
      have hh : 0≤hj j/2 := by unfold hj Kj; positivity
      have ht : ∀k, max (taujk j k x) 0≤hj j/2 := by
        intro k
        apply max_le _ hh
        unfold taujk
        linarith [abs_nonneg (x-mjk j k)]
      unfold dyadicLevelValue dyadicLevelCost
      rw [abs_mul]
      apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _))
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul,abs_of_nonneg (show 0 ≤ max (taujk j k x) 0 from le_max_right _ _)]
      exact mul_le_mul_of_nonneg_left (ht k) (abs_nonneg _)
    have dyadic_chain_nonnegative : ∀ (b slope : ℝ) (a : ℕ→ℕ→ℝ) (delta : ℕ→ℝ)
      (J n : ℕ) (hn : n≤J) (x : ℝ) (hx : x∈Set.Icc (0:ℝ) 1),
  0≤dyadicChainValue b slope (dyadicChainShift b slope a delta J) a delta n x := by
      intro b slope a delta J n hn x hx
      have hs : |∑j∈Finset.range n,dyadicLevelValue a delta j x|≤∑j∈Finset.range J,dyadicLevelCost a delta j := by
        calc _ ≤ ∑j∈Finset.range n,|dyadicLevelValue a delta j x| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑j∈Finset.range n,dyadicLevelCost a delta j :=
            Finset.sum_le_sum (fun j hj=>dyadic_level_value_bound a delta j x)
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
            (fun j hj hnj=>dyadic_level_cost_nonnegative a delta j)
      have hsl : |slope*x|≤|slope| := by
        rw [abs_mul,abs_of_nonneg hx.1]
        exact mul_le_of_le_one_right (abs_nonneg _) hx.2
      have hb := neg_abs_le b
      have hsl' := neg_abs_le (slope*x)
      have hs' := neg_abs_le (∑j∈Finset.range n,dyadicLevelValue a delta j x)
      unfold dyadicChainValue dyadicChainShift
      linarith
    exact ⟨dyadic_level_cost_nonnegative,dyadic_level_value_bound,dyadic_chain_nonnegative⟩
  /- @proof-region region.target-node.session.41e5b27953e143e6 end -/

end

end Statlib.Imported

