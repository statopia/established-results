import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_213150513_a37e1ecf_57a3911e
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
theorem statopia_math_node_1647996769_6b77acde : (∀ a : ℝ, Real.sqrt (1 + a ^ 2) ≤ 1 + a ^ 2 / 2) ∧
(∀ a : ℝ, Real.sqrt (1 + a ^ 2) ≤ Real.exp (a ^ 2 / 2)) ∧
(∀ d : ℝ, Real.sqrt (1 + 2 * d ^ 2) ≤ Real.exp (d ^ 2)) ∧
(∀ (a : ℕ→ℕ→ℝ) (delta : ℕ→ℝ) (J : ℕ),
(∏j∈Finset.range J,Real.sqrt (1+2*(delta j)^2)*
      (∏k∈Finset.range (Kj j),Real.sqrt (1+(a j k)^2))) ≤
      Real.exp ((∑j∈Finset.range J,∑k∈Finset.range (Kj j),(a j k)^2)/2+
        ∑j∈Finset.range J,(delta j)^2)) ∧
(∀ (b slope : ℝ) (a : ℕ→ℕ→ℝ) (delta : ℕ→ℝ)
    (J : ℕ) (hJ : 1≤J),
∃ R : LNN.FNNRep 1 (2*2^J-2), R.width≤10 ∧
      R.rho≤Real.sqrt (1+slope^2)*Real.exp
        ((∑j∈Finset.range J,∑k∈Finset.range (Kj j),(a j k)^2)/2+
          ∑j∈Finset.range J,(delta j)^2) ∧
      ∀x∈unitCube 1,R.toFun x=b+slope*x 0+∑j∈Finset.range J,dyadicLevelValue a delta j (x 0)) := by
  /- @proof-region region.target-node.session.1c805485b9b72355 begin -/
    let ssnpFixedEval {D : ℕ} {p : ℕ→ℕ} (T : SSNP.Representation D p)
        {m n : ℕ} (hi : p 0=m) (ho : p (D+1)=n) (x : Fin m→ℝ) : Fin n→ℝ :=
      fun i=>SSNP.netFun T (fun j=>x (Fin.cast hi j)) (Fin.cast ho.symm i)
    have dyadic_chain_FNN : ∀ (b slope : ℝ) (a : ℕ→ℕ→ℝ) (delta : ℕ→ℝ)
      (J : ℕ) (hJ : 1≤J),
  ∃ R : LNN.FNNRep 1 (2*2^J-2), R.width≤10 ∧
        R.rho≤Real.sqrt (1+slope^2)*(∏j∈Finset.range J,
          Real.sqrt (1+2*(delta j)^2)*(∏k∈Finset.range (Kj j),Real.sqrt (1+(a j k)^2))) ∧
        ∀x∈unitCube 1,R.toFun x=b+slope*x 0+∑j∈Finset.range J,dyadicLevelValue a delta j (x 0) := statopia_math_node_213150513_a37e1ecf
    have dyadic_sqrt_one_add : ∀ a : ℝ, Real.sqrt (1 + a ^ 2) ≤ 1 + a ^ 2 / 2 := by
      intro a
      have hnn : (0 : ℝ) ≤ 1 + a ^ 2 / 2 := by positivity
      have hsq : 1 + a ^ 2 ≤ (1 + a ^ 2 / 2) ^ 2 := by
        have hkey : (1 + a ^ 2 / 2) ^ 2 = 1 + a ^ 2 + (a ^ 2) ^ 2 / 4 := by ring
        have h4 : (0 : ℝ) ≤ (a ^ 2) ^ 2 / 4 := by positivity
        rw [hkey]
        linarith
      calc Real.sqrt (1 + a ^ 2) ≤ Real.sqrt ((1 + a ^ 2 / 2) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 1 + a ^ 2 / 2 := Real.sqrt_sq hnn
    have dyadic_sqrt_exp : ∀ a : ℝ, Real.sqrt (1 + a ^ 2) ≤ Real.exp (a ^ 2 / 2) := by
      intro a
      refine le_trans (dyadic_sqrt_one_add a) ?_
      have h := Real.add_one_le_exp (a ^ 2 / 2)
      linarith
    have dyadic_sqrt_exp2 : ∀ d : ℝ, Real.sqrt (1 + 2 * d ^ 2) ≤ Real.exp (d ^ 2) := by
      intro d
      have h1 : (2 : ℝ) * d ^ 2 = (Real.sqrt 2 * d) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have h2 : (Real.sqrt 2 * d) ^ 2 / 2 = d ^ 2 := by
        rw [← h1]
        ring
      calc Real.sqrt (1 + 2 * d ^ 2) = Real.sqrt (1 + (Real.sqrt 2 * d) ^ 2) := by rw [← h1]
        _ ≤ Real.exp ((Real.sqrt 2 * d) ^ 2 / 2) := dyadic_sqrt_exp _
        _ = Real.exp (d ^ 2) := by rw [h2]
    have dyadic_norm_ledger : ∀ (a : ℕ→ℕ→ℝ) (delta : ℕ→ℝ) (J : ℕ),
  (∏j∈Finset.range J,Real.sqrt (1+2*(delta j)^2)*
        (∏k∈Finset.range (Kj j),Real.sqrt (1+(a j k)^2))) ≤
        Real.exp ((∑j∈Finset.range J,∑k∈Finset.range (Kj j),(a j k)^2)/2+
          ∑j∈Finset.range J,(delta j)^2) := by
      intro a delta J
      have hinner : ∀j,
          (∏k∈Finset.range (Kj j),Real.sqrt (1+(a j k)^2))≤
          Real.exp ((∑k∈Finset.range (Kj j),(a j k)^2)/2) := by
        intro j
        calc _ ≤ ∏k∈Finset.range (Kj j),Real.exp ((a j k)^2/2) :=
            Finset.prod_le_prod (fun k hk=>Real.sqrt_nonneg _) (fun k hk=>dyadic_sqrt_exp (a j k))
          _ = _ := by rw [←Real.exp_sum,Finset.sum_div]
      calc _ ≤ ∏j∈Finset.range J,
          Real.exp ((delta j)^2+(∑k∈Finset.range (Kj j),(a j k)^2)/2) := by
            apply Finset.prod_le_prod (fun j hj=>by positivity)
            intro j hj
            rw [Real.exp_add]
            exact mul_le_mul (dyadic_sqrt_exp2 (delta j)) (hinner j)
              (Finset.prod_nonneg (fun k hk=>Real.sqrt_nonneg _)) (Real.exp_nonneg _)
        _ = _ := by
          rw [←Real.exp_sum,Finset.sum_add_distrib,Finset.sum_div]
          congr 1
          ring
    have dyadic_chain_FNN_ledger : ∀ (b slope : ℝ) (a : ℕ→ℕ→ℝ) (delta : ℕ→ℝ)
      (J : ℕ) (hJ : 1≤J),
  ∃ R : LNN.FNNRep 1 (2*2^J-2), R.width≤10 ∧
        R.rho≤Real.sqrt (1+slope^2)*Real.exp
          ((∑j∈Finset.range J,∑k∈Finset.range (Kj j),(a j k)^2)/2+
            ∑j∈Finset.range J,(delta j)^2) ∧
        ∀x∈unitCube 1,R.toFun x=b+slope*x 0+∑j∈Finset.range J,dyadicLevelValue a delta j (x 0) := by
      intro b slope a delta J hJ
      obtain ⟨R,hw,hr,hf⟩ := dyadic_chain_FNN b slope a delta J hJ
      exact ⟨R,hw,hr.trans (mul_le_mul_of_nonneg_left (dyadic_norm_ledger a delta J) (Real.sqrt_nonneg _)),hf⟩
    exact ⟨dyadic_sqrt_one_add,dyadic_sqrt_exp,dyadic_sqrt_exp2,dyadic_norm_ledger,dyadic_chain_FNN_ledger⟩
  /- @proof-region region.target-node.session.1c805485b9b72355 end -/

end

end Statlib.Imported

