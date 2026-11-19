import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroAccumulator.ReluNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroAccumulator.ReluNet))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroAccumulator then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroAccumulator))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroAccumulator _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroAccumulator.ReluNet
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
theorem statopia_math_node_2215434006_9dafdcc3 : ∀ (D : ℕ) (p : ℕ → ℕ) (d : ℕ)
    (R : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation D p)
    (hout : p (D + 1) = 1) (v : Fin (p 0) → ℝ),
    (⟨R.W, R.b⟩ : ReluNet d D p).eval hout v
      = PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun R v
          ⟨0, by rw [hout]; exact Nat.one_pos⟩ := by
  /- @proof-region region.target-node.session.6f0a98876adf3565 begin -/
  intro D p d R hout v
  have hstep : ∀ (i : Fin (D + 1)) (x : Fin (p 0) → ℝ),
      PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux D p R i.succ x
        = (if (i : ℕ) + 1 = D + 1 then
            PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.affineMap (R.W i) (R.b i)
              (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux D p R (Fin.castSucc i) x)
          else
            PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.reluVec
              (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.affineMap (R.W i) (R.b i)
                (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux D p R (Fin.castSucc i) x))) := by
    intro i x
    rfl
  have hzero : ∀ (x : Fin (p 0) → ℝ),
      PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux D p R (0 : Fin (D + 2)) x = x := by
    intro x
    rfl
  have hidVec_eq : ∀ (k : ℕ) (x : Fin (p 0) → ℝ),
      (⟨R.W, R.b⟩ : ReluNet d D p).hidVec (Nat.succ k) x
        = (if h : k < D then
            (fun i => relu ((∑ j : Fin (p k), (R.W ⟨k, by omega⟩) i j * (⟨R.W, R.b⟩ : ReluNet d D p).hidVec k x j) + (R.b ⟨k, by omega⟩) i))
          else fun _ => 0) := by
    intro k x
    rfl
  have hmain : ∀ (k : ℕ), k ≤ D → ∀ (j : Fin (D + 2)), (j : ℕ) = k →
      PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux D p R j v
        = (⟨R.W, R.b⟩ : ReluNet d D p).hidVec (j : ℕ) v := by
    intro k
    induction k with
    | zero =>
      intro hk j hj
      obtain ⟨kv, hkv⟩ := j
      have hjv : kv = 0 := hj
      subst hjv
      exact hzero v
    | succ k ih =>
      intro hk j hj
      obtain ⟨kv, hkv⟩ := j
      have hjv : kv = Nat.succ k := hj
      subst hjv
      have hkD : k < D := by omega
      have hk' : k ≤ D := by omega
      have hne : ¬ (k + 1 = D + 1) := by omega
      have e1 : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux D p R ⟨Nat.succ k, by omega⟩ v
          = PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.reluVec
              (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.affineMap (R.W ⟨k, by omega⟩) (R.b ⟨k, by omega⟩)
                (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux D p R (Fin.castSucc (⟨k, by omega⟩ : Fin (D + 1))) v)) := by
        have hs := hstep (⟨k, by omega⟩ : Fin (D + 1)) v
        rw [if_neg (by exact hne)] at hs
        exact hs
      have e2 : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux D p R
            (Fin.castSucc (⟨k, by omega⟩ : Fin (D + 1))) v
          = (⟨R.W, R.b⟩ : ReluNet d D p).hidVec k v :=
        ih hk' (Fin.castSucc (⟨k, by omega⟩ : Fin (D + 1))) rfl
      have e3 : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.reluVec
            (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.affineMap (R.W ⟨k, by omega⟩) (R.b ⟨k, by omega⟩)
              ((⟨R.W, R.b⟩ : ReluNet d D p).hidVec k v))
          = (⟨R.W, R.b⟩ : ReluNet d D p).hidVec (Nat.succ k) v := by
        rw [hidVec_eq k v, dif_pos hkD]
        rfl
      have hk1 : k < D + 1 := by omega
      have emid : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.reluVec
            (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.affineMap (R.W ⟨k, hk1⟩) (R.b ⟨k, hk1⟩)
              (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux D p R (Fin.castSucc (⟨k, hk1⟩ : Fin (D + 1))) v))
          = PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.reluVec
              (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.affineMap (R.W ⟨k, hk1⟩) (R.b ⟨k, hk1⟩)
                ((⟨R.W, R.b⟩ : ReluNet d D p).hidVec k v)) := by
        rw [e2]
      exact e1.trans (emid.trans e3)
  have hD : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux D p R
        (⟨D, by omega⟩ : Fin (D + 2)) v
      = (⟨R.W, R.b⟩ : ReluNet d D p).hidVec D v := hmain D (le_refl D) ⟨D, by omega⟩ rfl
  have hlast : ∀ (x : Fin (p 0) → ℝ),
      PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux D p R (Fin.last (D + 1)) x
        = PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.affineMap
            (R.W ⟨D, Nat.lt_succ_self D⟩) (R.b ⟨D, Nat.lt_succ_self D⟩)
            (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux D p R (⟨D, by omega⟩ : Fin (D + 2)) x) := by
    intro x
    have hs := hstep (⟨D, Nat.lt_succ_self D⟩ : Fin (D + 1)) x
    rw [if_pos (by simp : ((⟨D, Nat.lt_succ_self D⟩ : Fin (D + 1)) : ℕ) + 1 = D + 1)] at hs
    exact hs
  have hfin : ∀ (i : Fin (p (D + 1))),
      PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux D p R (Fin.last (D + 1)) v i
        = (∑ j : Fin (p D), (R.W ⟨D, Nat.lt_succ_self D⟩) i j * (⟨R.W, R.b⟩ : ReluNet d D p).hidVec D v j)
            + (R.b ⟨D, Nat.lt_succ_self D⟩) i := by
    intro i
    rw [hlast v, hD]
    rfl
  unfold PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun
  rw [hfin ⟨0, by rw [hout]; exact Nat.one_pos⟩]
  simpa only [ReluNet.eval, ReluNet.output]
  /- @proof-region region.target-node.session.6f0a98876adf3565 end -/

end

end Statlib.Imported

