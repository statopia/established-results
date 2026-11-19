import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_918316665_a0e3b392_8753903d
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_92df20b4f917458da66b
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_973268f8a33841f6bb4e

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207




open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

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
theorem statopia_math_node_356025863_691a2716 : (∀ (m W : ℕ) (hW : m ≤ W) (Theta0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (h0 : Theta0.dim 0 = m) (hout0 : Theta0.dim (Theta0.depth + 1) = m)
    (hw0 : ∀ j : ℕ, j ≤ Theta0.depth + 1 → Theta0.dim j ≤ W)
    (e : Fin W ≃ Fin m ⊕ Fin (W - m)),
    ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Theta.depth = Theta0.depth)
      (hin : Theta.dim 0 = W) (hout : Theta.dim (Theta.depth + 1) = W),
      (∀ j : ℕ, j ≤ Theta0.depth + 1 → Theta.dim j = Theta0.dim j + (W - m)) ∧
      (∀ j : ℕ, Theta.dim j ≤ W + ((Finset.range (Theta0.depth + 2)).sup Theta0.dim - m)) ∧
      (∀ j : ℕ, j ≤ Theta0.depth → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta j ≤ max (1 : ℝ) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta0 j)) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ max (1 : ℝ) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta0) ∧
      (∀ (x : Fin W → ℝ), (∀ t : Fin (W - m), 0 ≤ x (e.symm (Sum.inr t))) →
        ∀ i : Fin W,
          Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
              (Fin.cast hout.symm i) =
            (match e i with
              | Sum.inl a =>
                Theta0.eval
                  (fun i0 : Fin (Theta0.dim 0) => x (e.symm (Sum.inl (Fin.cast h0 i0))))
                  (Fin.cast hout0.symm a)
              | Sum.inr t => x (e.symm (Sum.inr t))))) ∧
(∀ (Theta1 Theta2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (h12 : Theta1.dim (Theta1.depth + 1) = Theta2.dim 0)
    (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (hdepth : Theta.depth = Theta1.depth + Theta2.depth)
    (hdim1 : ∀ j : ℕ, j ≤ Theta1.depth → Theta.dim j = Theta1.dim j)
    (hdim2 : ∀ t : ℕ, t ≤ Theta2.depth → Theta.dim (Theta1.depth + 1 + t) = Theta2.dim (t + 1))
    (hW1 : ∀ (j : ℕ), j < Theta1.depth →
      ∀ (e1 : Theta.dim (j + 1) = Theta1.dim (j + 1)) (e2 : Theta.dim j = Theta1.dim j)
        (i : Fin (Theta.dim (j + 1))) (q : Fin (Theta.dim j)),
        Theta.weight j i q = Theta1.weight j (Fin.cast e1 i) (Fin.cast e2 q))
    (hB1 : ∀ (j : ℕ), j < Theta1.depth →
      ∀ (e1 : Theta.dim (j + 1) = Theta1.dim (j + 1)) (i : Fin (Theta.dim (j + 1))),
        Theta.bias j i = Theta1.bias j (Fin.cast e1 i))
    (hWf : ∀ (e1 : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
      (e2 : Theta.dim Theta1.depth = Theta1.dim Theta1.depth)
      (i : Fin (Theta.dim (Theta1.depth + 1))) (q : Fin (Theta.dim Theta1.depth)),
      Theta.weight Theta1.depth i q =
        ∑ p : Fin (Theta2.dim 0),
          Theta2.weight 0 (Fin.cast e1 i) p *
            Theta1.weight Theta1.depth (Fin.cast (Eq.symm h12) p) (Fin.cast e2 q))
    (hBf : ∀ (e1 : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
      (i : Fin (Theta.dim (Theta1.depth + 1))),
      Theta.bias Theta1.depth i =
        (∑ p : Fin (Theta2.dim 0),
          Theta2.weight 0 (Fin.cast e1 i) p *
            Theta1.bias Theta1.depth (Fin.cast (Eq.symm h12) p)) + Theta2.bias 0 (Fin.cast e1 i)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta Theta1.depth ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 Theta1.depth * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 0) ∧
(∀ (theta1 theta2 theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (hD2 : 1 ≤ theta2.depth)
    (hDim0 : theta2.dim 0 = theta1.dim (theta1.depth + 1))
    (hDepth : theta.depth = theta1.depth + theta2.depth)
    (hS1 : theta.dim (theta1.depth + 1) = theta2.dim 1)
    (hSm1 : theta.dim (theta1.depth + 2) = theta2.dim 2)
    (hQ1 : theta.dim theta1.depth = theta1.dim theta1.depth)
    (hSm0 : 1 ≤ theta1.depth →
      theta.dim ((theta1.depth - 1) + 1) = theta1.dim ((theta1.depth - 1) + 1))
    (hQ0 : 1 ≤ theta1.depth →
      theta.dim (theta1.depth - 1) = theta1.dim (theta1.depth - 1))
    (hWprev : ∀ (h1 : 1 ≤ theta1.depth)
      (i : Fin (theta.dim ((theta1.depth - 1) + 1))) (q : Fin (theta.dim (theta1.depth - 1))),
      theta.weight (theta1.depth - 1) i q =
        theta1.weight (theta1.depth - 1) (Fin.cast (hSm0 h1) i) (Fin.cast (hQ0 h1) q))
    (hBprev : ∀ (h1 : 1 ≤ theta1.depth)
      (i : Fin (theta.dim ((theta1.depth - 1) + 1))),
      theta.bias (theta1.depth - 1) i =
        theta1.bias (theta1.depth - 1) (Fin.cast (hSm0 h1) i))
    (hWglue : ∀ (i : Fin (theta.dim (theta1.depth + 1))) (q : Fin (theta.dim theta1.depth)),
      theta.weight theta1.depth i q =
        ∑ p : Fin (theta2.dim 0),
          theta2.weight 0 (Fin.cast hS1 i) p *
            theta1.weight theta1.depth (Fin.cast hDim0 p) (Fin.cast hQ1 q))
    (hBglue : ∀ (i : Fin (theta.dim (theta1.depth + 1))),
      theta.bias theta1.depth i =
        (∑ p : Fin (theta2.dim 0),
          theta2.weight 0 (Fin.cast hS1 i) p *
            theta1.bias theta1.depth (Fin.cast hDim0 p)) +
          theta2.bias 0 (Fin.cast hS1 i))
    (hWnext : ∀ (i : Fin (theta.dim (theta1.depth + 2)))
      (q : Fin (theta.dim (theta1.depth + 1))),
      theta.weight (theta1.depth + 1) i q =
        theta2.weight 1 (Fin.cast hSm1 i) (Fin.cast hS1 q))
    (hBnext : ∀ (i : Fin (theta.dim (theta1.depth + 2))),
      theta.bias (theta1.depth + 1) i = theta2.bias 1 (Fin.cast hSm1 i)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor theta theta1.depth ≤
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor theta1 theta1.depth * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor theta2 0 ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor theta (theta1.depth + 1) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor theta2 1) ∧
(∀ (thetaA thetaB : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (n n' : ℕ)
    (hnA : n ≤ thetaA.depth) (hnB : n' ≤ thetaB.depth)
    (hdepth : n = thetaA.depth ↔ n' = thetaB.depth)
    (hzero : n = 0 ↔ n' = 0)
    (hS : thetaA.dim (n + 1) = thetaB.dim (n' + 1))
    (hQ : thetaA.dim n = thetaB.dim n')
    (hQp : 1 ≤ n → thetaA.dim (n - 1) = thetaB.dim (n' - 1))
    (hW : ∀ (i : Fin (thetaA.dim (n + 1))) (q : Fin (thetaA.dim n)),
      thetaA.weight n i q = thetaB.weight n' (Fin.cast hS i) (Fin.cast hQ q))
    (hb : ∀ i : Fin (thetaA.dim (n + 1)),
      thetaA.bias n i = thetaB.bias n' (Fin.cast hS i))
    (hWp : ∀ (hn : 1 ≤ n) (i : Fin (thetaA.dim n)) (q : Fin (thetaA.dim (n - 1))),
      thetaA.weight (n - 1) (Fin.cast (by rw [Nat.sub_add_cancel hn]) i) q =
        thetaB.weight (n' - 1)
          (Fin.cast (by
            have hn' : 1 ≤ n' := by
              have hne : n' ≠ 0 := fun h => by
                have h0 : n = 0 := hzero.mpr h
                omega
              omega
            rw [Nat.sub_add_cancel hn']) (Fin.cast hQ i))
          (Fin.cast (hQp hn) q))
    (hbp : ∀ (hn : 1 ≤ n) (i : Fin (thetaA.dim n)),
      thetaA.bias (n - 1) (Fin.cast (by rw [Nat.sub_add_cancel hn]) i) =
        thetaB.bias (n' - 1)
          (Fin.cast (by
            have hn' : 1 ≤ n' := by
              have hne : n' ≠ 0 := fun h => by
                have h0 : n = 0 := hzero.mpr h
                omega
              omega
            rw [Nat.sub_add_cancel hn']) (Fin.cast hQ i))), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor thetaA n = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor thetaB n') ∧
(∀ (Theta1 Theta2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (h12 : Theta1.dim (Theta1.depth + 1) = Theta2.dim 0)
    (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (hdepth : Theta.depth = Theta1.depth + Theta2.depth)
    (hdim1 : ∀ j : ℕ, j ≤ Theta1.depth → Theta.dim j = Theta1.dim j)
    (hdim2 : ∀ t : ℕ, t ≤ Theta2.depth →
      Theta.dim (Theta1.depth + 1 + t) = Theta2.dim (t + 1))
    (hWf : ∀ (e1 : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
      (e2 : Theta.dim Theta1.depth = Theta1.dim Theta1.depth)
      (i : Fin (Theta.dim (Theta1.depth + 1))) (q : Fin (Theta.dim Theta1.depth)),
      Theta.weight Theta1.depth i q =
        Finset.sum Finset.univ (fun p : Fin (Theta2.dim 0) =>
          Theta2.weight 0 (Fin.cast e1 i) p *
            Theta1.weight Theta1.depth (Fin.cast (Eq.symm h12) p) (Fin.cast e2 q)))
    (hBf : ∀ (e1 : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
      (i : Fin (Theta.dim (Theta1.depth + 1))),
      Theta.bias Theta1.depth i =
        Finset.sum Finset.univ (fun p : Fin (Theta2.dim 0) =>
          Theta2.weight 0 (Fin.cast e1 i) p *
            Theta1.bias Theta1.depth (Fin.cast (Eq.symm h12) p)) +
          Theta2.bias 0 (Fin.cast e1 i))
    (hW2 : ∀ (j : ℕ), Theta1.depth < j →
      ∀ (e1 : Theta.dim (j + 1) = Theta2.dim (j - Theta1.depth + 1))
        (e2 : Theta.dim j = Theta2.dim (j - Theta1.depth))
        (i : Fin (Theta.dim (j + 1))) (q : Fin (Theta.dim j)),
        Theta.weight j i q =
          Theta2.weight (j - Theta1.depth) (Fin.cast e1 i) (Fin.cast e2 q))
    (hB2 : ∀ (j : ℕ), Theta1.depth < j →
      ∀ (e1 : Theta.dim (j + 1) = Theta2.dim (j - Theta1.depth + 1))
        (i : Fin (Theta.dim (j + 1))),
        Theta.bias j i = Theta2.bias (j - Theta1.depth) (Fin.cast e1 i)),
    Finset.prod (Finset.range Theta2.depth)
        (fun t => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta (Theta1.depth + 1 + t)) ≤
      Finset.prod (Finset.range Theta2.depth) (fun t => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 (t + 1))) ∧
(∀ (Theta1 Theta2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (h12 : Theta1.dim (Theta1.depth + 1) = Theta2.dim 0)
    (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (hdepth : Theta.depth = Theta1.depth + Theta2.depth)
    (hdim1 : ∀ j : ℕ, j ≤ Theta1.depth → Theta.dim j = Theta1.dim j)
    (hdim2 : ∀ t : ℕ, t ≤ Theta2.depth →
      Theta.dim (Theta1.depth + 1 + t) = Theta2.dim (t + 1))
    (hW1 : ∀ (j : ℕ), j < Theta1.depth →
      ∀ (e1 : Theta.dim (j + 1) = Theta1.dim (j + 1)) (e2 : Theta.dim j = Theta1.dim j)
        (i : Fin (Theta.dim (j + 1))) (q : Fin (Theta.dim j)),
        Theta.weight j i q = Theta1.weight j (Fin.cast e1 i) (Fin.cast e2 q))
    (hB1 : ∀ (j : ℕ), j < Theta1.depth →
      ∀ (e1 : Theta.dim (j + 1) = Theta1.dim (j + 1)) (i : Fin (Theta.dim (j + 1))),
        Theta.bias j i = Theta1.bias j (Fin.cast e1 i))
    (hWf : ∀ (e1 : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
      (e2 : Theta.dim Theta1.depth = Theta1.dim Theta1.depth)
      (i : Fin (Theta.dim (Theta1.depth + 1))) (q : Fin (Theta.dim Theta1.depth)),
      Theta.weight Theta1.depth i q =
        ∑ p : Fin (Theta2.dim 0),
          Theta2.weight 0 (Fin.cast e1 i) p *
            Theta1.weight Theta1.depth (Fin.cast h12.symm p) (Fin.cast e2 q))
    (hBf : ∀ (e1 : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
      (i : Fin (Theta.dim (Theta1.depth + 1))),
      Theta.bias Theta1.depth i =
        (∑ p : Fin (Theta2.dim 0),
          Theta2.weight 0 (Fin.cast e1 i) p *
            Theta1.bias Theta1.depth (Fin.cast h12.symm p)) + Theta2.bias 0 (Fin.cast e1 i))
    (hW2 : ∀ (j : ℕ), Theta1.depth < j →
      ∀ (e1 : Theta.dim (j + 1) = Theta2.dim (j - Theta1.depth + 1))
        (e2 : Theta.dim j = Theta2.dim (j - Theta1.depth))
        (i : Fin (Theta.dim (j + 1))) (q : Fin (Theta.dim j)),
        Theta.weight j i q = Theta2.weight (j - Theta1.depth) (Fin.cast e1 i) (Fin.cast e2 q))
    (hB2 : ∀ (j : ℕ), Theta1.depth < j →
      ∀ (e1 : Theta.dim (j + 1) = Theta2.dim (j - Theta1.depth + 1))
        (i : Fin (Theta.dim (j + 1))),
        Theta.bias j i = Theta2.bias (j - Theta1.depth) (Fin.cast e1 i)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta1 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta2) ∧
(∀ (Theta1 Theta2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (h12 : Theta1.dim (Theta1.depth + 1) = Theta2.dim 0)
    (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (hdepth : Theta.depth = Theta1.depth + Theta2.depth)
    (hdim1 : ∀ j : ℕ, j ≤ Theta1.depth → Theta.dim j = Theta1.dim j)
    (hdim2 : ∀ t : ℕ, t ≤ Theta2.depth → Theta.dim (Theta1.depth + 1 + t) = Theta2.dim (t + 1))
    (hW1 : ∀ (j : ℕ), j < Theta1.depth →
      ∀ (e1 : Theta.dim (j + 1) = Theta1.dim (j + 1)) (e2 : Theta.dim j = Theta1.dim j)
        (i : Fin (Theta.dim (j + 1))) (q : Fin (Theta.dim j)),
        Theta.weight j i q = Theta1.weight j (Fin.cast e1 i) (Fin.cast e2 q))
    (hB1 : ∀ (j : ℕ), j < Theta1.depth →
      ∀ (e1 : Theta.dim (j + 1) = Theta1.dim (j + 1)) (i : Fin (Theta.dim (j + 1))),
        Theta.bias j i = Theta1.bias j (Fin.cast e1 i))
    (hWf : ∀ (e1 : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
      (e2 : Theta.dim Theta1.depth = Theta1.dim Theta1.depth)
      (i : Fin (Theta.dim (Theta1.depth + 1))) (q : Fin (Theta.dim Theta1.depth)),
      Theta.weight Theta1.depth i q =
        ∑ p : Fin (Theta2.dim 0),
          Theta2.weight 0 (Fin.cast e1 i) p *
            Theta1.weight Theta1.depth (Fin.cast h12.symm p) (Fin.cast e2 q))
    (hBf : ∀ (e1 : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
      (i : Fin (Theta.dim (Theta1.depth + 1))),
      Theta.bias Theta1.depth i =
        (∑ p : Fin (Theta2.dim 0),
          Theta2.weight 0 (Fin.cast e1 i) p * Theta1.bias Theta1.depth (Fin.cast h12.symm p)) +
          Theta2.bias 0 (Fin.cast e1 i))
    (hW2 : ∀ (j : ℕ), Theta1.depth < j →
      ∀ (e1 : Theta.dim (j + 1) = Theta2.dim (j - Theta1.depth + 1))
        (e2 : Theta.dim j = Theta2.dim (j - Theta1.depth))
        (i : Fin (Theta.dim (j + 1))) (q : Fin (Theta.dim j)),
        Theta.weight j i q = Theta2.weight (j - Theta1.depth) (Fin.cast e1 i) (Fin.cast e2 q))
    (hB2 : ∀ (j : ℕ), Theta1.depth < j →
      ∀ (e1 : Theta.dim (j + 1) = Theta2.dim (j - Theta1.depth + 1))
        (i : Fin (Theta.dim (j + 1))),
        Theta.bias j i = Theta2.bias (j - Theta1.depth) (Fin.cast e1 i))
    (hin : Theta.dim 0 = Theta1.dim 0)
    (hout : Theta.dim (Theta.depth + 1) = Theta2.dim (Theta2.depth + 1))
    (x : Fin (Theta1.dim 0) → ℝ) (i : Fin (Theta2.dim (Theta2.depth + 1))),
    Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j)) (Fin.cast hout.symm i) =
      Theta2.eval (fun q : Fin (Theta2.dim 0) => Theta1.eval x (Fin.cast h12.symm q)) i) ∧
(∀ (Theta1 Theta2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (h12 : Theta1.dim (Theta1.depth + 1) = Theta2.dim 0),
    ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Theta.depth = Theta1.depth + Theta2.depth)
      (hin : Theta.dim 0 = Theta1.dim 0)
      (hmid : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
      (hout : Theta.dim (Theta.depth + 1) = Theta2.dim (Theta2.depth + 1)),
      (∀ j : ℕ, j ≤ Theta1.depth → Theta.dim j = Theta1.dim j) ∧
      (∀ t : ℕ, t ≤ Theta2.depth →
        Theta.dim (Theta1.depth + 1 + t) = Theta2.dim (t + 1)) ∧
      (∀ j : ℕ, j ≤ Theta.depth + 1 →
        Theta.dim j ≤ max ((Finset.range (Theta1.depth + 2)).sup Theta1.dim)
          ((Finset.range (Theta2.depth + 2)).sup Theta2.dim)) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta1 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta2 ∧
      (∀ (x : Fin (Theta1.dim 0) → ℝ) (i : Fin (Theta2.dim (Theta2.depth + 1))),
        Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
            (Fin.cast hout.symm i) =
          Theta2.eval (fun q : Fin (Theta2.dim 0) =>
            Theta1.eval x (Fin.cast h12.symm q)) i)) := by
  /- @proof-region region.target-node.session.a9a7c7117228d3fa begin -/
  have native_cross_statopia_math_node_3274047771_a3b24dd4 : ∀ (m n m' n' : Type) [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype m'] [Fintype n'] [DecidableEq n']
    (e : m ≃ m') (e' : n ≃ n') (A : Matrix m n ℝ),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : m') (j : n') => A (e.symm i) (e'.symm j)) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A := statopia_math_node_918316665_a0e3b392.1
  have native_cross_statopia_math_node_3582304565_bdfe3085 : ∀ (N d : ℕ) (Theta0 Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (al mu : ℕ → ℝ)
    (hd0 : Theta0.depth = d) (hd : Theta.depth = d)
    (halpos : ∀ j : ℕ, j ≤ d → 0 < al j)
    (hmupos : ∀ j : ℕ, j ≤ d → 0 < mu j)
    (phi : ∀ j : ℕ, j ≤ d + 1 → (Fin (Theta.dim j) ≃ Fin (Theta0.dim j) ⊕ Fin N))
    (hwt : ∀ (j : ℕ) (hj : j ≤ d) (hj1 : j + 1 ≤ d + 1)
        (i : Fin (Theta.dim (j + 1))) (q : Fin (Theta.dim j)),
      Theta.weight j i q =
        (match phi (j + 1) hj1 i, phi j (Nat.le_trans hj (Nat.le_succ d)) q with
          | Sum.inl a, Sum.inl c => al j * Theta0.weight j a c
          | Sum.inr b, Sum.inr g => if b = g then mu j else 0
          | _, _ => 0))
    (hbs : ∀ (j : ℕ) (hj : j ≤ d) (hj1 : j + 1 ≤ d + 1) (i : Fin (Theta.dim (j + 1))),
      Theta.bias j i =
        (match phi (j + 1) hj1 i with
          | Sum.inl a => (∏ t ∈ Finset.range (j + 1), al t) * Theta0.bias j a
          | Sum.inr _ => 0)),
    ∀ j : ℕ, j ≤ d → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta j ≤ max (al j * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta0 j) (mu j) := statopia_math_node_918316665_a0e3b392.2.2.2.2.2.2.1
  have native_cross_statopia_math_node_650303793_16dfb669 : ∀ (n : ℕ) (hn : 0 < n) (f : ℕ → ℝ)
    (hf : ∀ j ∈ Finset.range n, 0 ≤ f j),
    ∃ al mu : ℕ → ℝ,
      (∀ j ∈ Finset.range n, 0 < al j) ∧
      (∀ j ∈ Finset.range n, 0 < mu j) ∧
      (∏ j ∈ Finset.range n, al j) = 1 ∧
      (∏ j ∈ Finset.range n, mu j) = 1 ∧
      (∀ j ∈ Finset.range n, max (al j * f j) (mu j) ≤ max (1 : ℝ) (f j)) ∧
      (∏ j ∈ Finset.range n, max (al j * f j) (mu j)) ≤
        max (1 : ℝ) (∏ j ∈ Finset.range n, f j) := statopia_math_node_918316665_a0e3b392.2.2.2.2.2.2.2
  have native_cross_statopia_math_node_354878758_b06edb5d : ∀ (m W : ℕ) (hW : m ≤ W) (Theta0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (h0 : Theta0.dim 0 = m) (hout0 : Theta0.dim (Theta0.depth + 1) = m)
    (hw0 : ∀ j : ℕ, j ≤ Theta0.depth + 1 → Theta0.dim j ≤ W)
    (e : Fin W ≃ Fin m ⊕ Fin (W - m)),
    ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Theta.depth = Theta0.depth)
      (hin : Theta.dim 0 = W) (hout : Theta.dim (Theta.depth + 1) = W),
      (∀ j : ℕ, j ≤ Theta0.depth + 1 → Theta.dim j = Theta0.dim j + (W - m)) ∧
      (∀ j : ℕ, Theta.dim j ≤ W + ((Finset.range (Theta0.depth + 2)).sup Theta0.dim - m)) ∧
      (∀ j : ℕ, j ≤ Theta0.depth → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta j ≤ max (1 : ℝ) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta0 j)) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ max (1 : ℝ) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta0) ∧
      (∀ (x : Fin W → ℝ), (∀ t : Fin (W - m), 0 ≤ x (e.symm (Sum.inr t))) →
        ∀ i : Fin W,
          Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
              (Fin.cast hout.symm i) =
            (match e i with
              | Sum.inl a =>
                Theta0.eval
                  (fun i0 : Fin (Theta0.dim 0) => x (e.symm (Sum.inl (Fin.cast h0 i0))))
                  (Fin.cast hout0.symm a)
              | Sum.inr t => x (e.symm (Sum.inr t)))) := by
    intro m W hW Theta0 h0 hout0 hw0 e
    let d := Theta0.depth
    let dimT : ℕ → ℕ := fun j => if j ≤ d + 1 then Theta0.dim j + (W - m) else 0
    have hdimT : ∀ j : ℕ, j ≤ d + 1 → dimT j = Theta0.dim j + (W - m) :=
      fun j hj => if_pos hj
    have hin : dimT 0 = W := by
      rw [hdimT 0 (Nat.zero_le _), h0]; omega
    have hout : dimT (d + 1) = W := by
      rw [hdimT (d + 1) le_rfl, hout0]; omega
    have hsub_nonneg : ∀ (p q : ℕ) (M : Matrix (Fin p) (Fin q) ℝ) (I : Finset (Fin p))
        (J : Finset (Fin q)), 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm M I J := by
      intro p q M I J
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      split_ifs with h
      · unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm
        positivity
      · exact le_refl 0
    have hf_nonneg : ∀ j ∈ Finset.range (d + 1), 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta0 j := by
      intro j _
      refine Real.sSup_nonneg ?_
      rintro c ⟨I, J, hI, hJ, rfl⟩
      exact hsub_nonneg _ _ (Theta0.weight j) I J
    have key : ∃ al mu : ℕ → ℝ,
        (∀ j ∈ Finset.range (d + 1), 0 < al j) ∧
        (∀ j ∈ Finset.range (d + 1), 0 < mu j) ∧
        (∏ j ∈ Finset.range (d + 1), al j = 1) ∧
        (∏ j ∈ Finset.range (d + 1), mu j = 1) ∧
        (∀ j ∈ Finset.range (d + 1), max (al j * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta0 j) (mu j) ≤
          max 1 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta0 j)) ∧
        ((∏ j ∈ Finset.range (d + 1), max (al j * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta0 j) (mu j)) ≤
          max 1 (∏ j ∈ Finset.range (d + 1), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta0 j)) := by
      obtain ⟨al, mu, h1, h2, h3, h4, h5, h6⟩ :=
        native_cross_statopia_math_node_650303793_16dfb669 (d + 1) (by omega)
          (fun j => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta0 j) hf_nonneg
      exact ⟨al, mu, h1, h2, h3, h4, h5, h6⟩
    obtain ⟨al, mu, halpos, hmupos, halprod, hmulprod, hallayer, halprod2⟩ := key
    let phi : (j : ℕ) → j ≤ d + 1 → (Fin (dimT j) ≃ Fin (Theta0.dim j) ⊕ Fin (W - m)) :=
      fun j hj =>
        if h0j : j = 0 then
          h0j.symm ▸ ((finCongr hin).trans
            (e.trans (Equiv.sumCongr (finCongr h0.symm) (Equiv.refl (Fin (W - m))))))
        else if hdj : j = d + 1 then
          hdj.symm ▸ ((finCongr hout).trans
            (e.trans (Equiv.sumCongr (finCongr hout0.symm) (Equiv.refl (Fin (W - m))))))
        else
          (finCongr (hdimT j hj)).trans finSumFinEquiv.symm
  
    let hup1 : ∀ j : ℕ, j ≤ d → j + 1 ≤ d + 1 := fun j h => by omega
    let hup0 : ∀ j : ℕ, j ≤ d → j ≤ d + 1 := fun j h => by omega
    let wtb : (j : ℕ) → j ≤ d → Matrix (Fin (dimT (j + 1))) (Fin (dimT j)) ℝ := fun j h =>
      Matrix.of fun (i : Fin (dimT (j + 1))) (q : Fin (dimT j)) =>
        match phi (j + 1) (hup1 j h) i, phi j (hup0 j h) q with
        | Sum.inl a, Sum.inl c => al j * Theta0.weight j a c
        | Sum.inr b, Sum.inr g => if b = g then mu j else 0
        | _, _ => 0
    let bsb : (j : ℕ) → j ≤ d → Fin (dimT (j + 1)) → ℝ := fun j h =>
      fun (i : Fin (dimT (j + 1))) =>
        match phi (j + 1) (hup1 j h) i with
        | Sum.inl a => (∏ t ∈ Finset.range (j + 1), al t) * Theta0.bias j a
        | Sum.inr _ => 0
    let wt : (j : ℕ) → Matrix (Fin (dimT (j + 1))) (Fin (dimT j)) ℝ := fun j =>
      if h : j ≤ d then wtb j h else 0
    let bs : (j : ℕ) → Fin (dimT (j + 1)) → ℝ := fun j =>
      if h : j ≤ d then bsb j h else 0
  
    let Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN :=
      { depth := d, dim := dimT, weight := wt, bias := bs }
    have hsharp : ∀ j : ℕ, j ≤ d →
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta j ≤ max (al j * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta0 j) (mu j) := by
      refine native_cross_statopia_math_node_3582304565_bdfe3085 (W - m) d Theta0 Theta al mu rfl rfl
        (fun t ht => halpos t (Finset.mem_range.mpr (Nat.lt_succ_of_le ht)))
        (fun t ht => hmupos t (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))) phi ?_ ?_
      · intro j hj hj1 i q
        have h1 : wt j i q = wtb j hj i q := by
          simp only [wt]
          rw [dif_pos hj]
        have h2 : wtb j hj i q =
            (match phi (j + 1) (hup1 j hj) i, phi j (hup0 j hj) q with
              | Sum.inl a, Sum.inl c => al j * Theta0.weight j a c
              | Sum.inr b, Sum.inr g => if b = g then mu j else 0
              | _, _ => 0) := rfl
        have h3 : phi (j + 1) (hup1 j hj) i = phi (j + 1) hj1 i := rfl
        have h4 : phi j (hup0 j hj) q = phi j (Nat.le_trans hj (Nat.le_succ d)) q := rfl
        refine Eq.trans h1 (Eq.trans h2 ?_)
        rw [h3, h4]
        cases hA : phi (j + 1) hj1 i with
        | inl a =>
          cases hB : phi j (Nat.le_trans hj (Nat.le_succ d)) q with
          | inl c => rfl
          | inr g => rfl
        | inr b =>
          cases hB : phi j (Nat.le_trans hj (Nat.le_succ d)) q with
          | inl c => rfl
          | inr g =>
            by_cases hbg : b = g
            · simp only [if_pos hbg]
            · simp only [if_neg hbg]
      · intro j hj hj1 i
        have h1 : bs j i = bsb j hj i := by
          simp only [bs]
          rw [dif_pos hj]
        have h2 : bsb j hj i =
            (match phi (j + 1) (hup1 j hj) i with
              | Sum.inl a => (∏ t ∈ Finset.range (j + 1), al t) * Theta0.bias j a
              | Sum.inr _ => 0) := rfl
        have h3 : phi (j + 1) (hup1 j hj) i = phi (j + 1) hj1 i := rfl
        refine Eq.trans h1 (Eq.trans h2 ?_)
        rw [h3]
        cases hA : phi (j + 1) hj1 i with
        | inl a => rfl
        | inr b => rfl
  
  
    have heval : ∀ (x : Fin W → ℝ), (∀ t : Fin (W - m), 0 ≤ x (e.symm (Sum.inr t))) →
        ∀ i : Fin W,
          Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
              (Fin.cast hout.symm i) =
            (match e i with
              | Sum.inl a =>
                Theta0.eval
                  (fun i0 : Fin (Theta0.dim 0) => x (e.symm (Sum.inl (Fin.cast h0 i0))))
                  (Fin.cast hout0.symm a)
              | Sum.inr t => x (e.symm (Sum.inr t))) := by
      intro x hx i
      let x' : Fin (dimT 0) → ℝ := fun q => x (Fin.cast hin q)
      let x0 : Fin (Theta0.dim 0) → ℝ := fun a => x (e.symm (Sum.inl (Fin.cast h0 a)))
      let yv : Fin (W - m) → ℝ := fun t => x (e.symm (Sum.inr t))
      have hcongr_cast : ∀ {p q : ℕ} (h : p = q) (y : Fin p), finCongr h y = Fin.cast h y :=
        fun h y => rfl
      have hcast_inv : ∀ {p q : ℕ} (h : p = q) (y : Fin q), Fin.cast h (Fin.cast h.symm y) = y :=
        fun h y => Fin.ext rfl
      have hsumCongr_inl : ∀ {α β γ δ : Type} (f : α ≃ β) (g : γ ≃ δ) (a : α),
          Equiv.sumCongr f g (Sum.inl a) = Sum.inl (f a) := fun f g a => rfl
      have hsumCongr_inr : ∀ {α β γ δ : Type} (f : α ≃ β) (g : γ ≃ δ) (b : γ),
          Equiv.sumCongr f g (Sum.inr b) = Sum.inr (g b) := fun f g b => rfl
      have hphi_last : ∀ (hj : d + 1 ≤ d + 1),
          phi (d + 1) hj = (finCongr hout).trans
            (e.trans (Equiv.sumCongr (finCongr hout0.symm) (Equiv.refl (Fin (W - m))))) := by
        intro hj
        simp only [phi]
        rw [dif_neg (by omega : ¬ (d + 1 = 0))]
        simp
      have hinv : ∀ (j : ℕ) (hj : j ≤ d + 1) (i : Fin (dimT j)),
          Theta.evalAux j x' i =
            (match phi j hj i with
              | Sum.inl a => (∏ t ∈ Finset.range j, al t) * Theta0.evalAux j x0 a
              | Sum.inr t => (∏ t ∈ Finset.range j, mu t) * yv t) := by
        intro j
        induction j with
        | zero =>
          intro hj i
          have hphi_zero : phi 0 hj = (finCongr hin).trans
              (e.trans (Equiv.sumCongr (finCongr h0.symm) (Equiv.refl (Fin (W - m))))) := by
            simp only [phi]
            simp
          have hpt : phi 0 hj i =
              Equiv.sumCongr (finCongr h0.symm) (Equiv.refl (Fin (W - m)))
                (e (finCongr hin i)) := by
            rw [hphi_zero]
            rfl
          cases hh : phi 0 hj i with
          | inl a =>
            rw [hpt] at hh
            have h2 : e (finCongr hin i) = Sum.inl (Fin.cast h0 a) := by
              apply (Equiv.sumCongr (finCongr h0.symm) (Equiv.refl (Fin (W - m)))).injective
              rw [hh, hsumCongr_inl, hcongr_cast, hcast_inv h0.symm a]
            show x (Fin.cast hin i) =
              (∏ t ∈ Finset.range 0, al t) * Theta0.evalAux 0 x0 a
            rw [Finset.range_zero, Finset.prod_empty, one_mul]
            show x (Fin.cast hin i) = x (e.symm (Sum.inl (Fin.cast h0 a)))
            rw [← h2, Equiv.symm_apply_apply, hcongr_cast]
          | inr t =>
            rw [hpt] at hh
            have h2 : e (finCongr hin i) = Sum.inr t := by
              apply (Equiv.sumCongr (finCongr h0.symm) (Equiv.refl (Fin (W - m)))).injective
              rw [hh, hsumCongr_inr]
              rfl
            show x (Fin.cast hin i) = (∏ s ∈ Finset.range 0, mu s) * yv t
            rw [Finset.range_zero, Finset.prod_empty, one_mul]
            show x (Fin.cast hin i) = x (e.symm (Sum.inr t))
            rw [← h2, Equiv.symm_apply_apply, hcongr_cast]
        | succ j ih =>
          intro hj i
          have hjd : j ≤ d := by omega
          have hpi_irrel : ∀ {h1 h2 : j + 1 ≤ d + 1} (y : Fin (dimT (j + 1))),
              phi (j + 1) h1 y = phi (j + 1) h2 y := fun y => rfl
          have hpi_irrel0 : ∀ {h1 h2 : j ≤ d + 1} (y : Fin (dimT j)),
              phi j h1 y = phi j h2 y := fun y => rfl
          have hrelu : ∀ (c z : ℝ), 0 ≤ c → max (c * z) 0 = c * max z 0 := by
            intro c z hc
            by_cases hz : z ≤ 0
            · rw [max_eq_right hz, mul_zero, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc hz)]
            · rw [max_eq_left (le_of_lt (not_le.mp hz)),
                max_eq_left (mul_nonneg hc (le_of_lt (not_le.mp hz)))]
          have hLv : Theta.evalAux (j + 1) x' i =
              (if j < d then (fun u : ℝ => max u 0) else fun u : ℝ => u)
                ((∑ q : Fin (dimT j), wt j i q * Theta.evalAux j x' q) + bs j i) := rfl
          have hval_inl : ∀ (c : Fin (Theta0.dim j)),
              Theta.evalAux j x' ((phi j (hup0 j hjd)).symm (Sum.inl c)) =
                (∏ t ∈ Finset.range j, al t) * Theta0.evalAux j x0 c := by
            intro c
            rw [ih (hup0 j hjd) ((phi j (hup0 j hjd)).symm (Sum.inl c)),
              Equiv.apply_symm_apply]
          have hval_inr : ∀ (g : Fin (W - m)),
              Theta.evalAux j x' ((phi j (hup0 j hjd)).symm (Sum.inr g)) =
                (∏ t ∈ Finset.range j, mu t) * yv g := by
            intro g
            rw [ih (hup0 j hjd) ((phi j (hup0 j hjd)).symm (Sum.inr g)),
              Equiv.apply_symm_apply]
          cases hpi : phi (j + 1) hj i with
          | inl a =>
            have hwt_inl : ∀ (c : Fin (Theta0.dim j)),
                wt j i ((phi j (hup0 j hjd)).symm (Sum.inl c)) = al j * Theta0.weight j a c := by
              intro c
              simp only [wt]
              rw [dif_pos hjd]
              show (match phi (j + 1) (hup1 j hjd) i,
                    phi j (hup0 j hjd) ((phi j (hup0 j hjd)).symm (Sum.inl c)) with
                  | Sum.inl a, Sum.inl c => al j * Theta0.weight j a c
                  | Sum.inr b, Sum.inr g => if b = g then mu j else 0
                  | _, _ => 0) = al j * Theta0.weight j a c
              rw [hpi_irrel (h1 := hup1 j hjd) (h2 := hj) (y := i), hpi,
                Equiv.apply_symm_apply]
            have hwt_inr : ∀ (g : Fin (W - m)),
                wt j i ((phi j (hup0 j hjd)).symm (Sum.inr g)) = 0 := by
              intro g
              simp only [wt]
              rw [dif_pos hjd]
              show (match phi (j + 1) (hup1 j hjd) i,
                    phi j (hup0 j hjd) ((phi j (hup0 j hjd)).symm (Sum.inr g)) with
                  | Sum.inl a, Sum.inl c => al j * Theta0.weight j a c
                  | Sum.inr b, Sum.inr g => if b = g then mu j else 0
                  | _, _ => 0) = 0
              rw [hpi_irrel (h1 := hup1 j hjd) (h2 := hj) (y := i), hpi,
                Equiv.apply_symm_apply]
            have hbsv : bs j i = (∏ t ∈ Finset.range (j + 1), al t) * Theta0.bias j a := by
              simp only [bs]
              rw [dif_pos hjd]
              show (match phi (j + 1) (hup1 j hjd) i with
                  | Sum.inl a => (∏ t ∈ Finset.range (j + 1), al t) * Theta0.bias j a
                  | Sum.inr _ => 0) = (∏ t ∈ Finset.range (j + 1), al t) * Theta0.bias j a
              rw [hpi_irrel (h1 := hup1 j hjd) (h2 := hj) (y := i), hpi]
            have hzero : (∑ g : Fin (W - m), (0 : ℝ) * yv g) = 0 := by simp
            have hfac : al j * (∏ t ∈ Finset.range j, al t) =
                (∏ t ∈ Finset.range (j + 1), al t) := by
              rw [Finset.prod_range_succ]
              ring
            have hnn : 0 ≤ (∏ t ∈ Finset.range (j + 1), al t) := by
              refine Finset.prod_nonneg ?_
              intro t ht
              rw [Finset.mem_range] at ht
              exact le_of_lt (halpos t (Finset.mem_range.mpr (by omega)))
            have hsumfac : (∑ c : Fin (Theta0.dim j),
                  al j * Theta0.weight j a c * ((∏ t ∈ Finset.range j, al t) * Theta0.evalAux j x0 c))
                = (∏ t ∈ Finset.range (j + 1), al t)
                  * (∑ c : Fin (Theta0.dim j), Theta0.weight j a c * Theta0.evalAux j x0 c) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro c _
              rw [← hfac]
              ring
            have hsum1 : (∑ q : Fin (dimT j), wt j i q * Theta.evalAux j x' q) =
                (∑ c : Fin (Theta0.dim j),
                    al j * Theta0.weight j a c * ((∏ t ∈ Finset.range j, al t) * Theta0.evalAux j x0 c))
                  + (∑ g : Fin (W - m), (0 : ℝ) * yv g) := by
              rw [← Equiv.sum_comp (phi j (hup0 j hjd)).symm
                (fun q => wt j i q * Theta.evalAux j x' q)]
              rw [Fintype.sum_sum_type]
              have e1 : ∀ c : Fin (Theta0.dim j),
                  wt j i ((phi j (hup0 j hjd)).symm (Sum.inl c))
                      * Theta.evalAux j x' ((phi j (hup0 j hjd)).symm (Sum.inl c))
                    = al j * Theta0.weight j a c
                      * ((∏ t ∈ Finset.range j, al t) * Theta0.evalAux j x0 c) := by
                intro c
                rw [hwt_inl c, hval_inl c]
              have e2 : ∀ g : Fin (W - m),
                  wt j i ((phi j (hup0 j hjd)).symm (Sum.inr g))
                      * Theta.evalAux j x' ((phi j (hup0 j hjd)).symm (Sum.inr g))
                    = (0 : ℝ) * yv g := by
                intro g
                rw [hwt_inr g, hval_inr g, zero_mul, zero_mul]
              rw [Finset.sum_congr rfl (fun c _ => e1 c), Finset.sum_congr rfl (fun g _ => e2 g)]
            have hT : Theta0.evalAux (j + 1) x0 a =
                (if j < d then (fun u : ℝ => max u 0) else fun u : ℝ => u)
                  ((∑ c : Fin (Theta0.dim j), Theta0.weight j a c * Theta0.evalAux j x0 c)
                    + Theta0.bias j a) := rfl
            show Theta.evalAux (j + 1) x' i =
              (∏ t ∈ Finset.range (j + 1), al t) * Theta0.evalAux (j + 1) x0 a
            rw [hLv, hsum1, hzero, add_zero, hbsv, hsumfac, ← mul_add, hT]
            by_cases hlt : j < d
            · rw [if_pos hlt]
              exact hrelu _ _ hnn
            · rw [if_neg hlt]
  
  
          | inr t =>
            have hwt_inl : ∀ (c : Fin (Theta0.dim j)),
                wt j i ((phi j (hup0 j hjd)).symm (Sum.inl c)) = 0 := by
              intro c
              simp only [wt]
              rw [dif_pos hjd]
              show (match phi (j + 1) (hup1 j hjd) i,
                    phi j (hup0 j hjd) ((phi j (hup0 j hjd)).symm (Sum.inl c)) with
                  | Sum.inl a, Sum.inl c => al j * Theta0.weight j a c
                  | Sum.inr b, Sum.inr g => if b = g then mu j else 0
                  | _, _ => 0) = 0
              rw [hpi_irrel (h1 := hup1 j hjd) (h2 := hj) (y := i), hpi,
                Equiv.apply_symm_apply]
            have hwt_inr : ∀ (g : Fin (W - m)),
                wt j i ((phi j (hup0 j hjd)).symm (Sum.inr g)) = (if t = g then mu j else 0) := by
              intro g
              simp only [wt]
              rw [dif_pos hjd]
              show (match phi (j + 1) (hup1 j hjd) i,
                    phi j (hup0 j hjd) ((phi j (hup0 j hjd)).symm (Sum.inr g)) with
                  | Sum.inl a, Sum.inl c => al j * Theta0.weight j a c
                  | Sum.inr b, Sum.inr g => if b = g then mu j else 0
                  | _, _ => 0) = (if t = g then mu j else 0)
              rw [hpi_irrel (h1 := hup1 j hjd) (h2 := hj) (y := i), hpi,
                Equiv.apply_symm_apply]
            have hbsv : bs j i = 0 := by
              simp only [bs]
              rw [dif_pos hjd]
              show (match phi (j + 1) (hup1 j hjd) i with
                  | Sum.inl a => (∏ t ∈ Finset.range (j + 1), al t) * Theta0.bias j a
                  | Sum.inr _ => 0) = 0
              rw [hpi_irrel (h1 := hup1 j hjd) (h2 := hj) (y := i), hpi]
            have hfacm : mu j * (∏ s ∈ Finset.range j, mu s) =
                (∏ s ∈ Finset.range (j + 1), mu s) := by
              rw [Finset.prod_range_succ]
              ring
            have hreassoc : mu j * ((∏ s ∈ Finset.range j, mu s) * yv t) =
                (∏ s ∈ Finset.range (j + 1), mu s) * yv t := by
              rw [← hfacm]
              ring
            have hnnc : 0 ≤ (∏ s ∈ Finset.range (j + 1), mu s) := by
              refine Finset.prod_nonneg ?_
              intro s hs
              rw [Finset.mem_range] at hs
              exact le_of_lt (hmupos s (Finset.mem_range.mpr (by omega)))
            have hsum1 : (∑ q : Fin (dimT j), wt j i q * Theta.evalAux j x' q) =
                mu j * ((∏ s ∈ Finset.range j, mu s) * yv t) := by
              rw [← Equiv.sum_comp (phi j (hup0 j hjd)).symm
                (fun q => wt j i q * Theta.evalAux j x' q)]
              rw [Fintype.sum_sum_type]
              have e1 : ∀ c : Fin (Theta0.dim j),
                  wt j i ((phi j (hup0 j hjd)).symm (Sum.inl c))
                      * Theta.evalAux j x' ((phi j (hup0 j hjd)).symm (Sum.inl c)) = 0 := by
                intro c
                rw [hwt_inl c, zero_mul]
              have e2 : ∀ g : Fin (W - m),
                  wt j i ((phi j (hup0 j hjd)).symm (Sum.inr g))
                      * Theta.evalAux j x' ((phi j (hup0 j hjd)).symm (Sum.inr g))
                    = (if t = g then mu j else 0) * ((∏ s ∈ Finset.range j, mu s) * yv g) := by
                intro g
                rw [hwt_inr g, hval_inr g]
              rw [Finset.sum_congr rfl (fun c _ => e1 c), Finset.sum_congr rfl (fun g _ => e2 g)]
              have hz : (∑ c : Fin (Theta0.dim j), (0 : ℝ)) = 0 := by simp
              rw [hz, zero_add]
              refine Eq.trans (Finset.sum_eq_single t ?_ ?_) ?_
              · intro g _ hg
                rw [if_neg (fun h => hg h.symm), zero_mul]
              · intro ht
                exact absurd (Finset.mem_univ t) ht
              · rw [if_pos rfl]
            show Theta.evalAux (j + 1) x' i =
              (∏ s ∈ Finset.range (j + 1), mu s) * yv t
            rw [hLv, hsum1, hbsv, add_zero, hreassoc]
            by_cases hlt : j < d
            · rw [if_pos hlt]
              exact max_eq_left (mul_nonneg hnnc (hx t))
            · rw [if_neg hlt]
  
  
  
  
      have hkey := hinv (d + 1) le_rfl (Fin.cast hout.symm i)
      have hphi_pt : phi (d + 1) le_rfl (Fin.cast hout.symm i) =
          Equiv.sumCongr (finCongr hout0.symm) (Equiv.refl (Fin (W - m))) (e i) := by
        rw [hphi_last le_rfl]
        change Equiv.sumCongr (finCongr hout0.symm) (Equiv.refl (Fin (W - m)))
            (e ((finCongr hout) (Fin.cast hout.symm i))) =
          Equiv.sumCongr (finCongr hout0.symm) (Equiv.refl (Fin (W - m))) (e i)
        rw [hcongr_cast, hcast_inv hout i]
      refine hkey.trans ?_
      rw [hphi_pt]
      cases hh : e i with
      | inl a =>
        rw [hsumCongr_inl]
        simp only [hcongr_cast, halprod, one_mul]
        rfl
      | inr t =>
        show (∏ s ∈ Finset.range (d + 1), mu s) * yv ((Equiv.refl (Fin (W - m))) t) =
          x (e.symm (Sum.inr t))
        rw [hmulprod, one_mul]
        rfl
  
  
  
  
  
    refine ⟨Theta, rfl, hin, hout, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      exact hdimT j hj
    · intro j
      have hmem : 0 ∈ Finset.range (Theta0.depth + 2) := by
        rw [Finset.mem_range]; omega
      have hmS : m ≤ (Finset.range (Theta0.depth + 2)).sup Theta0.dim := by
        calc m = Theta0.dim 0 := h0.symm
          _ ≤ (Finset.range (Theta0.depth + 2)).sup Theta0.dim := Finset.le_sup hmem
      by_cases hj : j ≤ d + 1
      · have hj' : j ≤ Theta0.depth + 1 := hj
        have hmemj : j ∈ Finset.range (Theta0.depth + 2) := by
          rw [Finset.mem_range]; omega
        have hjS : Theta0.dim j ≤ (Finset.range (Theta0.depth + 2)).sup Theta0.dim :=
          Finset.le_sup hmemj
        rw [show Theta.dim j = Theta0.dim j + (W - m) from hdimT j hj]
        omega
      · rw [show Theta.dim j = 0 from if_neg hj]
        omega
    · intro j hj
      have hj' : j ≤ d := hj
      exact le_trans (hsharp j hj') (hallayer j (Finset.mem_range.mpr (by omega)))
    · have hstep : (∏ j ∈ Finset.range (d + 1), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta j) ≤
          ∏ j ∈ Finset.range (d + 1), max (al j * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta0 j) (mu j) := by
        refine Finset.prod_le_prod ?_ ?_
        · intro j _
          refine Real.sSup_nonneg ?_
          rintro c ⟨I, J, hI, hJ, rfl⟩
          exact hsub_nonneg _ _ (Theta.weight j) I J
        · intro j hj
          exact hsharp j (by rw [Finset.mem_range] at hj; omega)
      have hgoal : (∏ j ∈ Finset.range (d + 1), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta j) ≤
          max 1 (∏ j ∈ Finset.range (d + 1), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta0 j) :=
        le_trans hstep halprod2
      exact hgoal
    · exact heval
  have native_cross_statopia_math_node_2498682842_6ea51a52 : ∀ (Theta1 Theta2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (h12 : Theta1.dim (Theta1.depth + 1) = Theta2.dim 0)
    (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (hdepth : Theta.depth = Theta1.depth + Theta2.depth)
    (hdim1 : ∀ j : ℕ, j ≤ Theta1.depth → Theta.dim j = Theta1.dim j)
    (hdim2 : ∀ t : ℕ, t ≤ Theta2.depth → Theta.dim (Theta1.depth + 1 + t) = Theta2.dim (t + 1))
    (hW1 : ∀ (j : ℕ), j < Theta1.depth →
      ∀ (e1 : Theta.dim (j + 1) = Theta1.dim (j + 1)) (e2 : Theta.dim j = Theta1.dim j)
        (i : Fin (Theta.dim (j + 1))) (q : Fin (Theta.dim j)),
        Theta.weight j i q = Theta1.weight j (Fin.cast e1 i) (Fin.cast e2 q))
    (hB1 : ∀ (j : ℕ), j < Theta1.depth →
      ∀ (e1 : Theta.dim (j + 1) = Theta1.dim (j + 1)) (i : Fin (Theta.dim (j + 1))),
        Theta.bias j i = Theta1.bias j (Fin.cast e1 i))
    (hWf : ∀ (e1 : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
      (e2 : Theta.dim Theta1.depth = Theta1.dim Theta1.depth)
      (i : Fin (Theta.dim (Theta1.depth + 1))) (q : Fin (Theta.dim Theta1.depth)),
      Theta.weight Theta1.depth i q =
        ∑ p : Fin (Theta2.dim 0),
          Theta2.weight 0 (Fin.cast e1 i) p *
            Theta1.weight Theta1.depth (Fin.cast (Eq.symm h12) p) (Fin.cast e2 q))
    (hBf : ∀ (e1 : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
      (i : Fin (Theta.dim (Theta1.depth + 1))),
      Theta.bias Theta1.depth i =
        (∑ p : Fin (Theta2.dim 0),
          Theta2.weight 0 (Fin.cast e1 i) p *
            Theta1.bias Theta1.depth (Fin.cast (Eq.symm h12) p)) + Theta2.bias 0 (Fin.cast e1 i)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta Theta1.depth ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 Theta1.depth * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 0 := by
    intro Theta1 Theta2 h12 Theta hdepth hdim1 hdim2 hW1 hB1 hWf hBf
    have e1 : Theta.dim (Theta1.depth + 1) = Theta2.dim 1 := by
      simpa using hdim2 0 (Nat.zero_le Theta2.depth)
    have e2 : Theta.dim Theta1.depth = Theta1.dim Theta1.depth := hdim1 Theta1.depth le_rfl
    have hrow_transfer_J : ∀ (n : ℕ) (hn : n < Theta1.depth)
        (e1 : Theta.dim (n + 1) = Theta1.dim (n + 1)) (e2' : Theta.dim n = Theta1.dim n)
        (i j : Fin (Theta.dim (n + 1))),
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta1 n (Fin.cast e1 i) = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta1 n (Fin.cast e1 j)) →
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta n i = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta n j) := by
      intro n hn e1 e2' i j hij
      have hWl : ∀ q : Fin (Theta.dim n),
          Theta.weight n i q = Theta1.weight n (Fin.cast e1 i) (Fin.cast e2' q) :=
        fun q => hW1 n hn e1 e2' i q
      have hWr : ∀ q : Fin (Theta.dim n),
          Theta.weight n j q = Theta1.weight n (Fin.cast e1 j) (Fin.cast e2' q) :=
        fun q => hW1 n hn e1 e2' j q
      have hBl : Theta.bias n i = Theta1.bias n (Fin.cast e1 i) := hB1 n hn e1 i
      have hBr : Theta.bias n j = Theta1.bias n (Fin.cast e1 j) := hB1 n hn e1 j
      refine Prod.ext ?_ ?_
      · funext q
        show Theta.weight n i q = -Theta.weight n j q
        rw [hWl q, hWr q]
        have h3 := congrArg (fun z => z.1 (Fin.cast e2' q)) hij
        simpa using h3
      · show Theta.bias n i = -Theta.bias n j
        rw [hBl, hBr]
        have h3 := congrArg (fun z => z.2) hij
        simpa using h3
    have hJadm2 : ∀ (n : ℕ) (hn : n ≤ Theta1.depth) (e : Theta.dim n = Theta1.dim n)
        (K : Finset (Fin (Theta.dim n))),
        K ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta n → K.image (Fin.cast e) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta1 n := by
      intro n
      cases n with
      | zero =>
        intro hn e K hK
        have hKuniv : K = Finset.univ := by
          simpa only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet] using hK
        rw [hKuniv]
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
        apply Finset.eq_univ_of_forall
        intro b
        exact Finset.mem_image.mpr ⟨Fin.cast e.symm b, Finset.mem_univ _, Fin.ext rfl⟩
      | succ m =>
        intro hn e K hK
        have hKcond : ∀ i ∈ K, ∀ j ∈ K, i ≠ j →
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta m i ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta m j) := by
          have h := hK
          simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet] at h
          rw [if_neg (by omega : ¬ m = Theta.depth)] at h
          exact h
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
        rw [if_neg (by omega : ¬ m = Theta1.depth)]
        intro i hi j hj hij
        obtain ⟨i0, hi0, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨j0, hj0, rfl⟩ := Finset.mem_image.mp hj
        intro hcontra
        exact (hKcond i0 hi0 j0 hj0 (fun h => hij (by rw [h])))
          (hrow_transfer_J m (by omega) e (hdim1 m (by omega)) i0 j0 hcontra)
    have hW : ∀ (i : Fin (Theta.dim (Theta1.depth + 1))) (q : Fin (Theta.dim Theta1.depth)),
        Theta.weight Theta1.depth i q =
          ∑ p : Fin (Theta2.dim 0),
            Theta2.weight 0 (Fin.cast e1 i) p *
              Theta1.weight Theta1.depth (Fin.cast (Eq.symm h12) p) (Fin.cast e2 q) := hWf e1 e2
    have hB : ∀ (i : Fin (Theta.dim (Theta1.depth + 1))),
        Theta.bias Theta1.depth i =
          (∑ p : Fin (Theta2.dim 0),
            Theta2.weight 0 (Fin.cast e1 i) p *
              Theta1.bias Theta1.depth (Fin.cast (Eq.symm h12) p)) + Theta2.bias 0 (Fin.cast e1 i) :=
      hBf e1
    have matOpNorm_nonneg : ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
        (A : Matrix m n ℝ), 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A := by
      intro m n _ _ _ A
      exact norm_nonneg _
    have matOpNorm_mul_le : ∀ {m n l : Type} [Fintype m] [Fintype n] [Fintype l]
        [DecidableEq n] [DecidableEq l] (A : Matrix m n ℝ) (B : Matrix n l ℝ),
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (A * B) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm B := by
      intro m n l _ _ _ _ _ A B
      have hcomp : ∀ x : EuclideanSpace ℝ l,
          (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A * B))) x =
            (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A))
              ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)) x) := by
        intro x
        ext i
        show ((Matrix.toEuclideanLin (A * B)) x).ofLp i =
          ((Matrix.toEuclideanLin A) ((Matrix.toEuclideanLin B) x)).ofLp i
        rw [Matrix.ofLp_toEuclideanLin_apply, Matrix.ofLp_toEuclideanLin_apply,
          Matrix.ofLp_toEuclideanLin_apply, ← Matrix.mulVec_mulVec]
      have hbound : ∀ x : EuclideanSpace ℝ l,
          ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A * B))) x‖
            ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm B * ‖x‖ := by
        intro x
        rw [hcomp x]
        calc ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A))
                ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)) x)‖
            ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A *
                ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)) x‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm B * ‖x‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
                (matOpNorm_nonneg A)
          _ = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm B * ‖x‖ := by ring
      exact ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (matOpNorm_nonneg A) (matOpNorm_nonneg B)) hbound
    let G : (I : Finset (Fin (Theta.dim (Theta1.depth + 1)))) →
        Matrix ↥I (Fin (Theta2.dim 0)) ℝ :=
      fun I i p => Theta2.weight 0 (Fin.cast e1 (i : Fin (Theta.dim (Theta1.depth + 1)))) p
    let F : (J : Finset (Fin (Theta.dim Theta1.depth))) →
        Matrix (Fin (Theta2.dim 0)) ↥J ℝ :=
      fun J p q => Theta1.weight Theta1.depth (Fin.cast (Eq.symm h12) p)
        (Fin.cast e2 (q : Fin (Theta.dim Theta1.depth)))
    have hmat : ∀ (I : Finset (Fin (Theta.dim (Theta1.depth + 1))))
        (J : Finset (Fin (Theta.dim Theta1.depth))),
        ((fun (i : ↥I) (q : ↥J) =>
            Theta.weight Theta1.depth (i : Fin (Theta.dim (Theta1.depth + 1)))
              (q : Fin (Theta.dim Theta1.depth))) : Matrix ↥I ↥J ℝ) = G I * F J := by
      intro I J
      funext i q
      rw [Matrix.mul_apply]
      exact hW (i : Fin (Theta.dim (Theta1.depth + 1))) (q : Fin (Theta.dim Theta1.depth))
    have hstep : ∀ (I : Finset (Fin (Theta.dim (Theta1.depth + 1))))
        (J : Finset (Fin (Theta.dim Theta1.depth))),
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta.weight Theta1.depth) I J ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (G I) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (F J) := by
      intro I J
      by_cases hIJ : I.Nonempty ∧ J.Nonempty
      · unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
        rw [if_pos hIJ]
        rw [hmat I J]
        exact matOpNorm_mul_le _ _
      · unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
        rw [if_neg hIJ]
        exact mul_nonneg (matOpNorm_nonneg _) (matOpNorm_nonneg _)
    have admSet_nonempty : ∀ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (n : ℕ), (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ n).Nonempty := by
      intro Θ n
      cases n with
      | zero => exact ⟨Finset.univ, by simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]⟩
      | succ k =>
        by_cases hk : k = Θ.depth
        · exact ⟨Finset.univ, by simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, hk]⟩
        · exact ⟨∅, by simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, hk]⟩
    have submatrixNorm_nonneg : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ)
        (I : Finset (Fin p)) (J : Finset (Fin q)), 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm W I J := by
      intro p q W I J
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      by_cases h : I.Nonempty ∧ J.Nonempty
      · rw [if_pos h]
        exact matOpNorm_nonneg _
      · rw [if_neg h]
    have bddAbove_ssnp : ∀ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (j : ℕ), BddAbove {c : ℝ |
        ∃ (I : Finset (Fin (Θ.dim (j + 1)))) (J : Finset (Fin (Θ.dim j))),
          I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ (j + 1) ∧ J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ j ∧
            c = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Θ.weight j) I J} := by
      intro Θ j
      have hfin : {c : ℝ | ∃ (I : Finset (Fin (Θ.dim (j + 1))))
          (J : Finset (Fin (Θ.dim j))),
          I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ (j + 1) ∧ J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ j ∧
            c = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Θ.weight j) I J}.Finite :=
        (Set.finite_range (fun p : Finset (Fin (Θ.dim (j + 1))) × Finset (Fin (Θ.dim j)) =>
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Θ.weight j) p.1 p.2)).subset (by
            rintro c ⟨I, J, hI, hJ, rfl⟩
            exact ⟨(I, J), rfl⟩)
      exact hfin.bddAbove
    have nonempty_ssnp : ∀ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (j : ℕ), {c : ℝ |
        ∃ (I : Finset (Fin (Θ.dim (j + 1)))) (J : Finset (Fin (Θ.dim j))),
          I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ (j + 1) ∧ J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ j ∧
            c = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Θ.weight j) I J}.Nonempty := by
      intro Θ j
      obtain ⟨I, hI⟩ := admSet_nonempty Θ (j + 1)
      obtain ⟨J, hJ⟩ := admSet_nonempty Θ j
      exact ⟨PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Θ.weight j) I J, I, J, hI, hJ, rfl⟩
    have le_ssnp : ∀ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (j : ℕ) (I : Finset (Fin (Θ.dim (j + 1))))
        (J : Finset (Fin (Θ.dim j))), I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ (j + 1) → J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ j →
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Θ.weight j) I J ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ j := by
      intro Θ j I J hI hJ
      exact (Real.isLUB_sSup (nonempty_ssnp Θ j) (bddAbove_ssnp Θ j)).1
        ⟨I, J, hI, hJ, rfl⟩
    have hfac2 : 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 0 := by
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
      obtain ⟨I0, hI0⟩ := admSet_nonempty Theta2 1
      exact Real.sSup_nonneg' ⟨PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta2.weight 0) I0 Finset.univ,
        ⟨I0, Finset.univ, hI0, by simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet], rfl⟩, submatrixNorm_nonneg _ _ _⟩
    have hfac1 : 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 Theta1.depth := by
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
      obtain ⟨J0, hJ0⟩ := admSet_nonempty Theta1 Theta1.depth
      exact Real.sSup_nonneg' ⟨PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta1.weight Theta1.depth) Finset.univ J0,
        ⟨Finset.univ, J0, by simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet], hJ0, rfl⟩, submatrixNorm_nonneg _ _ _⟩
    have reindexE_norm : ∀ {β β' : Type} [Fintype β] [Fintype β'] (ψ : β' ≃ β)
        (u : EuclideanSpace ℝ β'),
        ‖(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ψ) u‖ = ‖u‖ := by
      intro β β' _ _ ψ u
      exact LinearIsometryEquiv.norm_map _ u
    have reindexE_ofLp : ∀ {β β' : Type} [Fintype β] [Fintype β'] (ψ : β' ≃ β)
        (u : EuclideanSpace ℝ β') (j : β),
        ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ψ) u).ofLp j = u.ofLp (ψ.symm j) := by
      intro β β' _ _ ψ u j
      rw [LinearIsometryEquiv.piLpCongrLeft_apply]
      simp
    have reindexE_symm : ∀ {β β' : Type} [Fintype β] [Fintype β'] (ψ : β' ≃ β)
        (z : EuclideanSpace ℝ β) (i : β'),
        ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ψ).symm z).ofLp i = z.ofLp (ψ i) := by
      intro β β' _ _ ψ z i
      rw [LinearIsometryEquiv.piLpCongrLeft_symm]
      rw [LinearIsometryEquiv.piLpCongrLeft_apply]
      simp
    have sum_reindex : ∀ {β β' : Type} [Fintype β] [Fintype β'] (ψ : β' ≃ β) (f : β → ℝ),
        (∑ j : β, f j) = ∑ j' : β', f (ψ j') := by
      intro β β' _ _ ψ f
      refine Finset.sum_bij (fun (a : β) (_ : a ∈ Finset.univ) => ψ.symm a) ?_ ?_ ?_ ?_
      · intro a _
        exact Finset.mem_univ _
      · intro a₁ _ a₂ _ h
        exact ψ.symm.injective h
      · intro b _
        exact ⟨ψ b, Finset.mem_univ _, by simp⟩
      · intro a _
        simp
    have submatrix_mulVec_reindex : ∀ {α α' β β' : Type} [Fintype β] [Fintype β']
        (g : α' → α) (f : β' ≃ β) (A : Matrix α β ℝ) (v : β' → ℝ) (i : α'),
        (A.submatrix g (fun j => f j)).mulVec v i = (A.mulVec (fun j => v (f.symm j))) (g i) := by
      intro α α' β β' _ _ g f A v i
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      rw [sum_reindex f (fun j => A (g i) j * v (f.symm j))]
      simp
    have reindexE_apply_symm : ∀ {β β' : Type} [Fintype β] [Fintype β'] (ψ : β' ≃ β)
        (z : EuclideanSpace ℝ β),
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ψ)
          ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ψ).symm z) = z := by
      intro β β' _ _ ψ z
      ext i
      rw [reindexE_ofLp, reindexE_symm]
      simp
    have matOpNorm_submatrix_equiv : ∀ {α α' β β' : Type} [Fintype α] [Fintype α']
        [Fintype β] [Fintype β'] [DecidableEq β] [DecidableEq β']
        (e : α' ≃ α) (f : β' ≃ β) (A : Matrix α β ℝ),
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (A.submatrix (fun i => e i) (fun j => f j)) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A := by
      intro α α' β β' _ _ _ _ _ _ e f A
      have hpt : ∀ x : EuclideanSpace ℝ β',
          (LinearMap.toContinuousLinearMap
              (Matrix.toEuclideanLin (A.submatrix (fun i => e i) (fun j => f j)))) x =
            (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm
              ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A))
                ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ f) x)) := by
        intro x
        ext i
        show ((Matrix.toEuclideanLin (A.submatrix (fun i => e i) (fun j => f j))) x).ofLp i =
          (((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm
            ((Matrix.toEuclideanLin A)
              ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ f) x))).ofLp i)
        rw [reindexE_symm]
        rw [Matrix.ofLp_toEuclideanLin_apply, Matrix.ofLp_toEuclideanLin_apply]
        rw [show ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ f) x).ofLp =
            fun j => x.ofLp (f.symm j) from funext (fun j => reindexE_ofLp f x j)]
        exact submatrix_mulVec_reindex (fun i => e i) f A x.ofLp i
      have hle1 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (A.submatrix (fun i => e i) (fun j => f j)) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A := by
        refine ContinuousLinearMap.opNorm_le_bound _ (matOpNorm_nonneg A) ?_
        intro x
        rw [hpt x, LinearIsometryEquiv.piLpCongrLeft_symm, reindexE_norm]
        calc ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A))
                ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ f) x)‖
            ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A * ‖(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ f) x‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A * ‖x‖ := by rw [reindexE_norm]
      have hle2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (A.submatrix (fun i => e i) (fun j => f j)) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (matOpNorm_nonneg _) ?_
        intro y
        have h := hpt ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ f).symm y)
        have h2 := reindexE_apply_symm f y
        rw [h2] at h
        have hid : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) y =
            (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e)
              ((LinearMap.toContinuousLinearMap
                (Matrix.toEuclideanLin (A.submatrix (fun i => e i) (fun j => f j))))
                ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ f).symm y)) := by
          rw [h]
          exact (reindexE_apply_symm e ((LinearMap.toContinuousLinearMap
            (Matrix.toEuclideanLin A)) y)).symm
        rw [hid, reindexE_norm]
        calc ‖(LinearMap.toContinuousLinearMap
                (Matrix.toEuclideanLin (A.submatrix (fun i => e i) (fun j => f j))))
                ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ f).symm y)‖
            ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (A.submatrix (fun i => e i) (fun j => f j)) *
                ‖(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ f).symm y‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (A.submatrix (fun i => e i) (fun j => f j)) * ‖y‖ := by
              rw [LinearIsometryEquiv.piLpCongrLeft_symm, reindexE_norm]
      exact le_antisymm hle1 hle2
    have hrow_transfer : ∀ (i j : Fin (Theta.dim (Theta1.depth + 1))),
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta2 0 (Fin.cast e1 i) = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta2 0 (Fin.cast e1 j)) →
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta Theta1.depth i = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta Theta1.depth j) := by
      intro i j hij
      have hW2 : ∀ p : Fin (Theta2.dim 0),
          Theta2.weight 0 (Fin.cast e1 i) p = -Theta2.weight 0 (Fin.cast e1 j) p := by
        intro p
        have h := congrArg (fun z => z.1 p) hij
        simpa using h
      have hB2 : Theta2.bias 0 (Fin.cast e1 i) = -Theta2.bias 0 (Fin.cast e1 j) := by
        have h := congrArg (fun z => z.2) hij
        simpa using h
      have hsumW : ∀ q : Fin (Theta.dim Theta1.depth),
          (∑ p : Fin (Theta2.dim 0),
              Theta2.weight 0 (Fin.cast e1 i) p *
                Theta1.weight Theta1.depth (Fin.cast (Eq.symm h12) p) (Fin.cast e2 q))
            = -(∑ p : Fin (Theta2.dim 0),
              Theta2.weight 0 (Fin.cast e1 j) p *
                Theta1.weight Theta1.depth (Fin.cast (Eq.symm h12) p) (Fin.cast e2 q)) := by
        intro q
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun p _ => by rw [hW2 p]; ring)
      have hsumB : (∑ p : Fin (Theta2.dim 0),
            Theta2.weight 0 (Fin.cast e1 i) p *
              Theta1.bias Theta1.depth (Fin.cast (Eq.symm h12) p))
          = -(∑ p : Fin (Theta2.dim 0),
            Theta2.weight 0 (Fin.cast e1 j) p *
              Theta1.bias Theta1.depth (Fin.cast (Eq.symm h12) p)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun p _ => by rw [hW2 p]; ring)
      refine Prod.ext ?_ ?_
      · funext q
        show Theta.weight Theta1.depth i q = -Theta.weight Theta1.depth j q
        rw [hW i q, hW j q]
        exact hsumW q
      · show Theta.bias Theta1.depth i = -Theta.bias Theta1.depth j
        rw [hB i, hB j, hsumB, hB2]
        ring
    have hIimage_adm : ∀ (I : Finset (Fin (Theta.dim (Theta1.depth + 1)))),
        I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta (Theta1.depth + 1) →
        I.image (Fin.cast e1) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta2 (0 + 1) := by
      intro I hI
      by_cases h2 : Theta2.depth = 0
      · have hIuniv : I = Finset.univ := by
          have h := hI
          simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet] at h
          rw [if_pos (by omega : Theta1.depth = Theta.depth)] at h
          exact h
        rw [hIuniv]
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
        rw [if_pos (by omega : (0 : ℕ) = Theta2.depth)]
        apply Finset.eq_univ_of_forall
        intro b
        exact Finset.mem_image.mpr ⟨Fin.cast e1.symm b, Finset.mem_univ _, Fin.ext rfl⟩
      · have hIcond : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta Theta1.depth i ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta Theta1.depth j) := by
          have h := hI
          simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet] at h
          rw [if_neg (by omega : ¬ Theta1.depth = Theta.depth)] at h
          exact h
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
        rw [if_neg (by omega : ¬ (0 : ℕ) = Theta2.depth)]
        intro i hi j hj hij
        obtain ⟨i0, hi0, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨j0, hj0, rfl⟩ := Finset.mem_image.mp hj
        intro hcontra
        exact (hIcond i0 hi0 j0 hj0 (fun h => hij (by rw [h]))) (hrow_transfer i0 j0 hcontra)
    have matOpNorm_eq_zero_of_norm_zero : ∀ {m n : Type} [Fintype m] [Fintype n]
        [DecidableEq n] (A : Matrix m n ℝ),
        ((∀ z : EuclideanSpace ℝ m, ‖z‖ = 0) ∨ (∀ x : EuclideanSpace ℝ n, ‖x‖ = 0)) →
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A = 0 := by
      intro m n _ _ _ A h
      rcases h with h | h
      · refine le_antisymm ?_ (matOpNorm_nonneg A)
        refine ContinuousLinearMap.opNorm_le_bound _ le_rfl ?_
        intro x
        rw [h]
        simp
      · refine le_antisymm ?_ (matOpNorm_nonneg A)
        refine ContinuousLinearMap.opNorm_le_bound _ le_rfl ?_
        intro x
        have h1 := ContinuousLinearMap.le_opNorm
          (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) x
        rw [h x, mul_zero] at h1
        rw [h x, mul_zero]
        exact h1
    have hIside : ∀ (I : Finset (Fin (Theta.dim (Theta1.depth + 1)))),
        I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta (Theta1.depth + 1) → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (G I) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 0 := by
      intro I hI
      have hadm := hIimage_adm I hI
      have huniv0 : (Finset.univ : Finset (Fin (Theta2.dim 0))) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta2 0 := by
        simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
      have memI' : ∀ i : ↥I,
          Fin.cast e1 (i : Fin (Theta.dim (Theta1.depth + 1))) ∈ I.image (Fin.cast e1) :=
        fun i => Finset.mem_image.mpr ⟨(i : Fin (Theta.dim (Theta1.depth + 1))), i.2, rfl⟩
      let eII : ↥I ≃ ↥(I.image (Fin.cast e1)) :=
        Equiv.ofBijective
          (fun i : ↥I => (⟨Fin.cast e1 (i : Fin (Theta.dim (Theta1.depth + 1))), memI' i⟩ :
            ↥(I.image (Fin.cast e1))))
          ⟨fun i1 i2 hh => Subtype.ext
              (Fin.ext (a := (i1 : Fin (Theta.dim (Theta1.depth + 1))))
                (b := (i2 : Fin (Theta.dim (Theta1.depth + 1))))
                (congrArg (fun z : Fin (Theta2.dim 1) => z.val) (congrArg
                  (fun z : ↥(I.image (Fin.cast e1)) => (z : Fin (Theta2.dim 1))) hh))),
            fun i' => by
              obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp i'.2
              exact ⟨⟨a, ha⟩, Subtype.ext hfa⟩⟩
      let eC : Fin (Theta2.dim 0) ≃ ↥(Finset.univ : Finset (Fin (Theta2.dim 0))) :=
        { toFun := fun j => ⟨j, Finset.mem_univ j⟩
          invFun := fun j => (j : Fin (Theta2.dim 0))
          left_inv := fun j => rfl
          right_inv := fun j => rfl }
      let B : Matrix ↥(I.image (Fin.cast e1)) ↥(Finset.univ : Finset (Fin (Theta2.dim 0))) ℝ :=
        fun i j => Theta2.weight 0 (i : Fin (Theta2.dim 1)) (j : Fin (Theta2.dim 0))
      have hGeq : (G I : Matrix ↥I (Fin (Theta2.dim 0)) ℝ) =
          B.submatrix (fun i => eII i) (fun j => eC j) := by
        funext i j
        rfl
      have heq : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (G I) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm B := by
        rw [hGeq, matOpNorm_submatrix_equiv eII eC B]
      by_cases hne : (I.image (Fin.cast e1)).Nonempty ∧
          (Finset.univ : Finset (Fin (Theta2.dim 0))).Nonempty
      · have hsub : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta2.weight 0) (I.image (Fin.cast e1)) Finset.univ =
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm B := by
          unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
          rw [if_pos hne]
        rw [heq, ← hsub]
        exact le_ssnp Theta2 0 (I.image (Fin.cast e1)) Finset.univ hadm huniv0
      · have hzero : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (G I) = 0 := by
          rw [heq]
          refine matOpNorm_eq_zero_of_norm_zero B ?_
          by_cases hemp : I.image (Fin.cast e1) = ∅
          · left
            intro z
            rw [EuclideanSpace.norm_eq]
            have hsum : (∑ i : ↥(I.image (Fin.cast e1)), ‖z.ofLp i‖ ^ 2) = 0 := by
              apply Finset.sum_eq_zero
              intro xi hxi
              obtain ⟨a, ha⟩ := xi
              rw [hemp] at ha
              simp at ha
            rw [hsum]
            simp
          · right
            have huniv : ¬ (Finset.univ : Finset (Fin (Theta2.dim 0))).Nonempty := by
              intro huu
              exact hne ⟨Finset.nonempty_iff_ne_empty.mpr hemp, huu⟩
            intro x
            rw [EuclideanSpace.norm_eq]
            have hdim0 : Theta2.dim 0 = 0 := by
              rcases Nat.eq_zero_or_pos (Theta2.dim 0) with h | h
              · exact h
              · exact absurd ⟨⟨0, h⟩, Finset.mem_univ _⟩ huniv
            have hsum : (∑ i : ↥(Finset.univ : Finset (Fin (Theta2.dim 0))),
                ‖x.ofLp i‖ ^ 2) = 0 := by
              apply Finset.sum_eq_zero
              intro xi hxi
              obtain ⟨a, ha⟩ := xi
              have h1 : a.val < Theta2.dim 0 := a.isLt
              have h2 : a.val < 0 := by omega
              exact absurd h2 (Nat.not_lt_zero _)
            rw [hsum]
            simp
        rw [hzero]
        exact hfac2
    have hJside : ∀ (J : Finset (Fin (Theta.dim Theta1.depth))),
        J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta Theta1.depth → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (F J) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 Theta1.depth := by
      intro J hJ
      have hadm := hJadm2 Theta1.depth le_rfl e2 J hJ
      have huniv1 : (Finset.univ : Finset (Fin (Theta1.dim (Theta1.depth + 1)))) ∈
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta1 (Theta1.depth + 1) := by
        simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
      have memJ : ∀ q : ↥J,
          Fin.cast e2 (q : Fin (Theta.dim Theta1.depth)) ∈ J.image (Fin.cast e2) :=
        fun q => Finset.mem_image.mpr ⟨(q : Fin (Theta.dim Theta1.depth)), q.2, rfl⟩
      let eJ : ↥J ≃ ↥(J.image (Fin.cast e2)) :=
        Equiv.ofBijective
          (fun q : ↥J => (⟨Fin.cast e2 (q : Fin (Theta.dim Theta1.depth)), memJ q⟩ :
            ↥(J.image (Fin.cast e2))))
          ⟨fun q1 q2 hh => Subtype.ext
              (Fin.ext (a := (q1 : Fin (Theta.dim Theta1.depth)))
                (b := (q2 : Fin (Theta.dim Theta1.depth)))
                (congrArg (fun z : Fin (Theta1.dim Theta1.depth) => z.val) (congrArg
                  (fun z : ↥(J.image (Fin.cast e2)) => (z : Fin (Theta1.dim Theta1.depth))) hh))),
            fun q' => by
              obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp q'.2
              exact ⟨⟨a, ha⟩, Subtype.ext hfa⟩⟩
      let eR : Fin (Theta2.dim 0) ≃
          ↥(Finset.univ : Finset (Fin (Theta1.dim (Theta1.depth + 1)))) :=
        { toFun := fun p => ⟨Fin.cast h12.symm p, Finset.mem_univ _⟩
          invFun := fun i => Fin.cast h12 (i : Fin (Theta1.dim (Theta1.depth + 1)))
          left_inv := fun p => Fin.ext rfl
          right_inv := fun i => Subtype.ext (Fin.ext rfl) }
      let B : Matrix ↥(Finset.univ : Finset (Fin (Theta1.dim (Theta1.depth + 1))))
          ↥(J.image (Fin.cast e2)) ℝ :=
        fun i j => Theta1.weight Theta1.depth (i : Fin (Theta1.dim (Theta1.depth + 1)))
          (j : Fin (Theta1.dim Theta1.depth))
      have hGeq : (F J : Matrix (Fin (Theta2.dim 0)) ↥J ℝ) =
          B.submatrix (fun p => eR p) (fun q => eJ q) := by
        funext p q
        rfl
      have heq : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (F J) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm B := by
        rw [hGeq, matOpNorm_submatrix_equiv eR eJ B]
      by_cases hne : (Finset.univ : Finset (Fin (Theta1.dim (Theta1.depth + 1)))).Nonempty ∧
          (J.image (Fin.cast e2)).Nonempty
      · have hsub : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta1.weight Theta1.depth) Finset.univ
            (J.image (Fin.cast e2)) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm B := by
          unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
          rw [if_pos hne]
        rw [heq, ← hsub]
        exact le_ssnp Theta1 Theta1.depth Finset.univ (J.image (Fin.cast e2)) huniv1 hadm
      · have hzero : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (F J) = 0 := by
          rw [heq]
          refine matOpNorm_eq_zero_of_norm_zero B ?_
          by_cases hemp : J.image (Fin.cast e2) = ∅
          · right
            intro x
            rw [EuclideanSpace.norm_eq]
            have hsum : (∑ i : ↥(J.image (Fin.cast e2)), ‖x.ofLp i‖ ^ 2) = 0 := by
              apply Finset.sum_eq_zero
              intro xi hxi
              obtain ⟨a, ha⟩ := xi
              rw [hemp] at ha
              simp at ha
            rw [hsum]
            simp
          · left
            have huniv : ¬ (Finset.univ :
                Finset (Fin (Theta1.dim (Theta1.depth + 1)))).Nonempty := by
              intro huu
              exact hne ⟨huu, Finset.nonempty_iff_ne_empty.mpr hemp⟩
            intro z
            rw [EuclideanSpace.norm_eq]
            have hdim0 : Theta1.dim (Theta1.depth + 1) = 0 := by
              rcases Nat.eq_zero_or_pos (Theta1.dim (Theta1.depth + 1)) with h | h
              · exact h
              · exact absurd ⟨⟨0, h⟩, Finset.mem_univ _⟩ huniv
            have hsum : (∑ i : ↥(Finset.univ : Finset (Fin (Theta1.dim (Theta1.depth + 1)))),
                ‖z.ofLp i‖ ^ 2) = 0 := by
              apply Finset.sum_eq_zero
              intro xi hxi
              obtain ⟨a, ha⟩ := xi
              have h1 : a.val < Theta1.dim (Theta1.depth + 1) := a.isLt
              have h2 : a.val < 0 := by omega
              exact absurd h2 (Nat.not_lt_zero _)
            rw [hsum]
            simp
        rw [hzero]
        exact hfac1
    have hS : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta Theta1.depth = sSup {c : ℝ |
        ∃ (I : Finset (Fin (Theta.dim (Theta1.depth + 1))))
          (J : Finset (Fin (Theta.dim Theta1.depth))),
          I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta (Theta1.depth + 1) ∧ J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta Theta1.depth ∧
            c = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta.weight Theta1.depth) I J} := rfl
    rw [hS]
    refine Real.sSup_le ?_ (mul_nonneg hfac1 hfac2)
    rintro c ⟨I, J, hI, hJ, rfl⟩
    calc PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta.weight Theta1.depth) I J
        ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (G I) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (F J) := hstep I J
      _ ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (F J) :=
          mul_le_mul_of_nonneg_right (hIside I hI) (matOpNorm_nonneg (F J))
      _ ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 Theta1.depth :=
          mul_le_mul_of_nonneg_left (hJside J hJ) hfac2
      _ = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 Theta1.depth * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 0 := mul_comm _ _
  have native_cross_statopia_math_node_3207542314_84500998 : ∀ (theta1 theta2 theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (hD2 : 1 ≤ theta2.depth)
    (hDim0 : theta2.dim 0 = theta1.dim (theta1.depth + 1))
    (hDepth : theta.depth = theta1.depth + theta2.depth)
    (hS1 : theta.dim (theta1.depth + 1) = theta2.dim 1)
    (hSm1 : theta.dim (theta1.depth + 2) = theta2.dim 2)
    (hQ1 : theta.dim theta1.depth = theta1.dim theta1.depth)
    (hSm0 : 1 ≤ theta1.depth →
      theta.dim ((theta1.depth - 1) + 1) = theta1.dim ((theta1.depth - 1) + 1))
    (hQ0 : 1 ≤ theta1.depth →
      theta.dim (theta1.depth - 1) = theta1.dim (theta1.depth - 1))
    (hWprev : ∀ (h1 : 1 ≤ theta1.depth)
      (i : Fin (theta.dim ((theta1.depth - 1) + 1))) (q : Fin (theta.dim (theta1.depth - 1))),
      theta.weight (theta1.depth - 1) i q =
        theta1.weight (theta1.depth - 1) (Fin.cast (hSm0 h1) i) (Fin.cast (hQ0 h1) q))
    (hBprev : ∀ (h1 : 1 ≤ theta1.depth)
      (i : Fin (theta.dim ((theta1.depth - 1) + 1))),
      theta.bias (theta1.depth - 1) i =
        theta1.bias (theta1.depth - 1) (Fin.cast (hSm0 h1) i))
    (hWglue : ∀ (i : Fin (theta.dim (theta1.depth + 1))) (q : Fin (theta.dim theta1.depth)),
      theta.weight theta1.depth i q =
        ∑ p : Fin (theta2.dim 0),
          theta2.weight 0 (Fin.cast hS1 i) p *
            theta1.weight theta1.depth (Fin.cast hDim0 p) (Fin.cast hQ1 q))
    (hBglue : ∀ (i : Fin (theta.dim (theta1.depth + 1))),
      theta.bias theta1.depth i =
        (∑ p : Fin (theta2.dim 0),
          theta2.weight 0 (Fin.cast hS1 i) p *
            theta1.bias theta1.depth (Fin.cast hDim0 p)) +
          theta2.bias 0 (Fin.cast hS1 i))
    (hWnext : ∀ (i : Fin (theta.dim (theta1.depth + 2)))
      (q : Fin (theta.dim (theta1.depth + 1))),
      theta.weight (theta1.depth + 1) i q =
        theta2.weight 1 (Fin.cast hSm1 i) (Fin.cast hS1 q))
    (hBnext : ∀ (i : Fin (theta.dim (theta1.depth + 2))),
      theta.bias (theta1.depth + 1) i = theta2.bias 1 (Fin.cast hSm1 i)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor theta theta1.depth ≤
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor theta1 theta1.depth * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor theta2 0 ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor theta (theta1.depth + 1) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor theta2 1 := by
    intro theta1 theta2 theta hD2 hDim0 hDepth hS1 hSm1 hQ1 hSm0 hQ0
      hWprev hBprev hWglue hBglue hWnext hBnext
    have hsub_nonneg : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ)
        (I : Finset (Fin p)) (J : Finset (Fin q)), 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm W I J := by
      intro p q W I J
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      split_ifs with h
      · exact norm_nonneg _
      · exact le_refl 0
    have hbdd : ∀ (Ξ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (n : ℕ), BddAbove {c : ℝ |
        ∃ (I : Finset (Fin (Ξ.dim (n + 1)))) (J : Finset (Fin (Ξ.dim n))),
          I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Ξ (n + 1) ∧ J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Ξ n ∧ c = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Ξ.weight n) I J} := by
      intro Ξ n
      have hfin : (Set.range (fun (p : Finset (Fin (Ξ.dim (n + 1))) × Finset (Fin (Ξ.dim n))) =>
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Ξ.weight n) p.1 p.2)).Finite := Set.finite_range _
      exact (hfin.subset (by rintro c ⟨I, J, -, -, rfl⟩; exact ⟨(I, J), rfl⟩)).bddAbove
    have hle_csSup : ∀ (Ξ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (n : ℕ) (I : Finset (Fin (Ξ.dim (n + 1))))
        (J : Finset (Fin (Ξ.dim n))), I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Ξ (n + 1) → J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Ξ n →
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Ξ.weight n) I J ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Ξ n := by
      intro Ξ n I J hI hJ
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
      exact le_csSup (hbdd Ξ n) ⟨I, J, hI, hJ, rfl⟩
    have hSnnp_nonneg : ∀ (Ξ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (n : ℕ), 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Ξ n := by
      intro Ξ n
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
      exact Real.sSup_nonneg (by rintro c ⟨I, J, -, -, rfl⟩; exact hsub_nonneg _ _ _)
    constructor
    · unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
      refine Real.sSup_le ?_ (mul_nonneg (hSnnp_nonneg theta1 theta1.depth) (hSnnp_nonneg theta2 0))
      rintro c ⟨I, J, hI, hJ, rfl⟩
      have hsub_pos : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (S : Finset (Fin p))
          (T : Finset (Fin q)), S.Nonempty → T.Nonempty →
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm W S T = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : ↥S) (j : ↥T) => W i.1 j.1) := by
        intro p q W S T h1 h2
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
        rw [if_pos ⟨h1, h2⟩]
      have hsub_neg : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (S : Finset (Fin p))
          (T : Finset (Fin q)), ¬ (S.Nonempty ∧ T.Nonempty) → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm W S T = 0 := by
        intro p q W S T h
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
        rw [if_neg h]
      have hequiv : ∀ {p q : ℕ} (h : p = q) (S : Finset (Fin p)),
          ∃ (e : ↥S ≃ ↥(S.image (Fin.cast h))),
            (∀ i, (e i).1 = Fin.cast h i.1) ∧ (∀ j, Fin.cast h (e.symm j).1 = j.1) := by
        intro p q h S
        let e : ↥S ≃ ↥(S.image (Fin.cast h)) :=
          { toFun := fun i => ⟨Fin.cast h i.1, Finset.mem_image.mpr ⟨i.1, i.2, rfl⟩⟩
            invFun := fun j => ⟨Fin.cast h.symm j.1, by
              obtain ⟨a, ha, hja⟩ := Finset.mem_image.mp j.2
              have hcast : Fin.cast h.symm j.1 = a := by rw [← hja]; rfl
              rwa [hcast]⟩
            left_inv := fun i => Subtype.ext rfl
            right_inv := fun j => Subtype.ext rfl }
        refine ⟨e, ?_, ?_⟩
        · intro i; rfl
        · intro j
          exact congrArg Subtype.val (Equiv.apply_symm_apply e j)
      have huniv0 : (Finset.univ : Finset (Fin (theta2.dim 0))) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet theta2 0 := by
        simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
      have huniv1 :
          (Finset.univ : Finset (Fin (theta1.dim (theta1.depth + 1)))) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet theta1 (theta1.depth + 1) := by
        simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
      have hneD : ¬ (theta1.depth = theta.depth) := by omega
      have hne0 : ¬ (0 = theta2.depth) := by omega
      have hI₂ : I.image (Fin.cast hS1) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet theta2 1 := by
        show I.image (Fin.cast hS1) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet theta2 (0 + 1)
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, if_neg hne0, Set.mem_setOf_eq]
        intro i hi j hj hij hneg
        obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
        have hi'j' : i' ≠ j' := fun h => hij (by rw [h])
        have hIpair : ∀ a ∈ I, ∀ b ∈ I, a ≠ b →
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair theta theta1.depth a ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair theta theta1.depth b) := by
          simpa only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, if_neg hneD, Set.mem_setOf_eq] using hI
        have h1p : ∀ p, theta2.weight 0 (Fin.cast hS1 i') p = -theta2.weight 0 (Fin.cast hS1 j') p :=
          fun p => congrFun (congrArg Prod.fst hneg) p
        have h2 : theta2.bias 0 (Fin.cast hS1 i') = -theta2.bias 0 (Fin.cast hS1 j') :=
          congrArg Prod.snd hneg
        refine hIpair i' hi' j' hj' hi'j' (Prod.ext ?_ ?_)
        · funext q
          show theta.weight theta1.depth i' q = -theta.weight theta1.depth j' q
          rw [hWglue i' q, hWglue j' q]
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl (fun p _ => by rw [h1p p, neg_mul])
        · show theta.bias theta1.depth i' = -theta.bias theta1.depth j'
          rw [hBglue i', hBglue j']
          have hS : (∑ p : Fin (theta2.dim 0),
                theta2.weight 0 (Fin.cast hS1 i') p * theta1.bias theta1.depth (Fin.cast hDim0 p))
              = -∑ p : Fin (theta2.dim 0),
                theta2.weight 0 (Fin.cast hS1 j') p * theta1.bias theta1.depth (Fin.cast hDim0 p) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl (fun p _ => by rw [h1p p, neg_mul])
          rw [hS, h2, neg_add]
      have hJ₁ : J.image (Fin.cast hQ1) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet theta1 theta1.depth := by
        have himage_univ : ∀ {p q : ℕ} (h : p = q),
            (Finset.univ : Finset (Fin p)).image (Fin.cast h) = Finset.univ := by
          intro p q h
          apply Finset.eq_univ_of_forall
          intro x
          exact Finset.mem_image.mpr ⟨Fin.cast h.symm x, Finset.mem_univ _, rfl⟩
        have hcast : ∀ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) {n n' : ℕ} (h : n = n') (S : Finset (Fin (Θ.dim n))),
            (S.image (Fin.cast (congrArg Θ.dim h)) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ n') ↔ (S ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ n) := by
          intro Θ n n' h S
          cases h
          have key : ∀ (p : Θ.dim n = Θ.dim n) (x : Finset (Fin (Θ.dim n))),
              x.image (Fin.cast p) = x := by
            intro p x
            ext y
            constructor
            · intro hy
              obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp hy
              rw [← hfa]
              exact ha
            · intro hy
              exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
          rw [key]
        have hpair : ∀ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (m : ℕ), m ≠ Θ.depth → ∀ S : Finset (Fin (Θ.dim (m + 1))),
            S ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ (m + 1) → ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ m i ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ m j) := by
          intro Θ m hm S hS
          simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, if_neg hm, Set.mem_setOf_eq] at hS
          exact hS
        have hpairMem : ∀ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (m : ℕ), m ≠ Θ.depth → ∀ S : Finset (Fin (Θ.dim (m + 1))),
            (∀ i ∈ S, ∀ j ∈ S, i ≠ j → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ m i ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ m j)) →
              S ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ (m + 1) := by
          intro Θ m hm S hS
          simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, if_neg hm, Set.mem_setOf_eq]
          exact hS
        by_cases hD1 : theta1.depth = 0
        · refine (hcast theta1 hD1 (J.image (Fin.cast hQ1))).mp ?_
          have hjuniv : J.image (Fin.cast (congrArg theta.dim hD1)) = Finset.univ := by
            have h := (hcast theta hD1 J).mpr hJ
            simpa [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet] using h
          have hJuniv : J = Finset.univ := by
            apply Finset.eq_univ_of_forall
            intro a
            have hmem : Fin.cast (congrArg theta.dim hD1) a ∈
                J.image (Fin.cast (congrArg theta.dim hD1)) := by
              rw [hjuniv]
              exact Finset.mem_univ _
            obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hmem
            have hba' : b = a := Fin.ext (congrArg (fun (z : Fin (theta.dim 0)) => z.1) hba)
            rw [hba'] at hb
            exact hb
          simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, Set.mem_setOf_eq]
          rw [hJuniv, himage_univ hQ1, himage_univ (congrArg theta1.dim hD1)]
        · have h1 : 1 ≤ theta1.depth := by omega
          have hD1eq : theta1.depth = (theta1.depth - 1) + 1 := (Nat.sub_add_cancel h1).symm
          have hcT : theta.dim theta1.depth = theta.dim ((theta1.depth - 1) + 1) :=
            congrArg theta.dim hD1eq
          have hcQ : theta1.dim theta1.depth = theta1.dim ((theta1.depth - 1) + 1) :=
            congrArg theta1.dim hD1eq
          have hcondT : (theta1.depth - 1) ≠ theta.depth := by omega
          have hcondO : (theta1.depth - 1) ≠ theta1.depth := by omega
          have hJc : J.image (Fin.cast hcT) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet theta ((theta1.depth - 1) + 1) :=
            (hcast theta hD1eq J).mpr hJ
          have hJpairT := hpair theta (theta1.depth - 1) hcondT (J.image (Fin.cast hcT)) hJc
          refine (hcast theta1 hD1eq (J.image (Fin.cast hQ1))).mp ?_
          have himgEq : (J.image (Fin.cast hQ1)).image (Fin.cast hcQ)
              = (J.image (Fin.cast hcT)).image (Fin.cast (hSm0 h1)) := by
            rw [Finset.image_image, Finset.image_image]
            congr 1
          rw [himgEq]
          refine hpairMem theta1 (theta1.depth - 1) hcondO _ ?_
          intro i hi j hj hij hneg
          obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
          obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi'
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj'
          have hab : a ≠ b := fun h => hij (by rw [h])
          have hw : ∀ q : Fin (theta.dim (theta1.depth - 1)),
              theta.weight (theta1.depth - 1) (Fin.cast hcT a) q
                = -(theta.weight (theta1.depth - 1) (Fin.cast hcT b) q) := by
            intro q
            rw [hWprev h1 (Fin.cast hcT a) q, hWprev h1 (Fin.cast hcT b) q]
            exact congrFun (congrArg Prod.fst hneg) (Fin.cast (hQ0 h1) q)
          have hb' : theta.bias (theta1.depth - 1) (Fin.cast hcT a)
              = -(theta.bias (theta1.depth - 1) (Fin.cast hcT b)) := by
            rw [hBprev h1 (Fin.cast hcT a), hBprev h1 (Fin.cast hcT b)]
            exact congrArg Prod.snd hneg
          exact hJpairT (Fin.cast hcT a) (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
            (Fin.cast hcT b) (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
            (fun hcon => hab (Fin.ext (congrArg (fun (z : Fin (theta.dim ((theta1.depth - 1) + 1))) => z.1) hcon)))
            (Prod.ext (funext hw) hb')
      have hA : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (theta2.weight 0) (I.image (Fin.cast hS1)) Finset.univ ≤
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor theta2 0 := hle_csSup theta2 0 _ _ hI₂ huniv0
      have hB : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (theta1.weight theta1.depth) Finset.univ (J.image (Fin.cast hQ1)) ≤
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor theta1 theta1.depth := hle_csSup theta1 theta1.depth _ _ huniv1 hJ₁
      have hcore : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (theta.weight theta1.depth) I J ≤
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (theta2.weight 0) (I.image (Fin.cast hS1)) Finset.univ *
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (theta1.weight theta1.depth) Finset.univ (J.image (Fin.cast hQ1)) := by
        by_cases hne : I.Nonempty ∧ J.Nonempty
        · by_cases hN : theta2.dim 0 = 0
          · rw [hsub_pos (theta.weight theta1.depth) I J hne.1 hne.2]
            have hzero : (fun (i : ↥I) (j : ↥J) => theta.weight theta1.depth i.1 j.1) =
                (0 : Matrix ↥I ↥J ℝ) := by
              funext i j
              show theta.weight theta1.depth i.1 j.1 = 0
              rw [hWglue i.1 j.1]
              exact Finset.sum_eq_zero (fun p _ => absurd p.2 (by omega))
            have hz : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (0 : Matrix ↥I ↥J ℝ) = 0 := by
              show ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (0 : Matrix ↥I ↥J ℝ))‖ = 0
              simp
            rw [hzero, hz]
            exact mul_nonneg (hsub_nonneg _ _ _) (hsub_nonneg _ _ _)
          · obtain ⟨x, hx⟩ := hne.1
            obtain ⟨y, hy⟩ := hne.2
            have hNpos : 1 ≤ theta2.dim 0 := Nat.pos_of_ne_zero hN
            have hN1 : theta1.dim (theta1.depth + 1) ≠ 0 := by
              rw [← hDim0]; exact hN
            have hunivN : (Finset.univ : Finset (Fin (theta2.dim 0))).Nonempty :=
              ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
            have hunivU :
                (Finset.univ : Finset (Fin (theta1.dim (theta1.depth + 1)))).Nonempty :=
              ⟨⟨0, Nat.pos_of_ne_zero hN1⟩, Finset.mem_univ _⟩
            have hI₂ne : (I.image (Fin.cast hS1)).Nonempty :=
              ⟨Fin.cast hS1 x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
            have hJ₁ne : (J.image (Fin.cast hQ1)).Nonempty :=
              ⟨Fin.cast hQ1 y, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩
            obtain ⟨eI, -, hIsymm⟩ := hequiv hS1 I
            obtain ⟨eJ1, -, hJ1symm⟩ := hequiv hQ1 J
            let hunivEq : (Fin (theta2.dim 0)) ≃ ↥(Finset.univ : Finset (Fin (theta2.dim 0))) :=
              { toFun := fun p => ⟨p, Finset.mem_univ p⟩
                invFun := fun p => p.1
                left_inv := fun p => rfl
                right_inv := fun p => Subtype.ext rfl }
            let heB : (Fin (theta2.dim 0)) ≃
                ↥(Finset.univ : Finset (Fin (theta1.dim (theta1.depth + 1)))) :=
              { toFun := fun p => ⟨Fin.cast hDim0 p, Finset.mem_univ _⟩
                invFun := fun q => Fin.cast hDim0.symm q.1
                left_inv := fun p => Fin.ext rfl
                right_inv := fun q => Subtype.ext (Fin.ext rfl) }
            let A : Matrix ↥I (Fin (theta2.dim 0)) ℝ :=
              fun (i : ↥I) (p : Fin (theta2.dim 0)) => theta2.weight 0 (Fin.cast hS1 i.1) p
            let B : Matrix (Fin (theta2.dim 0)) ↥J ℝ :=
              fun (p : Fin (theta2.dim 0)) (j : ↥J) =>
                theta1.weight theta1.depth (Fin.cast hDim0 p) (Fin.cast hQ1 j.1)
            have hprod : (fun (i : ↥I) (j : ↥J) => theta.weight theta1.depth i.1 j.1) = A * B := by
              funext i j
              rw [Matrix.mul_apply]
              exact hWglue i.1 j.1
            have hmul : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (A * B) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm B := by
              have hofLp : ∀ (x y : EuclideanSpace ℝ ↥I), x.ofLp = y.ofLp → x = y := by
                intro x y hxy
                exact congrArg (WithLp.toLp 2) hxy
              have hcomp : Matrix.toEuclideanLin (A * B)
                  = (Matrix.toEuclideanLin A).comp (Matrix.toEuclideanLin B) := by
                refine LinearMap.ext (fun v => ?_)
                refine hofLp _ _ ?_
                show ((A * B).toEuclideanLin v).ofLp = (A.toEuclideanLin (B.toEuclideanLin v)).ofLp
                simp only [Matrix.ofLp_toEuclideanLin_apply, Matrix.mulVec_mulVec]
              have hCLM : LinearMap.toContinuousLinearMap ((A * B).toEuclideanLin)
                  = (LinearMap.toContinuousLinearMap (A.toEuclideanLin)).comp
                      (LinearMap.toContinuousLinearMap (B.toEuclideanLin)) := by
                rw [hcomp]
                ext v
                rfl
              have hAB2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (A * B)
                  = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A * B))‖ := rfl
              have hA2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A
                  = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ := rfl
              have hB2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm B
                  = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)‖ := rfl
              rw [hAB2, hA2, hB2, hCLM]
              exact ContinuousLinearMap.opNorm_comp_le _ _
            have hAeq : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A =
                PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (theta2.weight 0) (I.image (Fin.cast hS1)) Finset.univ := by
              rw [hsub_pos (theta2.weight 0) (I.image (Fin.cast hS1)) Finset.univ hI₂ne hunivN]
              have hkey := native_cross_statopia_math_node_3274047771_a3b24dd4 (m := ↥I) (n := Fin (theta2.dim 0))
                (m' := ↥(I.image (Fin.cast hS1)))
                (n' := ↥(Finset.univ : Finset (Fin (theta2.dim 0)))) eI hunivEq A
              rw [← hkey]
              congr 1
              funext i p
              show theta2.weight 0 (Fin.cast hS1 (eI.symm i).1) (hunivEq.symm p)
                  = theta2.weight 0 i.1 p.1
              rw [hIsymm i]
              have hp : hunivEq.symm p = p.1 := rfl
              rw [hp]
            have hBeq : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm B =
                PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (theta1.weight theta1.depth) Finset.univ (J.image (Fin.cast hQ1)) := by
              rw [hsub_pos (theta1.weight theta1.depth) Finset.univ (J.image (Fin.cast hQ1)) hunivU hJ₁ne]
              have hkey := native_cross_statopia_math_node_3274047771_a3b24dd4 (m := Fin (theta2.dim 0)) (n := ↥J)
                (m' := ↥(Finset.univ : Finset (Fin (theta1.dim (theta1.depth + 1)))))
                (n' := ↥(J.image (Fin.cast hQ1))) heB eJ1 B
              rw [← hkey]
              congr 1
              funext i j
              show theta1.weight theta1.depth (Fin.cast hDim0 (heB.symm i)) (Fin.cast hQ1 (eJ1.symm j).1)
                  = theta1.weight theta1.depth i.1 j.1
              rw [hJ1symm j]
              have hp : Fin.cast hDim0 (heB.symm i) = i.1 := rfl
              rw [hp]
            rw [hsub_pos (theta.weight theta1.depth) I J hne.1 hne.2, hprod]
            refine le_trans hmul ?_
            rw [hAeq, hBeq]
        · rw [hsub_neg (theta.weight theta1.depth) I J hne]
          exact mul_nonneg (hsub_nonneg _ _ _) (hsub_nonneg _ _ _)
      calc PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (theta.weight theta1.depth) I J
          ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (theta2.weight 0) (I.image (Fin.cast hS1)) Finset.univ *
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (theta1.weight theta1.depth) Finset.univ (J.image (Fin.cast hQ1)) := hcore
        _ ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor theta2 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor theta1 theta1.depth :=
            mul_le_mul hA hB (hsub_nonneg _ _ _) (hSnnp_nonneg theta2 0)
        _ = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor theta1 theta1.depth * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor theta2 0 := mul_comm _ _
    · unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
      refine Real.sSup_le ?_ (hSnnp_nonneg theta2 1)
      rintro c ⟨I, J, hI, hJ, rfl⟩
      have hsub_pos : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (S : Finset (Fin p))
          (T : Finset (Fin q)), S.Nonempty → T.Nonempty →
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm W S T = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : ↥S) (j : ↥T) => W i.1 j.1) := by
        intro p q W S T h1 h2
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
        rw [if_pos ⟨h1, h2⟩]
      have hsub_neg : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (S : Finset (Fin p))
          (T : Finset (Fin q)), ¬ (S.Nonempty ∧ T.Nonempty) → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm W S T = 0 := by
        intro p q W S T h
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
        rw [if_neg h]
      have hneD : ¬ (theta1.depth = theta.depth) := by omega
      have hne0 : ¬ (0 = theta2.depth) := by omega
      have hJpair : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair theta theta1.depth i ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair theta theta1.depth j) := by
        simpa only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, if_neg hneD, Set.mem_setOf_eq] using hJ
      have hJ₂ : J.image (Fin.cast hS1) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet theta2 1 := by
        show J.image (Fin.cast hS1) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet theta2 (0 + 1)
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, if_neg hne0, Set.mem_setOf_eq]
        intro i hi j hj hij hneg
        obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
        have hi'j' : i' ≠ j' := fun h => hij (by rw [h])
        have h1p : ∀ p, theta2.weight 0 (Fin.cast hS1 i') p = -theta2.weight 0 (Fin.cast hS1 j') p :=
          fun p => congrFun (congrArg Prod.fst hneg) p
        have h2 : theta2.bias 0 (Fin.cast hS1 i') = -theta2.bias 0 (Fin.cast hS1 j') :=
          congrArg Prod.snd hneg
        refine hJpair i' hi' j' hj' hi'j' (Prod.ext ?_ ?_)
        · funext q
          show theta.weight theta1.depth i' q = -theta.weight theta1.depth j' q
          rw [hWglue i' q, hWglue j' q]
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl (fun p _ => by rw [h1p p, neg_mul])
        · show theta.bias theta1.depth i' = -theta.bias theta1.depth j'
          rw [hBglue i', hBglue j']
          have hS : (∑ p : Fin (theta2.dim 0),
                theta2.weight 0 (Fin.cast hS1 i') p * theta1.bias theta1.depth (Fin.cast hDim0 p))
              = -∑ p : Fin (theta2.dim 0),
                theta2.weight 0 (Fin.cast hS1 j') p * theta1.bias theta1.depth (Fin.cast hDim0 p) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl (fun p _ => by rw [h1p p, neg_mul])
          rw [hS, h2, neg_add]
      have hI₂ : I.image (Fin.cast hSm1) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet theta2 2 := by
        show I.image (Fin.cast hSm1) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet theta2 (1 + 1)
        by_cases hD2one : theta2.depth = 1
        · have hcond : theta1.depth + 1 = theta.depth := by omega
          have hIuniv : I = Finset.univ := by
            simpa only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, if_pos hcond, Set.mem_setOf_eq] using hI
          simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, if_pos (by omega : (1:ℕ) = theta2.depth), Set.mem_setOf_eq]
          rw [hIuniv]
          apply Finset.eq_univ_of_forall
          intro x
          exact Finset.mem_image.mpr ⟨Fin.cast hSm1.symm x, Finset.mem_univ _, rfl⟩
        · have hcond : ¬ (theta1.depth + 1 = theta.depth) := by omega
          have hIpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair theta (theta1.depth + 1) i ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair theta (theta1.depth + 1) j) := by
            simpa only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, if_neg hcond, Set.mem_setOf_eq] using hI
          simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, if_neg (by omega : ¬ ((1:ℕ) = theta2.depth)), Set.mem_setOf_eq]
          intro i hi j hj hij hneg
          obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
          obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
          have hi'j' : i' ≠ j' := fun h => hij (by rw [h])
          have h1p : ∀ q, theta2.weight 1 (Fin.cast hSm1 i') q = -theta2.weight 1 (Fin.cast hSm1 j') q :=
            fun q => congrFun (congrArg Prod.fst hneg) q
          have h2 : theta2.bias 1 (Fin.cast hSm1 i') = -theta2.bias 1 (Fin.cast hSm1 j') :=
            congrArg Prod.snd hneg
          refine hIpair i' hi' j' hj' hi'j' (Prod.ext ?_ ?_)
          · funext q
            show theta.weight (theta1.depth + 1) i' q = -theta.weight (theta1.depth + 1) j' q
            rw [hWnext i' q, hWnext j' q]
            exact h1p (Fin.cast hS1 q)
          · show theta.bias (theta1.depth + 1) i' = -theta.bias (theta1.depth + 1) j'
            rw [hBnext i', hBnext j']
            exact h2
      have hequiv : ∀ {p q : ℕ} (h : p = q) (S : Finset (Fin p)),
          ∃ (e : ↥S ≃ ↥(S.image (Fin.cast h))),
            (∀ i, (e i).1 = Fin.cast h i.1) ∧ (∀ j, Fin.cast h (e.symm j).1 = j.1) := by
        intro p q h S
        let e : ↥S ≃ ↥(S.image (Fin.cast h)) :=
          { toFun := fun i => ⟨Fin.cast h i.1, Finset.mem_image.mpr ⟨i.1, i.2, rfl⟩⟩
            invFun := fun j => ⟨Fin.cast h.symm j.1, by
              obtain ⟨a, ha, hja⟩ := Finset.mem_image.mp j.2
              have hcast : Fin.cast h.symm j.1 = a := by rw [← hja]; rfl
              rwa [hcast]⟩
            left_inv := fun i => Subtype.ext rfl
            right_inv := fun j => Subtype.ext rfl }
        refine ⟨e, ?_, ?_⟩
        · intro i; rfl
        · intro j
          exact congrArg Subtype.val (Equiv.apply_symm_apply e j)
      obtain ⟨eI, hIcast, hIsymm⟩ := hequiv hSm1 I
      obtain ⟨eJ, hJcast, hJsymm⟩ := hequiv hS1 J
      by_cases hne : I.Nonempty ∧ J.Nonempty
      · obtain ⟨x, hx⟩ := hne.1
        obtain ⟨y, hy⟩ := hne.2
        have hne₂ : (I.image (Fin.cast hSm1)).Nonempty ∧ (J.image (Fin.cast hS1)).Nonempty :=
          ⟨⟨Fin.cast hSm1 x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩,
           ⟨Fin.cast hS1 y, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩⟩
        have e1 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (theta.weight (theta1.depth + 1)) I J
            = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : ↥I) (j : ↥J) => theta.weight (theta1.depth + 1) i.1 j.1) :=
          hsub_pos _ _ _ hne.1 hne.2
        have e2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (theta2.weight 1) (I.image (Fin.cast hSm1)) (J.image (Fin.cast hS1))
            = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : ↥(I.image (Fin.cast hSm1)))
                (j : ↥(J.image (Fin.cast hS1))) => theta2.weight 1 i.1 j.1) :=
          hsub_pos _ _ _ hne₂.1 hne₂.2
        have hstep : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : ↥I) (j : ↥J) => theta.weight (theta1.depth + 1) i.1 j.1)
            = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : ↥(I.image (Fin.cast hSm1)))
                (j : ↥(J.image (Fin.cast hS1))) => theta2.weight 1 i.1 j.1) := by
          have hA : (fun (i : ↥I) (j : ↥J) => theta.weight (theta1.depth + 1) i.1 j.1)
              = (fun (i : ↥I) (j : ↥J) => theta2.weight 1 (Fin.cast hSm1 i.1) (Fin.cast hS1 j.1)) := by
            funext i j; exact hWnext i.1 j.1
          rw [hA]
          have hkey := native_cross_statopia_math_node_3274047771_a3b24dd4 (m := ↥I) (n := ↥J)
            (m' := ↥(I.image (Fin.cast hSm1))) (n' := ↥(J.image (Fin.cast hS1))) eI eJ
            (fun (i : ↥I) (j : ↥J) => theta2.weight 1 (Fin.cast hSm1 i.1) (Fin.cast hS1 j.1))
          rw [← hkey]
          congr 1
          funext i j
          show theta2.weight 1 (Fin.cast hSm1 (eI.symm i).1) (Fin.cast hS1 (eJ.symm j).1)
              = theta2.weight 1 i.1 j.1
          rw [hIsymm i, hJsymm j]
        calc PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (theta.weight (theta1.depth + 1)) I J
            = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : ↥I) (j : ↥J) => theta.weight (theta1.depth + 1) i.1 j.1) := e1
          _ = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : ↥(I.image (Fin.cast hSm1)))
                (j : ↥(J.image (Fin.cast hS1))) => theta2.weight 1 i.1 j.1) := hstep
          _ = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (theta2.weight 1) (I.image (Fin.cast hSm1)) (J.image (Fin.cast hS1)) := e2.symm
          _ ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor theta2 1 := hle_csSup theta2 1 _ _ hI₂ hJ₂
      · rw [hsub_neg (theta.weight (theta1.depth + 1)) I J hne]
        exact hSnnp_nonneg theta2 1
  have native_cross_statopia_math_node_4017677425_b5a12e6c : ∀ (thetaA thetaB : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (n n' : ℕ)
    (hnA : n ≤ thetaA.depth) (hnB : n' ≤ thetaB.depth)
    (hdepth : n = thetaA.depth ↔ n' = thetaB.depth)
    (hzero : n = 0 ↔ n' = 0)
    (hS : thetaA.dim (n + 1) = thetaB.dim (n' + 1))
    (hQ : thetaA.dim n = thetaB.dim n')
    (hQp : 1 ≤ n → thetaA.dim (n - 1) = thetaB.dim (n' - 1))
    (hW : ∀ (i : Fin (thetaA.dim (n + 1))) (q : Fin (thetaA.dim n)),
      thetaA.weight n i q = thetaB.weight n' (Fin.cast hS i) (Fin.cast hQ q))
    (hb : ∀ i : Fin (thetaA.dim (n + 1)),
      thetaA.bias n i = thetaB.bias n' (Fin.cast hS i))
    (hWp : ∀ (hn : 1 ≤ n) (i : Fin (thetaA.dim n)) (q : Fin (thetaA.dim (n - 1))),
      thetaA.weight (n - 1) (Fin.cast (by rw [Nat.sub_add_cancel hn]) i) q =
        thetaB.weight (n' - 1)
          (Fin.cast (by
            have hn' : 1 ≤ n' := by
              have hne : n' ≠ 0 := fun h => by
                have h0 : n = 0 := hzero.mpr h
                omega
              omega
            rw [Nat.sub_add_cancel hn']) (Fin.cast hQ i))
          (Fin.cast (hQp hn) q))
    (hbp : ∀ (hn : 1 ≤ n) (i : Fin (thetaA.dim n)),
      thetaA.bias (n - 1) (Fin.cast (by rw [Nat.sub_add_cancel hn]) i) =
        thetaB.bias (n' - 1)
          (Fin.cast (by
            have hn' : 1 ≤ n' := by
              have hne : n' ≠ 0 := fun h => by
                have h0 : n = 0 := hzero.mpr h
                omega
              omega
            rw [Nat.sub_add_cancel hn']) (Fin.cast hQ i))), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor thetaA n = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor thetaB n' := by
    intro thetaA thetaB n n' hnA hnB hdepth hzero hS hQ hQp hW hb hWp hbp
    let eS : Fin (thetaA.dim (n + 1)) ≃ Fin (thetaB.dim (n' + 1)) :=
      { toFun := Fin.cast hS
        invFun := Fin.cast hS.symm
        left_inv := fun i => Fin.ext rfl
        right_inv := fun i => Fin.ext rfl }
    let eQ : Fin (thetaA.dim n) ≃ Fin (thetaB.dim n') :=
      { toFun := Fin.cast hQ
        invFun := Fin.cast hQ.symm
        left_inv := fun i => Fin.ext rfl
        right_inv := fun i => Fin.ext rfl }
    have hunivS : ∀ I : Finset (Fin (thetaA.dim (n + 1))),
        I = Finset.univ ↔ I.map eS.toEmbedding = Finset.univ := by
      intro I
      constructor
      · intro h
        rw [h, Finset.map_univ_equiv]
      · intro h
        have h2 : Finset.map eS.toEmbedding I
            = Finset.map eS.toEmbedding (Finset.univ : Finset (Fin (thetaA.dim (n + 1)))) := by
          rw [h, Finset.map_univ_equiv]
        exact Finset.map_injective eS.toEmbedding h2
    have hunivQ : ∀ J : Finset (Fin (thetaA.dim n)),
        J = Finset.univ ↔ J.map eQ.toEmbedding = Finset.univ := by
      intro J
      constructor
      · intro h
        rw [h, Finset.map_univ_equiv]
      · intro h
        have h2 : Finset.map eQ.toEmbedding J
            = Finset.map eQ.toEmbedding (Finset.univ : Finset (Fin (thetaA.dim n))) := by
          rw [h, Finset.map_univ_equiv]
        exact Finset.map_injective eQ.toEmbedding h2
    have trW : ∀ (i : Fin (thetaA.dim (n + 1))) (q : Fin (thetaB.dim n')),
        thetaB.weight n' (eS i) q = thetaA.weight n i (eQ.symm q) := by
      intro i q
      rw [hW i (eQ.symm q)]
      rw [show Fin.cast hS i = eS i from rfl,
        show Fin.cast hQ (eQ.symm q) = q from by apply Fin.ext; rfl]
    have hred : ∀ i j : Fin (thetaA.dim (n + 1)),
        (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair thetaB n' (eS i) = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair thetaB n' (eS j)))
          ↔ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair thetaA n i = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair thetaA n j)) := by
      intro i j
      constructor
      · intro hcon
        have w : ∀ q : Fin (thetaA.dim n), thetaA.weight n i q = -(thetaA.weight n j q) := by
          intro q
          have hq : thetaB.weight n' (eS i) (eQ q) = -(thetaB.weight n' (eS j) (eQ q)) :=
            congrFun (congrArg Prod.fst hcon) (eQ q)
          rw [trW i (eQ q), trW j (eQ q)] at hq
          simpa using hq
        have b : thetaA.bias n i = -(thetaA.bias n j) := by
          have h1 : thetaB.bias n' (eS i) = thetaA.bias n i := (hb i).symm
          have h2 : thetaB.bias n' (eS j) = thetaA.bias n j := (hb j).symm
          rw [← h1, ← h2]
          exact congrArg Prod.snd hcon
        exact Prod.ext (funext w) b
      · intro hcon
        have w : ∀ q : Fin (thetaB.dim n'),
            thetaB.weight n' (eS i) q = -(thetaB.weight n' (eS j) q) := by
          intro q
          rw [trW i q, trW j q]
          exact congrFun (congrArg Prod.fst hcon) (eQ.symm q)
        have b : thetaB.bias n' (eS i) = -(thetaB.bias n' (eS j)) := by
          have h1 : thetaB.bias n' (eS i) = thetaA.bias n i := (hb i).symm
          have h2 : thetaB.bias n' (eS j) = thetaA.bias n j := (hb j).symm
          rw [h1, h2]
          exact congrArg Prod.snd hcon
        exact Prod.ext (funext w) b
    have hrow : ∀ I : Finset (Fin (thetaA.dim (n + 1))),
        I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet thetaA (n + 1) ↔ I.map eS.toEmbedding ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet thetaB (n' + 1) := by
      intro I
      by_cases hnd : n = thetaA.depth
      · have hnd' : n' = thetaB.depth := hdepth.mp hnd
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
        rw [if_pos hnd, if_pos hnd']
        exact hunivS I
      · have hnd' : ¬ (n' = thetaB.depth) := fun h => hnd (hdepth.mpr h)
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
        rw [if_neg hnd, if_neg hnd']
        constructor
        · intro h i hi j hj hij
          obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_map.mp hi
          obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_map.mp hj
          exact fun hcon => h i₀ hi₀ j₀ hj₀ (fun he => hij (by rw [he])) ((hred i₀ j₀).mp hcon)
        · intro h i hi j hj hij
          intro hcon
          exact h (eS.toEmbedding i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
            (eS.toEmbedding j) (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
            (fun he => hij (eS.injective he)) ((hred i j).mpr hcon)
    have hcol : ∀ J : Finset (Fin (thetaA.dim n)),
        J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet thetaA n ↔ J.map eQ.toEmbedding ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet thetaB n' := by
      intro J
      rcases n with _ | k
      · rcases n' with _ | k'
        · simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
          exact hunivQ J
        · have h0 : k' + 1 = 0 := hzero.mp rfl
          omega
      · rcases n' with _ | k'
        · have h0 : k + 1 = 0 := hzero.mpr rfl
          omega
        · have hkA : k ≠ thetaA.depth := by omega
          have hkB : k' ≠ thetaB.depth := by omega
          have hk1 : 1 ≤ k + 1 := by omega
          have hW2 : ∀ (i : Fin (thetaA.dim (k + 1))) (q : Fin (thetaB.dim k')),
              thetaB.weight k' (eQ i) q = thetaA.weight k i (Fin.cast (hQp hk1).symm q) := by
            intro i q
            have h := hWp hk1 i (Fin.cast (hQp hk1).symm q)
            convert h.symm <;> first | exact Fin.ext rfl | rfl
          have hb2 : ∀ i : Fin (thetaA.dim (k + 1)), thetaB.bias k' (eQ i) = thetaA.bias k i := by
            intro i
            have h := hbp hk1 i
            convert h.symm <;> first | exact Fin.ext rfl | rfl
          have hred2 : ∀ i j : Fin (thetaA.dim (k + 1)),
              (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair thetaB k' (eQ i) = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair thetaB k' (eQ j)))
                ↔ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair thetaA k i = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair thetaA k j)) := by
            intro i j
            constructor
            · intro hcon
              have h1 : ∀ q : Fin (thetaA.dim k), thetaA.weight k i q = -(thetaA.weight k j q) := by
                intro q
                have hq : thetaB.weight k' (eQ i) (Fin.cast (hQp hk1) q)
                    = -(thetaB.weight k' (eQ j) (Fin.cast (hQp hk1) q)) :=
                  congrFun (congrArg Prod.fst hcon) (Fin.cast (hQp hk1) q)
                rw [hW2 i (Fin.cast (hQp hk1) q), hW2 j (Fin.cast (hQp hk1) q)] at hq
                rwa [show Fin.cast (hQp hk1).symm (Fin.cast (hQp hk1) q) = q from Fin.ext rfl] at hq
              have h2 : thetaA.bias k i = -(thetaA.bias k j) := by
                have hq : thetaB.bias k' (eQ i) = -(thetaB.bias k' (eQ j)) := congrArg Prod.snd hcon
                rw [hb2 i, hb2 j] at hq
                exact hq
              exact Prod.ext (funext h1) h2
            · intro hcon
              have h1 : ∀ q : Fin (thetaB.dim k'),
                  thetaB.weight k' (eQ i) q = -(thetaB.weight k' (eQ j) q) := by
                intro q
                rw [hW2 i q, hW2 j q]
                exact congrFun (congrArg Prod.fst hcon) (Fin.cast (hQp hk1).symm q)
              have h2 : thetaB.bias k' (eQ i) = -(thetaB.bias k' (eQ j)) := by
                rw [hb2 i, hb2 j]
                exact congrArg Prod.snd hcon
              exact Prod.ext (funext h1) h2
          simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
          rw [if_neg hkA, if_neg hkB]
          constructor
          · intro h i hi j hj hij
            obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_map.mp hi
            obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_map.mp hj
            exact fun hcon => h i₀ hi₀ j₀ hj₀ (fun he => hij (by rw [he])) ((hred2 i₀ j₀).mp hcon)
          · intro h i hi j hj hij
            intro hcon
            exact h (eQ.toEmbedding i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
              (eQ.toEmbedding j) (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
              (fun he => hij (eQ.injective he)) ((hred2 i j).mpr hcon)
    have hval : ∀ (I : Finset (Fin (thetaA.dim (n + 1)))) (J : Finset (Fin (thetaA.dim n))),
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (thetaA.weight n) I J
          = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (thetaB.weight n') (I.map eS.toEmbedding) (J.map eQ.toEmbedding) := by
      intro I J
      have hneS : I.Nonempty ↔ (I.map eS.toEmbedding).Nonempty := by
        constructor
        · rintro ⟨a, ha⟩
          exact ⟨eS.toEmbedding a, Finset.mem_map.mpr ⟨a, ha, rfl⟩⟩
        · rintro ⟨b, hb⟩
          obtain ⟨a, ha, -⟩ := Finset.mem_map.mp hb
          exact ⟨a, ha⟩
      have hneQ : J.Nonempty ↔ (J.map eQ.toEmbedding).Nonempty := by
        constructor
        · rintro ⟨a, ha⟩
          exact ⟨eQ.toEmbedding a, Finset.mem_map.mpr ⟨a, ha, rfl⟩⟩
        · rintro ⟨b, hb⟩
          obtain ⟨a, ha, -⟩ := Finset.mem_map.mp hb
          exact ⟨a, ha⟩
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      by_cases h : I.Nonempty ∧ J.Nonempty
      · have h' : (I.map eS.toEmbedding).Nonempty ∧ (J.map eQ.toEmbedding).Nonempty :=
          ⟨hneS.mp h.1, hneQ.mp h.2⟩
        rw [if_pos h, if_pos h']
        let eI : ↥I ≃ ↥(I.map eS.toEmbedding) :=
          { toFun := fun x => ⟨eS x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
            invFun := fun y => ⟨eS.symm y.1, by
              obtain ⟨a, ha, he⟩ := Finset.mem_map.mp y.2
              have h2 : eS.symm y.1 = a :=
                ((congrArg eS.symm he).symm).trans (Equiv.symm_apply_apply eS a)
              rw [h2]
              exact ha⟩
            left_inv := fun x => by
              apply Subtype.ext
              exact eS.symm_apply_apply x.1
            right_inv := fun y => by
              apply Subtype.ext
              exact eS.apply_symm_apply y.1 }
        let eJ : ↥J ≃ ↥(J.map eQ.toEmbedding) :=
          { toFun := fun x => ⟨eQ x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
            invFun := fun y => ⟨eQ.symm y.1, by
              obtain ⟨a, ha, he⟩ := Finset.mem_map.mp y.2
              have h2 : eQ.symm y.1 = a :=
                ((congrArg eQ.symm he).symm).trans (Equiv.symm_apply_apply eQ a)
              rw [h2]
              exact ha⟩
            left_inv := fun x => by
              apply Subtype.ext
              exact eQ.symm_apply_apply x.1
            right_inv := fun y => by
              apply Subtype.ext
              exact eQ.apply_symm_apply y.1 }
        have heI : ∀ y : ↥(I.map eS.toEmbedding), eS (eI.symm y).1 = y.1 :=
          fun y => eS.apply_symm_apply y.1
        have heJ : ∀ y : ↥(J.map eQ.toEmbedding), eQ (eJ.symm y).1 = y.1 :=
          fun y => eQ.apply_symm_apply y.1
        have hkey := native_cross_statopia_math_node_3274047771_a3b24dd4 ↥I ↥J ↥(I.map eS.toEmbedding)
          ↥(J.map eQ.toEmbedding) eI eJ (fun (i : ↥I) (j : ↥J) => thetaB.weight n' (eS i.1) (eQ j.1))
        have h2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : ↥I) (j : ↥J) => thetaB.weight n' (eS i.1) (eQ j.1))
            = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : ↥I) (j : ↥J) => thetaA.weight n i.1 j.1) := by
          apply congrArg PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm
          funext i j
          exact (hW i.1 j.1).symm
        have h1 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : ↥(I.map eS.toEmbedding))
              (j : ↥(J.map eQ.toEmbedding)) => thetaB.weight n' i.1 j.1)
            = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : ↥I) (j : ↥J) => thetaB.weight n' (eS i.1) (eQ j.1)) := by
          rw [← hkey]
          apply congrArg PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm
          funext i j
          show thetaB.weight n' i.1 j.1
            = thetaB.weight n' (eS (eI.symm i).1) (eQ (eJ.symm j).1)
          rw [heI i, heJ j]
        exact h2.symm.trans h1.symm
      · have h' : ¬ ((I.map eS.toEmbedding).Nonempty ∧ (J.map eQ.toEmbedding).Nonempty) := by
          rintro ⟨h1, h2⟩
          exact h ⟨hneS.mpr h1, hneQ.mpr h2⟩
        rw [if_neg h, if_neg h']
    have hinvS : ∀ I : Finset (Fin (thetaB.dim (n' + 1))),
        (I.map eS.symm.toEmbedding).map eS.toEmbedding = I := by
      intro I
      ext x
      simp only [Finset.mem_map]
      constructor
      · rintro ⟨y, ⟨z, hz, hzy⟩, hyx⟩
        rw [← hyx, ← hzy]
        rw [show eS.toEmbedding (eS.symm.toEmbedding z) = z from Equiv.apply_symm_apply eS z]
        exact hz
      · intro hx
        exact ⟨eS.symm x, ⟨x, hx, rfl⟩, eS.apply_symm_apply x⟩
    have hinvQ : ∀ J : Finset (Fin (thetaB.dim n')),
        (J.map eQ.symm.toEmbedding).map eQ.toEmbedding = J := by
      intro J
      ext x
      simp only [Finset.mem_map]
      constructor
      · rintro ⟨y, ⟨z, hz, hzy⟩, hyx⟩
        rw [← hyx, ← hzy]
        rw [show eQ.toEmbedding (eQ.symm.toEmbedding z) = z from Equiv.apply_symm_apply eQ z]
        exact hz
      · intro hx
        exact ⟨eQ.symm x, ⟨x, hx, rfl⟩, eQ.apply_symm_apply x⟩
    have hsets : {c : ℝ | ∃ (I : Finset (Fin (thetaA.dim (n + 1))))
          (J : Finset (Fin (thetaA.dim n))),
          I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet thetaA (n + 1) ∧ J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet thetaA n ∧
            c = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (thetaA.weight n) I J}
        = {c : ℝ | ∃ (I : Finset (Fin (thetaB.dim (n' + 1))))
          (J : Finset (Fin (thetaB.dim n'))),
          I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet thetaB (n' + 1) ∧ J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet thetaB n' ∧
            c = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (thetaB.weight n') I J} := by
      ext c
      constructor
      · rintro ⟨I, J, hI, hJ, rfl⟩
        exact ⟨I.map eS.toEmbedding, J.map eQ.toEmbedding, (hrow I).mp hI, (hcol J).mp hJ, hval I J⟩
      · rintro ⟨I, J, hI, hJ, rfl⟩
        refine ⟨I.map eS.symm.toEmbedding, J.map eQ.symm.toEmbedding, ?_, ?_, ?_⟩
        · have h1 : (I.map eS.symm.toEmbedding).map eS.toEmbedding ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet thetaB (n' + 1) := by
            rw [hinvS]
            exact hI
          exact (hrow _).mpr h1
        · have h1 : (J.map eQ.symm.toEmbedding).map eQ.toEmbedding ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet thetaB n' := by
            rw [hinvQ]
            exact hJ
          exact (hcol _).mpr h1
        · rw [hval, hinvS, hinvQ]
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
    exact congrArg sSup hsets
  have native_cross_statopia_math_node_3991659383_9639b946 : ∀ (Theta1 Theta2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (h12 : Theta1.dim (Theta1.depth + 1) = Theta2.dim 0)
    (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (hdepth : Theta.depth = Theta1.depth + Theta2.depth)
    (hdim1 : ∀ j : ℕ, j ≤ Theta1.depth → Theta.dim j = Theta1.dim j)
    (hdim2 : ∀ t : ℕ, t ≤ Theta2.depth →
      Theta.dim (Theta1.depth + 1 + t) = Theta2.dim (t + 1))
    (hWf : ∀ (e1 : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
      (e2 : Theta.dim Theta1.depth = Theta1.dim Theta1.depth)
      (i : Fin (Theta.dim (Theta1.depth + 1))) (q : Fin (Theta.dim Theta1.depth)),
      Theta.weight Theta1.depth i q =
        Finset.sum Finset.univ (fun p : Fin (Theta2.dim 0) =>
          Theta2.weight 0 (Fin.cast e1 i) p *
            Theta1.weight Theta1.depth (Fin.cast (Eq.symm h12) p) (Fin.cast e2 q)))
    (hBf : ∀ (e1 : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
      (i : Fin (Theta.dim (Theta1.depth + 1))),
      Theta.bias Theta1.depth i =
        Finset.sum Finset.univ (fun p : Fin (Theta2.dim 0) =>
          Theta2.weight 0 (Fin.cast e1 i) p *
            Theta1.bias Theta1.depth (Fin.cast (Eq.symm h12) p)) +
          Theta2.bias 0 (Fin.cast e1 i))
    (hW2 : ∀ (j : ℕ), Theta1.depth < j →
      ∀ (e1 : Theta.dim (j + 1) = Theta2.dim (j - Theta1.depth + 1))
        (e2 : Theta.dim j = Theta2.dim (j - Theta1.depth))
        (i : Fin (Theta.dim (j + 1))) (q : Fin (Theta.dim j)),
        Theta.weight j i q =
          Theta2.weight (j - Theta1.depth) (Fin.cast e1 i) (Fin.cast e2 q))
    (hB2 : ∀ (j : ℕ), Theta1.depth < j →
      ∀ (e1 : Theta.dim (j + 1) = Theta2.dim (j - Theta1.depth + 1))
        (i : Fin (Theta.dim (j + 1))),
        Theta.bias j i = Theta2.bias (j - Theta1.depth) (Fin.cast e1 i)),
    Finset.prod (Finset.range Theta2.depth)
        (fun t => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta (Theta1.depth + 1 + t)) ≤
      Finset.prod (Finset.range Theta2.depth) (fun t => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 (t + 1)) := by
    intro Theta1 Theta2 h12 Theta hdepth hdim1 hdim2 hWf hBf hW2 hB2
    have hbound : ∀ t ∈ Finset.range Theta2.depth,
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta (Theta1.depth + 1 + t) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 (t + 1) := by
      intro t ht
      have htd : t < Theta2.depth := Finset.mem_range.mp ht
      rcases Nat.eq_zero_or_pos t with h0 | hpos
      · subst h0
        have hD2 : 1 ≤ Theta2.depth := by omega
        have hSm0 : 1 ≤ Theta1.depth → Theta.dim ((Theta1.depth - 1) + 1) = Theta1.dim ((Theta1.depth - 1) + 1) :=
          fun _ => hdim1 ((Theta1.depth - 1) + 1) (by omega)
        have hQ0 : 1 ≤ Theta1.depth → Theta.dim (Theta1.depth - 1) = Theta1.dim (Theta1.depth - 1) :=
          fun _ => hdim1 (Theta1.depth - 1) (by omega)
        let T1 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN :=
          { depth := Theta1.depth
            dim := Theta1.dim
            weight := fun j =>
              if h : j + 1 = Theta1.depth then
                (Theta.weight (Theta1.depth - 1)).submatrix
                  (fun i => Fin.cast (hSm0 (by omega)).symm
                    (Fin.cast (by rw [show j + 1 = (Theta1.depth - 1) + 1 by omega]) i))
                  (fun q => Fin.cast (hQ0 (by omega)).symm
                    (Fin.cast (by rw [show j = Theta1.depth - 1 by omega]) q))
              else Theta1.weight j
            bias := fun j =>
              if h : j + 1 = Theta1.depth then
                fun i => Theta.bias (Theta1.depth - 1)
                  (Fin.cast (hSm0 (by omega)).symm
                    (Fin.cast (by rw [show j + 1 = (Theta1.depth - 1) + 1 by omega]) i))
              else Theta1.bias j }
        have hT1w : T1.weight Theta1.depth = Theta1.weight Theta1.depth := by
          simp only [T1]
          rw [dif_neg (by omega)]
        have hT1b : T1.bias Theta1.depth = Theta1.bias Theta1.depth := by
          simp only [T1]
          rw [dif_neg (by omega)]
        have hDim0 : Theta2.dim 0 = Theta1.dim (Theta1.depth + 1) := h12.symm
        have hDepth : Theta.depth = T1.depth + Theta2.depth := hdepth
        have hS1 : Theta.dim (T1.depth + 1) = Theta2.dim 1 := by
          simpa only [show Theta1.depth + 1 + 0 = Theta1.depth + 1 by omega, T1]
            using hdim2 0 (by omega)
        have hSm1 : Theta.dim (T1.depth + 2) = Theta2.dim 2 := by
          simpa only [show Theta1.depth + 1 + 1 = Theta1.depth + 2 by omega, T1]
            using hdim2 1 (by omega)
        have hQ1 : Theta.dim T1.depth = T1.dim T1.depth := by
          simpa only [T1] using hdim1 Theta1.depth le_rfl
        have wcast : ∀ (a b : ℕ) (hab : a = b)
            (x : Fin (Theta2.dim (a + 1))) (y : Fin (Theta2.dim a))
            (x' : Fin (Theta2.dim (b + 1))) (y' : Fin (Theta2.dim b)),
            x.val = x'.val → y.val = y'.val → Theta2.weight a x y = Theta2.weight b x' y' := by
          intro a b hab x y x' y' hx hy
          subst hab
          rw [Fin.ext hx, Fin.ext hy]
        have bcast : ∀ (a b : ℕ) (hab : a = b)
            (x : Fin (Theta2.dim (a + 1))) (x' : Fin (Theta2.dim (b + 1))),
            x.val = x'.val → Theta2.bias a x = Theta2.bias b x' := by
          intro a b hab x x' hx
          subst hab
          rw [Fin.ext hx]
        have hWprev : ∀ (h1 : 1 ≤ T1.depth) (i : Fin (Theta.dim ((T1.depth - 1) + 1))) (q : Fin (Theta.dim (T1.depth - 1))),
            Theta.weight (T1.depth - 1) i q = T1.weight (T1.depth - 1) (Fin.cast (hSm0 h1) i) (Fin.cast (hQ0 h1) q) := by
          intro h1 i q
          simp only [T1]
          rw [dif_pos (show (Theta1.depth - 1) + 1 = Theta1.depth by omega)]
          simp only [Matrix.submatrix]
          congr 2 <;> exact Fin.ext rfl
        have hBprev : ∀ (h1 : 1 ≤ T1.depth) (i : Fin (Theta.dim ((T1.depth - 1) + 1))),
            Theta.bias (T1.depth - 1) i = T1.bias (T1.depth - 1) (Fin.cast (hSm0 h1) i) := by
          intro h1 i
          simp only [T1]
          rw [dif_pos (show (Theta1.depth - 1) + 1 = Theta1.depth by omega)]
          congr 1 <;> exact Fin.ext rfl
        have hWglue : ∀ (i : Fin (Theta.dim (T1.depth + 1))) (q : Fin (Theta.dim T1.depth)),
            Theta.weight T1.depth i q =
              ∑ p : Fin (Theta2.dim 0), Theta2.weight 0 (Fin.cast hS1 i) p * T1.weight T1.depth (Fin.cast hDim0 p) (Fin.cast hQ1 q) := by
          intro i q
          rw [show T1.weight T1.depth = Theta1.weight Theta1.depth from hT1w]
          exact hWf hS1 hQ1 i q
        have hBglue : ∀ (i : Fin (Theta.dim (T1.depth + 1))),
            Theta.bias T1.depth i =
              (∑ p : Fin (Theta2.dim 0), Theta2.weight 0 (Fin.cast hS1 i) p * T1.bias T1.depth (Fin.cast hDim0 p)) + Theta2.bias 0 (Fin.cast hS1 i) := by
          intro i
          rw [show T1.bias T1.depth = Theta1.bias Theta1.depth from hT1b]
          exact hBf hS1 i
        have hWnext : ∀ (i : Fin (Theta.dim (T1.depth + 2))) (q : Fin (Theta.dim (T1.depth + 1))),
            Theta.weight (T1.depth + 1) i q = Theta2.weight 1 (Fin.cast hSm1 i) (Fin.cast hS1 q) := by
          intro i q
          have ex1 : Theta.dim ((Theta1.depth + 1) + 1) = Theta2.dim ((Theta1.depth + 1) - Theta1.depth + 1) := by
            simpa only [T1, show Theta1.depth + 2 = (Theta1.depth + 1) + 1 by omega,
              show (Theta1.depth + 1) - Theta1.depth + 1 = 2 by omega] using hSm1
          have ex2 : Theta.dim (Theta1.depth + 1) = Theta2.dim ((Theta1.depth + 1) - Theta1.depth) := by
            simpa only [T1, show (Theta1.depth + 1) - Theta1.depth = 1 by omega] using hS1
          have key := hW2 (Theta1.depth + 1) (by omega) ex1 ex2 i q
          exact key.trans (wcast ((Theta1.depth + 1) - Theta1.depth) 1 (by omega)
            (Fin.cast ex1 i) (Fin.cast ex2 q) (Fin.cast hSm1 i) (Fin.cast hS1 q) rfl rfl)
        have hBnext : ∀ (i : Fin (Theta.dim (T1.depth + 2))),
            Theta.bias (T1.depth + 1) i = Theta2.bias 1 (Fin.cast hSm1 i) := by
          intro i
          have ex1 : Theta.dim ((Theta1.depth + 1) + 1) = Theta2.dim ((Theta1.depth + 1) - Theta1.depth + 1) := by
            simpa only [T1, show Theta1.depth + 2 = (Theta1.depth + 1) + 1 by omega,
              show (Theta1.depth + 1) - Theta1.depth + 1 = 2 by omega] using hSm1
          have key := hB2 (Theta1.depth + 1) (by omega) ex1 i
          exact key.trans (bcast ((Theta1.depth + 1) - Theta1.depth) 1 (by omega)
            (Fin.cast ex1 i) (Fin.cast hSm1 i) rfl)
        have hconj := native_cross_statopia_math_node_3207542314_84500998 T1 Theta2 Theta hD2 hDim0 hDepth hS1 hSm1 hQ1 hSm0 hQ0 hWprev hBprev hWglue hBglue hWnext hBnext
        exact hconj.2
      · have wcast : ∀ (a b : ℕ) (hab : a = b)
            (x : Fin (Theta2.dim (a + 1))) (y : Fin (Theta2.dim a))
            (x' : Fin (Theta2.dim (b + 1))) (y' : Fin (Theta2.dim b)),
            x.val = x'.val → y.val = y'.val → Theta2.weight a x y = Theta2.weight b x' y' := by
          intro a b hab x y x' y' hx hy
          subst hab
          rw [Fin.ext hx, Fin.ext hy]
        have bcast : ∀ (a b : ℕ) (hab : a = b)
            (x : Fin (Theta2.dim (a + 1))) (x' : Fin (Theta2.dim (b + 1))),
            x.val = x'.val → Theta2.bias a x = Theta2.bias b x' := by
          intro a b hab x x' hx
          subst hab
          rw [Fin.ext hx]
        have hS : Theta.dim ((Theta1.depth + 1 + t) + 1) = Theta2.dim ((t + 1) + 1) := by
          simpa only [show Theta1.depth + 1 + (t + 1) = (Theta1.depth + 1 + t) + 1 by omega]
            using hdim2 (t + 1) (by omega)
        have hQ : Theta.dim (Theta1.depth + 1 + t) = Theta2.dim (t + 1) := hdim2 t (by omega)
        have hQp : 1 ≤ Theta1.depth + 1 + t →
            Theta.dim ((Theta1.depth + 1 + t) - 1) = Theta2.dim ((t + 1) - 1) := by
          intro hn
          have h := hdim2 (t - 1) (by omega)
          rw [show Theta1.depth + 1 + (t - 1) = (Theta1.depth + 1 + t) - 1 by omega,
              show (t - 1) + 1 = (t + 1) - 1 by omega] at h
          exact h
        refine le_of_eq (native_cross_statopia_math_node_4017677425_b5a12e6c Theta Theta2
          (Theta1.depth + 1 + t) (t + 1) ?_ ?_ ?_ ?_ hS hQ hQp ?_ ?_ ?_ ?_)
        · omega
        · omega
        · constructor <;> intro hh <;> omega
        · constructor <;> intro hh <;> omega
        · intro i q
          have ex1 : Theta.dim ((Theta1.depth + 1 + t) + 1)
              = Theta2.dim ((Theta1.depth + 1 + t) - Theta1.depth + 1) := by
            rw [show (Theta1.depth + 1 + t) - Theta1.depth + 1 = (t + 1) + 1 by omega]; exact hS
          have ex2 : Theta.dim (Theta1.depth + 1 + t)
              = Theta2.dim ((Theta1.depth + 1 + t) - Theta1.depth) := by
            rw [show (Theta1.depth + 1 + t) - Theta1.depth = t + 1 by omega]; exact hQ
          have key := hW2 (Theta1.depth + 1 + t) (by omega) ex1 ex2 i q
          exact key.trans (wcast ((Theta1.depth + 1 + t) - Theta1.depth) (t + 1) (by omega)
            (Fin.cast ex1 i) (Fin.cast ex2 q) (Fin.cast hS i) (Fin.cast hQ q) rfl rfl)
        · intro i
          have ex1 : Theta.dim ((Theta1.depth + 1 + t) + 1)
              = Theta2.dim ((Theta1.depth + 1 + t) - Theta1.depth + 1) := by
            rw [show (Theta1.depth + 1 + t) - Theta1.depth + 1 = (t + 1) + 1 by omega]; exact hS
          have key := hB2 (Theta1.depth + 1 + t) (by omega) ex1 i
          exact key.trans (bcast ((Theta1.depth + 1 + t) - Theta1.depth) (t + 1) (by omega)
            (Fin.cast ex1 i) (Fin.cast hS i) rfl)
        · intro hn i q
          have pn : Theta.dim (Theta1.depth + 1 + t) = Theta.dim ((Theta1.depth + 1 + t) - 1 + 1) := by
            rw [Nat.sub_add_cancel hn]
          have e1 : Theta.dim (((Theta1.depth + 1 + t) - 1) + 1)
              = Theta2.dim (((Theta1.depth + 1 + t) - 1) - Theta1.depth + 1) := by
            simpa only [show ((Theta1.depth + 1 + t) - 1) + 1 = Theta1.depth + 1 + t by omega,
              show ((Theta1.depth + 1 + t) - 1) - Theta1.depth + 1 = t + 1 by omega] using hQ
          have e2 : Theta.dim ((Theta1.depth + 1 + t) - 1)
              = Theta2.dim (((Theta1.depth + 1 + t) - 1) - Theta1.depth) := by
            have h := hdim2 (t - 1) (by omega)
            rw [show Theta1.depth + 1 + (t - 1) = (Theta1.depth + 1 + t) - 1 by omega,
                show (t - 1) + 1 = ((Theta1.depth + 1 + t) - 1) - Theta1.depth by omega] at h
            exact h
          have key := hW2 ((Theta1.depth + 1 + t) - 1) (by omega) e1 e2 (Fin.cast pn i) q
          exact key.trans (wcast (((Theta1.depth + 1 + t) - 1) - Theta1.depth) ((t + 1) - 1) (by omega)
            (Fin.cast e1 (Fin.cast pn i)) (Fin.cast e2 q)
            (Fin.cast (by rw [Nat.sub_add_cancel (by omega : 1 ≤ t + 1)]) (Fin.cast hQ i))
            (Fin.cast (hQp hn) q) rfl rfl)
        · intro hn i
          have pn : Theta.dim (Theta1.depth + 1 + t) = Theta.dim ((Theta1.depth + 1 + t) - 1 + 1) := by
            rw [Nat.sub_add_cancel hn]
          have e1 : Theta.dim (((Theta1.depth + 1 + t) - 1) + 1)
              = Theta2.dim (((Theta1.depth + 1 + t) - 1) - Theta1.depth + 1) := by
            simpa only [show ((Theta1.depth + 1 + t) - 1) + 1 = Theta1.depth + 1 + t by omega,
              show ((Theta1.depth + 1 + t) - 1) - Theta1.depth + 1 = t + 1 by omega] using hQ
          have key := hB2 ((Theta1.depth + 1 + t) - 1) (by omega) e1 (Fin.cast pn i)
          exact key.trans (bcast (((Theta1.depth + 1 + t) - 1) - Theta1.depth) ((t + 1) - 1) (by omega)
            (Fin.cast e1 (Fin.cast pn i))
            (Fin.cast (by rw [Nat.sub_add_cancel (by omega : 1 ≤ t + 1)]) (Fin.cast hQ i)) rfl)
    have hnn : ∀ t ∈ Finset.range Theta2.depth,
        0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta (Theta1.depth + 1 + t) := by
      intro t ht
      apply Real.sSup_nonneg
      rintro c ⟨I, J, hI, hJ, rfl⟩
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      split_ifs with h
      · unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm
        positivity
      · exact le_refl 0
    exact Finset.prod_le_prod hnn hbound
  have native_cross_statopia_math_node_1533997102_41e09a54 : ∀ (Theta1 Theta2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (h12 : Theta1.dim (Theta1.depth + 1) = Theta2.dim 0)
    (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (hdepth : Theta.depth = Theta1.depth + Theta2.depth)
    (hdim1 : ∀ j : ℕ, j ≤ Theta1.depth → Theta.dim j = Theta1.dim j)
    (hdim2 : ∀ t : ℕ, t ≤ Theta2.depth →
      Theta.dim (Theta1.depth + 1 + t) = Theta2.dim (t + 1))
    (hW1 : ∀ (j : ℕ), j < Theta1.depth →
      ∀ (e1 : Theta.dim (j + 1) = Theta1.dim (j + 1)) (e2 : Theta.dim j = Theta1.dim j)
        (i : Fin (Theta.dim (j + 1))) (q : Fin (Theta.dim j)),
        Theta.weight j i q = Theta1.weight j (Fin.cast e1 i) (Fin.cast e2 q))
    (hB1 : ∀ (j : ℕ), j < Theta1.depth →
      ∀ (e1 : Theta.dim (j + 1) = Theta1.dim (j + 1)) (i : Fin (Theta.dim (j + 1))),
        Theta.bias j i = Theta1.bias j (Fin.cast e1 i))
    (hWf : ∀ (e1 : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
      (e2 : Theta.dim Theta1.depth = Theta1.dim Theta1.depth)
      (i : Fin (Theta.dim (Theta1.depth + 1))) (q : Fin (Theta.dim Theta1.depth)),
      Theta.weight Theta1.depth i q =
        ∑ p : Fin (Theta2.dim 0),
          Theta2.weight 0 (Fin.cast e1 i) p *
            Theta1.weight Theta1.depth (Fin.cast h12.symm p) (Fin.cast e2 q))
    (hBf : ∀ (e1 : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
      (i : Fin (Theta.dim (Theta1.depth + 1))),
      Theta.bias Theta1.depth i =
        (∑ p : Fin (Theta2.dim 0),
          Theta2.weight 0 (Fin.cast e1 i) p *
            Theta1.bias Theta1.depth (Fin.cast h12.symm p)) + Theta2.bias 0 (Fin.cast e1 i))
    (hW2 : ∀ (j : ℕ), Theta1.depth < j →
      ∀ (e1 : Theta.dim (j + 1) = Theta2.dim (j - Theta1.depth + 1))
        (e2 : Theta.dim j = Theta2.dim (j - Theta1.depth))
        (i : Fin (Theta.dim (j + 1))) (q : Fin (Theta.dim j)),
        Theta.weight j i q = Theta2.weight (j - Theta1.depth) (Fin.cast e1 i) (Fin.cast e2 q))
    (hB2 : ∀ (j : ℕ), Theta1.depth < j →
      ∀ (e1 : Theta.dim (j + 1) = Theta2.dim (j - Theta1.depth + 1))
        (i : Fin (Theta.dim (j + 1))),
        Theta.bias j i = Theta2.bias (j - Theta1.depth) (Fin.cast e1 i)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta1 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta2 := by
    intro Theta1 Theta2 h12 Theta hdepth hdim1 hdim2 hW1 hB1 hWf hBf hW2 hB2
    have hTheta_split :
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta
          = (∏ j ∈ Finset.range Theta1.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta j)
            * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta Theta1.depth
            * (∏ t ∈ Finset.range Theta2.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta (Theta1.depth + 1 + t)) := by
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
      rw [hdepth]
      rw [show Theta1.depth + Theta2.depth + 1 = Theta1.depth + (Theta2.depth + 1) by omega]
      rw [Finset.prod_range_add]
      rw [Finset.prod_range_succ']
      rw [show (∏ x ∈ Finset.range Theta2.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta (Theta1.depth + (x + 1)))
            = (∏ t ∈ Finset.range Theta2.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta (Theta1.depth + 1 + t)) from by
        apply Finset.prod_congr rfl
        intro x hx
        have h : Theta1.depth + (x + 1) = Theta1.depth + 1 + x := by omega
        rw [h]]
      simp only [Nat.add_zero]
      ring
    have hTheta1_split :
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta1
          = (∏ j ∈ Finset.range Theta1.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 j)
            * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 Theta1.depth := by
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
      rw [Finset.prod_range_succ]
    have hTheta2_split :
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta2
          = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 0
            * (∏ t ∈ Finset.range Theta2.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 (t + 1)) := by
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
      rw [Finset.prod_range_succ']
      ring
    have hAprod :
        (∏ j ∈ Finset.range Theta1.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta j)
          = (∏ j ∈ Finset.range Theta1.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 j) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hj' : j < Theta1.depth := Finset.mem_range.mp hj
      exact native_cross_statopia_math_node_4017677425_b5a12e6c Theta Theta1 j j
        (by omega) (le_of_lt hj')
        (by constructor <;> intro h <;> omega)
        Iff.rfl
        (hdim1 (j + 1) (by omega))
        (hdim1 j (by omega))
        (fun _ => hdim1 (j - 1) (by omega))
        (fun i q => hW1 j hj' (hdim1 (j + 1) (by omega)) (hdim1 j (by omega)) i q)
        (fun i => hB1 j hj' (hdim1 (j + 1) (by omega)) i)
        (fun hn i q => hW1 (j - 1) (by omega) (hdim1 ((j - 1) + 1) (by omega)) (hdim1 (j - 1) (by omega)) (Fin.cast (by rw [Nat.sub_add_cancel hn]) i) q)
        (fun hn i => hB1 (j - 1) (by omega) (hdim1 ((j - 1) + 1) (by omega)) (Fin.cast (by rw [Nat.sub_add_cancel hn]) i))
    have hBprod_le :
        (∏ t ∈ Finset.range Theta2.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta (Theta1.depth + 1 + t))
          ≤ (∏ t ∈ Finset.range Theta2.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 (t + 1)) :=
      native_cross_statopia_math_node_3991659383_9639b946 Theta1 Theta2 h12 Theta hdepth hdim1 hdim2 hWf hBf hW2 hB2
    have hfused :
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta Theta1.depth
          ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 Theta1.depth * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 0 := by
      exact native_cross_statopia_math_node_2498682842_6ea51a52 Theta1 Theta2 h12 Theta hdepth hdim1 hdim2 hW1 hB1 hWf hBf
    have hadm_ne : ∀ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (m : ℕ), (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ m).Nonempty := by
      intro Θ m
      cases m with
      | zero => exact ⟨Finset.univ, by simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]⟩
      | succ n =>
          show (if n = Θ.depth then ({(I : Finset (Fin (Θ.dim (n + 1)))) | I = Finset.univ})
                else {(I : Finset (Fin (Θ.dim (n + 1)))) |
                  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ n i ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ n j)}).Nonempty
          by_cases h : n = Θ.depth
          · rw [if_pos h]
            exact ⟨Finset.univ, rfl⟩
          · rw [if_neg h]
            exact ⟨∅, by simp⟩
    have hsubnn : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (I : Finset (Fin p)) (J : Finset (Fin q)),
        0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm W I J := by
      intro p q W I J
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      split_ifs with h
      · simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm]; exact norm_nonneg _
      · exact le_refl 0
    have hssnp_nonneg : ∀ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (j : ℕ), 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ j := by
      intro Θ j
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
      set S : Set ℝ := {c : ℝ | ∃ (I : Finset (Fin (Θ.dim (j + 1)))) (J : Finset (Fin (Θ.dim j))),
          I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ (j + 1) ∧ J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ j ∧ c = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Θ.weight j) I J} with hS
      have hBdd : BddAbove S := by
        have hsub : S ⊆ Set.range (fun (IJ : Finset (Fin (Θ.dim (j + 1))) × Finset (Fin (Θ.dim j))) =>
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Θ.weight j) IJ.1 IJ.2) := by
          intro c hc
          rw [hS] at hc
          obtain ⟨I, J, hI, hJ, rfl⟩ := hc
          exact ⟨(I, J), rfl⟩
        exact (Set.finite_range _).bddAbove.mono hsub
      have hne : S.Nonempty := by
        obtain ⟨I, hI⟩ := hadm_ne Θ (j + 1)
        obtain ⟨J, hJ⟩ := hadm_ne Θ j
        refine ⟨PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Θ.weight j) I J, ?_⟩
        rw [hS]
        exact ⟨I, J, hI, hJ, rfl⟩
      obtain ⟨b, hb⟩ := hne
      refine le_csSup_of_le hBdd hb ?_
      rw [hS] at hb
      obtain ⟨I, J, hI, hJ, rfl⟩ := hb
      exact hsubnn (Θ.weight j) I J
    have hA1nn : 0 ≤ ∏ j ∈ Finset.range Theta1.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 j :=
      Finset.prod_nonneg (fun j _ => hssnp_nonneg Theta1 j)
    have hB1nn : 0 ≤ ∏ t ∈ Finset.range Theta2.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 (t + 1) :=
      Finset.prod_nonneg (fun t _ => hssnp_nonneg Theta2 (t + 1))
    have hBTnn : 0 ≤ ∏ t ∈ Finset.range Theta2.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta (Theta1.depth + 1 + t) :=
      Finset.prod_nonneg (fun t _ => hssnp_nonneg Theta (Theta1.depth + 1 + t))
    have hF1nn : 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 Theta1.depth := hssnp_nonneg Theta1 Theta1.depth
    have hF2nn : 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 0 := hssnp_nonneg Theta2 0
    rw [hTheta_split, hTheta1_split, hTheta2_split, hAprod]
    calc (∏ j ∈ Finset.range Theta1.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 j)
              * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta Theta1.depth
              * (∏ t ∈ Finset.range Theta2.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta (Theta1.depth + 1 + t))
        ≤ (∏ j ∈ Finset.range Theta1.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 j)
              * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 Theta1.depth * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 0)
              * (∏ t ∈ Finset.range Theta2.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta (Theta1.depth + 1 + t)) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfused hA1nn) hBTnn
      _ ≤ (∏ j ∈ Finset.range Theta1.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 j)
              * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 Theta1.depth * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 0)
              * (∏ t ∈ Finset.range Theta2.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 (t + 1)) := by
          exact mul_le_mul_of_nonneg_left hBprod_le (mul_nonneg hA1nn (mul_nonneg hF1nn hF2nn))
      _ = ((∏ j ∈ Finset.range Theta1.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 j)
              * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 Theta1.depth)
            * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 0
              * (∏ t ∈ Finset.range Theta2.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 (t + 1))) := by ring
  have native_cross_statopia_math_node_2512882933_50a21a56 : ∀ (Theta1 Theta2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (h12 : Theta1.dim (Theta1.depth + 1) = Theta2.dim 0)
    (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (hdepth : Theta.depth = Theta1.depth + Theta2.depth)
    (hdim1 : ∀ j : ℕ, j ≤ Theta1.depth → Theta.dim j = Theta1.dim j)
    (hdim2 : ∀ t : ℕ, t ≤ Theta2.depth → Theta.dim (Theta1.depth + 1 + t) = Theta2.dim (t + 1))
    (hW1 : ∀ (j : ℕ), j < Theta1.depth →
      ∀ (e1 : Theta.dim (j + 1) = Theta1.dim (j + 1)) (e2 : Theta.dim j = Theta1.dim j)
        (i : Fin (Theta.dim (j + 1))) (q : Fin (Theta.dim j)),
        Theta.weight j i q = Theta1.weight j (Fin.cast e1 i) (Fin.cast e2 q))
    (hB1 : ∀ (j : ℕ), j < Theta1.depth →
      ∀ (e1 : Theta.dim (j + 1) = Theta1.dim (j + 1)) (i : Fin (Theta.dim (j + 1))),
        Theta.bias j i = Theta1.bias j (Fin.cast e1 i))
    (hWf : ∀ (e1 : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
      (e2 : Theta.dim Theta1.depth = Theta1.dim Theta1.depth)
      (i : Fin (Theta.dim (Theta1.depth + 1))) (q : Fin (Theta.dim Theta1.depth)),
      Theta.weight Theta1.depth i q =
        ∑ p : Fin (Theta2.dim 0),
          Theta2.weight 0 (Fin.cast e1 i) p *
            Theta1.weight Theta1.depth (Fin.cast h12.symm p) (Fin.cast e2 q))
    (hBf : ∀ (e1 : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
      (i : Fin (Theta.dim (Theta1.depth + 1))),
      Theta.bias Theta1.depth i =
        (∑ p : Fin (Theta2.dim 0),
          Theta2.weight 0 (Fin.cast e1 i) p * Theta1.bias Theta1.depth (Fin.cast h12.symm p)) +
          Theta2.bias 0 (Fin.cast e1 i))
    (hW2 : ∀ (j : ℕ), Theta1.depth < j →
      ∀ (e1 : Theta.dim (j + 1) = Theta2.dim (j - Theta1.depth + 1))
        (e2 : Theta.dim j = Theta2.dim (j - Theta1.depth))
        (i : Fin (Theta.dim (j + 1))) (q : Fin (Theta.dim j)),
        Theta.weight j i q = Theta2.weight (j - Theta1.depth) (Fin.cast e1 i) (Fin.cast e2 q))
    (hB2 : ∀ (j : ℕ), Theta1.depth < j →
      ∀ (e1 : Theta.dim (j + 1) = Theta2.dim (j - Theta1.depth + 1))
        (i : Fin (Theta.dim (j + 1))),
        Theta.bias j i = Theta2.bias (j - Theta1.depth) (Fin.cast e1 i))
    (hin : Theta.dim 0 = Theta1.dim 0)
    (hout : Theta.dim (Theta.depth + 1) = Theta2.dim (Theta2.depth + 1))
    (x : Fin (Theta1.dim 0) → ℝ) (i : Fin (Theta2.dim (Theta2.depth + 1))),
    Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j)) (Fin.cast hout.symm i) =
      Theta2.eval (fun q : Fin (Theta2.dim 0) => Theta1.eval x (Fin.cast h12.symm q)) i := by
    intro Theta1 Theta2 h12 Theta hdepth hdim1 hdim2 hW1 hB1 hWf hBf hW2 hB2 hin hout x i
    let xin : Fin (Theta.dim 0) → ℝ := fun j => x (Fin.cast hin j)
    let y : Fin (Theta2.dim 0) → ℝ := fun q => Theta1.eval x (Fin.cast h12.symm q)
    have cast_irrel : ∀ {a b : ℕ} (e1 e2 : a = b) (i : Fin a), Fin.cast e1 i = Fin.cast e2 i := by
      intro a b e1 e2 i
      exact Fin.ext rfl
    have cast_sum : ∀ {a b : ℕ} (e : a = b) (f : Fin b → ℝ),
        (∑ q : Fin a, f (Fin.cast e q)) = ∑ q : Fin b, f q := by
      intro a b e f
      cases e
      simp
    have evalAux_castT : ∀ {a b : ℕ} (h : a = b) (p : Fin (Theta.dim a)),
        Theta.evalAux a xin p = Theta.evalAux b xin (Fin.cast (congrArg Theta.dim h) p) := by
      intro a b h p
      cases h
      rfl
    have evalAux_cast2 : ∀ {a b : ℕ} (h : a = b) (p : Fin (Theta2.dim a)),
        Theta2.evalAux a y p = Theta2.evalAux b y (Fin.cast (congrArg Theta2.dim h) p) := by
      intro a b h p
      cases h
      rfl
    have key1 : ∀ (n : ℕ), n ≤ Theta1.depth → ∀ (e : Theta.dim n = Theta1.dim n),
        Theta.evalAux n xin = fun i : Fin (Theta.dim n) => Theta1.evalAux n x (Fin.cast e i) := by
      intro n
      induction n with
      | zero =>
        intro _ e
        funext i
        exact congrArg x (cast_irrel hin e i)
      | succ n ih =>
        intro hn e
        have hnlt : n < Theta1.depth := by omega
        have hnle : n ≤ Theta1.depth := by omega
        have hguardT : n < Theta.depth := by omega
        have e2 : Theta.dim n = Theta1.dim n := hdim1 n hnle
        funext i
        have haff : (∑ q : Fin (Theta.dim n), Theta.weight n i q * Theta.evalAux n xin q) + Theta.bias n i
            = (∑ q : Fin (Theta1.dim n), Theta1.weight n (Fin.cast e i) q * Theta1.evalAux n x q)
              + Theta1.bias n (Fin.cast e i) := by
          have hsum : (∑ q : Fin (Theta.dim n), Theta.weight n i q * Theta.evalAux n xin q)
              = ∑ q : Fin (Theta1.dim n), Theta1.weight n (Fin.cast e i) q * Theta1.evalAux n x q := by
            have h1 : (∑ q : Fin (Theta.dim n), Theta.weight n i q * Theta.evalAux n xin q)
                = ∑ q : Fin (Theta.dim n),
                    Theta1.weight n (Fin.cast e i) (Fin.cast e2 q) * Theta1.evalAux n x (Fin.cast e2 q) := by
              apply Finset.sum_congr rfl
              intro q _
              simp only [hW1 n hnlt e e2 i q, ih hnle e2]
            have h2 : (∑ q : Fin (Theta.dim n),
                  Theta1.weight n (Fin.cast e i) (Fin.cast e2 q) * Theta1.evalAux n x (Fin.cast e2 q))
                = ∑ q : Fin (Theta1.dim n), Theta1.weight n (Fin.cast e i) q * Theta1.evalAux n x q :=
              cast_sum e2 (fun q => Theta1.weight n (Fin.cast e i) q * Theta1.evalAux n x q)
            exact h1.trans h2
          rw [hsum, hB1 n hnlt e i]
        show (if n < Theta.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
              ((∑ q : Fin (Theta.dim n), Theta.weight n i q * Theta.evalAux n xin q) + Theta.bias n i)
            = (if n < Theta1.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
              ((∑ q : Fin (Theta1.dim n), Theta1.weight n (Fin.cast e i) q * Theta1.evalAux n x q)
                + Theta1.bias n (Fin.cast e i))
        rw [if_pos hguardT, if_pos hnlt, haff]
    have key2 : ∀ (e1 : Theta.dim (Theta1.depth + 1) = Theta2.dim 1),
        Theta.evalAux (Theta1.depth + 1) xin = fun i : Fin (Theta.dim (Theta1.depth + 1)) =>
          Theta2.evalAux 1 y (Fin.cast e1 i) := by
      intro e1
      have eD1 : Theta.dim Theta1.depth = Theta1.dim Theta1.depth := hdim1 Theta1.depth (le_refl _)
      have hmid : Theta.evalAux Theta1.depth xin
          = fun i : Fin (Theta.dim Theta1.depth) => Theta1.evalAux Theta1.depth x (Fin.cast eD1 i) :=
        key1 Theta1.depth (le_refl _) eD1
      have hy : ∀ p : Fin (Theta2.dim 0), y p
          = (∑ q : Fin (Theta1.dim Theta1.depth),
                Theta1.weight Theta1.depth (Fin.cast h12.symm p) q * Theta1.evalAux Theta1.depth x q)
            + Theta1.bias Theta1.depth (Fin.cast h12.symm p) := by
        intro p
        have h1 : y p = Theta1.evalAux (Theta1.depth + 1) x (Fin.cast h12.symm p) := rfl
        rw [h1]
        rw [show Theta1.evalAux (Theta1.depth + 1) x (Fin.cast h12.symm p)
            = (if Theta1.depth < Theta1.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
              ((∑ q : Fin (Theta1.dim Theta1.depth),
                  Theta1.weight Theta1.depth (Fin.cast h12.symm p) q * Theta1.evalAux Theta1.depth x q)
                + Theta1.bias Theta1.depth (Fin.cast h12.symm p)) from rfl]
        rw [if_neg (show ¬ Theta1.depth < Theta1.depth by omega)]
      funext i
      have hstep : (∑ q : Fin (Theta1.dim Theta1.depth),
            (∑ p : Fin (Theta2.dim 0),
                Theta2.weight 0 (Fin.cast e1 i) p * Theta1.weight Theta1.depth (Fin.cast h12.symm p) q)
              * Theta1.evalAux Theta1.depth x q)
          = ∑ p : Fin (Theta2.dim 0), Theta2.weight 0 (Fin.cast e1 i) p *
              (∑ q : Fin (Theta1.dim Theta1.depth),
                Theta1.weight Theta1.depth (Fin.cast h12.symm p) q * Theta1.evalAux Theta1.depth x q) := by
        calc (∑ q : Fin (Theta1.dim Theta1.depth),
              (∑ p : Fin (Theta2.dim 0),
                  Theta2.weight 0 (Fin.cast e1 i) p * Theta1.weight Theta1.depth (Fin.cast h12.symm p) q)
                * Theta1.evalAux Theta1.depth x q)
            = ∑ q : Fin (Theta1.dim Theta1.depth), ∑ p : Fin (Theta2.dim 0),
                (Theta2.weight 0 (Fin.cast e1 i) p * Theta1.weight Theta1.depth (Fin.cast h12.symm p) q)
                  * Theta1.evalAux Theta1.depth x q := by
              apply Finset.sum_congr rfl
              intro q _
              rw [Finset.sum_mul]
          _ = ∑ p : Fin (Theta2.dim 0), ∑ q : Fin (Theta1.dim Theta1.depth),
                (Theta2.weight 0 (Fin.cast e1 i) p * Theta1.weight Theta1.depth (Fin.cast h12.symm p) q)
                  * Theta1.evalAux Theta1.depth x q := Finset.sum_comm
          _ = ∑ p : Fin (Theta2.dim 0), Theta2.weight 0 (Fin.cast e1 i) p *
                (∑ q : Fin (Theta1.dim Theta1.depth),
                  Theta1.weight Theta1.depth (Fin.cast h12.symm p) q * Theta1.evalAux Theta1.depth x q) := by
              apply Finset.sum_congr rfl
              intro p _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro q _
              ring
      have haff : (∑ q : Fin (Theta.dim Theta1.depth), Theta.weight Theta1.depth i q * Theta.evalAux Theta1.depth xin q)
            + Theta.bias Theta1.depth i
          = (∑ p : Fin (Theta2.dim 0), Theta2.weight 0 (Fin.cast e1 i) p * y p)
            + Theta2.bias 0 (Fin.cast e1 i) := by
        have hL : (∑ q : Fin (Theta.dim Theta1.depth), Theta.weight Theta1.depth i q * Theta.evalAux Theta1.depth xin q)
            = ∑ q : Fin (Theta1.dim Theta1.depth),
                (∑ p : Fin (Theta2.dim 0),
                    Theta2.weight 0 (Fin.cast e1 i) p * Theta1.weight Theta1.depth (Fin.cast h12.symm p) q)
                  * Theta1.evalAux Theta1.depth x q := by
          have h1 : (∑ q : Fin (Theta.dim Theta1.depth),
                Theta.weight Theta1.depth i q * Theta.evalAux Theta1.depth xin q)
              = ∑ q : Fin (Theta.dim Theta1.depth),
                  (∑ p : Fin (Theta2.dim 0),
                      Theta2.weight 0 (Fin.cast e1 i) p
                        * Theta1.weight Theta1.depth (Fin.cast h12.symm p) (Fin.cast eD1 q))
                    * Theta1.evalAux Theta1.depth x (Fin.cast eD1 q) := by
            apply Finset.sum_congr rfl
            intro q _
            simp only [hWf e1 eD1 i q, hmid]
          have h2 : (∑ q : Fin (Theta.dim Theta1.depth),
                (∑ p : Fin (Theta2.dim 0),
                    Theta2.weight 0 (Fin.cast e1 i) p
                      * Theta1.weight Theta1.depth (Fin.cast h12.symm p) (Fin.cast eD1 q))
                  * Theta1.evalAux Theta1.depth x (Fin.cast eD1 q))
              = ∑ q : Fin (Theta1.dim Theta1.depth),
                  (∑ p : Fin (Theta2.dim 0),
                      Theta2.weight 0 (Fin.cast e1 i) p * Theta1.weight Theta1.depth (Fin.cast h12.symm p) q)
                    * Theta1.evalAux Theta1.depth x q :=
            cast_sum eD1 (fun q => (∑ p : Fin (Theta2.dim 0),
                      Theta2.weight 0 (Fin.cast e1 i) p * Theta1.weight Theta1.depth (Fin.cast h12.symm p) q)
                    * Theta1.evalAux Theta1.depth x q)
          exact h1.trans h2
        have hR : (∑ p : Fin (Theta2.dim 0), Theta2.weight 0 (Fin.cast e1 i) p * y p)
            = ∑ p : Fin (Theta2.dim 0), Theta2.weight 0 (Fin.cast e1 i) p *
                ((∑ q : Fin (Theta1.dim Theta1.depth),
                    Theta1.weight Theta1.depth (Fin.cast h12.symm p) q * Theta1.evalAux Theta1.depth x q)
                  + Theta1.bias Theta1.depth (Fin.cast h12.symm p)) := by
          apply Finset.sum_congr rfl
          intro p _
          rw [hy p]
        rw [hL, hR, hstep, hBf e1 i]
        simp only [mul_add, Finset.sum_add_distrib]
        ring
      show (if Theta1.depth < Theta.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
            ((∑ q : Fin (Theta.dim Theta1.depth), Theta.weight Theta1.depth i q * Theta.evalAux Theta1.depth xin q)
              + Theta.bias Theta1.depth i)
          = (if 0 < Theta2.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
            ((∑ p : Fin (Theta2.dim 0), Theta2.weight 0 (Fin.cast e1 i) p * y p)
              + Theta2.bias 0 (Fin.cast e1 i))
      by_cases hg : Theta1.depth < Theta.depth
      · rw [if_pos hg, if_pos (show 0 < Theta2.depth by omega), haff]
      · rw [if_neg hg, if_neg (show ¬ 0 < Theta2.depth by omega), haff]
    have key3 : ∀ (j : ℕ), Theta1.depth ≤ j → j ≤ Theta1.depth + Theta2.depth →
        ∀ (e1 : Theta.dim (j + 1) = Theta2.dim (j - Theta1.depth + 1)),
        Theta.evalAux (j + 1) xin = fun i : Fin (Theta.dim (j + 1)) =>
          Theta2.evalAux (j - Theta1.depth + 1) y (Fin.cast e1 i) := by
      intro j hj1
      induction j, hj1 using Nat.le_induction with
      | base =>
        intro _ e1
        have hs : Theta1.depth - Theta1.depth + 1 = 1 := by rw [Nat.sub_self]
        have e1' : Theta.dim (Theta1.depth + 1) = Theta2.dim 1 := e1.trans (congrArg Theta2.dim hs)
        rw [key2 e1']
        funext i
        refine (evalAux_cast2 hs.symm (Fin.cast e1' i)).trans ?_
        exact congrArg (Theta2.evalAux (Theta1.depth - Theta1.depth + 1) y) (Fin.ext rfl)
      | succ j hj1 ih =>
        intro hj2 e1
        have hlt : Theta1.depth < j + 1 := by omega
        have hsub2 : (j + 1) - Theta1.depth = j - Theta1.depth + 1 := by omega
        have eIH : Theta.dim (j + 1) = Theta2.dim (j - Theta1.depth + 1) := by
          have h1 : Theta1.depth + 1 + (j - Theta1.depth) = j + 1 := by omega
          rw [← h1]
          exact hdim2 (j - Theta1.depth) (by omega)
        have IH := ih (by omega) eIH
        have e2h : Theta.dim (j + 1) = Theta2.dim ((j + 1) - Theta1.depth) := by
          rw [hsub2]
          exact eIH
        have hsummand : ∀ q : Fin (Theta.dim (j + 1)),
            Theta.evalAux (j + 1) xin q = Theta2.evalAux ((j + 1) - Theta1.depth) y (Fin.cast e2h q) := by
          intro q
          refine (congrFun IH q).trans ?_
          rw [show Fin.cast eIH q
              = Fin.cast (congrArg Theta2.dim hsub2) (Fin.cast e2h q) from Fin.ext rfl]
          exact (evalAux_cast2 hsub2 (Fin.cast e2h q)).symm
        funext i
        have haff : (∑ q : Fin (Theta.dim (j + 1)), Theta.weight (j + 1) i q * Theta.evalAux (j + 1) xin q)
              + Theta.bias (j + 1) i
            = (∑ p : Fin (Theta2.dim ((j + 1) - Theta1.depth)),
                Theta2.weight ((j + 1) - Theta1.depth) (Fin.cast e1 i) p
                  * Theta2.evalAux ((j + 1) - Theta1.depth) y p)
              + Theta2.bias ((j + 1) - Theta1.depth) (Fin.cast e1 i) := by
          have hsum : (∑ q : Fin (Theta.dim (j + 1)),
                Theta.weight (j + 1) i q * Theta.evalAux (j + 1) xin q)
              = ∑ q : Fin (Theta.dim (j + 1)),
                  Theta2.weight ((j + 1) - Theta1.depth) (Fin.cast e1 i) (Fin.cast e2h q)
                    * Theta2.evalAux ((j + 1) - Theta1.depth) y (Fin.cast e2h q) := by
            apply Finset.sum_congr rfl
            intro q _
            simp only [hW2 (j + 1) hlt e1 e2h i q, hsummand q]
          have hsum' : (∑ q : Fin (Theta.dim (j + 1)),
                Theta2.weight ((j + 1) - Theta1.depth) (Fin.cast e1 i) (Fin.cast e2h q)
                  * Theta2.evalAux ((j + 1) - Theta1.depth) y (Fin.cast e2h q))
              = ∑ p : Fin (Theta2.dim ((j + 1) - Theta1.depth)),
                  Theta2.weight ((j + 1) - Theta1.depth) (Fin.cast e1 i) p
                    * Theta2.evalAux ((j + 1) - Theta1.depth) y p :=
            cast_sum e2h (fun p => Theta2.weight ((j + 1) - Theta1.depth) (Fin.cast e1 i) p
                    * Theta2.evalAux ((j + 1) - Theta1.depth) y p)
          rw [hsum, hsum', hB2 (j + 1) hlt e1 i]
        show (if (j + 1) < Theta.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
              ((∑ q : Fin (Theta.dim (j + 1)), Theta.weight (j + 1) i q * Theta.evalAux (j + 1) xin q)
                + Theta.bias (j + 1) i)
            = (if ((j + 1) - Theta1.depth) < Theta2.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
              ((∑ p : Fin (Theta2.dim ((j + 1) - Theta1.depth)),
                  Theta2.weight ((j + 1) - Theta1.depth) (Fin.cast e1 i) p
                    * Theta2.evalAux ((j + 1) - Theta1.depth) y p)
                + Theta2.bias ((j + 1) - Theta1.depth) (Fin.cast e1 i))
        by_cases hg : (j + 1) < Theta.depth
        · rw [if_pos hg, if_pos (show ((j + 1) - Theta1.depth) < Theta2.depth by omega), haff]
        · rw [if_neg hg, if_neg (show ¬ ((j + 1) - Theta1.depth) < Theta2.depth by omega), haff]
    have hs1 : Theta.depth + 1 = Theta1.depth + Theta2.depth + 1 := by omega
    have hs2 : (Theta1.depth + Theta2.depth) - Theta1.depth + 1 = Theta2.depth + 1 := by omega
    have eFinal : Theta.dim (Theta1.depth + Theta2.depth + 1)
        = Theta2.dim ((Theta1.depth + Theta2.depth) - Theta1.depth + 1) := by
      have h1 : Theta1.depth + 1 + Theta2.depth = Theta1.depth + Theta2.depth + 1 := by omega
      have hh := hdim2 Theta2.depth (le_refl _)
      rw [h1, ← hs2] at hh
      exact hh
    have hfinal := key3 (Theta1.depth + Theta2.depth) (by omega) (by omega) eFinal
    show Theta.evalAux (Theta.depth + 1) xin (Fin.cast hout.symm i) = Theta2.evalAux (Theta2.depth + 1) y i
    refine (evalAux_castT hs1 (Fin.cast hout.symm i)).trans ?_
    refine (congrFun hfinal (Fin.cast (congrArg Theta.dim hs1) (Fin.cast hout.symm i))).trans ?_
    show Theta2.evalAux ((Theta1.depth + Theta2.depth) - Theta1.depth + 1) y
        (Fin.cast eFinal (Fin.cast (congrArg Theta.dim hs1) (Fin.cast hout.symm i)))
      = Theta2.evalAux (Theta2.depth + 1) y i
    refine (evalAux_cast2 hs2 (Fin.cast eFinal (Fin.cast (congrArg Theta.dim hs1) (Fin.cast hout.symm i)))).trans ?_
    exact congrArg (Theta2.evalAux (Theta2.depth + 1) y) (Fin.ext rfl)
  have native_cross_statopia_math_node_3599193743_cde832a2 : ∀ (Theta1 Theta2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (h12 : Theta1.dim (Theta1.depth + 1) = Theta2.dim 0),
    ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Theta.depth = Theta1.depth + Theta2.depth)
      (hin : Theta.dim 0 = Theta1.dim 0)
      (hmid : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
      (hout : Theta.dim (Theta.depth + 1) = Theta2.dim (Theta2.depth + 1)),
      (∀ j : ℕ, j ≤ Theta1.depth → Theta.dim j = Theta1.dim j) ∧
      (∀ t : ℕ, t ≤ Theta2.depth →
        Theta.dim (Theta1.depth + 1 + t) = Theta2.dim (t + 1)) ∧
      (∀ j : ℕ, j ≤ Theta.depth + 1 →
        Theta.dim j ≤ max ((Finset.range (Theta1.depth + 2)).sup Theta1.dim)
          ((Finset.range (Theta2.depth + 2)).sup Theta2.dim)) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta1 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta2 ∧
      (∀ (x : Fin (Theta1.dim 0) → ℝ) (i : Fin (Theta2.dim (Theta2.depth + 1))),
        Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
            (Fin.cast hout.symm i) =
          Theta2.eval (fun q : Fin (Theta2.dim 0) =>
            Theta1.eval x (Fin.cast h12.symm q)) i) := by
    intro Theta1 Theta2 h12
    classical
    let dim : ℕ → ℕ := fun j => if j ≤ Theta1.depth then Theta1.dim j else Theta2.dim (j - Theta1.depth)
    have hdim_le : ∀ {j : ℕ}, j ≤ Theta1.depth → dim j = Theta1.dim j := by
      intro j hj
      show (if j ≤ Theta1.depth then Theta1.dim j else Theta2.dim (j - Theta1.depth)) = Theta1.dim j
      rw [if_pos hj]
    have hdim_gt : ∀ {j : ℕ}, Theta1.depth < j → dim j = Theta2.dim (j - Theta1.depth) := by
      intro j hj
      have h : ¬ j ≤ Theta1.depth := by omega
      show (if j ≤ Theta1.depth then Theta1.dim j else Theta2.dim (j - Theta1.depth)) =
        Theta2.dim (j - Theta1.depth)
      rw [if_neg h]
    let PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.weight : (j : ℕ) → Matrix (Fin (dim (j + 1))) (Fin (dim j)) ℝ := fun j =>
      if h : j < Theta1.depth then
        (Theta1.weight j).submatrix
          (Fin.cast (hdim_le (j := j + 1) (by omega)))
          (Fin.cast (hdim_le (j := j) (by omega)))
      else if hj : j = Theta1.depth then
        ((Theta2.weight 0) * (Theta1.weight Theta1.depth).submatrix (Fin.cast h12.symm) id).submatrix
          (Fin.cast (by rw [hdim_gt (j := j + 1) (by omega)]; congr 1; omega))
          (Fin.cast ((hdim_le (j := j) (by omega)).trans (congrArg Theta1.dim hj)))
      else
        (Theta2.weight (j - Theta1.depth)).submatrix
          (Fin.cast (by rw [hdim_gt (j := j + 1) (by omega)]; congr 1; omega))
          (Fin.cast (hdim_gt (j := j) (by omega)))
    let bias : (j : ℕ) → Fin (dim (j + 1)) → ℝ := fun j =>
      if h : j < Theta1.depth then
        fun i => Theta1.bias j (Fin.cast (hdim_le (j := j + 1) (by omega)) i)
      else if hj : j = Theta1.depth then
        fun i =>
          (∑ p : Fin (Theta2.dim 0),
              Theta2.weight 0 (Fin.cast (by rw [hdim_gt (j := j + 1) (by omega)]; congr 1; omega) i) p *
                Theta1.bias Theta1.depth (Fin.cast h12.symm p)) +
            Theta2.bias 0 (Fin.cast (by rw [hdim_gt (j := j + 1) (by omega)]; congr 1; omega) i)
      else
        fun i =>
          Theta2.bias (j - Theta1.depth)
            (Fin.cast (by rw [hdim_gt (j := j + 1) (by omega)]; congr 1; omega) i)
    let Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN :=
      { depth := Theta1.depth + Theta2.depth, dim := dim, weight := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.weight, bias := bias }
    have hdepth : Theta.depth = Theta1.depth + Theta2.depth := rfl
    have hin : Theta.dim 0 = Theta1.dim 0 := hdim_le (j := 0) (by omega)
    have hmid : Theta.dim (Theta1.depth + 1) = Theta2.dim 1 := by
      show dim (Theta1.depth + 1) = Theta2.dim 1
      rw [hdim_gt (by omega)]
      congr 1
      omega
    have hout : Theta.dim (Theta.depth + 1) = Theta2.dim (Theta2.depth + 1) := by
      show dim (Theta1.depth + Theta2.depth + 1) = Theta2.dim (Theta2.depth + 1)
      rw [hdim_gt (by omega)]
      congr 1
      omega
    have hdim1 : ∀ j : ℕ, j ≤ Theta1.depth → Theta.dim j = Theta1.dim j := fun j hj => hdim_le hj
    have hdim2 : ∀ t : ℕ, t ≤ Theta2.depth → Theta.dim (Theta1.depth + 1 + t) = Theta2.dim (t + 1) := by
      intro t ht
      show dim (Theta1.depth + 1 + t) = Theta2.dim (t + 1)
      rw [hdim_gt (by omega)]
      congr 1
      omega
    have hwidth : ∀ j : ℕ, j ≤ Theta.depth + 1 →
        Theta.dim j ≤ max ((Finset.range (Theta1.depth + 2)).sup Theta1.dim)
          ((Finset.range (Theta2.depth + 2)).sup Theta2.dim) := by
      intro j hj
      show dim j ≤ max ((Finset.range (Theta1.depth + 2)).sup Theta1.dim)
          ((Finset.range (Theta2.depth + 2)).sup Theta2.dim)
      by_cases h : j ≤ Theta1.depth
      · rw [hdim_le h]
        exact le_trans
          (Finset.le_sup (s := Finset.range (Theta1.depth + 2)) (f := Theta1.dim)
            (Finset.mem_range.mpr (by omega))) (le_max_left _ _)
      · have h' : Theta1.depth < j := by omega
        rw [hdim_gt h']
        exact le_trans
          (Finset.le_sup (s := Finset.range (Theta2.depth + 2)) (f := Theta2.dim)
            (Finset.mem_range.mpr (by omega))) (le_max_right _ _)
    have hW1 : ∀ (j : ℕ), j < Theta1.depth →
        ∀ (e1 : Theta.dim (j + 1) = Theta1.dim (j + 1)) (e2 : Theta.dim j = Theta1.dim j)
          (i : Fin (Theta.dim (j + 1))) (q : Fin (Theta.dim j)),
        Theta.weight j i q = Theta1.weight j (Fin.cast e1 i) (Fin.cast e2 q) := by
      intro j hj e1 e2 i q
      show PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.weight j i q = Theta1.weight j (Fin.cast e1 i) (Fin.cast e2 q)
      dsimp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.weight]
      first | rw [dif_pos hj] | rw [if_pos hj]
      rfl
    have hB1 : ∀ (j : ℕ), j < Theta1.depth →
        ∀ (e1 : Theta.dim (j + 1) = Theta1.dim (j + 1)) (i : Fin (Theta.dim (j + 1))),
        Theta.bias j i = Theta1.bias j (Fin.cast e1 i) := by
      intro j hj e1 i
      show bias j i = Theta1.bias j (Fin.cast e1 i)
      dsimp only [bias]
      first | rw [dif_pos hj] | rw [if_pos hj]
    have hW2 : ∀ (j : ℕ), Theta1.depth < j →
        ∀ (e1 : Theta.dim (j + 1) = Theta2.dim (j - Theta1.depth + 1))
          (e2 : Theta.dim j = Theta2.dim (j - Theta1.depth))
          (i : Fin (Theta.dim (j + 1))) (q : Fin (Theta.dim j)),
        Theta.weight j i q = Theta2.weight (j - Theta1.depth) (Fin.cast e1 i) (Fin.cast e2 q) := by
      intro j hj e1 e2 i q
      show PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.weight j i q = Theta2.weight (j - Theta1.depth) (Fin.cast e1 i) (Fin.cast e2 q)
      dsimp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.weight]
      first | rw [dif_neg (by omega : ¬ (j < Theta1.depth))] | rw [if_neg (by omega : ¬ (j < Theta1.depth))]
      first | rw [dif_neg (by omega : ¬ (j = Theta1.depth))] | rw [if_neg (by omega : ¬ (j = Theta1.depth))]
      rfl
    have hB2 : ∀ (j : ℕ), Theta1.depth < j →
        ∀ (e1 : Theta.dim (j + 1) = Theta2.dim (j - Theta1.depth + 1))
          (i : Fin (Theta.dim (j + 1))),
        Theta.bias j i = Theta2.bias (j - Theta1.depth) (Fin.cast e1 i) := by
      intro j hj e1 i
      show bias j i = Theta2.bias (j - Theta1.depth) (Fin.cast e1 i)
      dsimp only [bias]
      first | rw [dif_neg (by omega : ¬ (j < Theta1.depth))] | rw [if_neg (by omega : ¬ (j < Theta1.depth))]
      first | rw [dif_neg (by omega : ¬ (j = Theta1.depth))] | rw [if_neg (by omega : ¬ (j = Theta1.depth))]
    have hWf : ∀ (e1 : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
        (e2 : Theta.dim Theta1.depth = Theta1.dim Theta1.depth)
        (i : Fin (Theta.dim (Theta1.depth + 1))) (q : Fin (Theta.dim Theta1.depth)),
        Theta.weight Theta1.depth i q = ∑ p : Fin (Theta2.dim 0),
          Theta2.weight 0 (Fin.cast e1 i) p *
            Theta1.weight Theta1.depth (Fin.cast h12.symm p) (Fin.cast e2 q) := by
      intro e1 e2 i q
      show PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.weight Theta1.depth i q = ∑ p : Fin (Theta2.dim 0),
          Theta2.weight 0 (Fin.cast e1 i) p *
            Theta1.weight Theta1.depth (Fin.cast h12.symm p) (Fin.cast e2 q)
      dsimp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.weight]
      first | rw [dif_neg (by omega : ¬ (Theta1.depth < Theta1.depth))] |
        rw [if_neg (by omega : ¬ (Theta1.depth < Theta1.depth))]
      first | rw [dif_pos (rfl : Theta1.depth = Theta1.depth)] | rw [if_pos (rfl : Theta1.depth = Theta1.depth)]
      rfl
    have hBf : ∀ (e1 : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
        (i : Fin (Theta.dim (Theta1.depth + 1))),
        Theta.bias Theta1.depth i = (∑ p : Fin (Theta2.dim 0),
            Theta2.weight 0 (Fin.cast e1 i) p * Theta1.bias Theta1.depth (Fin.cast h12.symm p)) +
          Theta2.bias 0 (Fin.cast e1 i) := by
      intro e1 i
      show bias Theta1.depth i = (∑ p : Fin (Theta2.dim 0),
            Theta2.weight 0 (Fin.cast e1 i) p * Theta1.bias Theta1.depth (Fin.cast h12.symm p)) +
          Theta2.bias 0 (Fin.cast e1 i)
      dsimp only [bias]
      first | rw [dif_neg (by omega : ¬ (Theta1.depth < Theta1.depth))] |
        rw [if_neg (by omega : ¬ (Theta1.depth < Theta1.depth))]
      first | rw [dif_pos (rfl : Theta1.depth = Theta1.depth)] | rw [if_pos (rfl : Theta1.depth = Theta1.depth)]
    refine ⟨Theta, hdepth, hin, hmid, hout, hdim1, hdim2, hwidth, ?_, ?_⟩
    · exact native_cross_statopia_math_node_1533997102_41e09a54 Theta1 Theta2 h12 Theta hdepth hdim1 hdim2
        hW1 hB1 hWf hBf hW2 hB2
    · intro x i
      exact native_cross_statopia_math_node_2512882933_50a21a56 Theta1 Theta2 h12 Theta hdepth hdim1 hdim2
        hW1 hB1 hWf hBf hW2 hB2 hin hout x i
  exact ⟨native_cross_statopia_math_node_354878758_b06edb5d,native_cross_statopia_math_node_2498682842_6ea51a52,native_cross_statopia_math_node_3207542314_84500998,native_cross_statopia_math_node_4017677425_b5a12e6c,native_cross_statopia_math_node_3991659383_9639b946,native_cross_statopia_math_node_1533997102_41e09a54,native_cross_statopia_math_node_2512882933_50a21a56,native_cross_statopia_math_node_3599193743_cde832a2⟩
  /- @proof-region region.target-node.session.a9a7c7117228d3fa end -/

end

end Statlib.Imported

