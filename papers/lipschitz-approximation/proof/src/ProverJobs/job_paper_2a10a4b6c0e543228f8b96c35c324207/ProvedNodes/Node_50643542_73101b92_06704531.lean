import Statlib.HighDim.MatrixAnalysis.WedinSinTheta
import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_356025863_691a2716_90982930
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
theorem statopia_math_node_50643542_73101b92 : ((∀ (Theta1 Theta2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (h12 : Theta1.dim (Theta1.depth + 1) = Theta2.dim 0),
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
                Theta1.eval x (Fin.cast h12.symm q)) i)) ∧
      (∀ (m W : ℕ) (hW : m ≤ W) (Theta0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
          (h0 : Theta0.dim 0 = m) (hout0 : Theta0.dim (Theta0.depth + 1) = m)
          (hw0 : ∀ j : ℕ, j ≤ Theta0.depth + 1 → Theta0.dim j ≤ W)
          (e : Fin W ≃ Fin m ⊕ Fin (W - m)),
        ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Theta.depth = Theta0.depth)
          (hin : Theta.dim 0 = W)
          (hout : Theta.dim (Theta.depth + 1) = W),
          (∀ j : ℕ, j ≤ Theta0.depth + 1 → Theta.dim j = Theta0.dim j + (W - m)) ∧
          (∀ j : ℕ,
            Theta.dim j ≤ W + ((Finset.range (Theta0.depth + 2)).sup Theta0.dim - m)) ∧
          (∀ j : ℕ, j ≤ Theta0.depth →
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta j ≤ max (1 : ℝ) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta0 j)) ∧
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ max (1 : ℝ) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta0) ∧
          (∀ (x : Fin W → ℝ), (∀ t : Fin (W - m), 0 ≤ x (e.symm (Sum.inr t))) →
            ∀ i : Fin W,
              Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
                  (Fin.cast hout.symm i) =
                (match e i with
                  | Sum.inl a =>
                    Theta0.eval
                      (fun i' : Fin (Theta0.dim 0) => x (e.symm (Sum.inl (Fin.cast h0 i'))))
                      (Fin.cast hout0.symm a)
                  | Sum.inr t => x (e.symm (Sum.inr t)))))) ∧
(∀ (p q : ℕ) (M : Matrix (Fin p) (Fin q) ℝ)
    (h01 : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hrow : ∀ i, ∀ j j', M i j ≠ 0 → M i j' ≠ 0 → j = j')
    (hcol : ∀ j, ∀ i i', M i j ≠ 0 → M i' j ≠ 0 → i = i')
    (I : Finset (Fin p)) (J : Finset (Fin q)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm M I J ≤ 1) ∧
(∀ (n : ℕ) (B : ℝ) (α β : Fin n → ℝ)
    (hB : 0 ≤ B) (hαβ : ∀ k, α k < β k),
    ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = n + 1)
      (h1 : Θ.dim 1 = 2 * n + 1) (h2 : Θ.dim 2 = n + 2) (h3 : Θ.dim 3 = n + 1)
      (hout : Θ.dim (Θ.depth + 1) = n + 1),
      (∀ j, j ≤ 3 → Θ.dim j ≤ 2 * n + 3) ∧
        ∀ (H : ℝ) (z : Fin n → ℝ), 0 ≤ H → (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
          (fun i : Fin (n + 1) =>
              Θ.eval
                (fun j : Fin (Θ.dim 0) =>
                  @Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z (Fin.cast h0 j))
                (Fin.cast hout.symm i)) =
            @Fin.cons n (fun _ : Fin (n + 1) => ℝ)
              (min H (∑ k : Fin n, (B / (β k - α k)) * max (β k - z k) 0)) z) ∧
(∀ (n : ℕ) (c t h : ℝ) (M α β : Fin n → ℝ)
    (hc : 0 ≤ c) (hh : 0 < h) (hαβ : ∀ k, α k < β k) (hM : ∀ k, 0 ≤ M k),
    ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = n + 2) (h1 : Θ.dim 1 = 2 * n + 4)
      (h2 : Θ.dim 2 = n + 3) (h3 : Θ.dim 3 = n + 2) (hout : Θ.dim (Θ.depth + 1) = n + 2),
      (∀ j, j ≤ 3 → Θ.dim j ≤ 2 * n + 4) ∧
        ∀ (H y : ℝ) (z : Fin n → ℝ), 0 ≤ H → (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
          (fun i : Fin (n + 2) =>
              Θ.eval
                (fun j : Fin (Θ.dim 0) =>
                  @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H
                    (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) (Fin.cast h0 j))
                (Fin.cast hout.symm i)) =
            @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ)
              (max H (c * max 0 (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (β k - z k) 0))
              (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z)) ∧
((∀ (c t h : ℝ), 0 ≤ c → 0 < h →
        ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = 2) (h1 : Θ.dim 1 = 5)
          (h2 : Θ.dim 2 = 3) (h3 : Θ.dim 3 = 2) (hout : Θ.dim (Θ.depth + 1) = 2),
          (∀ j, j ≤ 3 → Θ.dim j ≤ 5) ∧
            ∀ (H z : ℝ), 0 ≤ H → z ∈ Set.Icc (0 : ℝ) 1 →
              (fun i : Fin 2 =>
                  Θ.eval (fun j : Fin (Θ.dim 0) => if (j : ℕ) = 0 then H else z)
                    (Fin.cast hout.symm i)) =
                fun i : Fin 2 =>
                  if (i : ℕ) = 0 then max H (c * max 0 (h / 2 - |z - t|)) else z) ∧
      (∀ (n : ℕ) (B : ℝ) (α β : Fin n → ℝ), 0 ≤ B → (∀ k, α k < β k) →
        ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = n + 1) (h1 : Θ.dim 1 = 2 * n + 1)
          (h2 : Θ.dim 2 = n + 2) (h3 : Θ.dim 3 = n + 1) (hout : Θ.dim (Θ.depth + 1) = n + 1),
          (∀ j, j ≤ 3 → Θ.dim j ≤ 2 * n + 3) ∧
            ∀ (H : ℝ) (z : Fin n → ℝ), 0 ≤ H → (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
              (fun i : Fin (n + 1) =>
                  Θ.eval
                    (fun j : Fin (Θ.dim 0) =>
                      @Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z (Fin.cast h0 j))
                    (Fin.cast hout.symm i)) =
                @Fin.cons n (fun _ : Fin (n + 1) => ℝ)
                  (min H (∑ k : Fin n, (B / (β k - α k)) * max (β k - z k) 0)) z) ∧
        (∀ (n : ℕ) (c t h : ℝ) (M α β : Fin n → ℝ), 0 ≤ c → 0 < h → (∀ k, α k < β k) →
          (∀ k, 0 ≤ M k) →
          ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = n + 2) (h1 : Θ.dim 1 = 2 * n + 4)
            (h2 : Θ.dim 2 = n + 3) (h3 : Θ.dim 3 = n + 2) (hout : Θ.dim (Θ.depth + 1) = n + 2),
            (∀ j, j ≤ 3 → Θ.dim j ≤ 2 * n + 4) ∧
              ∀ (H y : ℝ) (z : Fin n → ℝ), 0 ≤ H → (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
                (fun i : Fin (n + 2) =>
                    Θ.eval
                      (fun j : Fin (Θ.dim 0) =>
                        @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H
                          (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) (Fin.cast h0 j))
                      (Fin.cast hout.symm i)) =
                  @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ)
                    (max H
                      (c * max 0 (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (β k - z k) 0))
                    (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z))) ∧
(∀ (m W : ℕ) (hmW : m ≤ W)
    (e : Fin W ≃ Fin m ⊕ Fin (W - m)),
    (∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (_hdepth : Θ.depth = 0) (h0 : Θ.dim 0 = m) (h1 : Θ.dim 1 = W)
        (hout : Θ.dim (Θ.depth + 1) = W),
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤ 1 ∧
          ∀ x : Fin m → ℝ, x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube m →
            (fun j : Fin W =>
                Θ.eval (fun k : Fin (Θ.dim 0) => x (Fin.cast h0 k)) (Fin.cast hout.symm j)) =
              fun j : Fin W => match e j with
                | Sum.inl i => x i
                | Sum.inr _ => 0) ∧
      (∃ (Θ' : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (_hdepth : Θ'.depth = 0) (h0 : Θ'.dim 0 = W) (h1 : Θ'.dim 1 = m)
        (hout : Θ'.dim (Θ'.depth + 1) = m),
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ' ≤ 1 ∧
          ∀ y : Fin W → ℝ, (∀ i : Fin m, 0 ≤ y (e.symm (Sum.inl i))) →
            (fun i : Fin m =>
                Θ'.eval (fun k : Fin (Θ'.dim 0) => y (Fin.cast h0 k)) (Fin.cast hout.symm i)) =
              fun i : Fin m => y (e.symm (Sum.inl i)))) ∧
(∀ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (q : ℕ)
    (M : Matrix (Fin q) (Fin (Θ.dim (Θ.depth + 1))) ℝ) (b : Fin q → ℝ),
    ∃ (Θ' : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hd : Θ'.depth = Θ.depth) (hin : Θ'.dim 0 = Θ.dim 0)
      (hmid : ∀ j : ℕ, 1 ≤ j → j ≤ Θ.depth → Θ'.dim j = Θ.dim j)
      (hout : Θ'.dim (Θ'.depth + 1) = q),
      Θ'.dim (Θ.depth + 1) = q ∧
        (∀ (x : Fin (Θ.dim 0) → ℝ) (i : Fin q),
          Θ'.eval (fun k => x (Fin.cast hin k)) (Fin.cast hout.symm i) =
            (∑ j : Fin (Θ.dim (Θ.depth + 1)), M i j * Θ.eval x j) + b i) ∧
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ' ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm M) ∧
(∀ {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin b) (Fin c) ℝ)
    (I : Finset (Fin a)) (J : Finset (Fin c)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (A * B) I J ≤
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm A I Finset.univ * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm B Finset.univ J) := by
  /- @proof-region region.target-node.session.507a1467ffd20297 begin -/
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
              | Sum.inr t => x (e.symm (Sum.inr t)))) := statopia_math_node_356025863_691a2716.1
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
            Theta1.eval x (Fin.cast h12.symm q)) i) := statopia_math_node_356025863_691a2716.2.2.2.2.2.2.2
  have native_cross_statopia_math_node_4042412331_12f7e441 : (∀ (Theta1 Theta2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (h12 : Theta1.dim (Theta1.depth + 1) = Theta2.dim 0),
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
                Theta1.eval x (Fin.cast h12.symm q)) i)) ∧
      (∀ (m W : ℕ) (hW : m ≤ W) (Theta0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
          (h0 : Theta0.dim 0 = m) (hout0 : Theta0.dim (Theta0.depth + 1) = m)
          (hw0 : ∀ j : ℕ, j ≤ Theta0.depth + 1 → Theta0.dim j ≤ W)
          (e : Fin W ≃ Fin m ⊕ Fin (W - m)),
        ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Theta.depth = Theta0.depth)
          (hin : Theta.dim 0 = W)
          (hout : Theta.dim (Theta.depth + 1) = W),
          (∀ j : ℕ, j ≤ Theta0.depth + 1 → Theta.dim j = Theta0.dim j + (W - m)) ∧
          (∀ j : ℕ,
            Theta.dim j ≤ W + ((Finset.range (Theta0.depth + 2)).sup Theta0.dim - m)) ∧
          (∀ j : ℕ, j ≤ Theta0.depth →
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta j ≤ max (1 : ℝ) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta0 j)) ∧
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ max (1 : ℝ) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta0) ∧
          (∀ (x : Fin W → ℝ), (∀ t : Fin (W - m), 0 ≤ x (e.symm (Sum.inr t))) →
            ∀ i : Fin W,
              Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
                  (Fin.cast hout.symm i) =
                (match e i with
                  | Sum.inl a =>
                    Theta0.eval
                      (fun i' : Fin (Theta0.dim 0) => x (e.symm (Sum.inl (Fin.cast h0 i'))))
                      (Fin.cast hout0.symm a)
                  | Sum.inr t => x (e.symm (Sum.inr t))))) := by
    constructor
    · exact native_cross_statopia_math_node_3599193743_cde832a2
    · exact native_cross_statopia_math_node_354878758_b06edb5d
  have native_cross_statopia_math_node_154337137_0d6ae6e6 : ∀ (p q : ℕ) (M : Matrix (Fin p) (Fin q) ℝ)
    (h01 : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hrow : ∀ i, ∀ j j', M i j ≠ 0 → M i j' ≠ 0 → j = j')
    (hcol : ∀ j, ∀ i i', M i j ≠ 0 → M i' j ≠ 0 → i = i')
    (I : Finset (Fin p)) (J : Finset (Fin q)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm M I J ≤ 1 := by
    intro p q M h01 hrow hcol I J
    rw [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm]
    split_ifs with h
    · unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm
      apply ContinuousLinearMap.opNorm_le_bound (M := 1)
      · norm_num
      · intro v
        rw [LinearMap.coe_toContinuousLinearMap', EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
          Matrix.ofLp_toEuclideanLin_apply, one_mul]
        apply Real.sqrt_le_sqrt
        have hns : ∀ r : ℝ, ‖r‖ ^ 2 = r ^ 2 := fun r => by rw [Real.norm_eq_abs, sq_abs]
        have hprod : ∀ (i : ↥I) (a b : ↥J), a ≠ b → M ↑i ↑a * M ↑i ↑b = 0 := by
          intro i a b hab
          by_cases ha : M ↑i ↑a = 0
          · rw [ha, zero_mul]
          · by_cases hb : M ↑i ↑b = 0
            · rw [hb, mul_zero]
            · exact absurd (Subtype.ext (hrow ↑i ↑a ↑b ha hb)) hab
        have hmv : ∀ i : ↥I,
            (Matrix.mulVec (fun (i : ↥I) (j : ↥J) => M ↑i ↑j) v.ofLp) i
              = ∑ j : ↥J, M ↑i ↑j * v.ofLp j := fun i => rfl
        have cross_term : ∀ (f : ↥J → ℝ), (∀ a b, a ≠ b → f a * f b = 0) →
            (∑ j : ↥J, f j) ^ 2 = ∑ j : ↥J, (f j) ^ 2 := by
          intro f hf
          calc (∑ j : ↥J, f j) ^ 2 = ∑ j : ↥J, ∑ k : ↥J, f j * f k := by
                rw [pow_two, Finset.sum_mul_sum]
            _ = ∑ j : ↥J, f j * f j := by
                apply Finset.sum_congr rfl
                intro j _
                exact Finset.sum_eq_single j (fun k _ hkj => hf j k (Ne.symm hkj))
                  (fun hj => absurd (Finset.mem_univ j) hj)
            _ = ∑ j : ↥J, (f j) ^ 2 := by
                apply Finset.sum_congr rfl
                intro j _; rw [pow_two]
        have hrow_sq : ∀ i : ↥I,
            (∑ j : ↥J, M ↑i ↑j * v.ofLp j) ^ 2 = ∑ j : ↥J, M ↑i ↑j * (v.ofLp j) ^ 2 := by
          intro i
          have hAB : ∀ a b : ↥J, a ≠ b →
              (M ↑i ↑a * v.ofLp a) * (M ↑i ↑b * v.ofLp b) = 0 := by
            intro a b hab
            have hz := hprod i a b hab
            calc (M ↑i ↑a * v.ofLp a) * (M ↑i ↑b * v.ofLp b)
                = (M ↑i ↑a * M ↑i ↑b) * (v.ofLp a * v.ofLp b) := by ring
              _ = 0 := by rw [hz, zero_mul]
          calc (∑ j : ↥J, M ↑i ↑j * v.ofLp j) ^ 2 = ∑ j : ↥J, (M ↑i ↑j * v.ofLp j) ^ 2 :=
                cross_term _ hAB
            _ = ∑ j : ↥J, M ↑i ↑j * (v.ofLp j) ^ 2 := by
                apply Finset.sum_congr rfl
                intro j _
                rcases h01 ↑i ↑j with h | h <;> rw [h] <;> ring
        have hcolsum : ∀ j : ↥J, ∑ i : ↥I, M ↑i ↑j ≤ 1 := by
          intro j
          have hstep : ∑ i : ↥I, M ↑i ↑j
              = ∑ i : ↥I, (if M ↑i ↑j ≠ 0 then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl
            intro i _
            by_cases h : M ↑i ↑j = 0
            · simp [h]
            · rcases h01 ↑i ↑j with h0 | h1
              · exact absurd h0 h
              · simp [h, h1]
          rw [hstep, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hc : (Finset.univ.filter (fun i : ↥I => M ↑i ↑j ≠ 0)).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro a ha b hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            exact Subtype.ext (hcol ↑j ↑a ↑b ha hb)
          exact_mod_cast hc
        have hmain : ∑ i : ↥I, (∑ j : ↥J, M ↑i ↑j * v.ofLp j) ^ 2
            = ∑ j : ↥J, (∑ i : ↥I, M ↑i ↑j) * (v.ofLp j) ^ 2 := by
          calc ∑ i : ↥I, (∑ j : ↥J, M ↑i ↑j * v.ofLp j) ^ 2
              = ∑ i : ↥I, ∑ j : ↥J, M ↑i ↑j * (v.ofLp j) ^ 2 := by
                apply Finset.sum_congr rfl
                intro i _; exact hrow_sq i
            _ = ∑ j : ↥J, ∑ i : ↥I, M ↑i ↑j * (v.ofLp j) ^ 2 := Finset.sum_comm
            _ = ∑ j : ↥J, (∑ i : ↥I, M ↑i ↑j) * (v.ofLp j) ^ 2 := by
                apply Finset.sum_congr rfl
                intro j _; rw [Finset.sum_mul]
        simp only [hns, hmv]
        rw [hmain]
        apply Finset.sum_le_sum
        intro j _
        calc (∑ i : ↥I, M ↑i ↑j) * (v.ofLp j) ^ 2 ≤ 1 * (v.ofLp j) ^ 2 :=
              mul_le_mul_of_nonneg_right (hcolsum j) (sq_nonneg _)
          _ = (v.ofLp j) ^ 2 := one_mul _
    · norm_num
  have native_cross_statopia_math_node_2336719844_605fa483 : ∀ (n : ℕ) (B : ℝ) (α β : Fin n → ℝ)
    (hB : 0 ≤ B) (hαβ : ∀ k, α k < β k),
    ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = n + 1)
      (h1 : Θ.dim 1 = 2 * n + 1) (h2 : Θ.dim 2 = n + 2) (h3 : Θ.dim 3 = n + 1)
      (hout : Θ.dim (Θ.depth + 1) = n + 1),
      (∀ j, j ≤ 3 → Θ.dim j ≤ 2 * n + 3) ∧
        ∀ (H : ℝ) (z : Fin n → ℝ), 0 ≤ H → (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
          (fun i : Fin (n + 1) =>
              Θ.eval
                (fun j : Fin (Θ.dim 0) =>
                  @Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z (Fin.cast h0 j))
                (Fin.cast hout.symm i)) =
            @Fin.cons n (fun _ : Fin (n + 1) => ℝ)
              (min H (∑ k : Fin n, (B / (β k - α k)) * max (β k - z k) 0)) z := by
    intro n B α β hB hαβ
    let D : ℕ → ℕ := fun j => match j with
      | 0 => n + 1
      | 1 => (n + 1) + n
      | 2 => (n + 1) + 1
      | _ => n + 1
    let rowL : Fin (n + 1) → Fin (n + 1) → ℝ :=
      Fin.cases (fun q => if q = 0 then (1 : ℝ) else 0)
        (fun k => fun q => if q = k.succ then (-1 : ℝ) else 0)
    let rowR : Fin n → Fin (n + 1) → ℝ :=
      fun b => fun q => if q = b.succ then (1 : ℝ) else 0
    let W0 : Matrix (Fin ((n + 1) + n)) (Fin (n + 1)) ℝ := Matrix.of (Fin.append rowL rowR)
    let b0 : Fin ((n + 1) + n) → ℝ :=
      Fin.append (Fin.cases (0 : ℝ) (fun k => β k)) (fun _ => (0 : ℝ))
    let rH1 : Fin ((n + 1) + n) → ℝ :=
      Fin.append (fun (a : Fin (n + 1)) => if a = 0 then (1 : ℝ) else 0) (fun _ => (0 : ℝ))
    let rR1 : Fin ((n + 1) + n) → ℝ :=
      Fin.append (Fin.cases (1 : ℝ) (fun k => -(B / (β k - α k)))) (fun _ => (0 : ℝ))
    let rZ1 : Fin n → Fin ((n + 1) + n) → ℝ :=
      fun (k : Fin n) => Fin.append (fun _ => (0 : ℝ)) (fun (b : Fin n) => if b = k then (1 : ℝ) else 0)
    let rest1 : Fin (n + 1) → Fin ((n + 1) + n) → ℝ := fun a' => Fin.cases rR1 rZ1 a'
    let W1 : Matrix (Fin ((n + 1) + 1)) (Fin ((n + 1) + n)) ℝ :=
      Matrix.of (Fin.cases rH1 rest1)
    let rH2 : Fin ((n + 1) + 1) → ℝ :=
      Fin.cases (1 : ℝ) (fun (q' : Fin (n + 1)) => Fin.cases (-1 : ℝ) (fun _ => (0 : ℝ)) q')
    let rZ2 : Fin n → Fin ((n + 1) + 1) → ℝ :=
      fun (k : Fin n) => Fin.cases (0 : ℝ) (fun (q' : Fin (n + 1)) => Fin.cases (0 : ℝ) (fun (j : Fin n) => if j = k then (1 : ℝ) else 0) q')
    let W2 : Matrix (Fin (n + 1)) (Fin ((n + 1) + 1)) ℝ :=
      Matrix.of (Fin.cases rH2 rZ2)
    let Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN :=
      { depth := 2
        dim := D
        weight := fun j => match j with
          | 0 => W0
          | 1 => W1
          | 2 => W2
          | _ => 0
        bias := fun j => match j with
          | 0 => b0
          | 1 => 0
          | 2 => 0
          | _ => 0 }
    refine ⟨Θ, rfl, rfl, ?_, ?_, rfl, rfl, ?_⟩
    · show (n + 1) + n = 2 * n + 1
      omega
    · show (n + 1) + 1 = n + 2
      omega
    · refine ⟨?_, ?_⟩
      · intro j hj
        interval_cases j
        · show n + 1 ≤ 2 * n + 3; omega
        · show (n + 1) + n ≤ 2 * n + 3; omega
        · show (n + 1) + 1 ≤ 2 * n + 3; omega
        · show n + 1 ≤ 2 * n + 3; omega
      · intro H z hH hz
        have hsum_ite : ∀ (m : ℕ) (f : Fin m → ℝ) (a : Fin m) (c : ℝ),
            (∑ q : Fin m, (if q = a then c else 0) * f q) = c * f a := by
          intro m f a c
          have key : (∑ q : Fin m, (if q = a then c else 0) * f q)
              = (if a = a then c else 0) * f a := by
            apply Finset.sum_eq_single a
            · intro b _ hb; simp [hb]
            · intro h; exact absurd (Finset.mem_univ a) h
          simpa using key
        have hsum_cases : ∀ (m : ℕ) (A : ℝ) (B : Fin m → ℝ) (f : Fin (m+1) → ℝ),
            (∑ i : Fin (m+1), (Fin.cases A B i) * f i)
              = A * f 0 + ∑ k : Fin m, B k * f k.succ := by
          intro m A B f
          rw [Fin.sum_univ_succ]
          simp only [Fin.cases_zero, Fin.cases_succ]
        have key : ∀ (h0' : Θ.dim 0 = n + 1) (hout' : Θ.dim (Θ.depth + 1) = n + 1),
            (fun i : Fin (n + 1) =>
                Θ.eval
                  (fun j : Fin (Θ.dim 0) => @Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z (Fin.cast h0' j))
                  (Fin.cast hout'.symm i)) =
              @Fin.cons n (fun _ : Fin (n + 1) => ℝ)
                (min H (∑ k : Fin n, (B / (β k - α k)) * max (β k - z k) 0)) z := by
          intro h0' hout'
          have hin : (fun j : Fin (Θ.dim 0) => @Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z (Fin.cast h0' j))
              = @Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z := by
            funext j
            exact congrArg (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z) (Fin.ext rfl)
          have hi : ∀ i : Fin (n + 1), (Fin.cast hout'.symm i : Fin (n + 1)) = i := fun i => Fin.ext rfl
          rw [hin]
          simp only [hi]
          show Θ.eval (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z) =
              @Fin.cons n (fun _ : Fin (n + 1) => ℝ) (min H (∑ k : Fin n, (B / (β k - α k)) * max (β k - z k) 0)) z
          have h1_0 : Θ.evalAux 1 (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z) (Fin.castAdd n (0 : Fin (n + 1))) = H := by
            show max ((∑ q : Fin (n + 1), W0 (Fin.castAdd n (0 : Fin (n + 1))) q * (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z) q) + b0 (Fin.castAdd n (0 : Fin (n + 1)))) 0 = H
            have hb0 : b0 (Fin.castAdd n (0 : Fin (n + 1))) = 0 := by
              show (Fin.append (Fin.cases (0 : ℝ) (fun k => β k)) (fun _ : Fin n => (0 : ℝ))) (Fin.castAdd n (0 : Fin (n + 1))) = 0
              rw [Fin.append_left]
              exact Fin.cases_zero
            have hs : (∑ q : Fin (n + 1), W0 (Fin.castAdd n (0 : Fin (n + 1))) q * (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z) q) = H := by
              have e1 : (∑ q : Fin (n + 1), W0 (Fin.castAdd n (0 : Fin (n + 1))) q * (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z) q)
                  = (∑ q : Fin (n + 1), (if q = 0 then (1 : ℝ) else 0) * (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z) q) := by
                apply Finset.sum_congr rfl
                intro q _
                have hrow : W0 (Fin.castAdd n (0 : Fin (n + 1))) q = (if q = 0 then (1 : ℝ) else 0) := by
                  show (Fin.append rowL rowR) (Fin.castAdd n (0 : Fin (n + 1))) q = (if q = 0 then (1 : ℝ) else 0)
                  rw [Fin.append_left]
                  show rowL 0 q = (if q = 0 then (1 : ℝ) else 0)
                  rw [show rowL 0 = (fun q => if q = 0 then (1 : ℝ) else 0) from Fin.cases_zero]
                rw [hrow]
              rw [e1, hsum_ite (m := n + 1) (f := fun q => (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z) q) (a := (0 : Fin (n + 1))) (c := 1)]
              simp [Fin.cons_zero]
            rw [hs, hb0, add_zero]
            exact max_eq_left hH
          have h1_u : ∀ k : Fin n, Θ.evalAux 1 (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z) (Fin.castAdd n k.succ) = max (β k - z k) 0 := by
            intro k
            show max ((∑ q : Fin (n + 1), W0 (Fin.castAdd n k.succ) q * (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z) q) + b0 (Fin.castAdd n k.succ)) 0 = max (β k - z k) 0
            have hb0 : b0 (Fin.castAdd n k.succ) = β k := by
              show (Fin.append (Fin.cases (0 : ℝ) (fun k => β k)) (fun _ : Fin n => (0 : ℝ))) (Fin.castAdd n k.succ) = β k
              rw [Fin.append_left]
              exact Fin.cases_succ k
            have hs : (∑ q : Fin (n + 1), W0 (Fin.castAdd n k.succ) q * (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z) q) = - z k := by
              have e1 : (∑ q : Fin (n + 1), W0 (Fin.castAdd n k.succ) q * (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z) q)
                  = (∑ q : Fin (n + 1), (if q = k.succ then (-1 : ℝ) else 0) * (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z) q) := by
                apply Finset.sum_congr rfl
                intro q _
                have hrow : W0 (Fin.castAdd n k.succ) q = (if q = k.succ then (-1 : ℝ) else 0) := by
                  show (Fin.append rowL rowR) (Fin.castAdd n k.succ) q = (if q = k.succ then (-1 : ℝ) else 0)
                  rw [Fin.append_left]
                  show rowL k.succ q = (if q = k.succ then (-1 : ℝ) else 0)
                  rw [show rowL k.succ = (fun q => if q = k.succ then (-1 : ℝ) else 0) from Fin.cases_succ k]
                rw [hrow]
              rw [e1, hsum_ite (m := n + 1) (f := fun q => (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z) q) (a := k.succ) (c := -1)]
              simp [Fin.cons_succ]
            rw [hs, hb0]
            rw [show -z k + β k = β k - z k from by ring]
          have h1_z : ∀ k : Fin n, Θ.evalAux 1 (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z) (Fin.natAdd (n + 1) k) = z k := by
            intro k
            show max ((∑ q : Fin (n + 1), W0 (Fin.natAdd (n + 1) k) q * (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z) q) + b0 (Fin.natAdd (n + 1) k)) 0 = z k
            have hb0 : b0 (Fin.natAdd (n + 1) k) = 0 := by
              show (Fin.append (Fin.cases (0 : ℝ) (fun k => β k)) (fun _ : Fin n => (0 : ℝ))) (Fin.natAdd (n + 1) k) = 0
              rw [Fin.append_right]
            have hs : (∑ q : Fin (n + 1), W0 (Fin.natAdd (n + 1) k) q * (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z) q) = z k := by
              have e1 : (∑ q : Fin (n + 1), W0 (Fin.natAdd (n + 1) k) q * (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z) q)
                  = (∑ q : Fin (n + 1), (if q = k.succ then (1 : ℝ) else 0) * (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z) q) := by
                apply Finset.sum_congr rfl
                intro q _
                have hrow : W0 (Fin.natAdd (n + 1) k) q = (if q = k.succ then (1 : ℝ) else 0) := by
                  show (Fin.append rowL rowR) (Fin.natAdd (n + 1) k) q = (if q = k.succ then (1 : ℝ) else 0)
                  rw [Fin.append_right]
                rw [hrow]
              rw [e1, hsum_ite (m := n + 1) (f := fun q => (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z) q) (a := k.succ) (c := 1)]
              simp [Fin.cons_succ]
            rw [hs, hb0, add_zero]
            exact max_eq_left (hz k).1
          let v : Fin (n + 1) → ℝ := @Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z
          let y1 : Fin ((n + 1) + n) → ℝ := Θ.evalAux 1 v
          let y2 : Fin ((n + 1) + 1) → ℝ := Θ.evalAux 2 v
          set S : ℝ := (∑ k : Fin n, (B / (β k - α k)) * max (β k - z k) 0) with hS
          have hv0 : y1 (Fin.castAdd n (0 : Fin (n + 1))) = H := h1_0
          have hvu : ∀ k : Fin n, y1 (Fin.castAdd n k.succ) = max (β k - z k) 0 := fun k => h1_u k
          have hvz : ∀ k : Fin n, y1 (Fin.natAdd (n + 1) k) = z k := fun k => h1_z k
          have L1a : y2 0 = H := by
            show max ((∑ q : Fin ((n + 1) + n), W1 0 q * y1 q) + (0 : ℝ)) 0 = H
            have hW10 : W1 0 = rH1 := by
              show (Fin.cases rH1 rest1 (0 : Fin ((n + 1) + 1))) = rH1
              exact Fin.cases_zero
            have ha1 : (∑ a : Fin (n + 1), W1 0 (Fin.castAdd n a) * y1 (Fin.castAdd n a)) = H := by
              have e1 : (∑ a : Fin (n + 1), W1 0 (Fin.castAdd n a) * y1 (Fin.castAdd n a))
                  = (∑ a : Fin (n + 1), (if a = 0 then (1 : ℝ) else 0) * y1 (Fin.castAdd n a)) := by
                apply Finset.sum_congr rfl
                intro a _
                have hrow : W1 0 (Fin.castAdd n a) = (if a = 0 then (1 : ℝ) else 0) := by
                  rw [hW10]
                  show rH1 (Fin.castAdd n a) = (if a = 0 then (1 : ℝ) else 0)
                  show (Fin.append (fun a : Fin (n + 1) => if a = 0 then (1 : ℝ) else 0) (fun _ => (0 : ℝ))) (Fin.castAdd n a) = (if a = 0 then (1 : ℝ) else 0)
                  rw [Fin.append_left]
                rw [hrow]
              rw [e1, hsum_ite (m := n + 1) (f := fun a => y1 (Fin.castAdd n a)) (a := (0 : Fin (n + 1))) (c := 1)]
              simp only [one_mul]
              exact hv0
            have hb1 : (∑ b : Fin n, W1 0 (Fin.natAdd (n + 1) b) * y1 (Fin.natAdd (n + 1) b)) = 0 := by
              apply Finset.sum_eq_zero
              intro b _
              rw [hW10]
              have hz0 : rH1 (Fin.natAdd (n + 1) b) = 0 := by
                show (Fin.append (fun a : Fin (n + 1) => if a = 0 then (1 : ℝ) else 0) (fun _ => (0 : ℝ))) (Fin.natAdd (n + 1) b) = 0
                rw [Fin.append_right]
              rw [hz0]
              simp
            rw [Fin.sum_univ_add, ha1, hb1]
            simp only [add_zero]
            exact max_eq_left hH
          have L1r : y2 ((0 : Fin (n + 1)).succ) = max (H - S) 0 := by
            show max ((∑ q : Fin ((n + 1) + n), W1 ((0 : Fin (n + 1)).succ) q * y1 q) + (0 : ℝ)) 0 = max (H - S) 0
            have hW1r : W1 ((0 : Fin (n + 1)).succ) = rR1 := by
              show (Fin.cases rH1 rest1 ((0 : Fin (n + 1)).succ)) = rR1
              rw [Fin.cases_succ]
              show (Fin.cases rR1 rZ1 (0 : Fin (n + 1))) = rR1
              exact Fin.cases_zero
            have hb1 : (∑ b : Fin n, W1 ((0 : Fin (n + 1)).succ) (Fin.natAdd (n + 1) b) * y1 (Fin.natAdd (n + 1) b)) = 0 := by
              apply Finset.sum_eq_zero
              intro b _
              rw [hW1r]
              have hz0 : rR1 (Fin.natAdd (n + 1) b) = 0 := by
                show (Fin.append (Fin.cases (1 : ℝ) (fun k => -(B / (β k - α k)))) (fun _ => (0 : ℝ))) (Fin.natAdd (n + 1) b) = 0
                rw [Fin.append_right]
              rw [hz0]
              simp
            have ha1 : (∑ a : Fin (n + 1), W1 ((0 : Fin (n + 1)).succ) (Fin.castAdd n a) * y1 (Fin.castAdd n a)) = H - S := by
              have e1 : (∑ a : Fin (n + 1), W1 ((0 : Fin (n + 1)).succ) (Fin.castAdd n a) * y1 (Fin.castAdd n a))
                  = (∑ a : Fin (n + 1), (Fin.cases (1 : ℝ) (fun k => -(B / (β k - α k))) a) * y1 (Fin.castAdd n a)) := by
                apply Finset.sum_congr rfl
                intro a _
                have hrow : W1 ((0 : Fin (n + 1)).succ) (Fin.castAdd n a) = (Fin.cases (1 : ℝ) (fun k => -(B / (β k - α k))) a) := by
                  rw [hW1r]
                  show rR1 (Fin.castAdd n a) = (Fin.cases (1 : ℝ) (fun k => -(B / (β k - α k))) a)
                  show (Fin.append (Fin.cases (1 : ℝ) (fun k => -(B / (β k - α k)))) (fun _ => (0 : ℝ))) (Fin.castAdd n a) = (Fin.cases (1 : ℝ) (fun k => -(B / (β k - α k))) a)
                  rw [Fin.append_left]
                rw [hrow]
              rw [e1, hsum_cases n (1 : ℝ) (fun k => -(B / (β k - α k))) (fun a => y1 (Fin.castAdd n a))]
              simp only [one_mul]
              have e2 : (∑ k : Fin n, (-(B / (β k - α k))) * y1 (Fin.castAdd n k.succ)) = -S := by
                have e3 : (∑ k : Fin n, (-(B / (β k - α k))) * y1 (Fin.castAdd n k.succ))
                    = -(∑ k : Fin n, (B / (β k - α k)) * max (β k - z k) 0) := by
                  rw [← Finset.sum_neg_distrib]
                  apply Finset.sum_congr rfl
                  intro k _
                  rw [hvu k]
                  ring
                rw [e3, ← hS]
              rw [hv0, e2]
              ring
            rw [Fin.sum_univ_add, ha1, hb1]
            simp only [add_zero]
          have L1z : ∀ k : Fin n, y2 ((k.succ).succ) = z k := by
            intro k
            show max ((∑ q : Fin ((n + 1) + n), W1 ((k.succ).succ) q * y1 q) + (0 : ℝ)) 0 = z k
            have hW1z : W1 ((k.succ).succ) = rZ1 k := by
              show (Fin.cases rH1 rest1 ((k.succ).succ)) = rZ1 k
              rw [Fin.cases_succ]
              show (Fin.cases rR1 rZ1 (k.succ)) = rZ1 k
              rw [Fin.cases_succ]
            have ha1 : (∑ a : Fin (n + 1), W1 ((k.succ).succ) (Fin.castAdd n a) * y1 (Fin.castAdd n a)) = 0 := by
              apply Finset.sum_eq_zero
              intro a _
              rw [hW1z]
              have hz0 : rZ1 k (Fin.castAdd n a) = 0 := by
                show (Fin.append (fun _ : Fin (n + 1) => (0 : ℝ)) (fun b : Fin n => if b = k then (1 : ℝ) else 0)) (Fin.castAdd n a) = 0
                rw [Fin.append_left]
              rw [hz0]
              simp
            have hb1 : (∑ b : Fin n, W1 ((k.succ).succ) (Fin.natAdd (n + 1) b) * y1 (Fin.natAdd (n + 1) b)) = z k := by
              have e1 : (∑ b : Fin n, W1 ((k.succ).succ) (Fin.natAdd (n + 1) b) * y1 (Fin.natAdd (n + 1) b))
                  = (∑ b : Fin n, (if b = k then (1 : ℝ) else 0) * y1 (Fin.natAdd (n + 1) b)) := by
                apply Finset.sum_congr rfl
                intro b _
                have hrow : W1 ((k.succ).succ) (Fin.natAdd (n + 1) b) = (if b = k then (1 : ℝ) else 0) := by
                  rw [hW1z]
                  show rZ1 k (Fin.natAdd (n + 1) b) = (if b = k then (1 : ℝ) else 0)
                  show (Fin.append (fun _ : Fin (n + 1) => (0 : ℝ)) (fun b : Fin n => if b = k then (1 : ℝ) else 0)) (Fin.natAdd (n + 1) b) = (if b = k then (1 : ℝ) else 0)
                  rw [Fin.append_right]
                rw [hrow]
              rw [e1]
              have e2 : (∑ b : Fin n, (if b = k then (1 : ℝ) else 0) * y1 (Fin.natAdd (n + 1) b))
                  = (∑ b : Fin n, (if b = k then (1 : ℝ) else 0) * z b) := by
                apply Finset.sum_congr rfl
                intro b _
                rw [hvz b]
              rw [e2, hsum_ite (m := n) (f := fun b => z b) (a := k) (c := 1)]
              simp only [one_mul]
            rw [Fin.sum_univ_add, ha1, hb1]
            simp only [zero_add, add_zero]
            exact max_eq_left (hz k).1
          have he0 : Θ.evalAux 3 v 0 = H - max (H - S) 0 := by
            show ((∑ q : Fin ((n + 1) + 1), W2 0 q * y2 q) + (0 : ℝ)) = H - max (H - S) 0
            have hW20 : W2 0 = rH2 := by
              show (Fin.cases rH2 rZ2 (0 : Fin (n + 1))) = rH2
              exact Fin.cases_zero
            have hsum : (∑ q : Fin ((n + 1) + 1), W2 0 q * y2 q) = H - max (H - S) 0 := by
              have e1 : (∑ q : Fin ((n + 1) + 1), W2 0 q * y2 q) = (∑ q : Fin ((n + 1) + 1), rH2 q * y2 q) := by
                apply Finset.sum_congr rfl
                intro q _
                rw [hW20]
              rw [e1]
              simp only [rH2]
              rw [hsum_cases (n + 1) (1 : ℝ) (fun (q' : Fin (n + 1)) => Fin.cases (-1 : ℝ) (fun _ => (0 : ℝ)) q') y2]
              simp only [one_mul]
              have hsum2 : (∑ k : Fin (n + 1), (Fin.cases (-1 : ℝ) (fun _ => (0 : ℝ)) k) * y2 k.succ) = -max (H - S) 0 := by
                rw [hsum_cases n (-1 : ℝ) (fun _ => (0 : ℝ)) (fun k => y2 k.succ)]
                simp only [zero_mul, Finset.sum_const_zero, add_zero, neg_one_mul]
                rw [L1r]
              rw [L1a, hsum2]
              ring
            rw [hsum, add_zero]
          have hes : ∀ k : Fin n, Θ.evalAux 3 v k.succ = z k := by
            intro k
            show ((∑ q : Fin ((n + 1) + 1), W2 k.succ q * y2 q) + (0 : ℝ)) = z k
            have hW2s : W2 k.succ = rZ2 k := by
              show (Fin.cases rH2 rZ2 k.succ) = rZ2 k
              rw [Fin.cases_succ]
            have hsum : (∑ q : Fin ((n + 1) + 1), W2 k.succ q * y2 q) = z k := by
              have e1 : (∑ q : Fin ((n + 1) + 1), W2 k.succ q * y2 q) = (∑ q : Fin ((n + 1) + 1), rZ2 k q * y2 q) := by
                apply Finset.sum_congr rfl
                intro q _
                rw [hW2s]
              rw [e1]
              simp only [rZ2]
              rw [hsum_cases (n + 1) (0 : ℝ) (fun (q' : Fin (n + 1)) => Fin.cases (0 : ℝ) (fun (j : Fin n) => if j = k then (1 : ℝ) else 0) q') y2]
              simp only [zero_mul, zero_add]
              rw [hsum_cases n (0 : ℝ) (fun (j : Fin n) => if j = k then (1 : ℝ) else 0) (fun q' => y2 q'.succ)]
              simp only [zero_mul, zero_add]
              rw [hsum_ite (m := n) (f := fun j => y2 (j.succ).succ) (a := k) (c := 1)]
              simp only [one_mul]
              exact L1z k
            rw [hsum, add_zero]
          have htailv : Fin.tail (Θ.evalAux 3 v) = z := by
            funext k
            show Θ.evalAux 3 v k.succ = z k
            exact hes k
          have heval3 : Θ.evalAux 3 v = @Fin.cons n (fun _ : Fin (n + 1) => ℝ) (H - max (H - S) 0) z := by
            rw [← Fin.cons_self_tail (Θ.evalAux 3 v)]
            rw [he0, htailv]
          have heval : Θ.eval v = @Fin.cons n (fun _ : Fin (n + 1) => ℝ) (min H S) z := by
            show Θ.evalAux 3 v = @Fin.cons n (fun _ : Fin (n + 1) => ℝ) (min H S) z
            rw [heval3]
            rw [show H - max (H - S) 0 = min H S from by
              rcases le_total H S with h | h
              · rw [min_eq_left h, max_eq_right (by linarith), sub_zero]
              · rw [min_eq_right h, max_eq_left (by linarith)]
                ring]
          exact heval
        exact key rfl rfl
  have native_cross_statopia_math_node_720897307_ffe20c39 : ∀ (n : ℕ) (c t h : ℝ) (M α β : Fin n → ℝ)
    (hc : 0 ≤ c) (hh : 0 < h) (hαβ : ∀ k, α k < β k) (hM : ∀ k, 0 ≤ M k),
    ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = n + 2) (h1 : Θ.dim 1 = 2 * n + 4)
      (h2 : Θ.dim 2 = n + 3) (h3 : Θ.dim 3 = n + 2) (hout : Θ.dim (Θ.depth + 1) = n + 2),
      (∀ j, j ≤ 3 → Θ.dim j ≤ 2 * n + 4) ∧
        ∀ (H y : ℝ) (z : Fin n → ℝ), 0 ≤ H → (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
          (fun i : Fin (n + 2) =>
              Θ.eval
                (fun j : Fin (Θ.dim 0) =>
                  @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H
                    (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) (Fin.cast h0 j))
                (Fin.cast hout.symm i)) =
            @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ)
              (max H (c * max 0 (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (β k - z k) 0))
              (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) := by
    intro n c t h M α β hc hh hαβ hM
    classical
    let qH : Fin ((n + 1) + 1) := 0
    let qy : Fin ((n + 1) + 1) := Fin.succ 0
    let qz : Fin n → Fin ((n + 1) + 1) := fun k => Fin.succ (Fin.succ k)
    let W0 : Matrix (Fin ((n + 4) + n)) (Fin ((n + 1) + 1)) ℝ :=
      Fin.append
        (Fin.cons (fun q => if q = qy then (1 : ℝ) else 0)
          (Fin.cons (fun q => if q = qy then (-1 : ℝ) else 0)
            (Fin.cons (fun q => if q = qH then (1 : ℝ) else 0)
              (Fin.cons (fun _ : Fin ((n + 1) + 1) => (0 : ℝ))
                (fun k => fun q => if q = qz k then (-1 : ℝ) else 0)))))
        (fun k => fun q => if q = qz k then (1 : ℝ) else 0)
    let b0 : Fin ((n + 4) + n) → ℝ :=
      Fin.append
        (Fin.cons (-t) (Fin.cons t (Fin.cons (0 : ℝ) (Fin.cons (0 : ℝ) (fun k => β k)))))
        (fun _ : Fin n => (0 : ℝ))
    let κ : ℝ := (2 * c)⁻¹
    let W1p : Matrix (Fin (((n + 1) + 1) + 1)) (Fin ((n + 4) + n)) ℝ :=
      Fin.cons
        (Fin.append (Fin.cons (1 : ℝ) (Fin.cons (0 : ℝ) (Fin.cons (0 : ℝ) (Fin.cons (0 : ℝ) (fun k => κ * M k))))) (fun _ : Fin n => (0 : ℝ)))
        (Fin.cons
          (Fin.append (Fin.cons (0 : ℝ) (Fin.cons (1 : ℝ) (Fin.cons (0 : ℝ) (Fin.cons (0 : ℝ) (fun k => κ * M k))))) (fun _ : Fin n => (0 : ℝ)))
          (Fin.cons
            (Fin.append (Fin.cons c (Fin.cons c (Fin.cons (1 : ℝ) (Fin.cons (0 : ℝ) (fun k => M k))))) (fun _ : Fin n => (0 : ℝ)))
            (fun k => Fin.append (fun _ : Fin (n + 4) => (0 : ℝ)) (fun it => if it = k then (1 : ℝ) else 0))))
    let b1p : Fin (((n + 1) + 1) + 1) → ℝ :=
      Fin.cons (0 : ℝ) (Fin.cons (0 : ℝ) (Fin.cons (-(c * h / 2)) (fun _ : Fin n => (0 : ℝ))))
    let W2p : Matrix (Fin ((n + 1) + 1)) (Fin (((n + 1) + 1) + 1)) ℝ :=
      Fin.cons
        (Fin.cons (-c) (Fin.cons (-c) (Fin.cons (1 : ℝ) (fun _ : Fin n => (0 : ℝ)))))
        (Fin.cons
          (Fin.cons (1 : ℝ) (Fin.cons (-1 : ℝ) (Fin.cons (0 : ℝ) (fun _ : Fin n => (0 : ℝ)))))
          (fun k => Fin.cons (0 : ℝ) (Fin.cons (0 : ℝ) (Fin.cons (0 : ℝ) (fun it => if it = k then (1 : ℝ) else 0)))))
    let b2p : Fin ((n + 1) + 1) → ℝ :=
      Fin.cons (c * h / 2) (Fin.cons t (fun _ : Fin n => (0 : ℝ)))
    let W1z : Matrix (Fin (((n + 1) + 1) + 1)) (Fin ((n + 4) + n)) ℝ :=
      Fin.cons
        (Fin.append (Fin.cons (0 : ℝ) (Fin.cons (0 : ℝ) (Fin.cons (1 : ℝ) (Fin.cons (0 : ℝ) (fun _ : Fin n => (0 : ℝ)))))) (fun _ : Fin n => (0 : ℝ)))
        (Fin.cons
          (Fin.append (Fin.cons (1 : ℝ) (Fin.cons (0 : ℝ) (Fin.cons (0 : ℝ) (Fin.cons (0 : ℝ) (fun _ : Fin n => (0 : ℝ)))))) (fun _ : Fin n => (0 : ℝ)))
          (Fin.cons
            (Fin.append (Fin.cons (0 : ℝ) (Fin.cons (1 : ℝ) (Fin.cons (0 : ℝ) (Fin.cons (0 : ℝ) (fun _ : Fin n => (0 : ℝ)))))) (fun _ : Fin n => (0 : ℝ)))
            (fun k => Fin.append (fun _ : Fin (n + 4) => (0 : ℝ)) (fun it => if it = k then (1 : ℝ) else 0))))
    let b1z : Fin (((n + 1) + 1) + 1) → ℝ :=
      Fin.cons (0 : ℝ) (Fin.cons (0 : ℝ) (Fin.cons (0 : ℝ) (fun _ : Fin n => (0 : ℝ))))
    let W2z : Matrix (Fin ((n + 1) + 1)) (Fin (((n + 1) + 1) + 1)) ℝ :=
      Fin.cons
        (Fin.cons (1 : ℝ) (Fin.cons (0 : ℝ) (Fin.cons (0 : ℝ) (fun _ : Fin n => (0 : ℝ)))))
        (Fin.cons
          (Fin.cons (0 : ℝ) (Fin.cons (1 : ℝ) (Fin.cons (-1 : ℝ) (fun _ : Fin n => (0 : ℝ)))))
          (fun k => Fin.cons (0 : ℝ) (Fin.cons (0 : ℝ) (Fin.cons (0 : ℝ) (fun it => if it = k then (1 : ℝ) else 0)))))
    let b2z : Fin ((n + 1) + 1) → ℝ :=
      Fin.cons (0 : ℝ) (Fin.cons t (fun _ : Fin n => (0 : ℝ)))
    let Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN :=
      { depth := 2
        dim := fun j => match j with
          | 0 => (n + 1) + 1
          | 1 => (n + 4) + n
          | 2 => ((n + 1) + 1) + 1
          | _ => (n + 1) + 1
        weight := fun j => match j with
          | 0 => W0
          | 1 => (if c = 0 then W1z else W1p)
          | 2 => (if c = 0 then W2z else W2p)
          | _ => 0
        bias := fun j => match j with
          | 0 => b0
          | 1 => (if c = 0 then b1z else b1p)
          | 2 => (if c = 0 then b2z else b2p)
          | _ => 0 }
    refine ⟨Θ, rfl, rfl, ?_, rfl, rfl, rfl, ?_⟩
    · show (n + 4) + n = 2 * n + 4
      omega
    · constructor
      · intro j hj
        interval_cases j
        · show (n + 1) + 1 ≤ 2 * n + 4; omega
        · show (n + 4) + n ≤ 2 * n + 4; omega
        · show ((n + 1) + 1) + 1 ≤ 2 * n + 4; omega
        · show (n + 1) + 1 ≤ 2 * n + 4; omega
      · intro H y z hH hz
        change (fun i : Fin (n + 2) => Θ.eval (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) i)
          = @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) (max H (c * max 0 (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (β k - z k) 0)) (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z)
        have hsingle : ∀ {m : ℕ} (g : Fin m → ℝ) (a : Fin m) (co : ℝ),
            (∑ q : Fin m, (if q = a then co else 0) * g q) = co * g a := by
          intro m g a co
          rw [Finset.sum_eq_single a (by intro b _ hb; simp [hb]) (by intro h; exact absurd (Finset.mem_univ a) h)]
          simp
        have hr1 : Θ.evalAux 1 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) (Fin.castAdd n (0 : Fin (n + 4))) = max (y - t) 0 := by
          have hW : W0 (Fin.castAdd n (0 : Fin (n + 4))) = (fun q => if q = qy then (1 : ℝ) else 0) := by
            simp only [W0]; rw [Fin.append_left]; rfl
          have hb : b0 (Fin.castAdd n (0 : Fin (n + 4))) = -t := by
            simp only [b0]; rw [Fin.append_left]; rfl
          show max ((∑ q : Fin ((n + 1) + 1), W0 (Fin.castAdd n (0 : Fin (n + 4))) q * (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) q) + b0 (Fin.castAdd n (0 : Fin (n + 4)))) 0 = max (y - t) 0
          simp only [hW, hb]
          rw [hsingle (Fin.cons H (Fin.cons y z)) (Fin.succ 0) 1]
          simp only [Fin.cons_succ, Fin.cons_zero, one_mul, sub_eq_add_neg]
        have hr2 : Θ.evalAux 1 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) (Fin.castAdd n (Fin.succ (0 : Fin (n + 3)))) = max (t - y) 0 := by
          have hW : W0 (Fin.castAdd n (Fin.succ (0 : Fin (n + 3)))) = (fun q => if q = qy then (-1 : ℝ) else 0) := by
            simp only [W0]; rw [Fin.append_left]; rfl
          have hb : b0 (Fin.castAdd n (Fin.succ (0 : Fin (n + 3)))) = t := by
            simp only [b0]; rw [Fin.append_left]; rfl
          show max ((∑ q : Fin ((n + 1) + 1), W0 (Fin.castAdd n (Fin.succ (0 : Fin (n + 3)))) q * (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) q) + b0 (Fin.castAdd n (Fin.succ (0 : Fin (n + 3))))) 0 = max (t - y) 0
          simp only [hW, hb]
          rw [hsingle (Fin.cons H (Fin.cons y z)) (Fin.succ 0) (-1)]
          simp only [Fin.cons_succ, Fin.cons_zero]
          rw [show (-1 : ℝ) * y + t = t - y by ring]
        have hHv : Θ.evalAux 1 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) (Fin.castAdd n (Fin.succ (Fin.succ (0 : Fin (n + 2))))) = H := by
          have hW : W0 (Fin.castAdd n (Fin.succ (Fin.succ (0 : Fin (n + 2))))) = (fun q => if q = qH then (1 : ℝ) else 0) := by
            simp only [W0]; rw [Fin.append_left]; rfl
          have hb : b0 (Fin.castAdd n (Fin.succ (Fin.succ (0 : Fin (n + 2))))) = 0 := by
            simp only [b0]; rw [Fin.append_left]; rfl
          show max ((∑ q : Fin ((n + 1) + 1), W0 (Fin.castAdd n (Fin.succ (Fin.succ (0 : Fin (n + 2))))) q * (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) q) + b0 (Fin.castAdd n (Fin.succ (Fin.succ (0 : Fin (n + 2)))))) 0 = H
          simp only [hW, hb]
          rw [hsingle (Fin.cons H (Fin.cons y z)) (0 : Fin ((n + 1) + 1)) 1]
          simp only [Fin.cons_zero, one_mul, add_zero]
          exact max_eq_left hH
        have hu : ∀ k : Fin n, Θ.evalAux 1 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) (Fin.castAdd n (Fin.succ (Fin.succ (Fin.succ (Fin.succ k))))) = max (β k - z k) 0 := by
          intro k
          have hW : W0 (Fin.castAdd n (Fin.succ (Fin.succ (Fin.succ (Fin.succ k))))) = (fun q => if q = qz k then (-1 : ℝ) else 0) := by
            simp only [W0]; rw [Fin.append_left]; rfl
          have hb : b0 (Fin.castAdd n (Fin.succ (Fin.succ (Fin.succ (Fin.succ k))))) = β k := by
            simp only [b0]; rw [Fin.append_left]; rfl
          show max ((∑ q : Fin ((n + 1) + 1), W0 (Fin.castAdd n (Fin.succ (Fin.succ (Fin.succ (Fin.succ k))))) q * (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) q) + b0 (Fin.castAdd n (Fin.succ (Fin.succ (Fin.succ (Fin.succ k)))))) 0 = max (β k - z k) 0
          simp only [hW, hb]
          rw [hsingle (Fin.cons H (Fin.cons y z)) (Fin.succ (Fin.succ k)) (-1)]
          simp only [Fin.cons_succ, Fin.cons_zero]
          rw [show (-1 : ℝ) * z k + β k = β k - z k by ring]
        have hz' : ∀ k : Fin n, Θ.evalAux 1 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) (Fin.natAdd (n + 4) k) = z k := by
          intro k
          have hW : W0 (Fin.natAdd (n + 4) k) = (fun q => if q = qz k then (1 : ℝ) else 0) := by
            simp only [W0]; rw [Fin.append_right]
          have hb : b0 (Fin.natAdd (n + 4) k) = 0 := by
            simp only [b0]; rw [Fin.append_right]
          show max ((∑ q : Fin ((n + 1) + 1), W0 (Fin.natAdd (n + 4) k) q * (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) q) + b0 (Fin.natAdd (n + 4) k)) 0 = z k
          simp only [hW, hb]
          rw [hsingle (Fin.cons H (Fin.cons y z)) (Fin.succ (Fin.succ k)) 1]
          simp only [Fin.cons_succ, Fin.cons_zero, one_mul, add_zero]
          exact max_eq_left (hz k).1
        have hSnn : 0 ≤ ∑ k : Fin n, M k * max (β k - z k) 0 :=
          Finset.sum_nonneg (fun k _ => mul_nonneg (hM k) (le_max_right _ _))
        by_cases hc0 : c = 0
        · have hRt : max H (c * max 0 (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (β k - z k) 0) = H := by
            rw [hc0, zero_mul, zero_sub]
            rw [max_eq_left]
            linarith [hSnn, hH]
          rw [hRt]
          have hW1 : Θ.weight 1 = W1z := by show (if c = 0 then W1z else W1p) = W1z; rw [if_pos hc0]
          have hB1 : Θ.bias 1 = b1z := by show (if c = 0 then b1z else b1p) = b1z; rw [if_pos hc0]
          have hz1 : ∀ (m : ℕ), (∑ x : Fin m, (0:ℝ)) = 0 := by intro m; simp
          have a1_0 : Θ.evalAux 2 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) (0 : Fin (((n + 1) + 1) + 1)) = H := by
            show max ((∑ q : Fin ((n + 4) + n), Θ.weight 1 (0 : Fin (((n + 1) + 1) + 1)) q * Θ.evalAux 1 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) q) + Θ.bias 1 (0 : Fin (((n + 1) + 1) + 1))) 0 = H
            rw [hW1, hB1]
            simp only [W1z, b1z, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_mul, mul_zero, add_zero, zero_add]
            rw [hHv]
            simp only [hz1, one_mul, add_zero]
            exact max_eq_left hH
          have a1_1 : Θ.evalAux 2 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) (Fin.succ (0 : Fin ((n + 1) + 1))) = max (y - t) 0 := by
            show max ((∑ q : Fin ((n + 4) + n), Θ.weight 1 (Fin.succ (0 : Fin ((n + 1) + 1))) q * Θ.evalAux 1 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) q) + Θ.bias 1 (Fin.succ (0 : Fin ((n + 1) + 1)))) 0 = max (y - t) 0
            rw [hW1, hB1]
            simp only [W1z, b1z, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_mul, mul_zero, add_zero, zero_add]
            rw [hr1]
            simp only [hz1, one_mul, add_zero]
            exact max_eq_left (le_max_right (y - t) 0)
          have a1_2 : Θ.evalAux 2 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) (Fin.succ (Fin.succ (0 : Fin (n + 1)))) = max (t - y) 0 := by
            show max ((∑ q : Fin ((n + 4) + n), Θ.weight 1 (Fin.succ (Fin.succ (0 : Fin (n + 1)))) q * Θ.evalAux 1 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) q) + Θ.bias 1 (Fin.succ (Fin.succ (0 : Fin (n + 1))))) 0 = max (t - y) 0
            rw [hW1, hB1]
            simp only [W1z, b1z, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_mul, mul_zero, add_zero, zero_add]
            rw [hr2]
            simp only [hz1, one_mul, add_zero]
            exact max_eq_left (le_max_right (t - y) 0)
          have a1_zk : ∀ k : Fin n, Θ.evalAux 2 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) (Fin.succ (Fin.succ (Fin.succ k))) = z k := by
            intro k
            show max ((∑ q : Fin ((n + 4) + n), Θ.weight 1 (Fin.succ (Fin.succ (Fin.succ k))) q * Θ.evalAux 1 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) q) + Θ.bias 1 (Fin.succ (Fin.succ (Fin.succ k)))) 0 = z k
            rw [hW1, hB1]
            simp only [W1z, b1z, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_add, Fin.append_left, Fin.append_right, zero_mul]
            rw [hsingle (fun j => Θ.evalAux 1 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) (Fin.natAdd (n + 4) j)) k 1]
            rw [hz' k]
            simp only [hz1, one_mul, add_zero, zero_add]
            exact max_eq_left (hz k).1
          have e1 : Θ.evalAux 2 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) = Fin.cons H (Fin.cons (max (y - t) 0) (Fin.cons (max (t - y) 0) z)) := by
            funext i
            refine Fin.cases ?_ ?_ i
            · rw [Fin.cons_zero]
              exact a1_0
            · intro i1
              refine Fin.cases ?_ ?_ i1
              · rw [Fin.cons_succ, Fin.cons_zero]
                exact a1_1
              · intro i2
                refine Fin.cases ?_ ?_ i2
                · rw [Fin.cons_succ, Fin.cons_succ, Fin.cons_zero]
                  exact a1_2
                · intro k
                  rw [Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
                  exact a1_zk k
          have hW2 : Θ.weight 2 = W2z := by show (if c = 0 then W2z else W2p) = W2z; rw [if_pos hc0]
          have hB2 : Θ.bias 2 = b2z := by show (if c = 0 then b2z else b2p) = b2z; rw [if_pos hc0]
          have hrt : max (y - t) 0 - max (t - y) 0 = y - t := by
            rcases le_total t y with h | h
            · rw [max_eq_left (show (0:ℝ) ≤ y - t by linarith), max_eq_right (show t - y ≤ 0 by linarith)]
              ring
            · rw [max_eq_right (show y - t ≤ 0 by linarith), max_eq_left (show (0:ℝ) ≤ t - y by linarith)]
              ring
          have a2_0 : Θ.evalAux 3 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) (0 : Fin ((n + 1) + 1)) = H := by
            show (∑ q : Fin (((n + 1) + 1) + 1), Θ.weight 2 (0 : Fin ((n + 1) + 1)) q * Θ.evalAux 2 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) q) + Θ.bias 2 (0 : Fin ((n + 1) + 1)) = H
            rw [hW2, hB2, e1]
            simp only [W2z, b2z, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_mul, mul_zero, add_zero, zero_add, one_mul, hz1]
          have a2_1 : Θ.evalAux 3 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) (Fin.succ (0 : Fin (n + 1))) = y := by
            show (∑ q : Fin (((n + 1) + 1) + 1), Θ.weight 2 (Fin.succ (0 : Fin (n + 1))) q * Θ.evalAux 2 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) q) + Θ.bias 2 (Fin.succ (0 : Fin (n + 1))) = y
            rw [hW2, hB2, e1]
            simp only [W2z, b2z, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_mul, mul_zero, add_zero, zero_add, one_mul, hz1, neg_one_mul]
            linarith [hrt]
          have a2_zk : ∀ k : Fin n, Θ.evalAux 3 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) (Fin.succ (Fin.succ k)) = z k := by
            intro k
            show (∑ q : Fin (((n + 1) + 1) + 1), Θ.weight 2 (Fin.succ (Fin.succ k)) q * Θ.evalAux 2 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) q) + Θ.bias 2 (Fin.succ (Fin.succ k)) = z k
            rw [hW2, hB2, e1]
            simp only [W2z, b2z, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ, zero_mul, mul_zero, add_zero, zero_add]
            rw [hsingle (fun it => z it) k 1]
            simp only [one_mul]
          have e2 : Θ.evalAux 3 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) = Fin.cons H (Fin.cons y z) := by
            funext i
            refine Fin.cases ?_ ?_ i
            · rw [Fin.cons_zero]
              exact a2_0
            · intro i1
              refine Fin.cases ?_ ?_ i1
              · rw [Fin.cons_succ, Fin.cons_zero]
                exact a2_1
              · intro k
                rw [Fin.cons_succ, Fin.cons_succ]
                exact a2_zk k
          exact e2
        · have hcpos : 0 < c := by
            rcases eq_or_lt_of_le hc with h | h
            · exact absurd h.symm hc0
            · exact h
          have hκpos : 0 < κ := by
            show (0:ℝ) < (2 * c)⁻¹
            exact inv_pos.mpr (by linarith)
          have h2cκ : 2 * c * κ = 1 := by
            show 2 * c * (2 * c)⁻¹ = 1
            exact mul_inv_cancel₀ (mul_ne_zero (by norm_num) (ne_of_gt hcpos))
          have hrt : max (y - t) 0 - max (t - y) 0 = y - t := by
            rcases le_total t y with h | h
            · rw [max_eq_left (show (0:ℝ) ≤ y - t by linarith), max_eq_right (show t - y ≤ 0 by linarith)]
              ring
            · rw [max_eq_right (show y - t ≤ 0 by linarith), max_eq_left (show (0:ℝ) ≤ t - y by linarith)]
              ring
          have hrsum : max (y - t) 0 + max (t - y) 0 = |y - t| := by
            rcases le_total t y with h | h
            · rw [max_eq_left (show (0:ℝ) ≤ y - t by linarith), max_eq_right (show t - y ≤ 0 by linarith), abs_of_nonneg (by linarith)]
              ring
            · rw [max_eq_right (show y - t ≤ 0 by linarith), max_eq_left (show (0:ℝ) ≤ t - y by linarith), abs_of_nonpos (by linarith)]
              ring
          have hW1p : Θ.weight 1 = W1p := by show (if c = 0 then W1z else W1p) = W1p; rw [if_neg hc0]
          have hB1p : Θ.bias 1 = b1p := by show (if c = 0 then b1z else b1p) = b1p; rw [if_neg hc0]
          have hW2p : Θ.weight 2 = W2p := by show (if c = 0 then W2z else W2p) = W2p; rw [if_neg hc0]
          have hB2p : Θ.bias 2 = b2p := by show (if c = 0 then b2z else b2p) = b2p; rw [if_neg hc0]
          have hz1 : ∀ (m : ℕ), (∑ x : Fin m, (0:ℝ)) = 0 := by intro m; simp
          have b1_0 : Θ.evalAux 2 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) (0 : Fin (((n + 1) + 1) + 1)) = max (y - t) 0 + ∑ k : Fin n, (κ * M k) * max (β k - z k) 0 := by
            show max ((∑ q : Fin ((n + 4) + n), Θ.weight 1 (0 : Fin (((n + 1) + 1) + 1)) q * Θ.evalAux 1 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) q) + Θ.bias 1 (0 : Fin (((n + 1) + 1) + 1))) 0 = max (y - t) 0 + ∑ k : Fin n, (κ * M k) * max (β k - z k) 0
            rw [hW1p, hB1p]
            simp only [W1p, b1p, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_mul, mul_zero, add_zero, zero_add, one_mul, hr1, hu, hz1]
            exact max_eq_left (by
              have h1 : (0:ℝ) ≤ max (y - t) 0 := le_max_right _ _
              have hT : 0 ≤ ∑ k : Fin n, (κ * M k) * max (β k - z k) 0 :=
                Finset.sum_nonneg (fun k _ => mul_nonneg (mul_nonneg (le_of_lt hκpos) (hM k)) (le_max_right _ _))
              linarith)
          have b1_1 : Θ.evalAux 2 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) (Fin.succ (0 : Fin ((n + 1) + 1))) = max (t - y) 0 + ∑ k : Fin n, (κ * M k) * max (β k - z k) 0 := by
            show max ((∑ q : Fin ((n + 4) + n), Θ.weight 1 (Fin.succ (0 : Fin ((n + 1) + 1))) q * Θ.evalAux 1 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) q) + Θ.bias 1 (Fin.succ (0 : Fin ((n + 1) + 1)))) 0 = max (t - y) 0 + ∑ k : Fin n, (κ * M k) * max (β k - z k) 0
            rw [hW1p, hB1p]
            simp only [W1p, b1p, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_mul, mul_zero, add_zero, zero_add, one_mul, hr2, hu, hz1]
            exact max_eq_left (by
              have h1 : (0:ℝ) ≤ max (t - y) 0 := le_max_right _ _
              have hT : 0 ≤ ∑ k : Fin n, (κ * M k) * max (β k - z k) 0 :=
                Finset.sum_nonneg (fun k _ => mul_nonneg (mul_nonneg (le_of_lt hκpos) (hM k)) (le_max_right _ _))
              linarith)
          have b1_2 : Θ.evalAux 2 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) (Fin.succ (Fin.succ (0 : Fin (n + 1)))) = max (H + c * max (y - t) 0 + c * max (t - y) 0 + ∑ k : Fin n, M k * max (β k - z k) 0 - c * h / 2) 0 := by
            show max ((∑ q : Fin ((n + 4) + n), Θ.weight 1 (Fin.succ (Fin.succ (0 : Fin (n + 1)))) q * Θ.evalAux 1 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) q) + Θ.bias 1 (Fin.succ (Fin.succ (0 : Fin (n + 1))))) 0 = max (H + c * max (y - t) 0 + c * max (t - y) 0 + ∑ k : Fin n, M k * max (β k - z k) 0 - c * h / 2) 0
            rw [hW1p, hB1p]
            simp only [W1p, b1p, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_mul, mul_zero, add_zero, zero_add, one_mul, hr1, hr2, hHv, hu, hz1]
            apply congrArg (fun u : ℝ => max u 0)
            ring
          have b1_zk : ∀ k : Fin n, Θ.evalAux 2 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) (Fin.succ (Fin.succ (Fin.succ k))) = z k := by
            intro k
            show max ((∑ q : Fin ((n + 4) + n), Θ.weight 1 (Fin.succ (Fin.succ (Fin.succ k))) q * Θ.evalAux 1 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) q) + Θ.bias 1 (Fin.succ (Fin.succ (Fin.succ k)))) 0 = z k
            rw [hW1p, hB1p]
            simp only [W1p, b1p, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_add, Fin.append_left, Fin.append_right, zero_mul]
            rw [hsingle (fun j => Θ.evalAux 1 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) (Fin.natAdd (n + 4) j)) k 1]
            rw [hz' k]
            simp only [hz1, one_mul, add_zero, zero_add]
            exact max_eq_left (hz k).1
          have e1p : Θ.evalAux 2 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) = Fin.cons (max (y - t) 0 + ∑ k : Fin n, (κ * M k) * max (β k - z k) 0) (Fin.cons (max (t - y) 0 + ∑ k : Fin n, (κ * M k) * max (β k - z k) 0) (Fin.cons (max (H + c * max (y - t) 0 + c * max (t - y) 0 + ∑ k : Fin n, M k * max (β k - z k) 0 - c * h / 2) 0) z)) := by
            funext i
            refine Fin.cases ?_ ?_ i
            · rw [Fin.cons_zero]
              exact b1_0
            · intro i1
              refine Fin.cases ?_ ?_ i1
              · rw [Fin.cons_succ, Fin.cons_zero]
                exact b1_1
              · intro i2
                refine Fin.cases ?_ ?_ i2
                · rw [Fin.cons_succ, Fin.cons_succ, Fin.cons_zero]
                  exact b1_2
                · intro k
                  rw [Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
                  exact b1_zk k
          have c2_1 : Θ.evalAux 3 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) (Fin.succ (0 : Fin (n + 1))) = y := by
            show (∑ q : Fin (((n + 1) + 1) + 1), Θ.weight 2 (Fin.succ (0 : Fin (n + 1))) q * Θ.evalAux 2 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) q) + Θ.bias 2 (Fin.succ (0 : Fin (n + 1))) = y
            rw [hW2p, hB2p, e1p]
            simp only [W2p, b2p, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_mul, mul_zero, add_zero, zero_add, one_mul, hz1, neg_one_mul]
            linarith [hrt]
          have c2_zk : ∀ k : Fin n, Θ.evalAux 3 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) (Fin.succ (Fin.succ k)) = z k := by
            intro k
            show (∑ q : Fin (((n + 1) + 1) + 1), Θ.weight 2 (Fin.succ (Fin.succ k)) q * Θ.evalAux 2 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) q) + Θ.bias 2 (Fin.succ (Fin.succ k)) = z k
            rw [hW2p, hB2p, e1p]
            simp only [W2p, b2p, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ, zero_mul, mul_zero, add_zero, zero_add]
            rw [hsingle (fun it => z it) k 1]
            simp only [one_mul]
          have c2_0 : Θ.evalAux 3 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) (0 : Fin ((n + 1) + 1)) = max H (c * max 0 (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (β k - z k) 0) := by
            show (∑ q : Fin (((n + 1) + 1) + 1), Θ.weight 2 (0 : Fin ((n + 1) + 1)) q * Θ.evalAux 2 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) q) + Θ.bias 2 (0 : Fin ((n + 1) + 1)) = max H (c * max 0 (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (β k - z k) 0)
            rw [hW2p, hB2p, e1p]
            simp only [W2p, b2p, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_mul, mul_zero, add_zero, zero_add, one_mul, hz1]
            have hTκ : 2 * c * (∑ k : Fin n, (κ * M k) * max (β k - z k) 0) = ∑ k : Fin n, M k * max (β k - z k) 0 := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro k _
              rw [show 2 * c * ((κ * M k) * max (β k - z k) 0) = (2 * c * κ) * (M k * max (β k - z k) 0) by ring]
              rw [h2cκ, one_mul]
            have hXX : max H (c * (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (β k - z k) 0) = max H (c * max 0 (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (β k - z k) 0) := by
              rcases le_total 0 (h / 2 - |y - t|) with hY | hY
              · simp only [max_eq_right hY]
              · have hYl : c * (h / 2 - |y - t|) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc hY
                have h1 : c * (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (β k - z k) 0 ≤ H := by linarith [hSnn, hH, hYl]
                have h2 : -(∑ k : Fin n, M k * max (β k - z k) 0) ≤ H := by linarith [hSnn, hH]
                simp only [max_eq_left hY, mul_zero, zero_sub, max_eq_left h1, max_eq_left h2]
            rw [← hXX]
            have hVW : max (H + c * max (y - t) 0 + c * max (t - y) 0 + ∑ k : Fin n, M k * max (β k - z k) 0 - c * h / 2) 0 = max (H - (c * (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (β k - z k) 0)) 0 := by
              apply congrArg (fun u : ℝ => max u 0)
              rw [← hrsum]
              ring
            rw [hVW]
            have hcore : (-c) * (max (y - t) 0 + ∑ k : Fin n, (κ * M k) * max (β k - z k) 0) + (-c) * (max (t - y) 0 + ∑ k : Fin n, (κ * M k) * max (β k - z k) 0) + c * h / 2 = c * (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (β k - z k) 0 := by
              rw [← hTκ, ← hrsum]
              ring
            have hmax1 : ∀ (D Hh : ℝ), 0 ≤ Hh → D + max (Hh - D) 0 = max Hh D := by
              intro D Hh hHh
              rcases le_total D Hh with h | h
              · rw [max_eq_left (show (0:ℝ) ≤ Hh - D by linarith), max_eq_left (show D ≤ Hh from h)]
                ring
              · rw [max_eq_right (show Hh - D ≤ 0 by linarith), max_eq_right (show Hh ≤ D from h)]
                ring
            rw [show (-c) * (max (y - t) 0 + ∑ k : Fin n, (κ * M k) * max (β k - z k) 0) + ((-c) * (max (t - y) 0 + ∑ k : Fin n, (κ * M k) * max (β k - z k) 0) + max (H - (c * (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (β k - z k) 0)) 0) + c * h / 2 = (c * (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (β k - z k) 0) + max (H - (c * (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (β k - z k) 0)) 0 by linarith [hcore]]
            exact hmax1 (c * (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (β k - z k) 0) H hH
          have e2p : Θ.evalAux 3 (fun j : Fin (Θ.dim 0) => @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) j) = Fin.cons (max H (c * max 0 (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (β k - z k) 0)) (Fin.cons y z) := by
            funext i
            refine Fin.cases ?_ ?_ i
            · rw [Fin.cons_zero]
              exact c2_0
            · intro i1
              refine Fin.cases ?_ ?_ i1
              · rw [Fin.cons_succ, Fin.cons_zero]
                exact c2_1
              · intro k
                rw [Fin.cons_succ, Fin.cons_succ]
                exact c2_zk k
          exact e2p
  have native_cross_statopia_math_node_17601390_fc1ad531 : (∀ (c t h : ℝ), 0 ≤ c → 0 < h →
        ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = 2) (h1 : Θ.dim 1 = 5)
          (h2 : Θ.dim 2 = 3) (h3 : Θ.dim 3 = 2) (hout : Θ.dim (Θ.depth + 1) = 2),
          (∀ j, j ≤ 3 → Θ.dim j ≤ 5) ∧
            ∀ (H z : ℝ), 0 ≤ H → z ∈ Set.Icc (0 : ℝ) 1 →
              (fun i : Fin 2 =>
                  Θ.eval (fun j : Fin (Θ.dim 0) => if (j : ℕ) = 0 then H else z)
                    (Fin.cast hout.symm i)) =
                fun i : Fin 2 =>
                  if (i : ℕ) = 0 then max H (c * max 0 (h / 2 - |z - t|)) else z) ∧
      (∀ (n : ℕ) (B : ℝ) (α β : Fin n → ℝ), 0 ≤ B → (∀ k, α k < β k) →
        ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = n + 1) (h1 : Θ.dim 1 = 2 * n + 1)
          (h2 : Θ.dim 2 = n + 2) (h3 : Θ.dim 3 = n + 1) (hout : Θ.dim (Θ.depth + 1) = n + 1),
          (∀ j, j ≤ 3 → Θ.dim j ≤ 2 * n + 3) ∧
            ∀ (H : ℝ) (z : Fin n → ℝ), 0 ≤ H → (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
              (fun i : Fin (n + 1) =>
                  Θ.eval
                    (fun j : Fin (Θ.dim 0) =>
                      @Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z (Fin.cast h0 j))
                    (Fin.cast hout.symm i)) =
                @Fin.cons n (fun _ : Fin (n + 1) => ℝ)
                  (min H (∑ k : Fin n, (B / (β k - α k)) * max (β k - z k) 0)) z) ∧
        (∀ (n : ℕ) (c t h : ℝ) (M α β : Fin n → ℝ), 0 ≤ c → 0 < h → (∀ k, α k < β k) →
          (∀ k, 0 ≤ M k) →
          ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = n + 2) (h1 : Θ.dim 1 = 2 * n + 4)
            (h2 : Θ.dim 2 = n + 3) (h3 : Θ.dim 3 = n + 2) (hout : Θ.dim (Θ.depth + 1) = n + 2),
            (∀ j, j ≤ 3 → Θ.dim j ≤ 2 * n + 4) ∧
              ∀ (H y : ℝ) (z : Fin n → ℝ), 0 ≤ H → (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
                (fun i : Fin (n + 2) =>
                    Θ.eval
                      (fun j : Fin (Θ.dim 0) =>
                        @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H
                          (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) (Fin.cast h0 j))
                      (Fin.cast hout.symm i)) =
                  @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ)
                    (max H
                      (c * max 0 (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (β k - z k) 0))
                    (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z)) := by
    refine ⟨?_, native_cross_statopia_math_node_2336719844_605fa483, native_cross_statopia_math_node_720897307_ffe20c39⟩
    intro c t h hc hh
    let W0 : Matrix (Fin 5) (Fin 2) ℝ := fun i j =>
      if (i : ℕ) = 0 then (if (j : ℕ) = 0 then (0 : ℝ) else 1)
      else if (i : ℕ) = 1 then (if (j : ℕ) = 0 then (0 : ℝ) else -1)
      else if (i : ℕ) = 2 then (if (j : ℕ) = 0 then (1 : ℝ) else 0)
      else if (i : ℕ) = 3 then (if (j : ℕ) = 0 then (0 : ℝ) else 1)
      else 0
    let b0 : Fin 5 → ℝ := fun i => if (i : ℕ) = 0 then -t else if (i : ℕ) = 1 then t else 0
    let W1 : Matrix (Fin 3) (Fin 5) ℝ := fun i j =>
      if (i : ℕ) = 0 then
        (if (j : ℕ) = 0 then -c else if (j : ℕ) = 1 then -c else if (j : ℕ) = 2 then -1 else 0)
      else if (i : ℕ) = 1 then (if (j : ℕ) = 2 then (1 : ℝ) else 0)
      else (if (j : ℕ) = 3 then (1 : ℝ) else 0)
    let b1 : Fin 3 → ℝ := fun i => if (i : ℕ) = 0 then c * (h / 2) else 0
    let W2 : Matrix (Fin 2) (Fin 3) ℝ := fun i j =>
      if (i : ℕ) = 0 then (if (j : ℕ) = 0 then (1 : ℝ) else if (j : ℕ) = 1 then 1 else 0)
      else (if (j : ℕ) = 2 then (1 : ℝ) else 0)
    let b2 : Fin 2 → ℝ := fun _ => 0
    let Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN :=
      { depth := 2
        dim := fun j =>
          if j = 0 then 2 else if j = 1 then 5 else if j = 2 then 3 else if j = 3 then 2 else 0
        weight := fun j => match j with | 0 => W0 | 1 => W1 | 2 => W2 | _ => 0
        bias := fun j => match j with | 0 => b0 | 1 => b1 | 2 => b2 | _ => fun _ => 0 }
    refine ⟨Θ, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · intro j hj
      interval_cases j <;> simp [Θ]
    · intro H z hH hz
      have hz0 : 0 ≤ z := hz.1
      have hmax : ∀ (Aq Bq : ℝ), 0 ≤ Aq → Aq + max (Bq - Aq) 0 = max Aq Bq := by
        intro Aq Bq hA
        rcases le_total Aq Bq with h' | h'
        · rw [max_eq_left (by linarith : (0 : ℝ) ≤ Bq - Aq), max_eq_right h']
          ring
        · rw [max_eq_right (by linarith : Bq - Aq ≤ 0), max_eq_left h']
          ring
      have habs : max (z - t) 0 + max (t - z) 0 = |z - t| := by
        rcases le_total t z with h' | h'
        · have h1 : (0 : ℝ) ≤ z - t := by linarith
          have h2 : t - z ≤ 0 := by linarith
          rw [max_eq_left h1, max_eq_right h2, abs_of_nonneg h1]
          ring
        · have h1 : z - t ≤ 0 := by linarith
          have h2 : (0 : ℝ) ≤ t - z := by linarith
          rw [max_eq_right h1, max_eq_left h2, abs_of_nonpos (by linarith : z - t ≤ 0)]
          ring
      let x : Fin (Θ.dim 0) → ℝ := fun j => if (j : ℕ) = 0 then H else z
      let A : ℝ := max (z - t) 0
      let B : ℝ := max (t - z) 0
      let V : ℝ := max (c * (h / 2 - A - B) - H) 0
      let g1 : Fin 5 → ℝ := fun i =>
        if (i : ℕ) = 0 then A else if (i : ℕ) = 1 then B else if (i : ℕ) = 2 then H
        else if (i : ℕ) = 3 then z else 0
      have step1 : Θ.evalAux 1 x =
          fun i : Fin 5 => max ((∑ q : Fin 2, W0 i q * x q) + b0 i) 0 := rfl
      have E1 : Θ.evalAux 1 x = g1 := by
        rw [step1]
        funext i
        fin_cases i
        · simp [Fin.sum_univ_succ, Fin.sum_univ_zero, W0, b0, x, g1, A, B]
          try (congr 1 <;> ring)
        · simp [Fin.sum_univ_succ, Fin.sum_univ_zero, W0, b0, x, g1, A, B]
          try (congr 1 <;> ring)
        · simp [Fin.sum_univ_succ, Fin.sum_univ_zero, W0, b0, x, g1, A, B, max_eq_left hH]
        · simp [Fin.sum_univ_succ, Fin.sum_univ_zero, W0, b0, x, g1, A, B, max_eq_left hz0]
        · simp [Fin.sum_univ_succ, Fin.sum_univ_zero, W0, b0, x, g1, A, B]
      let g2 : Fin 3 → ℝ := fun i => if (i : ℕ) = 0 then V else if (i : ℕ) = 1 then H else z
      have step2 : Θ.evalAux 2 x =
          fun i : Fin 3 => max ((∑ q : Fin 5, W1 i q * Θ.evalAux 1 x q) + b1 i) 0 := rfl
      have E2 : Θ.evalAux 2 x = g2 := by
        rw [step2, E1]
        funext i
        fin_cases i
        · simp [Fin.sum_univ_succ, Fin.sum_univ_zero, W1, b1, g1, g2, A, B, V]
          try (congr 1 <;> ring)
        · simp [Fin.sum_univ_succ, Fin.sum_univ_zero, W1, b1, g1, g2, A, B, V, max_eq_left hH]
        · simp [Fin.sum_univ_succ, Fin.sum_univ_zero, W1, b1, g1, g2, A, B, V, max_eq_left hz0]
      let g3 : Fin 2 → ℝ := fun i => if (i : ℕ) = 0 then H + V else z
      have step3 : Θ.evalAux 3 x =
          fun i : Fin 2 => (∑ q : Fin 3, W2 i q * Θ.evalAux 2 x q) + b2 i := rfl
      have E3 : Θ.evalAux 3 x = g3 := by
        rw [step3, E2]
        funext i
        fin_cases i
        · simp [Fin.sum_univ_succ, Fin.sum_univ_zero, W2, b2, g2, g3, V]
          try ring
        · simp [Fin.sum_univ_succ, Fin.sum_univ_zero, W2, b2, g2, g3, V]
      funext i
      fin_cases i
      · change Θ.evalAux 3 x (0 : Fin 2) = max H (c * max 0 (h / 2 - |z - t|))
        rw [E3]
        show H + max (c * (h / 2 - A - B) - H) 0 = max H (c * max 0 (h / 2 - |z - t|))
        have hAB : A + B = |z - t| := habs
        have hY : h / 2 - |z - t| = h / 2 - A - B := by rw [← hAB]; ring
        rw [hY, hmax H (c * (h / 2 - A - B)) hH]
        rcases le_total (h / 2 - A - B) 0 with hy | hy
        · have hcy : c * (h / 2 - A - B) ≤ 0 := by
            have h1 : c * (h / 2 - A - B) ≤ c * 0 := mul_le_mul_of_nonneg_left hy hc
            simpa using h1
          rw [max_eq_left hy, mul_zero, max_eq_left hH,
            max_eq_left (by linarith : c * (h / 2 - A - B) ≤ H)]
        · rw [max_eq_right hy]
      · change Θ.evalAux 3 x (1 : Fin 2) = z
        rw [E3]
        show z = z
        rfl
  have native_cross_statopia_math_node_2227831066_4665857d : ∀ (m W : ℕ) (hmW : m ≤ W)
    (e : Fin W ≃ Fin m ⊕ Fin (W - m)),
    (∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (_hdepth : Θ.depth = 0) (h0 : Θ.dim 0 = m) (h1 : Θ.dim 1 = W)
        (hout : Θ.dim (Θ.depth + 1) = W),
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤ 1 ∧
          ∀ x : Fin m → ℝ, x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube m →
            (fun j : Fin W =>
                Θ.eval (fun k : Fin (Θ.dim 0) => x (Fin.cast h0 k)) (Fin.cast hout.symm j)) =
              fun j : Fin W => match e j with
                | Sum.inl i => x i
                | Sum.inr _ => 0) ∧
      (∃ (Θ' : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (_hdepth : Θ'.depth = 0) (h0 : Θ'.dim 0 = W) (h1 : Θ'.dim 1 = m)
        (hout : Θ'.dim (Θ'.depth + 1) = m),
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ' ≤ 1 ∧
          ∀ y : Fin W → ℝ, (∀ i : Fin m, 0 ≤ y (e.symm (Sum.inl i))) →
            (fun i : Fin m =>
                Θ'.eval (fun k : Fin (Θ'.dim 0) => y (Fin.cast h0 k)) (Fin.cast hout.symm i)) =
              fun i : Fin m => y (e.symm (Sum.inl i))) := by
    intro m W hmW e
    constructor
    · -- clause (i): the scored coordinate embedding m → W
      let Wmat : Matrix (Fin W) (Fin m) ℝ := fun j i => if e j = Sum.inl i then (1 : ℝ) else 0
      let Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN :=
        { depth := 0
          dim := fun n => match n with | 0 => m | _ => W
          weight := fun j => match j with | 0 => Wmat | _ => 0
          bias := fun _ => 0 }
      refine ⟨Θ, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · have h01 : ∀ i j, Wmat i j = 0 ∨ Wmat i j = 1 := by
          intro i j
          by_cases h : e i = Sum.inl j
          · exact Or.inr (by simp [Wmat, h])
          · exact Or.inl (by simp [Wmat, h])
        have hrow : ∀ i, ∀ j j', Wmat i j ≠ 0 → Wmat i j' ≠ 0 → j = j' := by
          intro i j j' hj hj'
          have h1 : e i = Sum.inl j := by
            by_contra h; apply hj; simp [Wmat, h]
          have h2 : e i = Sum.inl j' := by
            by_contra h; apply hj'; simp [Wmat, h]
          rw [h1] at h2
          simpa using h2
        have hcol : ∀ j, ∀ i i', Wmat i j ≠ 0 → Wmat i' j ≠ 0 → i = i' := by
          intro j i i' hi hi'
          have h1 : e i = Sum.inl j := by
            by_contra h; apply hi; simp [Wmat, h]
          have h2 : e i' = Sum.inl j := by
            by_contra h; apply hi'; simp [Wmat, h]
          exact e.injective (by rw [h1, h2])
        have hbound : ∀ I J, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm Wmat I J ≤ 1 := fun I J =>
          native_cross_statopia_math_node_154337137_0d6ae6e6 W m Wmat h01 hrow hcol I J
        have hS : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ 0 := by
          simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct, Θ]
        rw [hS]
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
        refine Real.sSup_le (fun c hc => ?_) (by norm_num)
        obtain ⟨I, J, -, -, rfl⟩ := hc
        exact hbound I J
      · intro x hx
        funext j
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.eval, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux, Θ, Wmat]
        simp
        have key : ∀ (a : Fin m ⊕ Fin (W - m)),
            (∑ k : Fin (Θ.dim 0), (if a = Sum.inl k then x k else 0)) =
              (match a with | Sum.inl i => x i | Sum.inr _ => 0) := by
          intro a
          rcases a with i | t
          · simp
          · simp
        exact key (e j)
    · -- clause (ii): the scored coordinate selection W → m (dual)
      let Wmat' : Matrix (Fin m) (Fin W) ℝ := fun i j => if e.symm (Sum.inl i) = j then (1 : ℝ) else 0
      let Θ' : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN :=
        { depth := 0
          dim := fun n => match n with | 0 => W | _ => m
          weight := fun j => match j with | 0 => Wmat' | _ => 0
          bias := fun _ => 0 }
      refine ⟨Θ', rfl, rfl, rfl, rfl, ?_, ?_⟩
      · have h01 : ∀ i j, Wmat' i j = 0 ∨ Wmat' i j = 1 := by
          intro i j
          by_cases h : e.symm (Sum.inl i) = j
          · exact Or.inr (by simp [Wmat', h])
          · exact Or.inl (by simp [Wmat', h])
        have hrow : ∀ i, ∀ j j', Wmat' i j ≠ 0 → Wmat' i j' ≠ 0 → j = j' := by
          intro i j j' hj hj'
          have h1 : e.symm (Sum.inl i) = j := by
            by_contra h; apply hj; simp [Wmat', h]
          have h2 : e.symm (Sum.inl i) = j' := by
            by_contra h; apply hj'; simp [Wmat', h]
          rw [h1] at h2
          exact h2
        have hcol : ∀ j, ∀ i i', Wmat' i j ≠ 0 → Wmat' i' j ≠ 0 → i = i' := by
          intro j i i' hi hi'
          have h1 : e.symm (Sum.inl i) = j := by
            by_contra h; apply hi; simp [Wmat', h]
          have h2 : e.symm (Sum.inl i') = j := by
            by_contra h; apply hi'; simp [Wmat', h]
          have h3 : e.symm (Sum.inl i) = e.symm (Sum.inl i') := by rw [h1, h2]
          have h4 : Sum.inl i = Sum.inl i' := e.symm.injective h3
          simpa using h4
        have hbound : ∀ I J, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm Wmat' I J ≤ 1 := fun I J =>
          native_cross_statopia_math_node_154337137_0d6ae6e6 m W Wmat' h01 hrow hcol I J
        have hS : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ' = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ' 0 := by
          simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct, Θ']
        rw [hS]
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
        refine Real.sSup_le (fun c hc => ?_) (by norm_num)
        obtain ⟨I, J, -, -, rfl⟩ := hc
        exact hbound I J
      · intro y hy
        funext i
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.eval, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux, Θ', Wmat']
        simp
  have native_cross_statopia_math_node_4216339630_c544ce9f : ∀ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (q : ℕ)
    (M : Matrix (Fin q) (Fin (Θ.dim (Θ.depth + 1))) ℝ) (b : Fin q → ℝ),
    ∃ (Θ' : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hd : Θ'.depth = Θ.depth) (hin : Θ'.dim 0 = Θ.dim 0)
      (hmid : ∀ j : ℕ, 1 ≤ j → j ≤ Θ.depth → Θ'.dim j = Θ.dim j)
      (hout : Θ'.dim (Θ'.depth + 1) = q),
      Θ'.dim (Θ.depth + 1) = q ∧
        (∀ (x : Fin (Θ.dim 0) → ℝ) (i : Fin q),
          Θ'.eval (fun k => x (Fin.cast hin k)) (Fin.cast hout.symm i) =
            (∑ j : Fin (Θ.dim (Θ.depth + 1)), M i j * Θ.eval x j) + b i) ∧
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ' ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm M := by
    intro Θ q M b
    classical
    let D := Θ.depth
    let dim' : ℕ → ℕ := fun j => if j = D + 1 then q else Θ.dim j
    have dim'0 : dim' 0 = Θ.dim 0 := by
      show (if (0 : ℕ) = D + 1 then q else Θ.dim 0) = Θ.dim 0
      rw [if_neg (by omega)]
    have dim'D1 : dim' (D + 1) = q := by
      show (if (D + 1) = D + 1 then q else Θ.dim (D + 1)) = q
      rw [if_pos rfl]
    have dim'D : dim' D = Θ.dim D := by
      show (if D = D + 1 then q else Θ.dim D) = Θ.dim D
      rw [if_neg (by omega)]
    have dim'lt : ∀ j, j < D → dim' (j + 1) = Θ.dim (j + 1) := by
      intro j hj
      show (if (j + 1) = D + 1 then q else Θ.dim (j + 1)) = Θ.dim (j + 1)
      rw [if_neg (by omega)]
    have dim'lt' : ∀ j, j < D → dim' j = Θ.dim j := by
      intro j hj
      show (if j = D + 1 then q else Θ.dim j) = Θ.dim j
      rw [if_neg (by omega)]
    let PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.weight' : (j : ℕ) → Matrix (Fin (dim' (j + 1))) (Fin (dim' j)) ℝ :=
      fun j =>
        if h : j < D then
          (Θ.weight j).submatrix (Fin.cast (dim'lt j h)) (Fin.cast (dim'lt' j h))
        else if h2 : j = D then
          (M * Θ.weight D).submatrix
            (Fin.cast (by rw [h2]; exact dim'D1))
            (Fin.cast (by rw [h2]; exact dim'D))
        else 0
    let bias' : (j : ℕ) → Fin (dim' (j + 1)) → ℝ :=
      fun j =>
        if h : j < D then
          fun i => Θ.bias j (Fin.cast (dim'lt j h) i)
        else if h2 : j = D then
          fun i =>
            (∑ p : Fin (Θ.dim (D + 1)),
                M (Fin.cast (by rw [h2]; exact dim'D1) i) p * Θ.bias D p)
              + b (Fin.cast (by rw [h2]; exact dim'D1) i)
        else fun _ => 0
    let Θ' : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN := ⟨D, dim', PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.weight', bias'⟩
    have hd : Θ'.depth = Θ.depth := rfl
    have hin : Θ'.dim 0 = Θ.dim 0 := dim'0
    have hout : Θ'.dim (Θ'.depth + 1) = q := dim'D1
    have hmid : ∀ j : ℕ, 1 ≤ j → j ≤ Θ.depth → Θ'.dim j = Θ.dim j := by
      intro j hj1 hjD
      have hjD' : j ≤ D := hjD
      have hh : j ≠ D + 1 := by omega
      show (if j = D + 1 then q else Θ.dim j) = Θ.dim j
      rw [if_neg hh]
    refine ⟨Θ', hd, hin, hmid, hout, dim'D1, ?_, ?_⟩
    · intro x i
      have dim'le : ∀ j, j ≤ D → dim' j = Θ.dim j := by
        intro j hj
        have hh : j ≠ D + 1 := by omega
        show (if j = D + 1 then q else Θ.dim j) = Θ.dim j
        rw [if_neg hh]
      let x' : Fin (dim' 0) → ℝ := fun k => x (Fin.cast hin k)
      have cirr : ∀ {a b : ℕ} (h1 h2 : a = b) (k : Fin a), Fin.cast h1 k = Fin.cast h2 k :=
        fun h1 h2 k => Fin.ext rfl
      have cast_finCongr : ∀ {a b : ℕ} (e : a = b), (Fin.cast e : Fin a → Fin b) = ⇑(finCongr e) := by
        intro a b e
        funext k
        exact Fin.ext rfl
      have reindex : ∀ {m n : ℕ} (e : m = n) (g : Fin n → ℝ),
          (∑ k : Fin m, g (Fin.cast e k)) = ∑ k : Fin n, g k := by
        intro m n e g
        rw [cast_finCongr e]
        exact Equiv.sum_comp (finCongr e) g
      have key : ∀ j, ∀ hj : j ≤ D, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ' j x' = fun (k : Fin (dim' j)) => Θ.evalAux j x (Fin.cast (dim'le j hj) k) := by
        intro j
        induction j with
        | zero =>
          intro hj
          funext k
          show x (Fin.cast hin k) = x (Fin.cast (dim'le 0 hj) k)
          rw [cirr hin (dim'le 0 hj) k]
        | succ n ih =>
          intro hn
          have hn' : n ≤ D := by omega
          have hnD : n < D := by omega
          have ih' := ih hn'
          have hw : ∀ (i' : Fin (dim' (n + 1))) (q' : Fin (dim' n)),
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.weight' n i' q' = Θ.weight n (Fin.cast (dim'lt n hnD) i') (Fin.cast (dim'lt' n hnD) q') := by
            intro i' q'
            simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.weight', Matrix.submatrix, dif_pos hnD]
            rfl
          have hb : ∀ (i' : Fin (dim' (n + 1))),
              bias' n i' = Θ.bias n (Fin.cast (dim'lt n hnD) i') := by
            intro i'
            simp only [bias', dif_pos hnD]
          funext k
          change (if n < Θ'.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
              ((∑ q' : Fin (dim' n), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.weight' n k q' * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ' n x' q') + bias' n k)
            = (if n < Θ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
              ((∑ q'' : Fin (Θ.dim n), Θ.weight n (Fin.cast (dim'le (n + 1) hn) k) q'' * Θ.evalAux n x q'') + Θ.bias n (Fin.cast (dim'le (n + 1) hn) k))
          rw [if_pos (show n < Θ'.depth from hnD)]
          congr 1
          simp only [hw, hb, ih']
          rw [cirr (dim'lt n hnD) (dim'le (n + 1) hn) k]
          rw [show (Fin.cast (dim'le n hn') : Fin (dim' n) → Fin (Θ.dim n)) = Fin.cast (dim'lt' n hnD) from by
                funext q'; exact cirr (dim'le n hn') (dim'lt' n hnD) q']
          rw [reindex (dim'lt' n hnD) (fun c => Θ.weight n (Fin.cast (dim'le (n + 1) hn) k) c * Θ.evalAux n x c)]
      have hev : ∀ (j : Fin (Θ.dim (Θ.depth + 1))),
          Θ.eval x j = (∑ c : Fin (Θ.dim D), Θ.weight D j c * Θ.evalAux D x c) + Θ.bias D j := by
        intro j
        show (if D < Θ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
            ((∑ c : Fin (Θ.dim D), Θ.weight D j c * Θ.evalAux D x c) + Θ.bias D j)
          = (∑ c : Fin (Θ.dim D), Θ.weight D j c * Θ.evalAux D x c) + Θ.bias D j
        rw [if_neg (show ¬ (D < Θ.depth) from by simp [D])]
      have eR : (∑ j : Fin (Θ.dim (Θ.depth + 1)), M i j * Θ.eval x j)
          = (∑ c : Fin (Θ.dim D), (∑ p : Fin (Θ.dim (Θ.depth + 1)), M i p * Θ.weight D p c) * Θ.evalAux D x c)
            + (∑ p : Fin (Θ.dim (Θ.depth + 1)), M i p * Θ.bias D p) := by
        simp only [hev]
        simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro c _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring
      have hwD : ∀ (a : Fin (dim' (D + 1))) (c : Fin (dim' D)),
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.weight' D a c = (M * Θ.weight D) (Fin.cast dim'D1 a) (Fin.cast dim'D c) := by
        intro a c
        show (if h : D < D then (Θ.weight D).submatrix (Fin.cast (dim'lt D h)) (Fin.cast (dim'lt' D h))
              else if h2 : D = D then
                (M * Θ.weight D).submatrix
                  (Fin.cast (by rw [h2]; exact dim'D1)) (Fin.cast (by rw [h2]; exact dim'D))
              else 0) a c
            = (M * Θ.weight D) (Fin.cast dim'D1 a) (Fin.cast dim'D c)
        rw [dif_neg (show ¬ (D < D) from by omega)]
        rw [dif_pos (show D = D from rfl)]
        simp only [Matrix.submatrix]
        rfl
      have hbD : ∀ (a : Fin (dim' (D + 1))),
          bias' D a = (∑ p : Fin (Θ.dim (D + 1)), M (Fin.cast dim'D1 a) p * Θ.bias D p) + b (Fin.cast dim'D1 a) := by
        intro a
        show (if h : D < D then (fun i => Θ.bias D (Fin.cast (dim'lt D h) i))
              else if h2 : D = D then
                (fun i => (∑ p : Fin (Θ.dim (D + 1)),
                    M (Fin.cast (by rw [h2]; exact dim'D1) i) p * Θ.bias D p)
                  + b (Fin.cast (by rw [h2]; exact dim'D1) i))
              else fun _ => 0) a
            = (∑ p : Fin (Θ.dim (D + 1)), M (Fin.cast dim'D1 a) p * Θ.bias D p) + b (Fin.cast dim'D1 a)
        rw [dif_neg (show ¬ (D < D) from by omega)]
        rw [dif_pos (show D = D from rfl)]
      have hkeyD := key D (le_refl D)
      have hii : Fin.cast dim'D1 (Fin.cast hout.symm i) = i := Fin.ext rfl
      have hL0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ' (D + 1) x' (Fin.cast hout.symm i)
          = (∑ q' : Fin (dim' D), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.weight' D (Fin.cast hout.symm i) q' * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ' D x' q') + bias' D (Fin.cast hout.symm i) := by
        show (if D < Θ'.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
            ((∑ q' : Fin (dim' D), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.weight' D (Fin.cast hout.symm i) q' * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ' D x' q') + bias' D (Fin.cast hout.symm i))
          = (∑ q' : Fin (dim' D), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.weight' D (Fin.cast hout.symm i) q' * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ' D x' q') + bias' D (Fin.cast hout.symm i)
        rw [if_neg (show ¬ (D < Θ'.depth) from by simp [Θ'])]
      have eL : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ' (D + 1) x' (Fin.cast hout.symm i)
          = (∑ c : Fin (Θ.dim D), (∑ p : Fin (Θ.dim (Θ.depth + 1)), M i p * Θ.weight D p c) * Θ.evalAux D x c)
            + (∑ p : Fin (Θ.dim (Θ.depth + 1)), M i p * Θ.bias D p) + b i := by
        rw [hL0]
        simp only [hwD, hbD, hkeyD, hii]
        rw [show (Fin.cast (dim'le D (le_refl D)) : Fin (dim' D) → Fin (Θ.dim D)) = Fin.cast dim'D from by
              funext q'; exact cirr (dim'le D (le_refl D)) dim'D q']
        rw [reindex dim'D (fun c => (M * Θ.weight D) i c * Θ.evalAux D x c)]
        simp only [Matrix.mul_apply]
        rw [← add_assoc]
      show PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ' (D + 1) x' (Fin.cast hout.symm i) = (∑ j : Fin (Θ.dim (Θ.depth + 1)), M i j * Θ.eval x j) + b i
      rw [eL, eR]
    ·
      have hprod' : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ' = (∏ j ∈ Finset.range D, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ' j) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ' D := by
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
        exact Finset.prod_range_succ (fun j => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ' j) D
      have hprodΘ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ = (∏ j ∈ Finset.range D, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ j) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ D := by
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
        exact Finset.prod_range_succ (fun j => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ j) D
      rw [hprod', hprodΘ]
      have hsub_nonneg : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (I : Finset (Fin p)) (J : Finset (Fin q)),
          0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm W I J := by
        intro p q W I J
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
        split_ifs with h
        · exact norm_nonneg _
        · exact le_refl 0
      have hM0 : 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm M := by
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm
        exact norm_nonneg _
      have hadmD : ∀ (I : Finset (Fin (Θ'.dim (D + 1)))), I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ' (D + 1) ↔ I = Finset.univ := by
        have h : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ' (D + 1) = {J : Finset (Fin (Θ'.dim (D + 1))) | J = Finset.univ} := by
          show (if D = Θ'.depth then {J : Finset (Fin (Θ'.dim (D + 1))) | J = Finset.univ}
            else {J : Finset (Fin (Θ'.dim (D + 1))) | ∀ i ∈ J, ∀ k ∈ J, i ≠ k → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ' D i ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ' D k)})
            = {J : Finset (Fin (Θ'.dim (D + 1))) | J = Finset.univ}
          rw [if_pos (show D = Θ'.depth from rfl)]
        intro I
        rw [h]
        exact Iff.rfl
      have admSet_nonempty : ∀ (Ψ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (n : ℕ), (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Ψ n).Nonempty := by
        intro Ψ n
        cases n with
        | zero => exact ⟨Finset.univ, rfl⟩
        | succ m =>
          show (if m = Ψ.depth then {I : Finset (Fin (Ψ.dim (m + 1))) | I = Finset.univ}
            else {I : Finset (Fin (Ψ.dim (m + 1))) | ∀ i ∈ I, ∀ k ∈ I, i ≠ k → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Ψ m i ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Ψ m k)}).Nonempty
          split_ifs with h
          · exact ⟨Finset.univ, rfl⟩
          · exact ⟨∅, by simp⟩
      have hmem_le_ssnp : ∀ (Ψ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (j : ℕ) (I : Finset (Fin (Ψ.dim (j + 1)))) (J : Finset (Fin (Ψ.dim j))),
          I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Ψ (j + 1) → J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Ψ j →
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Ψ.weight j) I J ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Ψ j := by
        intro Ψ j I J hI hJ
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
        set S : Set ℝ := {c : ℝ | ∃ (I : Finset (Fin (Ψ.dim (j + 1)))) (J : Finset (Fin (Ψ.dim j))),
            I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Ψ (j + 1) ∧ J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Ψ j ∧ c = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Ψ.weight j) I J}
        have hne : S.Nonempty := by
          obtain ⟨I', hI'⟩ := admSet_nonempty Ψ (j + 1)
          obtain ⟨J', hJ'⟩ := admSet_nonempty Ψ j
          exact ⟨_, I', J', hI', hJ', rfl⟩
        have hbdd : BddAbove S := by
          let fs : Finset ℝ := ((Finset.univ : Finset (Fin (Ψ.dim (j + 1)))).powerset.product
              (Finset.univ : Finset (Fin (Ψ.dim j))).powerset).image
              (fun p : Finset (Fin (Ψ.dim (j + 1))) × Finset (Fin (Ψ.dim j)) =>
                PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Ψ.weight j) p.1 p.2)
          have hfin : (↑fs : Set ℝ).Finite := Finset.finite_toSet fs
          refine BddAbove.mono ?_ hfin.bddAbove
          intro c hc
          obtain ⟨I', J', -, -, rfl⟩ := hc
          rw [Finset.mem_coe]
          simp only [fs]
          rw [Finset.mem_image]
          exact ⟨(I', J'), by simp, rfl⟩
        have hupper : ∀ x ∈ S, x ≤ sSup S := (Real.isLUB_sSup hne hbdd).1
        exact hupper _ ⟨I, J, hI, hJ, rfl⟩
      have hssnp_nn : ∀ (Ψ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (j : ℕ), 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Ψ j := by
        intro Ψ j
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
        set S : Set ℝ := {c : ℝ | ∃ (I : Finset (Fin (Ψ.dim (j + 1)))) (J : Finset (Fin (Ψ.dim j))),
            I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Ψ (j + 1) ∧ J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Ψ j ∧ c = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Ψ.weight j) I J}
        have hne : S.Nonempty := by
          obtain ⟨I, hI⟩ := admSet_nonempty Ψ (j + 1)
          obtain ⟨J, hJ⟩ := admSet_nonempty Ψ j
          exact ⟨_, I, J, hI, hJ, rfl⟩
        have hbdd : BddAbove S := by
          let fs : Finset ℝ := ((Finset.univ : Finset (Fin (Ψ.dim (j + 1)))).powerset.product
              (Finset.univ : Finset (Fin (Ψ.dim j))).powerset).image
              (fun p : Finset (Fin (Ψ.dim (j + 1))) × Finset (Fin (Ψ.dim j)) =>
                PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Ψ.weight j) p.1 p.2)
          have hfin : (↑fs : Set ℝ).Finite := Finset.finite_toSet fs
          refine BddAbove.mono ?_ hfin.bddAbove
          intro c hc
          obtain ⟨I, J, -, -, rfl⟩ := hc
          rw [Finset.mem_coe]
          simp only [fs]
          rw [Finset.mem_image]
          exact ⟨(I, J), by simp, rfl⟩
        have hupper : ∀ x ∈ S, x ≤ sSup S := (Real.isLUB_sSup hne hbdd).1
        obtain ⟨I, hI⟩ := admSet_nonempty Ψ (j + 1)
        obtain ⟨J, hJ⟩ := admSet_nonempty Ψ j
        have hmem : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Ψ.weight j) I J ∈ S := ⟨I, J, hI, hJ, rfl⟩
        exact le_trans (hsub_nonneg (Ψ.weight j) I J) (hupper _ hmem)
      have hssnpD : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ' D
          = sSup {c : ℝ | ∃ J : Finset (Fin (Θ'.dim D)), J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ' D ∧ c = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.weight' D) Finset.univ J} := by
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
        congr 1
        ext c
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨I, J, hI, hJ, hc⟩
          rw [hadmD I] at hI
          rw [hI] at hc
          exact ⟨J, hJ, hc⟩
        · rintro ⟨J, hJ, hc⟩
          exact ⟨Finset.univ, J, (hadmD Finset.univ).mpr rfl, hJ, hc⟩
      have hmat_mul : ∀ {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ),
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (A * B) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm B := by
        intro m n p A B
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm
        rw [Statlib.HighDim.MatrixAnalysis.toEuclideanLin_mul]
        have hcomp : LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B)
            = (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)).comp
                (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)) := by
          ext x
          rfl
        rw [hcomp]
        exact ContinuousLinearMap.opNorm_comp_le _ _
      have hmat_mul_gen : ∀ {m n l : Type} [Fintype m] [Fintype n] [DecidableEq n]
          [Fintype l] [DecidableEq l] (A : Matrix m n ℝ) (B : Matrix n l ℝ),
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (A * B) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm B := by
        intro m n l _ _ _ _ _ A B
        have h1 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (A * B) = _ := (Matrix.l2_opNorm_def (A * B)).symm
        have h2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A = _ := (Matrix.l2_opNorm_def A).symm
        have h3 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm B = _ := (Matrix.l2_opNorm_def B).symm
        rw [h1, h2, h3]
        exact Matrix.l2_opNorm_mul A B
      have hmat_row : ∀ {m' m N : Type} [Fintype m'] [Fintype m] [Fintype N] [DecidableEq N]
          (A : Matrix m N ℝ) (e : m' ≃ m),
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (A.submatrix (⇑e) id) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A := by
        intro m' m N _ _ _ _ A e
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm
        let P : EuclideanSpace ℝ m ≃ₗᵢ[ℝ] EuclideanSpace ℝ m' := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm
        have hPofLp : ∀ (z : EuclideanSpace ℝ m), (P z).ofLp = fun i' => z.ofLp (e i') := by
          intro z
          funext i'
          change ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm) z).ofLp i' = z.ofLp (e i')
          rw [LinearIsometryEquiv.piLpCongrLeft_apply]
          rfl
        have hconj : Matrix.toEuclideanLin (A.submatrix (⇑e) id)
            = (P : EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ m') ∘ₗ Matrix.toEuclideanLin A := by
          apply LinearMap.ext
          intro x
          refine WithLp.ofLp_injective 2 ?_
          funext i'
          rw [LinearMap.comp_apply]
          show (Matrix.toEuclideanLin (A.submatrix (⇑e) id) x).ofLp i' = (P (Matrix.toEuclideanLin A x)).ofLp i'
          rw [Matrix.ofLp_toEuclideanLin_apply, hPofLp, Matrix.ofLp_toEuclideanLin_apply]
          simp [Matrix.mulVec, Matrix.submatrix]
        rw [hconj]
        have hcomp : LinearMap.toContinuousLinearMap
              ((P : EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ m') ∘ₗ Matrix.toEuclideanLin A)
            = (LinearMap.toContinuousLinearMap (P : EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ m')).comp
                (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) := by
          ext x
          rfl
        rw [hcomp]
        apply ContinuousLinearMap.opNorm_ext _ _
        intro x
        rw [ContinuousLinearMap.comp_apply]
        exact P.norm_map _
      have hmat_col : ∀ {M N' N : Type} [Fintype M] [Fintype N'] [Fintype N] [DecidableEq N']
          [DecidableEq N] (A : Matrix M N ℝ) (e : N' ≃ N),
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (A.submatrix id (⇑e)) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A := by
        intro M N' N _ _ _ _ _ A e
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm
        let Q : EuclideanSpace ℝ N' ≃ₗᵢ[ℝ] EuclideanSpace ℝ N := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
        have hQofLp : ∀ (z : EuclideanSpace ℝ N'), (Q z).ofLp = fun k => z.ofLp (e.symm k) := by
          intro z
          funext k
          change ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e) z).ofLp k = z.ofLp (e.symm k)
          rw [LinearIsometryEquiv.piLpCongrLeft_apply]
          rfl
        have hconj : Matrix.toEuclideanLin (A.submatrix id (⇑e))
            = (Matrix.toEuclideanLin A) ∘ₗ (Q : EuclideanSpace ℝ N' →ₗ[ℝ] EuclideanSpace ℝ N) := by
          apply LinearMap.ext
          intro x
          refine WithLp.ofLp_injective 2 ?_
          funext i
          rw [LinearMap.comp_apply]
          show (Matrix.toEuclideanLin (A.submatrix id (⇑e)) x).ofLp i = (Matrix.toEuclideanLin A (Q x)).ofLp i
          simp only [Matrix.ofLp_toEuclideanLin_apply, hQofLp, Matrix.mulVec, Matrix.submatrix]
          show ∑ j' : N', A (id i) (e j') * x.ofLp j' = ∑ k : N, A i k * x.ofLp (e.symm k)
          rw [← Equiv.sum_comp e (fun k => A i k * x.ofLp (e.symm k))]
          apply Finset.sum_congr rfl
          intro j' _
          rw [Equiv.symm_apply_apply]
          rfl
        rw [hconj]
        have hcomp : LinearMap.toContinuousLinearMap
              (Matrix.toEuclideanLin A ∘ₗ (Q : EuclideanSpace ℝ N' →ₗ[ℝ] EuclideanSpace ℝ N))
            = (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)).comp
                (LinearMap.toContinuousLinearMap (Q : EuclideanSpace ℝ N' →ₗ[ℝ] EuclideanSpace ℝ N)) := by
          ext x
          rfl
        rw [hcomp]
        rw [show LinearMap.toContinuousLinearMap (Q : EuclideanSpace ℝ N' →ₗ[ℝ] EuclideanSpace ℝ N)
              = Q.toLinearIsometry.toContinuousLinearMap from rfl]
        rw [ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
      have hmat_rowcol : ∀ {m' m n' n : Type} [Fintype m'] [Fintype m] [Fintype n'] [Fintype n]
          [DecidableEq n'] [DecidableEq n] (A : Matrix m n ℝ) (e₁ : m' ≃ m) (e₂ : n' ≃ n),
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (A.submatrix (⇑e₁) (⇑e₂)) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A := by
        intro m' m n' n _ _ _ _ _ _ A e₁ e₂
        have hcomp : A.submatrix (⇑e₁) (⇑e₂) = (A.submatrix (⇑e₁) id).submatrix id (⇑e₂) := by
          ext i j
          rfl
        rw [hcomp, hmat_col (A.submatrix (⇑e₁) id) e₂, hmat_row A e₁]
  
      have hwD' : ∀ (a : Fin (dim' (D + 1))) (c : Fin (dim' D)),
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.weight' D a c = (M * Θ.weight D) (Fin.cast dim'D1 a) (Fin.cast dim'D c) := by
        intro a c
        show (if h : D < D then (Θ.weight D).submatrix (Fin.cast (dim'lt D h)) (Fin.cast (dim'lt' D h))
              else if h2 : D = D then
                (M * Θ.weight D).submatrix
                  (Fin.cast (by rw [h2]; exact dim'D1)) (Fin.cast (by rw [h2]; exact dim'D))
              else 0) a c
            = (M * Θ.weight D) (Fin.cast dim'D1 a) (Fin.cast dim'D c)
        rw [dif_neg (show ¬ (D < D) from by omega)]
        rw [dif_pos (show D = D from rfl)]
        simp only [Matrix.submatrix]
        rfl
      have hsubper : ∀ (J : Finset (Fin (dim' D))),
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.weight' D) Finset.univ J
            = (if (Finset.univ : Finset (Fin (dim' (D + 1)))).Nonempty ∧ J.Nonempty
                then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : ↥(Finset.univ : Finset (Fin (dim' (D + 1))))) (j : ↥J) =>
                  (M * Θ.weight D) (Fin.cast dim'D1 i) (Fin.cast dim'D j))
                else 0) := by
        intro J
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
        by_cases h : (Finset.univ : Finset (Fin (dim' (D + 1)))).Nonempty ∧ J.Nonempty
        · rw [if_pos h, if_pos h]
          have hfeq : (fun (i : ↥(Finset.univ : Finset (Fin (dim' (D + 1))))) (j : ↥J) => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.weight' D i j)
              = (fun (i : ↥(Finset.univ : Finset (Fin (dim' (D + 1))))) (j : ↥J) =>
                  (M * Θ.weight D) (Fin.cast dim'D1 i) (Fin.cast dim'D j)) := by
            funext i j
            exact hwD' i j
          rw [hfeq]
        · rw [if_neg h, if_neg h]
      have univ_mem_admD : (Finset.univ : Finset (Fin (Θ.dim (D + 1)))) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ (D + 1) := by
        show (Finset.univ : Finset (Fin (Θ.dim (D + 1)))) ∈
          (if D = Θ.depth then {J : Finset (Fin (Θ.dim (D + 1))) | J = Finset.univ}
            else {J : Finset (Fin (Θ.dim (D + 1))) | ∀ i ∈ J, ∀ k ∈ J, i ≠ k → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ D i ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ D k)})
        rw [if_pos (show D = Θ.depth from rfl)]
        simp
      have hWle : ∀ (J'' : Finset (Fin (Θ.dim D))), J'' ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ D →
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Θ.weight D) Finset.univ J'' ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ D := by
        intro J'' hJ''
        exact hmem_le_ssnp Θ D Finset.univ J'' univ_mem_admD hJ''
      let Mre : Matrix (↥(Finset.univ : Finset (Fin (dim' (D + 1))))) (Fin (Θ.dim (D + 1))) ℝ :=
        fun i k => M (Fin.cast dim'D1 (i : Fin (dim' (D + 1)))) k
      have hMre : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Mre = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm M := by
        let e₁ : ↥(Finset.univ : Finset (Fin (dim' (D + 1)))) ≃ Fin q :=
          { toFun := fun i => Fin.cast dim'D1 (i : Fin (dim' (D + 1)))
            invFun := fun l => ⟨Fin.cast dim'D1.symm l, Finset.mem_univ _⟩
            left_inv := fun i => Subtype.ext (Fin.ext rfl)
            right_inv := fun l => Fin.ext rfl }
        have hrw : Mre = M.submatrix (⇑e₁) id := rfl
        rw [hrw, hmat_row M e₁]
      have hw' : ∀ (j : ℕ) (hj : j < D) (i : Fin (dim' (j + 1))) (q : Fin (dim' j)),
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.weight' j i q = Θ.weight j (Fin.cast (dim'lt j hj) i) (Fin.cast (dim'lt' j hj) q) := by
        intro j hj i q
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.weight', Matrix.submatrix, dif_pos hj]
        rfl
      have hb' : ∀ (j : ℕ) (hj : j < D) (i : Fin (dim' (j + 1))),
          bias' j i = Θ.bias j (Fin.cast (dim'lt j hj) i) := by
        intro j hj i
        simp only [bias', dif_pos hj]
      have e_row_univ : Fin (Θ.dim (D + 1)) ≃ ↥(Finset.univ : Finset (Fin (Θ.dim (D + 1)))) :=
        { toFun := fun k => ⟨k, Finset.mem_univ k⟩
          invFun := fun i => i.1
          left_inv := fun k => rfl
          right_inv := fun i => Subtype.ext rfl }
      have hrowPair : ∀ (j : ℕ) (hj : j < D) (i : Fin (dim' (j + 1))),
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ' j i =
            (fun q => (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ j (Fin.cast (dim'lt j hj) i)).1 (Fin.cast (dim'lt' j hj) q),
             (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ j (Fin.cast (dim'lt j hj) i)).2) := by
        intro j hj i
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair
        refine Prod.ext ?_ ?_
        · funext q
          exact hw' j hj i q
        · exact hb' j hj i
      have hrowNeg : ∀ (j : ℕ) (hj : j < D) (i k : Fin (dim' (j + 1))),
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ j (Fin.cast (dim'lt j hj) i) = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ j (Fin.cast (dim'lt j hj) k)) →
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ' j i = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ' j k) := by
        intro j hj i k h
        rw [hrowPair j hj i, hrowPair j hj k, h]
        refine Prod.ext ?_ ?_
        · funext q; rfl
        · rfl
      have hcast_inj : Function.Injective (Fin.cast dim'D) :=
        fun a b h => Fin.ext (by simpa using congrArg Fin.val h)
      have hcast_surj : Function.Surjective (Fin.cast dim'D) :=
        fun b => ⟨Fin.cast dim'D.symm b, Fin.ext rfl⟩
      have hfin_image_univ :
          (Finset.univ : Finset (Fin (dim' D))).image (Fin.cast dim'D)
            = (Finset.univ : Finset (Fin (Θ.dim D))) := by
        ext a
        constructor
        · intro _; exact Finset.mem_univ a
        · intro _
          obtain ⟨b, hb⟩ := hcast_surj a
          exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩
      have htranspSucc : ∀ (m : ℕ) (hm : m < D) (J : Finset (Fin (dim' (m + 1)))),
          J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ' (m + 1) → J.image (Fin.cast (dim'lt m hm)) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ (m + 1) := by
        intro m hm J hJ
        have hJc : ∀ i ∈ J, ∀ k ∈ J, i ≠ k → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ' m i ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ' m k) := by
          have h := hJ
          simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet] at h
          rw [if_neg (show ¬ (m = Θ'.depth) from by
            have hm' : m < Θ.depth := hm
            rw [show Θ'.depth = Θ.depth from rfl]
            omega)] at h
          exact h
        have hne : ¬ (m = Θ.depth) := by have hm' : m < Θ.depth := hm; omega
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
        rw [if_neg hne]
        intro i hi k hk hik
        rw [Finset.mem_image] at hi hk
        obtain ⟨i0, hi0, rfl⟩ := hi
        obtain ⟨k0, hk0, rfl⟩ := hk
        intro heq
        exact hJc i0 hi0 k0 hk0 (fun h => hik (by rw [h])) (hrowNeg m hm i0 k0 heq)
      have htranspCol : ∀ (j : ℕ) (hj : j < D) (K : Finset (Fin (dim' j))),
          K ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ' j → K.image (Fin.cast (dim'lt' j hj)) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ j := by
        intro j
        rcases j with _ | m
        · intro hj K hK
          have hKu : K = Finset.univ := by
            have h := hK
            simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet] at h
            exact h
          subst hKu
          change (Finset.univ : Finset (Fin (dim' 0))).image (Fin.cast (dim'lt' 0 hj))
            = (Finset.univ : Finset (Fin (Θ.dim 0)))
          ext a
          constructor
          · intro _; exact Finset.mem_univ a
          · intro _
            exact Finset.mem_image.mpr ⟨Fin.cast (dim'lt' 0 hj).symm a, Finset.mem_univ _, Fin.ext rfl⟩
        · intro hj K hK
          have hm : m < D := by omega
          rw [show (Fin.cast (dim'lt' (m + 1) hj)) = (Fin.cast (dim'lt m hm)) from by
            funext k; exact Fin.ext rfl]
          exact htranspSucc m hm K hK
      have htranspGen : ∀ (n : ℕ) (hn : n ≤ D) (e : dim' n = Θ.dim n) (J : Finset (Fin (dim' n))),
          J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ' n → J.image (Fin.cast e) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ n := by
        intro n
        rcases n with _ | m
        · intro hn e J hJ
          have hJ' : J = Finset.univ := by
            have h := hJ
            simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet] at h
            exact h
          subst hJ'
          change (Finset.univ : Finset (Fin (dim' 0))).image (Fin.cast e)
            = (Finset.univ : Finset (Fin (Θ.dim 0)))
          ext a
          constructor
          · intro _; exact Finset.mem_univ a
          · intro _
            exact Finset.mem_image.mpr ⟨Fin.cast e.symm a, Finset.mem_univ _, Fin.ext rfl⟩
        · intro hn e J hJ
          have hm : m < D := by omega
          rw [show (Fin.cast e : Fin (dim' (m + 1)) → Fin (Θ.dim (m + 1))) = Fin.cast (dim'lt m hm) from by
            funext k; exact Fin.ext rfl]
          exact htranspSucc m hm J hJ
      have hmatOpNorm_empty : ∀ {m N : Type} [Fintype m] [Fintype N] [DecidableEq N]
          (A : Matrix m N ℝ), (∀ i : m, False) → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A = 0 := by
        intro m N _ _ _ A hem
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm
        have hf : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) = 0 := by
          ext x
          rename_i i
          exact (hem i).elim
        rw [hf, norm_zero]
  
      suffices h : (∏ j ∈ Finset.range D, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ' j) ≤ (∏ j ∈ Finset.range D, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ j) ∧
          (∀ J : Finset (Fin (Θ'.dim D)), J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ' D → J.Nonempty →
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : ↥(Finset.univ : Finset (Fin (dim' (D + 1))))) (j : ↥J) =>
              (M * Θ.weight D) (Fin.cast dim'D1 i) (Fin.cast dim'D j)) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm M * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ D) from by
        obtain ⟨hA, hPerOp⟩ := h
        have hPer : ∀ J : Finset (Fin (Θ'.dim D)), J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ' D →
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.weight' D) Finset.univ J ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm M * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ D := by
          intro J hJ
          rw [hsubper J]
          by_cases hc : (Finset.univ : Finset (Fin (dim' (D + 1)))).Nonempty ∧ J.Nonempty
          · rw [if_pos hc]
            exact hPerOp J hJ hc.2
          · rw [if_neg hc]
            exact mul_nonneg hM0 (hssnp_nn Θ D)
        have hB : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ' D ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm M * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ D := by
          rw [hssnpD]
          exact Real.sSup_le (fun x hx => by
            obtain ⟨J, hJ, rfl⟩ := hx
            exact hPer J hJ) (mul_nonneg hM0 (hssnp_nn Θ D))
        calc (∏ j ∈ Finset.range D, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ' j) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ' D
            ≤ (∏ j ∈ Finset.range D, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ j) * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm M * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ D) :=
              mul_le_mul hA hB (hssnp_nn Θ' D) (Finset.prod_nonneg (fun j _ => hssnp_nn Θ j))
          _ = ((∏ j ∈ Finset.range D, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ j) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ D) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm M := by ring
      refine ⟨?_, ?_⟩
      · by_cases hD0 : D = 0
        · simp [hD0]
        · apply Finset.prod_le_prod
          · intro j _
            exact hssnp_nn Θ' j
          · intro j hj
            have hj' : j < D := Finset.mem_range.mp hj
            unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
            apply Real.sSup_le
            · intro x hx
              obtain ⟨I, K, hI, hK, rfl⟩ := hx
              unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
              by_cases hc : I.Nonempty ∧ K.Nonempty
              · rw [if_pos hc]
                rw [show (fun (i : ↥I) (j_1 : ↥K) => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.weight' j ↑i ↑j_1)
                    = (fun (i : ↥I) (j_1 : ↥K) =>
                        Θ.weight j (Fin.cast (dim'lt j hj') ↑i)
                          (Fin.cast (dim'lt' j hj') ↑j_1)) from by
                  funext i j_1
                  exact hw' j hj' ↑i ↑j_1]
                have hc1_inj : Function.Injective (Fin.cast (dim'lt j hj')) :=
                  fun a b h => Fin.ext (by simpa using congrArg Fin.val h)
                have hc2_inj : Function.Injective (Fin.cast (dim'lt' j hj')) :=
                  fun a b h => Fin.ext (by simpa using congrArg Fin.val h)
                have hne : (I.image (Fin.cast (dim'lt j hj'))).Nonempty ∧ (K.image (Fin.cast (dim'lt' j hj'))).Nonempty := by
                  refine ⟨?_, ?_⟩
                  · obtain ⟨a, ha⟩ := hc.1
                    exact ⟨Fin.cast (dim'lt j hj') a, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
                  · obtain ⟨a, ha⟩ := hc.2
                    exact ⟨Fin.cast (dim'lt' j hj') a, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
                have hreind : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : ↥I) (j_1 : ↥K) => Θ.weight j (Fin.cast (dim'lt j hj') ↑i) (Fin.cast (dim'lt' j hj') ↑j_1))
                    = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Θ.weight j) (I.image (Fin.cast (dim'lt j hj'))) (K.image (Fin.cast (dim'lt' j hj'))) := by
                  let B : Matrix ↥(I.image (Fin.cast (dim'lt j hj'))) ↥(K.image (Fin.cast (dim'lt' j hj'))) ℝ :=
                    fun i' j' => Θ.weight j ↑i' ↑j'
                  let f1 : ↥I → ↥(I.image (Fin.cast (dim'lt j hj'))) :=
                    fun i => ⟨Fin.cast (dim'lt j hj') ↑i, Finset.mem_image.mpr ⟨↑i, i.2, rfl⟩⟩
                  have hf1 : Function.Bijective f1 := by
                    refine ⟨?_, ?_⟩
                    · intro a b hab
                      apply Subtype.ext
                      exact hc1_inj (congrArg (fun z : ↥(I.image (Fin.cast (dim'lt j hj'))) => (z : Fin (Θ.dim (j + 1)))) hab)
                    · intro b
                      obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp b.2
                      exact ⟨⟨a, ha⟩, Subtype.ext hae⟩
                  let f2 : ↥K → ↥(K.image (Fin.cast (dim'lt' j hj'))) :=
                    fun k => ⟨Fin.cast (dim'lt' j hj') ↑k, Finset.mem_image.mpr ⟨↑k, k.2, rfl⟩⟩
                  have hf2 : Function.Bijective f2 := by
                    refine ⟨?_, ?_⟩
                    · intro a b hab
                      apply Subtype.ext
                      exact hc2_inj (congrArg (fun z : ↥(K.image (Fin.cast (dim'lt' j hj'))) => (z : Fin (Θ.dim j))) hab)
                    · intro b
                      obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp b.2
                      exact ⟨⟨a, ha⟩, Subtype.ext hae⟩
                  let e1 : ↥I ≃ ↥(I.image (Fin.cast (dim'lt j hj'))) := Equiv.ofBijective f1 hf1
                  let e2 : ↥K ≃ ↥(K.image (Fin.cast (dim'lt' j hj'))) := Equiv.ofBijective f2 hf2
                  have hS : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Θ.weight j) (I.image (Fin.cast (dim'lt j hj'))) (K.image (Fin.cast (dim'lt' j hj'))) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm B := by
                    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
                    rw [if_pos hne]
                  rw [hS]
                  have hsub : B.submatrix (⇑e1) (⇑e2) = (fun (i : ↥I) (j_1 : ↥K) => Θ.weight j (Fin.cast (dim'lt j hj') ↑i) (Fin.cast (dim'lt' j hj') ↑j_1)) := by
                    ext i j_1
                    rfl
                  rw [← hsub]
                  exact hmat_rowcol B e1 e2
                exact le_trans (le_of_eq hreind) (hmem_le_ssnp Θ j (I.image (Fin.cast (dim'lt j hj'))) (K.image (Fin.cast (dim'lt' j hj'))) (htranspSucc j hj' I hI) (htranspCol j hj' K hK))
              · rw [if_neg hc]
                exact hssnp_nn Θ j
            · exact hssnp_nn Θ j
      · intro J hJ hJn
        let W : Matrix (Fin (Θ.dim (D + 1))) ↥J ℝ := fun k j => Θ.weight D k (Fin.cast dim'D ↑j)
        have hJimg_ne : (J.image (Fin.cast dim'D)).Nonempty := by
          obtain ⟨j, hj⟩ := hJn
          exact ⟨Fin.cast dim'D j, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩
        have hsubeq : (fun (i : ↥(Finset.univ : Finset (Fin (dim' (D + 1))))) (j : ↥J) =>
            (M * Θ.weight D) (Fin.cast dim'D1 ↑i) (Fin.cast dim'D ↑j)) = Mre * W := by
          ext i j
          simp only [Matrix.mul_apply]
          rfl
        rw [hsubeq]
        have hWbound : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm W ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ D := by
          by_cases huniv : (Finset.univ : Finset (Fin (Θ.dim (D + 1)))).Nonempty
          · have hJD : J.image (Fin.cast dim'D) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ D :=
              htranspGen D (le_refl D) dim'D J hJ
            let B : Matrix ↥(Finset.univ : Finset (Fin (Θ.dim (D + 1)))) ↥(J.image (Fin.cast dim'D)) ℝ :=
              fun i j => Θ.weight D ↑i ↑j
            let f1 : Fin (Θ.dim (D + 1)) → ↥(Finset.univ : Finset (Fin (Θ.dim (D + 1)))) :=
              fun k => ⟨k, Finset.mem_univ k⟩
            have hf1 : Function.Bijective f1 := by
              refine ⟨?_, ?_⟩
              · intro a b hab
                simpa [f1] using congrArg (fun z : ↥(Finset.univ : Finset (Fin (Θ.dim (D + 1)))) => (z : Fin (Θ.dim (D + 1)))) hab
              · intro b
                exact ⟨b.1, Subtype.ext rfl⟩
            let e1 : Fin (Θ.dim (D + 1)) ≃ ↥(Finset.univ : Finset (Fin (Θ.dim (D + 1)))) := Equiv.ofBijective f1 hf1
            let f2 : ↥J → ↥(J.image (Fin.cast dim'D)) :=
              fun j => ⟨Fin.cast dim'D ↑j, Finset.mem_image.mpr ⟨↑j, j.2, rfl⟩⟩
            have hf2 : Function.Bijective f2 := by
              refine ⟨?_, ?_⟩
              · intro a b hab
                apply Subtype.ext
                exact hcast_inj (congrArg (fun z : ↥(J.image (Fin.cast dim'D)) => (z : Fin (Θ.dim D))) hab)
              · intro b
                obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp b.2
                exact ⟨⟨a, ha⟩, Subtype.ext hae⟩
            let e2 : ↥J ≃ ↥(J.image (Fin.cast dim'D)) := Equiv.ofBijective f2 hf2
            have hS : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Θ.weight D) Finset.univ (J.image (Fin.cast dim'D)) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm B := by
              unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
              rw [if_pos ⟨huniv, hJimg_ne⟩]
            have hsub : B.submatrix (⇑e1) (⇑e2) = W := by
              ext k j
              rfl
            have hWre : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm W = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Θ.weight D) Finset.univ (J.image (Fin.cast dim'D)) := by
              rw [hS, ← hsub]
              exact hmat_rowcol B e1 e2
            rw [hWre]
            exact hWle (J.image (Fin.cast dim'D)) hJD
          · rw [hmatOpNorm_empty W (fun i => huniv ⟨i, Finset.mem_univ i⟩)]
            exact hssnp_nn Θ D
        calc PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (Mre * W)
            ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Mre * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm W := hmat_mul_gen Mre W
          _ = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm M * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm W := by rw [hMre]
          _ ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm M * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ D :=
              mul_le_mul_of_nonneg_left hWbound hM0
  have native_cross_statopia_math_node_1957021541_ef30e247 : ∀ {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin b) (Fin c) ℝ)
    (I : Finset (Fin a)) (J : Finset (Fin c)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (A * B) I J ≤
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm A I Finset.univ * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm B Finset.univ J := by
    intro a b c A B I J
    classical
    have hsub : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (I : Finset (Fin p))
        (J : Finset (Fin q)), I.Nonempty → J.Nonempty →
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm W I J = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : ↥I) (j : ↥J) => W i j) := by
      intro p q W I J hI hJ
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      split_ifs with h
      · rfl
      · exact absurd ⟨hI, hJ⟩ h
    have hzero : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (I : Finset (Fin p))
        (J : Finset (Fin q)), ¬(I.Nonempty ∧ J.Nonempty) → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm W I J = 0 := by
      intro p q W I J h
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      exact if_neg h
    have hnn : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (I : Finset (Fin p))
        (J : Finset (Fin q)), 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm W I J := by
      intro p q W I J
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      split_ifs with h
      · exact norm_nonneg _
      · exact le_rfl
    have hmul : ∀ {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq β]
        [Fintype γ] [DecidableEq γ] (M : Matrix α β ℝ) (N : Matrix β γ ℝ),
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (M * N) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm M * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm N := by
      intro α β γ _ _ _ _ _ M N
      have h := Matrix.l2_opNorm_mul M N
      rw [Matrix.l2_opNorm_def] at h
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm
      exact h
    have hmul' : ∀ {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq β]
        [Fintype γ] [DecidableEq γ] (M : Matrix α β ℝ) (N : Matrix β γ ℝ)
        (P : Matrix α γ ℝ), P = M * N → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm P ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm M * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm N := by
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
        have hA0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm A I Finset.univ = 0 :=
          hzero A I Finset.univ (fun h => hb h.2)
        have hB0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm B Finset.univ J = 0 :=
          hzero B Finset.univ J (fun h => hb h.1)
        have hC0 : (fun (i : ↥I) (j : ↥J) => (A * B) i j) = (0 : Matrix ↥I ↥J ℝ) := by
          ext i j
          simp [Matrix.mul_apply]
        rw [hsub (A * B) I J hIJ.1 hIJ.2, hC0, hA0, hB0]
        simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm]
    · rw [hzero (A * B) I J hIJ]
      exact mul_nonneg (hnn A I Finset.univ) (hnn B Finset.univ J)
  exact ⟨native_cross_statopia_math_node_4042412331_12f7e441,native_cross_statopia_math_node_154337137_0d6ae6e6,native_cross_statopia_math_node_2336719844_605fa483,native_cross_statopia_math_node_720897307_ffe20c39,native_cross_statopia_math_node_17601390_fc1ad531,native_cross_statopia_math_node_2227831066_4665857d,native_cross_statopia_math_node_4216339630_c544ce9f,native_cross_statopia_math_node_1957021541_ef30e247⟩
  /- @proof-region region.target-node.session.507a1467ffd20297 end -/

end

end Statlib.Imported

