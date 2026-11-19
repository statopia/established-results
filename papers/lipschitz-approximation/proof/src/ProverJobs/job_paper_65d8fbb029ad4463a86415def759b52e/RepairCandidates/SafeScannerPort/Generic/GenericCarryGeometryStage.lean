import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_c23e38b59a9142ed90d0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_da8a828e262d467f91bd
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_9ca1bdff0467425a8ba0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SafeScannerPort.CrossBundles.CrossBundle2
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SafeScannerPort.CrossBundles.CrossBundle3
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SafeScannerPort.CrossBundles.CrossBundle7
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SafeScannerPort.Generic.GenericCarryGeometryCore

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e




open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
private theorem native_cross_statopia_math_node_4042412331_12f7e441 : (∀ (Theta1 Theta2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (h12 : Theta1.dim (Theta1.depth + 1) = Theta2.dim 0),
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
                  | Sum.inr t => x (e.symm (Sum.inr t))))) := native_cross_bundle_2.1
private theorem native_cross_statopia_math_node_4105825865_994503f7 : ∀ (d : ℕ) (hd : 1 ≤ d) (ℓ : Fin d → ℕ) (k : Fin d) (a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)),
    
    (∀ x : ℝ, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0
        - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - x) 0
        = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - |x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero|) ∧
    
    (∀ x : ℝ, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x
        = max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - |x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero|)) ∧
    (∀ x : ℝ, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.neg ≤ x → x ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.pos →
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x
          = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0
              - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - x) 0) ∧
    (∀ x : ℝ, x ∉ Set.Icc (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.neg) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.pos) →
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x = 0) ∧
    (∀ x : ℝ, x ∉ Set.Ioo (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.neg) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.pos) →
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0
            - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - x) 0 ≤ 0) ∧
    
    (∀ x : ℝ, 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x) ∧
    (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2) ∧
    ({x : ℝ | PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x > 0}
        = Set.Ioo (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.neg) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.pos)) ∧
    
    Continuous (fun x : ℝ => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x) ∧
    
    (∀ x : ℝ, ∀ b b' : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k b x > 0 → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k b' x > 0 → b = b') ∧
    (∀ b b' : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k), b ≠ b' → (b : ℕ) % 2 = (b' : ℕ) % 2 →
        Disjoint (Set.Ioo (((b : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ((((b : ℕ) : ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k))
          (Set.Ioo (((b' : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ((((b' : ℕ) : ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k))) := native_cross_bundle_3.2.2.2.2.1
private theorem native_cross_statopia_math_node_686620753_29e3d6fb : (∀ (c t h : ℝ), 0 ≤ c → 0 < h →
        ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = 2) (h3 : Θ.dim 3 = 2)
          (hout : Θ.dim (Θ.depth + 1) = 2),
          (∀ j, j ≤ 3 → Θ.dim j ≤ 5) ∧
            (∀ (H z : ℝ), 0 ≤ H → z ∈ Set.Icc (0 : ℝ) 1 →
              (fun i : Fin 2 =>
                  Θ.eval (fun j : Fin (Θ.dim 0) => if (j : ℕ) = 0 then H else z)
                    (Fin.cast hout.symm i)) =
                fun i : Fin 2 =>
                  if (i : ℕ) = 0 then max H (c * max 0 (h / 2 - |z - t|)) else z) ∧
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤ Real.sqrt (1 + c ^ 2)) ∧
      (∀ (n : ℕ) (B : ℝ) (α β : Fin n → ℝ), 0 ≤ B → (∀ k, α k < β k) →
        ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = n + 1) (h3 : Θ.dim 3 = n + 1)
          (hout : Θ.dim (Θ.depth + 1) = n + 1),
          (∀ j, j ≤ 3 → Θ.dim j ≤ 2 * n + 2) ∧
            (∀ (H : ℝ) (z : Fin n → ℝ), 0 ≤ H → H ≤ B →
                (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
              (fun i : Fin (n + 1) =>
                  Θ.eval
                    (fun j : Fin (Θ.dim 0) =>
                      @Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z (Fin.cast h0 j))
                    (Fin.cast hout.symm i)) =
                @Fin.cons n (fun _ : Fin (n + 1) => ℝ)
                  (min H (∑ k : Fin n, (B / (β k - α k)) * max (β k - z k) 0)) z) ∧
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤
                Real.sqrt (1 + ∑ k : Fin n, (B / (β k - α k)) ^ 2)) ∧
      (∀ (n : ℕ) (c t h : ℝ) (M α β : Fin n → ℝ), 0 ≤ c → 0 < h → (∀ k, α k < β k) →
        (∀ k, 0 ≤ M k) →
        ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = n + 2) (h3 : Θ.dim 3 = n + 2)
          (hout : Θ.dim (Θ.depth + 1) = n + 2),
          (∀ j, j ≤ 3 → Θ.dim j ≤ 2 * n + 4) ∧
            (∀ (H y : ℝ) (z : Fin n → ℝ), 0 ≤ H → y ∈ Set.Icc (0 : ℝ) 1 →
                (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
              (fun i : Fin (n + 2) =>
                  Θ.eval
                    (fun j : Fin (Θ.dim 0) =>
                      @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H
                        (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) (Fin.cast h0 j))
                    (Fin.cast hout.symm i)) =
                @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ)
                  (max H
                    (c * max 0 (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (β k - z k) 0))
                  (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z)) ∧
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤
                Real.sqrt (1 + c ^ 2 + ∑ k : Fin n, (M k) ^ 2)) := native_cross_bundle_7.2.2.2


set_option autoImplicit false in
theorem source_carry_geometry_stage : ∀ (Carry : Type) [Fintype Carry] [DecidableEq Carry] (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ) (i0 : Fin d) (hi0 : (i0 : ℕ) = 0)
    (W M : ℕ) (hW : 5 ≤ W) (hWM : W + 3 ≤ M)
    (e : Fin W ≃
      ((Carry) ⊕
        ((({k : Fin d // k ≠ i0}) × Fin 2) ⊕ Fin d)))
    (Theta0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (ho0 : Theta0.dim (Theta0.depth + 1) = W)
    (hw0 : ∀ j : ℕ, j ≤ Theta0.depth + 1 → Theta0.dim j ≤ M),
    ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : Theta.dim 0 = Theta0.dim 0)
      (hout : Theta.dim (Theta.depth + 1) = W),
      Theta.depth = Theta0.depth + 2 * (∑ k : {k : Fin d // k ≠ i0}, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val) ∧
      (∀ j : ℕ, j ≤ Theta.depth + 1 → Theta.dim j ≤ M) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta0 *
          ∏ k : {k : Fin d // k ≠ i0}, (Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val)) ^ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val) ∧
      (∀ x : Fin (Theta0.dim 0) → ℝ,
        let v : Fin W → ℝ := fun q => Theta0.eval x (Fin.cast ho0.symm q)
        (∀ (carry : Carry),
            0 ≤ v (e.symm (Sum.inl carry))) →
        (∀ k : Fin d, v (e.symm (Sum.inr (Sum.inr k))) ∈ Set.Icc (0 : ℝ) 1) →
        (∀ (k : {k : Fin d // k ≠ i0}) (gam : Fin 2),
            v (e.symm (Sum.inr (Sum.inl (k, gam)))) = 0) →
        ∀ i : Fin W,
          Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
              (Fin.cast hout.symm i) =
            (match e i with
              | Sum.inl carry => v i
              | Sum.inr (Sum.inr k) => v i
              | Sum.inr (Sum.inl (k, gam)) =>
                  Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) (1 / 2) *
                    (∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val),
                      if (b : ℕ) % 2 = (gam : ℕ) then
                        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (v (e.symm (Sum.inr (Sum.inr k.val))))
                      else 0))) := by
  /- @proof-region region.target-node.session.6e406f495048ea9c begin -/
  intro Carry _ _ d hd ℓ i0 hi0 W M hW hWM e Theta0 ho0 hw0
  classical
  let tailIdx : ({k : Fin d // k ≠ i0}) × Fin 2 → Fin W :=
    fun kg => e.symm (Sum.inr (Sum.inl kg))
  let coordIdx : Fin d → Fin W := fun k => e.symm (Sum.inr (Sum.inr k))
  have tailIdx_injective : Function.Injective tailIdx := by
    intro a b h
    have h' : (Sum.inr (Sum.inl a) :
        (Carry) ⊕
          (({k : Fin d // k ≠ i0} × Fin 2) ⊕ Fin d)) = Sum.inr (Sum.inl b) :=
      e.symm.injective h
    simpa using h'
  have coordIdx_injective : Function.Injective coordIdx := by
    intro a b h
    have h' : (Sum.inr (Sum.inr a) :
        (Carry) ⊕
          (({k : Fin d // k ≠ i0} × Fin 2) ⊕ Fin d)) = Sum.inr (Sum.inr b) :=
      e.symm.injective h
    simpa using h'
  have tailIdx_ne_coordIdx : ∀ (kg : ({k : Fin d // k ≠ i0}) × Fin 2) (k : Fin d),
      tailIdx kg ≠ coordIdx k := by
    intro kg k h
    have h' : (Sum.inr (Sum.inl kg) :
        (Carry) ⊕
          (({k : Fin d // k ≠ i0} × Fin 2) ⊕ Fin d)) = Sum.inr (Sum.inr k) :=
      e.symm.injective h
    have h'' : (Sum.inl kg : ({k : Fin d // k ≠ i0} × Fin 2) ⊕ Fin d) = Sum.inr k :=
      Sum.inr.inj h'
    exact absurd h'' (by simp)
  have pair_equiv : ∀ (a₀ a₁ : Fin W), a₀ ≠ a₁ →
      ∃ (e' : Fin W ≃ Fin 2 ⊕ Fin (W - 2)),
        e' a₀ = Sum.inl (0 : Fin 2) ∧ e' a₁ = Sum.inl (1 : Fin 2) := by
    intro a₀ a₁ hne
    let p : Fin W → Prop := fun i => i = a₀ ∨ i = a₁
    have hp₀ : p a₀ := Or.inl rfl
    have hp₁ : p a₁ := Or.inr rfl
    have hne' : a₁ ≠ a₀ := fun h => hne h.symm
    let f : {a : Fin W // p a} → Fin 2 := fun x => if (x : Fin W) = a₀ then 0 else 1
    let e2 : {a : Fin W // p a} ≃ Fin 2 :=
      { toFun := f
        invFun := fun j => if (j : ℕ) = 0 then ⟨a₀, hp₀⟩ else ⟨a₁, hp₁⟩
        left_inv := by
          rintro ⟨x, hx⟩
          rcases hx with hx | hx
          · simp [f, hx]
          · simp [f, hx, hne']
        right_inv := by
          intro j
          fin_cases j
          · simp [f]
          · simp [f, hne'] }
    have hcard2 : Fintype.card {a : Fin W // p a} = 2 := by
      rw [Fintype.card_congr e2, Fintype.card_fin]
    have hcard3 : Fintype.card {a : Fin W // ¬ p a} = W - 2 := by
      rw [Fintype.card_subtype_compl p, hcard2, Fintype.card_fin]
    let e3 : {a : Fin W // ¬ p a} ≃ Fin (W - 2) :=
      Fintype.equivOfCardEq (by rw [hcard3, Fintype.card_fin])
    have key₀ : (Equiv.sumCompl p).symm a₀ = Sum.inl ⟨a₀, hp₀⟩ :=
      Equiv.sumCompl_symm_apply_of_pos hp₀
    have key₁ : (Equiv.sumCompl p).symm a₁ = Sum.inl ⟨a₁, hp₁⟩ :=
      Equiv.sumCompl_symm_apply_of_pos hp₁
    refine ⟨(Equiv.sumCompl p).symm.trans (Equiv.sumCongr e2 e3), ?_, ?_⟩
    · show (Equiv.sumCongr e2 e3) ((Equiv.sumCompl p).symm a₀) = Sum.inl (0 : Fin 2)
      rw [key₀]
      change Sum.inl (f ⟨a₀, hp₀⟩) = Sum.inl (0 : Fin 2)
      simp [f]
    · show (Equiv.sumCongr e2 e3) ((Equiv.sumCompl p).symm a₁) = Sum.inl (1 : Fin 2)
      rw [key₁]
      change Sum.inl (f ⟨a₁, hp₁⟩) = Sum.inl (1 : Fin 2)
      simp [f, hne']
  have hlevK_pos : ∀ k : Fin d, 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k := fun k => by
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK
    positivity
  have hmesh_pos : ∀ k : Fin d, 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k := fun k => by
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh
    exact inv_pos.mpr (by exact_mod_cast hlevK_pos k)
  let w : Fin d → ℝ := fun k => Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2)
  have w_eq_sqrt : ∀ k : Fin d, w k = Real.sqrt (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) := fun k => by
    show Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) = Real.sqrt (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)
    exact (Real.sqrt_eq_rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)).symm
  have w_sq : ∀ k : Fin d, (w k) ^ 2 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k := fun k => by
    rw [w_eq_sqrt k]
    exact Real.sq_sqrt (le_of_lt (hmesh_pos k))
  let par : (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) → Fin 2 :=
    fun k b => ⟨(b : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
  have par_val : ∀ (k : Fin d) (b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)), ((par k b : Fin 2) : ℕ) = (b : ℕ) % 2 :=
    fun k b => rfl
  have fin2_if : ∀ x : Fin 2, (if (x : ℕ) = 0 then (0 : Fin 2) else 1) = x := by
    intro x
    fin_cases x <;> simp
  have hsqrt_ge_one : ∀ k : Fin d, 1 ≤ Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) := fun k => by
    have h : (1 : ℝ) ≤ 1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k := by linarith [hmesh_pos k]
    exact Real.one_le_sqrt.mpr h
  have hmax_sqrt : ∀ k : Fin d, max 1 (Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)) = Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) :=
    fun k => max_eq_right (hsqrt_ge_one k)
  have hW2 : 2 ≤ W := by omega
  have hWsub : W - 2 + 2 = W := by omega
  have hsymm_pair : ∀ (a₀ a₁ : Fin W) (e' : Fin W ≃ Fin 2 ⊕ Fin (W - 2)),
      e' a₀ = Sum.inl (0 : Fin 2) → e' a₁ = Sum.inl (1 : Fin 2) →
      e'.symm (Sum.inl (0 : Fin 2)) = a₀ ∧ e'.symm (Sum.inl (1 : Fin 2)) = a₁ := by
    intro a₀ a₁ e' h0 h1
    constructor
    · apply e'.injective
      simp [h0]
    · apply e'.injective
      simp [h1]
  have parStep : ∀ (k : {k : Fin d // k ≠ i0}) (b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val)),
      ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (h0 : Θ.dim 0 = W) (hout : Θ.dim (Θ.depth + 1) = W),
        Θ.depth = 2 ∧ (∀ j : ℕ, j ≤ Θ.depth + 1 → Θ.dim j ≤ M) ∧
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤ Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) ∧
        ∀ (u : Fin W → ℝ), (∀ i : Fin W, 0 ≤ u i) →
          u (coordIdx k.val) ∈ Set.Icc (0 : ℝ) 1 →
          ∀ i : Fin W,
            Θ.eval (fun j : Fin (Θ.dim 0) => u (Fin.cast h0 j)) (Fin.cast hout.symm i) =
              if i = tailIdx (k, par k.val b) then
                max (u (tailIdx (k, par k.val b)))
                  (w k.val * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (u (coordIdx k.val)))
              else u i := by
    intro k b
    set a₀ : Fin W := tailIdx (k, par k.val b) with ha₀
    set a₁ : Fin W := coordIdx k.val with ha₁
    obtain ⟨T, hTd, hT0, hT3, hTout, hTdims, hTval, hTsnp⟩ :=
      (native_cross_statopia_math_node_686620753_29e3d6fb).1 (w k.val)
        (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k.val b PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val)
        (Real.rpow_nonneg (le_of_lt (hmesh_pos k.val)) _) (hmesh_pos k.val)
    have hTsnp' : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) := by
      rw [w_sq k.val] at hTsnp
      exact hTsnp
    have hTW : ∀ j : ℕ, j ≤ T.depth + 1 → T.dim j ≤ W := by
      intro j hj
      have h5 := hTdims j (by omega)
      omega
    have hne : a₀ ≠ a₁ := by
      rw [ha₀, ha₁]
      exact tailIdx_ne_coordIdx (k, par k.val b) k.val
    obtain ⟨e', he'0, he'1⟩ := pair_equiv a₀ a₁ hne
    obtain ⟨hs0, hs1⟩ := hsymm_pair a₀ a₁ e' he'0 he'1
    obtain ⟨Θ, hdepth, hin, hout, hdim_eq, hdim_bound, hfac, hsnp, hval⟩ :=
      (native_cross_statopia_math_node_4042412331_12f7e441).2 2 W hW2 T hT0 hTout hTW e'
    refine ⟨Θ, hin, hout, ?_, ?_, ?_, ?_⟩
    · rw [hdepth, hTd]
    · intro j hj
      have hsup : (Finset.range (T.depth + 2)).sup T.dim ≤ 5 := by
        refine Finset.sup_le (fun i hi => ?_)
        rw [Finset.mem_range] at hi
        exact hTdims i (by omega)
      have hb := hdim_bound j
      omega
    · exact le_trans hsnp (max_le (hsqrt_ge_one k.val) hTsnp')
    · intro u hu huz i
      have hcomp : ∀ t : Fin (W - 2), 0 ≤ u (e'.symm (Sum.inr t)) := fun t => hu _
      rw [hval u hcomp i]
      rcases hei : e' i with a | t
      · have hcast : ∀ j : Fin (T.dim 0),
            (if (j : ℕ) = 0 then (0 : Fin 2) else 1) = Fin.cast hT0 j := by
          intro j
          have h1 := fin2_if (Fin.cast hT0 j)
          have h2 : ((Fin.cast hT0 j : Fin 2) : ℕ) = (j : ℕ) := by simp
          rw [h2] at h1
          exact h1
        have hinp : (fun j : Fin (T.dim 0) => u (e'.symm (Sum.inl (Fin.cast hT0 j))))
            = fun j : Fin (T.dim 0) => if (j : ℕ) = 0 then u a₀ else u a₁ := by
          funext j
          rw [← hcast j]
          by_cases hj : (j : ℕ) = 0
          · simp [hj, hs0]
          · simp [hj, hs1]
        rw [hinp]
        have hTv := congrFun (hTval (u a₀) (u a₁) (hu a₀) huz) a
        have htent : max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val / 2 - |u a₁ - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k.val b PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero|)
            = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (u a₁) :=
          ((native_cross_statopia_math_node_4105825865_994503f7 d (by omega) ℓ k.val b).2.1 (u a₁)).symm
        rw [htent] at hTv
        show T.eval (fun j : Fin (T.dim 0) => if (j : ℕ) = 0 then u a₀ else u a₁)
            (Fin.cast hTout.symm a) =
          (if i = a₀ then max (u a₀) (w k.val * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (u a₁)) else u i)
        rw [hTv]
        fin_cases a
        · have hi : i = a₀ := by
            have h2 : e' i = e' a₀ := by
              rw [hei]
              simpa using he'0.symm
            exact e'.injective h2
          simp [hi]
        · have hi : i = a₁ := by
            have h2 : e' i = e' a₁ := by
              rw [hei]
              simpa using he'1.symm
            exact e'.injective h2
          have hne' : a₁ ≠ a₀ := fun h => hne h.symm
          simp [hi, hne']
      · have hsymm : e'.symm (Sum.inr t) = i := by
          rw [← hei]
          simp
        show u (e'.symm (Sum.inr t)) =
          (if i = a₀ then max (u a₀) (w k.val * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (u a₁)) else u i)
        rw [hsymm]
        have hne2 : i ≠ a₀ := by
          intro h
          rw [h, he'0] at hei
          exact absurd hei (by simp)
        simp [hne2]
  have hssnp_nonneg : ∀ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (j : ℕ), 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ j := by
    intro Θ j
    refine Real.sSup_nonneg ?_
    rintro c ⟨I, J, hI, hJ, rfl⟩
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
    split_ifs with h
    · exact norm_nonneg _
    · exact le_refl 0
  have hprod_nonneg : ∀ Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN, 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ := fun Θ =>
    Finset.prod_nonneg (fun j _ => hssnp_nonneg Θ j)
  have hstep : ∀ (k : {k : Fin d // k ≠ i0}) (b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val)) (gam : Fin 2),
      (gam : ℕ) = (b : ℕ) % 2 →
      ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (h0 : Θ.dim 0 = W) (hout : Θ.dim (Θ.depth + 1) = W),
        Θ.depth = 2 ∧
        (∀ j : ℕ, j ≤ Θ.depth + 1 → Θ.dim j ≤ M) ∧
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤ Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) ∧
        ∀ (u : Fin W → ℝ), (∀ i : Fin W, 0 ≤ u i) →
          u (e.symm (Sum.inr (Sum.inr k.val))) ∈ Set.Icc (0 : ℝ) 1 →
          ∀ i : Fin W,
            Θ.eval (fun j : Fin (Θ.dim 0) => u (Fin.cast h0 j)) (Fin.cast hout.symm i) =
              if i = e.symm (Sum.inr (Sum.inl (k, gam))) then
                max (u (e.symm (Sum.inr (Sum.inl (k, gam)))))
                  (Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) (1 / 2) *
                    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (u (e.symm (Sum.inr (Sum.inr k.val)))))
              else u i := by
    intro k b gam hgam
    have hg : par k.val b = gam := Fin.ext (by rw [par_val k.val b]; exact hgam.symm)
    obtain ⟨Θ, h0, hout, hd, hdm, hsn, hv⟩ := parStep k b
    refine ⟨Θ, h0, hout, hd, hdm, hsn, ?_⟩
    intro u hu huz i
    have hv' := hv u hu huz i
    rw [hg] at hv'
    rw [show tailIdx (k, gam) = e.symm (Sum.inr (Sum.inl (k, gam))) from rfl,
      show coordIdx k.val = e.symm (Sum.inr (Sum.inr k.val)) from rfl] at hv'
    exact hv'
  obtain ⟨ΘT, hinT, houtT, hdepT, hdimT, hsnpT, hvalT⟩ :=
    source_carry_geometry_core Carry d hd ℓ i0 hi0 W M hW hWM e
      (native_cross_statopia_math_node_4042412331_12f7e441).1 hstep
  obtain ⟨Theta, hdepth, hin, hmid, hout, hdim_low, hdim_high, hwid, hsnp, hval⟩ :=
    (native_cross_statopia_math_node_4042412331_12f7e441).1 Theta0 ΘT (ho0.trans hinT.symm)
  have hs0 : (Finset.range (Theta0.depth + 2)).sup Theta0.dim ≤ M := by
    refine Finset.sup_le (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    exact hw0 i (by omega)
  have hsT : (Finset.range (ΘT.depth + 2)).sup ΘT.dim ≤ M := by
    refine Finset.sup_le (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    exact hdimT i (by omega)
  refine ⟨Theta, hin, hout.trans houtT, ?_, ?_, ?_, ?_⟩
  · rw [hdepth, hdepT]
  · intro j hj
    have hmax := max_le hs0 hsT
    have hb := hwid j hj
    omega
  · exact le_trans hsnp (mul_le_mul_of_nonneg_left hsnpT (hprod_nonneg Theta0))
  · intro x v
    have hv : v = fun q : Fin W => Theta0.eval x (Fin.cast ho0.symm q) := rfl
    rw [hv]
    intro hH1 hH2 hH3 i
    have hnn : ∀ q : Fin W, 0 ≤ (fun q : Fin W => Theta0.eval x (Fin.cast ho0.symm q)) q := by
      intro q
      have hq : q = e.symm (e q) := (e.symm_apply_apply q).symm
      rcases hcase : e q with carry | hrest
      · rw [hq, hcase]
        exact hH1 carry
      · rcases hcase2 : hrest with kg | k
        · obtain ⟨k', gam'⟩ := kg
          rw [hq, hcase, hcase2]
          exact le_of_eq (hH3 k' gam').symm
        · rw [hq, hcase, hcase2]
          exact (hH2 k).1
    have hcoord : ∀ k : Fin d,
        (fun q : Fin W => Theta0.eval x (Fin.cast ho0.symm q)) (e.symm (Sum.inr (Sum.inr k)))
          ∈ Set.Icc (0 : ℝ) 1 := fun k => hH2 k
    have hzero : ∀ (k : {k : Fin d // k ≠ i0}) (gam : Fin 2),
        (fun q : Fin W => Theta0.eval x (Fin.cast ho0.symm q))
          (e.symm (Sum.inr (Sum.inl (k, gam)))) = 0 := fun k gam => hH3 k gam
    have hT := hvalT (fun q : Fin W => Theta0.eval x (Fin.cast ho0.symm q)) hnn hcoord hzero i
    have hcomp := hval x (Fin.cast houtT.symm i)
    have hcast2 : (Fin.cast (hout.trans houtT).symm i : Fin (Theta.dim (Theta.depth + 1)))
        = Fin.cast hout.symm (Fin.cast houtT.symm i) := by
      apply Fin.ext
      simp
    have hcc : ∀ q : Fin (ΘT.dim 0), Fin.cast ho0.symm (Fin.cast hinT q)
        = (Fin.cast (ho0.trans hinT.symm).symm q : Fin (Theta0.dim (Theta0.depth + 1))) := by
      intro q
      apply Fin.ext
      simp
    have hfun : (fun q : Fin (ΘT.dim 0) => Theta0.eval x (Fin.cast (ho0.trans hinT.symm).symm q))
        = fun q : Fin (ΘT.dim 0) => Theta0.eval x (Fin.cast ho0.symm (Fin.cast hinT q)) := by
      funext q
      rw [hcc q]
    rw [hcast2, hcomp, hfun]
    exact hT
  /- @proof-region region.target-node.session.6e406f495048ea9c end -/

end
end Statlib.Imported

#print axioms Statlib.Imported.source_carry_geometry_stage

