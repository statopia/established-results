import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_c23e38b59a9142ed90d0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_da8a828e262d467f91bd
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_9ca1bdff0467425a8ba0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SafeScannerPort.CrossBundles.CrossBundle3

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
private theorem native_cross_statopia_math_node_223618666_151d41a5 : ∀ (d : ℕ) (hd : 2 ≤ d)
    (ℓ : Fin d → ℕ) (k : Fin d)
    (Y : Fin 2 → ℕ → ℝ → ℝ)
    (hY0 : ∀ (γ : Fin 2) (x : ℝ), Y γ 0 x = 0)
    (hYstep : ∀ (n : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (γ : Fin 2) (x : ℝ),
      Y γ ((n : ℕ) + 1) x =
        if (n : ℕ) % 2 = (γ : ℕ) then
          max (Y γ (n : ℕ) x)
            (Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) *
              (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k n PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0
                - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k n PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - x) 0))
        else Y γ (n : ℕ) x),
    (∀ (n : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (γ : Fin 2) (x : ℝ),
      Y γ ((n : ℕ) + 1) x =
        Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) *
          ∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k),
            if (b : ℕ) ≤ (n : ℕ) ∧ (b : ℕ) % 2 = (γ : ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k b x else 0) ∧
    (∀ (n : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (γ : Fin 2) (x : ℝ),
      0 ≤ Y γ ((n : ℕ) + 1) x ∧
        Y γ ((n : ℕ) + 1) x ≤ Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2) ∧
    (∀ (a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (γ : Fin 2) (x : ℝ),
      (a : ℕ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k < x →
        x < ((a : ℕ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k →
          Y γ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) x =
            if (a : ℕ) % 2 = (γ : ℕ) then Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x else 0) ∧
    (∀ (γ : Fin 2) (b : ℕ), b ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k → Y γ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) ((b : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) = 0) := native_cross_bundle_3.2.2.2.2.2.1


set_option autoImplicit false in
theorem source_carry_geometry_core : ∀ (Carry : Type) [Fintype Carry] [DecidableEq Carry] (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ) (i0 : Fin d) (hi0 : (i0 : ℕ) = 0)
    (W M : ℕ) (hW : 5 ≤ W) (hWM : W + 3 ≤ M)
    (e : Fin W ≃ ((Carry) ⊕
        ((({k : Fin d // k ≠ i0}) × Fin 2) ⊕ Fin d)))
    (hcompose : ∀ (Theta1 Theta2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
        (h12 : Theta1.dim (Theta1.depth + 1) = Theta2.dim 0),
      ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Theta.depth = Theta1.depth + Theta2.depth)
        (hin : Theta.dim 0 = Theta1.dim 0)
        (hmid : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
        (hout : Theta.dim (Theta.depth + 1) = Theta2.dim (Theta2.depth + 1)),
        (∀ j : ℕ, j ≤ Theta1.depth → Theta.dim j = Theta1.dim j) ∧
        (∀ t : ℕ, t ≤ Theta2.depth → Theta.dim (Theta1.depth + 1 + t) = Theta2.dim (t + 1)) ∧
        (∀ j : ℕ, j ≤ Theta.depth + 1 →
          Theta.dim j ≤ max ((Finset.range (Theta1.depth + 2)).sup Theta1.dim)
            ((Finset.range (Theta2.depth + 2)).sup Theta2.dim)) ∧
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta1 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta2 ∧
        (∀ (x : Fin (Theta1.dim 0) → ℝ) (i : Fin (Theta2.dim (Theta2.depth + 1))),
          Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
              (Fin.cast hout.symm i) =
            Theta2.eval (fun q : Fin (Theta2.dim 0) =>
              Theta1.eval x (Fin.cast h12.symm q)) i))
    (hstep : ∀ (k : {k : Fin d // k ≠ i0}) (b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val)) (gam : Fin 2),
      (gam : ℕ) = (b : ℕ) % 2 →
      ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (h0 : Theta.dim 0 = W) (hout : Theta.dim (Theta.depth + 1) = W),
        Theta.depth = 2 ∧
        (∀ j : ℕ, j ≤ Theta.depth + 1 → Theta.dim j ≤ M) ∧
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) ∧
        ∀ (u : Fin W → ℝ), (∀ i : Fin W, 0 ≤ u i) →
          u (e.symm (Sum.inr (Sum.inr k.val))) ∈ Set.Icc (0 : ℝ) 1 →
          ∀ i : Fin W,
            Theta.eval (fun j : Fin (Theta.dim 0) => u (Fin.cast h0 j))
                (Fin.cast hout.symm i) =
              if i = e.symm (Sum.inr (Sum.inl (k, gam))) then
                max (u (e.symm (Sum.inr (Sum.inl (k, gam)))))
                  (Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) (1 / 2) *
                    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (u (e.symm (Sum.inr (Sum.inr k.val)))))
              else u i),
    ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : Theta.dim 0 = W) (hout : Theta.dim (Theta.depth + 1) = W),
      Theta.depth = 2 * (∑ k : {k : Fin d // k ≠ i0}, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val) ∧
      (∀ j : ℕ, j ≤ Theta.depth + 1 → Theta.dim j ≤ M) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤
        ∏ k : {k : Fin d // k ≠ i0}, (Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val)) ^ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val) ∧
      ∀ (u : Fin W → ℝ), (∀ i : Fin W, 0 ≤ u i) →
        (∀ k : Fin d, u (e.symm (Sum.inr (Sum.inr k))) ∈ Set.Icc (0 : ℝ) 1) →
        (∀ (k : {k : Fin d // k ≠ i0}) (gam : Fin 2),
          u (e.symm (Sum.inr (Sum.inl (k, gam)))) = 0) →
        ∀ i : Fin W,
          Theta.eval (fun j : Fin (Theta.dim 0) => u (Fin.cast hin j))
              (Fin.cast hout.symm i) =
            (match e i with
              | Sum.inl carry => u i
              | Sum.inr (Sum.inr k) => u i
              | Sum.inr (Sum.inl (k, gam)) =>
                  Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) (1 / 2) *
                    (∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val),
                      if (b : ℕ) % 2 = (gam : ℕ) then
                        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (u (e.symm (Sum.inr (Sum.inr k.val))))
                      else 0)) := by
  /- @proof-region region.target-node.session.72333f27dfa39fcd begin -/
  intro Carry _ _ d hd ℓ i0 hi0 W M hW hWM e hcompose hstep
  classical
  let coord : Fin d → Fin W := fun k => e.symm (Sum.inr (Sum.inr k))
  let tl : {k : Fin d // k ≠ i0} → Fin 2 → Fin W := fun k γ => e.symm (Sum.inr (Sum.inl (k, γ)))
  have hcoord_inj : Function.Injective coord := by
    intro k k' h
    have h2 : e (coord k) = e (coord k') := congrArg e h
    simp only [coord, Equiv.apply_symm_apply] at h2
    exact Sum.inr_injective (Sum.inr_injective h2)
  have htl_eq : ∀ (k k' : {k : Fin d // k ≠ i0}) (γ γ' : Fin 2),
      tl k γ = tl k' γ' ↔ (k, γ) = (k', γ') := by
    intro k k' γ γ'
    constructor
    · intro h
      have h2 : e (tl k γ) = e (tl k' γ') := congrArg e h
      simp only [tl, Equiv.apply_symm_apply] at h2
      exact Sum.inl_injective (Sum.inr_injective h2)
    · intro h
      simp only [tl, h]
  have htl_ne_coord : ∀ (k : {k : Fin d // k ≠ i0}) (k' : Fin d) (γ : Fin 2),
      tl k γ ≠ coord k' := by
    intro k k' γ h
    have h2 : e (tl k γ) = e (coord k') := congrArg e h
    simp only [tl, coord, Equiv.apply_symm_apply] at h2
    have h3 : Sum.inl (k, γ) = Sum.inr k' := Sum.inr_injective h2
    cases h3
  have htl01 : ∀ k : {k : Fin d // k ≠ i0}, tl k (0 : Fin 2) ≠ tl k (1 : Fin 2) := by
    intro k h
    have h3 : (0 : Fin 2) = 1 := congrArg Prod.snd ((htl_eq k k 0 1).mp h)
    have h4 : (0 : ℕ) = 1 := congrArg Fin.val h3
    exact Nat.zero_ne_one h4
  have hmesh_nonneg : ∀ k : Fin d, 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k := by
    intro k
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  let ww : Fin d → ℝ := fun k => Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2)
  have hww_nonneg : ∀ k : Fin d, 0 ≤ ww k := by
    intro k
    exact Real.rpow_nonneg (hmesh_nonneg k) _
  have hlevKpos : ∀ k : Fin d, 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k := by
    intro k
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK
    positivity
  let tfun : Fin d → ℕ → ℝ := fun k n =>
    if h : n < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k ⟨n, h⟩ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero else 0
  let Y : (k : Fin d) → Fin 2 → ℕ → ℝ → ℝ := fun k γ =>
    Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 0)
      (fun n ih x =>
        if n % 2 = (γ : ℕ) then
          max (ih x) (ww k * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (x - tfun k n) 0 - max (tfun k n - x) 0))
        else ih x)
  have hY0 : ∀ (k : Fin d) (γ : Fin 2) (x : ℝ), Y k γ 0 x = 0 := by
    intro k γ x; rfl
  have htfun : ∀ (k : Fin d) (n : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)), tfun k (n : ℕ) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k n PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero := by
    intro k n
    show (if h : (n : ℕ) < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k ⟨(n : ℕ), h⟩ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero else 0)
        = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k n PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero
    rw [dif_pos n.isLt]
  have hYstep_t : ∀ (k : Fin d) (n : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (γ : Fin 2) (x : ℝ),
      Y k γ ((n : ℕ) + 1) x =
        if (n : ℕ) % 2 = (γ : ℕ) then
          max (Y k γ (n : ℕ) x)
            (ww k * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (x - tfun k (n : ℕ)) 0
              - max (tfun k (n : ℕ) - x) 0))
        else Y k γ (n : ℕ) x := by
    intro k n γ x
    rfl
  have hYstep : ∀ (k : Fin d) (n : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (γ : Fin 2) (x : ℝ),
      Y k γ ((n : ℕ) + 1) x =
        if (n : ℕ) % 2 = (γ : ℕ) then
          max (Y k γ (n : ℕ) x)
            (ww k * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k n PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0
              - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k n PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - x) 0))
        else Y k γ (n : ℕ) x := by
    intro k n γ x
    rw [hYstep_t k n γ x, htfun k n]
  have hdep : ∀ (k : Fin d),
      (∀ (n : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (γ : Fin 2) (x : ℝ),
        Y k γ ((n : ℕ) + 1) x =
          ww k * ∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k),
            if (b : ℕ) ≤ (n : ℕ) ∧ (b : ℕ) % 2 = (γ : ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k b x else 0) ∧
      (∀ (n : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (γ : Fin 2) (x : ℝ),
        0 ≤ Y k γ ((n : ℕ) + 1) x) := by
    intro k
    have h := native_cross_statopia_math_node_223618666_151d41a5 d hd ℓ k (Y k) (hY0 k) (hYstep k)
    exact ⟨h.1, fun n γ x => (h.2.1 n γ x).1⟩
  have htent_nonneg : ∀ (k : Fin d) (b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (x : ℝ), 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k b x := by
    intro k b x
    exact (native_cross_statopia_math_node_4105825865_994503f7 d (by omega) ℓ k b).2.2.2.2.2.1 x
  have chain : ∀ (k : {k : Fin d // k ≠ i0}) (n : ℕ), 1 ≤ n → n ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val →
      ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (h0 : Theta.dim 0 = W) (hout : Theta.dim (Theta.depth + 1) = W),
        Theta.depth = 2 * n ∧
        (∀ j : ℕ, j ≤ Theta.depth + 1 → Theta.dim j ≤ M) ∧
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ (Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val)) ^ n ∧
        ∀ (u : Fin W → ℝ), (∀ i : Fin W, 0 ≤ u i) →
          u (coord k.val) ∈ Set.Icc (0 : ℝ) 1 →
          u (tl k 0) = 0 → u (tl k 1) = 0 →
          ∀ i : Fin W,
            Theta.eval (fun j : Fin (Theta.dim 0) => u (Fin.cast h0 j))
                (Fin.cast hout.symm i) =
              if i = tl k 0 then Y k.val 0 n (u (coord k.val))
              else if i = tl k 1 then Y k.val 1 n (u (coord k.val))
              else u i := by
    intro k n
    induction n with
    | zero => intro hn1 _; omega
    | succ m ih =>
      intro hn1 hnk
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        have hKpos : 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val := by omega
        let b0 : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val) := ⟨0, hKpos⟩
        have hb0val : (b0 : ℕ) = 0 := rfl
        have hpar : ((0 : Fin 2) : ℕ) = (b0 : ℕ) % 2 := by simp [b0]
        obtain ⟨Step, h0Step, houtStep, hdepthStep, hwidStep, hnormStep, hvalStep⟩ := hstep k b0 (0 : Fin 2) hpar
        refine ⟨Step, h0Step, houtStep, ?_, hwidStep, ?_, ?_⟩
        · omega
        · simpa using hnormStep
        · intro u hu hcoord htl0 htl1 i
          simp only [Nat.succ_eq_add_one, Nat.zero_add]
          have hfa : (if (b0 : ℕ) ≤ 0 ∧ (b0 : ℕ) % 2 = 0 then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b0 (u (coord k.val)) else 0)
              = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b0 (u (coord k.val)) := by simp [b0]
          have hs : (∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val),
                (if (b : ℕ) ≤ 0 ∧ (b : ℕ) % 2 = 0 then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (u (coord k.val)) else 0))
              = (if (b0 : ℕ) ≤ 0 ∧ (b0 : ℕ) % 2 = 0 then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b0 (u (coord k.val)) else 0) := by
            apply Finset.sum_eq_single b0
            · intro b _ hb
              apply if_neg
              rintro ⟨h1, _⟩
              exact hb (Fin.ext (by rw [Nat.le_zero.mp h1, hb0val]))
            · intro hb
              exact absurd (Finset.mem_univ b0) hb
          have hsb : (∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val),
                (if (b : ℕ) ≤ 0 ∧ (b : ℕ) % 2 = 0 then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (u (coord k.val)) else 0))
              = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b0 (u (coord k.val)) := by rw [hs, hfa]
          have hY01 : Y k.val 0 1 (u (coord k.val)) = ww k.val * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b0 (u (coord k.val)) := by
            have h := (hdep k.val).1 b0 (0 : Fin 2) (u (coord k.val))
            rw [show ((b0 : ℕ) + 1) = 1 from by simp [b0]] at h
            have h0v : ((0 : Fin 2) : ℕ) = 0 := by simp
            rw [h0v, hb0val] at h
            rw [h, hsb]
          have hY11 : Y k.val 1 1 (u (coord k.val)) = 0 := by
            have h := hYstep k.val b0 (1 : Fin 2) (u (coord k.val))
            rw [show ((b0 : ℕ) + 1) = 1 from by simp [b0]] at h
            have hb : ¬ ((b0 : ℕ) % 2 = ((1 : Fin 2) : ℕ)) := by simp [b0]
            rw [if_neg hb, hY0] at h
            exact h
          have hv : Step.eval (fun j : Fin (Step.dim 0) => u (Fin.cast h0Step j)) (Fin.cast houtStep.symm i) =
              if i = tl k 0 then max (u (tl k 0)) (ww k.val * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b0 (u (coord k.val))) else u i :=
            hvalStep u hu hcoord i
          by_cases hi0 : i = tl k 0
          · rw [hv]
            simp only [hi0]
            rw [hY01, htl0]
            exact max_eq_right (mul_nonneg (hww_nonneg k.val) (htent_nonneg k.val b0 (u (coord k.val))))
          · by_cases hi1 : i = tl k 1
            · rw [hv, if_neg hi0, if_pos hi1, hY11, hi1, htl1, if_neg (fun h => htl01 k h.symm)]
            · rw [hv, if_neg hi0, if_neg hi1, if_neg hi0]
      · obtain ⟨Ψ, h0Ψ, houtΨ, hdepthΨ, hwidΨ, hnormΨ, hvalΨ⟩ := ih (by omega) (by omega)
        have hmK' : m < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val := by omega
        let b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val) := ⟨m, hmK'⟩
        let gam : Fin 2 := ⟨m % 2, Nat.mod_lt _ (by norm_num)⟩
        have hgam : (gam : ℕ) = (b : ℕ) % 2 := rfl
        obtain ⟨Step, h0Step, houtStep, hdepthStep, hwidStep, hnormStep, hvalStep⟩ := hstep k b gam hgam
        have h12 : Ψ.dim (Ψ.depth + 1) = Step.dim 0 := by rw [houtΨ, h0Step]
        obtain ⟨Theta, hdepth, hin, _, hout, _, _, hwidth, hsplitn, hvalC⟩ := hcompose Ψ Step h12
        refine ⟨Theta, hin.trans h0Ψ, hout.trans houtStep, ?_, ?_, ?_, ?_⟩
        · rw [hdepth, hdepthΨ, hdepthStep]; omega
        · intro j hj
          calc Theta.dim j ≤ max ((Finset.range (Ψ.depth + 2)).sup Ψ.dim) ((Finset.range (Step.depth + 2)).sup Step.dim) := hwidth j hj
            _ ≤ M := max_le (Finset.sup_le (fun r hr => hwidΨ r (by rw [Finset.mem_range] at hr; omega))) (Finset.sup_le (fun r hr => hwidStep r (by rw [Finset.mem_range] at hr; omega)))
        · have hsplit_nonneg : ∀ (A : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN), 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct A := by
            intro A
            unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
            apply Finset.prod_nonneg
            intro j hj
            unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
            apply Real.sSup_nonneg
            rintro c ⟨I, J, hI, hJ, rfl⟩
            unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
            by_cases h : I.Nonempty ∧ J.Nonempty
            · rw [if_pos h]; exact norm_nonneg _
            · rw [if_neg h]
          calc PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Ψ * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Step := hsplitn
            _ ≤ (Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val)) ^ m * Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) := mul_le_mul hnormΨ hnormStep (hsplit_nonneg Step) (pow_nonneg (Real.sqrt_nonneg _) m)
            _ = (Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val)) ^ (m + 1) := by rw [pow_succ]
        · intro u hu hcoord htl0 htl1 i
          let x : Fin (Ψ.dim 0) → ℝ := fun q => u (Fin.cast h0Ψ q)
          let z : ℝ := u (coord k.val)
          have hcast1 : ∀ {a c e : ℕ} (h1 : a = c) (h2 : c = e) (y : Fin a), Fin.cast h2 (Fin.cast h1 y) = Fin.cast (h1.trans h2) y := by
            intro a c e h1 h2 y
            exact Fin.ext (by simp)
          have hcast_irrel : ∀ {a c : ℕ} (h1 h2 : a = c) (y : Fin a), Fin.cast h1 y = Fin.cast h2 y := by
            intro a c h1 h2 y
            rw [Subsingleton.elim h1 h2]
          have hxval : ∀ (iW : Fin W), Ψ.eval x (Fin.cast houtΨ.symm iW) = if iW = tl k 0 then Y k.val 0 m z else if iW = tl k 1 then Y k.val 1 m z else u iW := by
            intro iW
            exact hvalΨ u hu hcoord htl0 htl1 iW
          have hYnonneg : ∀ (γ : Fin 2) (xx : ℝ), 0 ≤ Y k.val γ m xx := by
            intro γ xx
            have hm1 : m - 1 + 1 = m := by omega
            have hlt : m - 1 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val := by omega
            have h := (hdep k.val).2 ⟨m - 1, hlt⟩ γ xx
            rw [hm1] at h
            exact h
          have hbval : (b : ℕ) = m := rfl
          have hYstepz : ∀ (γ : Fin 2) (xx : ℝ), Y k.val γ (m + 1) xx = if m % 2 = (γ : ℕ) then max (Y k.val γ m xx) (ww k.val * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val / 2 - max (xx - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k.val b PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0 - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k.val b PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - xx) 0)) else Y k.val γ m xx := by
            intro γ xx
            have h := hYstep k.val b γ xx
            rw [show ((b : ℕ) + 1) = m + 1 from by rw [hbval], show (b : ℕ) = m from hbval] at h
            exact h
          have htent_tau : ∀ (xx : ℝ), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b xx = max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val / 2 - max (xx - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k.val b PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0 - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k.val b PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - xx) 0) := by
            intro xx
            have h1 := (native_cross_statopia_math_node_4105825865_994503f7 d (by omega) ℓ k.val b).1 xx
            have h2 := (native_cross_statopia_math_node_4105825865_994503f7 d (by omega) ℓ k.val b).2.1 xx
            rw [h2, ← h1]
          have hmax_mul : ∀ (c a : ℝ), 0 ≤ c → c * max 0 a = max 0 (c * a) := by
            intro c a hc
            by_cases ha : 0 ≤ a
            · rw [max_eq_right ha, max_eq_right (mul_nonneg hc ha)]
            · have ha' : a ≤ 0 := le_of_lt (not_le.mp ha)
              rw [max_eq_left ha', max_eq_left (mul_nonpos_of_nonneg_of_nonpos hc ha'), mul_zero]
          have hmaxY : ∀ (γ : Fin 2) (xx : ℝ), max (Y k.val γ m xx) (ww k.val * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b xx) = max (Y k.val γ m xx) (ww k.val * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val / 2 - max (xx - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k.val b PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0 - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k.val b PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - xx) 0)) := by
            intro γ xx
            rw [htent_tau xx, hmax_mul (ww k.val) _ (hww_nonneg k.val), ← max_assoc, max_eq_left (hYnonneg γ xx)]
          let w : Fin W → ℝ := fun iW => Ψ.eval x (Fin.cast houtΨ.symm iW)
          have hwv : ∀ (iW : Fin W), w iW = if iW = tl k 0 then Y k.val 0 m z else if iW = tl k 1 then Y k.val 1 m z else u iW := by
            intro iW; exact hxval iW
          have hw_nonneg : ∀ (iW : Fin W), 0 ≤ w iW := by
            intro iW
            rw [hwv iW]
            by_cases h0 : iW = tl k 0
            · rw [if_pos h0]; exact hYnonneg 0 z
            · by_cases h1 : iW = tl k 1
              · rw [if_neg h0, if_pos h1]; exact hYnonneg 1 z
              · rw [if_neg h0, if_neg h1]; exact hu iW
          have hcoord_ne0 : ¬ (coord k.val = tl k 0) := fun h => htl_ne_coord k k.val 0 h.symm
          have hcoord_ne1 : ¬ (coord k.val = tl k 1) := fun h => htl_ne_coord k k.val 1 h.symm
          have hwx : w (coord k.val) = z := by
            rw [hwv (coord k.val), if_neg hcoord_ne0, if_neg hcoord_ne1]
          have hw_coord : w (coord k.val) ∈ Set.Icc (0:ℝ) 1 := by
            rw [hwx]; exact hcoord
          have hfunEq : (fun q : Fin (Step.dim 0) => Ψ.eval x (Fin.cast h12.symm q)) = (fun q : Fin (Step.dim 0) => w (Fin.cast h0Step q)) := by
            funext q
            show Ψ.eval x (Fin.cast h12.symm q) = Ψ.eval x (Fin.cast houtΨ.symm (Fin.cast h0Step q))
            rw [hcast1 h0Step houtΨ.symm q]
          have hstepv : Step.eval (fun j : Fin (Step.dim 0) => w (Fin.cast h0Step j)) (Fin.cast houtStep.symm i) = if i = tl k gam then max (w (tl k gam)) (ww k.val * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (w (coord k.val))) else w i :=
            hvalStep w hw_nonneg hw_coord i
          have hLHS : Theta.eval (fun j : Fin (Theta.dim 0) => u (Fin.cast (hin.trans h0Ψ) j)) (Fin.cast (hout.trans houtStep).symm i) = Step.eval (fun q : Fin (Step.dim 0) => w (Fin.cast h0Step q)) (Fin.cast houtStep.symm i) := by
            have hfun1 : (fun j : Fin (Theta.dim 0) => u (Fin.cast (hin.trans h0Ψ) j)) = (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j)) := by
              funext j
              exact (congrArg u (hcast1 hin h0Ψ j)).symm
            have hidx : Fin.cast (hout.trans houtStep).symm i = Fin.cast hout.symm (Fin.cast houtStep.symm i) := by
              rw [hcast1 houtStep.symm hout.symm i]
            rw [hfun1, hidx]
            rw [hvalC x (Fin.cast houtStep.symm i), hfunEq]
          rw [hLHS, hstepv, hwx]
          have hw_tl0 : w (tl k 0) = Y k.val 0 m z := by rw [hwv (tl k 0), if_pos rfl]
          have hw_tl1 : w (tl k 1) = Y k.val 1 m z := by
            rw [hwv (tl k 1), if_neg (fun h => htl01 k h.symm), if_pos rfl]
          by_cases hm2 : m % 2 = 0
          · have hgam0 : gam = (0 : Fin 2) := Fin.ext (by simp [gam, hm2])
            rw [hgam0]
            have hY0s : Y k.val 0 (m + 1) z = max (Y k.val 0 m z) (ww k.val * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val / 2 - max (z - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k.val b PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0 - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k.val b PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - z) 0)) := by
              rw [hYstepz 0 z, if_pos (by simp [hm2])]
            have hY1s : Y k.val 1 (m + 1) z = Y k.val 1 m z := by
              rw [hYstepz 1 z, if_neg (by simp [hm2])]
            by_cases hi0 : i = tl k 0
            · simp only [if_pos hi0]
              rw [hw_tl0, hmaxY 0 z, ← hY0s]
            · by_cases hi1 : i = tl k 1
              · simp only [if_neg hi0, if_pos hi1]
                rw [hi1, hw_tl1, hY1s]
              · simp only [if_neg hi0, if_neg hi1]
                rw [hwv i]
                simp only [if_neg hi0, if_neg hi1]
          · have hm1 : m % 2 = 1 := by omega
            have hgam1 : gam = (1 : Fin 2) := Fin.ext (by simp [gam, hm1])
            rw [hgam1]
            have hY0s : Y k.val 0 (m + 1) z = Y k.val 0 m z := by
              rw [hYstepz 0 z, if_neg (by simp [hm1])]
            have hY1s : Y k.val 1 (m + 1) z = max (Y k.val 1 m z) (ww k.val * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val / 2 - max (z - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k.val b PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0 - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k.val b PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - z) 0)) := by
              rw [hYstepz 1 z, if_pos (by simp [hm1])]
            by_cases hi0 : i = tl k 0
            · have hne : ¬ (i = tl k 1) := fun h => htl01 k (by rw [← hi0, h])
              simp only [if_neg hne, if_pos hi0]
              rw [hi0, hw_tl0, hY0s]
            · by_cases hi1 : i = tl k 1
              · simp only [if_pos hi1, if_neg hi0]
                rw [hw_tl1, hmaxY 1 z, ← hY1s]
              · simp only [if_neg hi1, if_neg hi0]
                rw [hwv i]
                simp only [if_neg hi0, if_neg hi1]
  have coordNet : ∀ (k : {k : Fin d // k ≠ i0}),
      ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (h0 : Theta.dim 0 = W) (hout : Theta.dim (Theta.depth + 1) = W),
        Theta.depth = 2 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val ∧
        (∀ j : ℕ, j ≤ Theta.depth + 1 → Theta.dim j ≤ M) ∧
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ (Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val)) ^ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val) ∧
        ∀ (u : Fin W → ℝ), (∀ i : Fin W, 0 ≤ u i) →
          u (coord k.val) ∈ Set.Icc (0 : ℝ) 1 →
          u (tl k 0) = 0 → u (tl k 1) = 0 →
          ∀ i : Fin W,
            Theta.eval (fun j : Fin (Theta.dim 0) => u (Fin.cast h0 j))
                (Fin.cast hout.symm i) =
              (match e i with
                | Sum.inr (Sum.inl (k', gam)) =>
                    if k' = k then Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) (1 / 2) *
                      (∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val), if (b : ℕ) % 2 = (gam : ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (u (coord k.val)) else 0)
                    else u i
                | _ => u i) := by
    intro k
    obtain ⟨Theta, h0, hout, hdepth, hwid, hnorm, hval⟩ := chain k (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val) (by have := hlevKpos k.val; omega) le_rfl
    refine ⟨Theta, h0, hout, hdepth, hwid, hnorm, ?_⟩
    intro u hu hcoord htl0 htl1 i
    have hYsum : ∀ (gam : Fin 2), Y k.val gam (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val) (u (coord k.val)) =
        Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) (1 / 2) *
          (∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val), if (b : ℕ) % 2 = (gam : ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (u (coord k.val)) else 0) := by
      intro gam
      have hlt : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val - 1 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val := by have := hlevKpos k.val; omega
      have h := (hdep k.val).1 ⟨PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val - 1, hlt⟩ gam (u (coord k.val))
      rw [show PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val - 1 + 1 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val from by have := hlevKpos k.val; omega] at h
      rw [h]
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      have hbK : (b : ℕ) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val - 1 := by have := b.isLt; omega
      by_cases hg : (b : ℕ) % 2 = (gam : ℕ)
      · rw [if_pos ⟨hbK, hg⟩, if_pos hg]
      · rw [if_neg (fun hc => hg hc.2), if_neg hg]
    have htl_apply : ∀ (k' : {k : Fin d // k ≠ i0}) (g : Fin 2), e (tl k' g) = Sum.inr (Sum.inl (k', g)) := fun k' g => Equiv.apply_symm_apply e _
    rw [hval u hu hcoord htl0 htl1 i, hYsum 0, hYsum 1]
    cases hh : e i with
    | inl x =>
        let carry:=x
        have h0' : i ≠ tl k 0 := by
          intro hc
          have h2 : e i = Sum.inr (Sum.inl (k, (0 : Fin 2))) := by rw [hc]; exact htl_apply k 0
          rw [hh] at h2
          cases h2
        have h1' : i ≠ tl k 1 := by
          intro hc
          have h2 : e i = Sum.inr (Sum.inl (k, (1 : Fin 2))) := by rw [hc]; exact htl_apply k 1
          rw [hh] at h2
          cases h2
        rw [if_neg h0', if_neg h1']
    | inr y =>
        cases y with
        | inl kg =>
            obtain ⟨k', gam⟩ := kg
            dsimp only
            by_cases hk : k' = k
            · rw [hk] at hh ⊢
              fin_cases gam
              · have hi : i = tl k (0 : Fin 2) := by
                  apply e.injective
                  rw [hh]
                  exact (htl_apply k 0).symm
                rw [if_pos hi, if_pos rfl]
                rfl
              · have hi : i = tl k (1 : Fin 2) := by
                  apply e.injective
                  rw [hh]
                  exact (htl_apply k 1).symm
                rw [if_neg (fun hc => htl01 k (hc.symm.trans hi)), if_pos hi, if_pos rfl]
                rfl
            · have h0' : i ≠ tl k 0 := by
                intro hc
                have h2 : e i = Sum.inr (Sum.inl (k, (0 : Fin 2))) := by rw [hc]; exact htl_apply k 0
                rw [hh] at h2
                exact hk (congrArg Prod.fst (Sum.inl_injective (Sum.inr_injective h2)))
              have h1' : i ≠ tl k 1 := by
                intro hc
                have h2 : e i = Sum.inr (Sum.inl (k, (1 : Fin 2))) := by rw [hc]; exact htl_apply k 1
                rw [hh] at h2
                exact hk (congrArg Prod.fst (Sum.inl_injective (Sum.inr_injective h2)))
              rw [if_neg h0', if_neg h1', if_neg hk]
        | inr k' =>
            have h0' : i ≠ tl k 0 := by
              intro hc
              have h2 : e i = Sum.inr (Sum.inl (k, (0 : Fin 2))) := by rw [hc]; exact htl_apply k 0
              rw [hh] at h2
              have h3 : Sum.inr k' = Sum.inl (k, (0 : Fin 2)) := Sum.inr_injective h2
              cases h3
            have h1' : i ≠ tl k 1 := by
              intro hc
              have h2 : e i = Sum.inr (Sum.inl (k, (1 : Fin 2))) := by rw [hc]; exact htl_apply k 1
              rw [hh] at h2
              have h3 : Sum.inr k' = Sum.inl (k, (1 : Fin 2)) := Sum.inr_injective h2
              cases h3
            rw [if_neg h0', if_neg h1']
  let TI := {k : Fin d // k ≠ i0}
  let out : Finset TI → (Fin W → ℝ) → Fin W → ℝ := fun S u i =>
    match e i with
    | Sum.inr (Sum.inl (k, gam)) =>
      if k ∈ S then Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) (1 / 2) *
        (∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val), if (b : ℕ) % 2 = (gam : ℕ) then
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (u (coord k.val)) else 0)
      else u i
    | _ => u i
  have out_coord : ∀ S u k, out S u (coord k) = u (coord k) := by
    intros; simp [out, coord]
  have out_tl : ∀ S u k gam, out S u (tl k gam) =
      if k ∈ S then Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) (1 / 2) *
        (∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val), if (b : ℕ) % 2 = (gam : ℕ) then
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (u (coord k.val)) else 0) else u (tl k gam) := by
    intros; simp [out, tl]
  have snonneg : ∀ Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN, 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ := by
    intro Θ
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
    refine Finset.prod_nonneg (fun j _ => ?_)
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
    apply Real.sSup_nonneg
    rintro c ⟨I, J, hI, hJ, rfl⟩
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  have many : ∀ S : Finset TI, S.Nonempty →
      ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : Θ.dim 0 = W) (hout : Θ.dim (Θ.depth + 1) = W),
        Θ.depth = 2 * (∑ k ∈ S, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val) ∧
        (∀ j, j ≤ Θ.depth + 1 → Θ.dim j ≤ M) ∧
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤ ∏ k ∈ S, (Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val)) ^ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val ∧
        ∀ (u : Fin W → ℝ), (∀ i, 0 ≤ u i) →
          (∀ k, u (coord k) ∈ Set.Icc (0 : ℝ) 1) →
          (∀ k gam, u (tl k gam) = 0) →
          ∀ i, Θ.eval (fun j => u (Fin.cast hin j)) (Fin.cast hout.symm i) = out S u i := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert k S hk ih =>
      intro _
      by_cases hS : S.Nonempty
      · obtain ⟨Ψ, h0Ψ, hoΨ, hdΨ, hwΨ, hnΨ, hvΨ⟩ := ih hS
        obtain ⟨K, h0K, hoK, hdK, hwK, hnK, hvK⟩ := coordNet k
        have h12 : Ψ.dim (Ψ.depth + 1) = K.dim 0 := hoΨ.trans h0K.symm
        obtain ⟨Θ, hdΘ, hiΘ, _, hoΘ, _, _, hwΘ, hnΘ, hvΘ⟩ := hcompose Ψ K h12
        refine ⟨Θ, hiΘ.trans h0Ψ, hoΘ.trans hoK, ?_, ?_, ?_, ?_⟩
        · rw [hdΘ, hdΨ, hdK, Finset.sum_insert hk]; omega
        · intro j hj
          refine (hwΘ j hj).trans (max_le ?_ ?_)
          · exact Finset.sup_le (fun r hr => hwΨ r (by have := Finset.mem_range.mp hr; omega))
          · exact Finset.sup_le (fun r hr => hwK r (by have := Finset.mem_range.mp hr; omega))
        · calc
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Ψ * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct K := hnΘ
            _ ≤ (∏ r ∈ S, (Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ r.val)) ^ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ r.val) *
                (Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val)) ^ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val :=
              mul_le_mul hnΨ hnK (snonneg K) (Finset.prod_nonneg (fun _ _ => pow_nonneg (Real.sqrt_nonneg _) _))
            _ = _ := by rw [Finset.prod_insert hk, mul_comm]
        · intro u hu hc ht i
          let x : Fin (Ψ.dim 0) → ℝ := fun j => u (Fin.cast h0Ψ j)
          let v : Fin W → ℝ := fun q => Ψ.eval x (Fin.cast hoΨ.symm q)
          have hv : ∀ q, v q = out S u q := fun q => hvΨ u hu hc ht q
          have hv_nonneg : ∀ q, 0 ≤ v q := by
            intro q; rw [hv q]; dsimp [out]
            split <;> try exact hu q
            split_ifs
            · exact mul_nonneg (Real.rpow_nonneg (hmesh_nonneg _) _)
                (Finset.sum_nonneg (fun b _ => by split_ifs; exact htent_nonneg _ b _; exact le_rfl))
            · exact hu q
          have hvc : ∀ r, v (coord r) = u (coord r) := by
            intro r; rw [hv, out_coord]
          have hvt : ∀ gam, v (tl k gam) = 0 := by
            intro gam; rw [hv, out_tl, if_neg hk, ht]
          have hh : ∀ q, K.eval (fun j => v (Fin.cast h0K j)) (Fin.cast hoK.symm q) =
              out (insert k S) u q := by
            intro q
            rw [hvK v hv_nonneg (by rw [hvc]; exact hc k) (hvt 0) (hvt 1) q]
            dsimp [out]
            cases heq : e q with
            | inl a => simpa only [out, heq] using hv q
            | inr a =>
              cases a with
              | inr r => simpa only [out, heq] using hv q
              | inl kg =>
                obtain ⟨r, gam⟩ := kg
                dsimp only
                by_cases hr : r = k
                · subst r
                  rw [if_pos rfl, if_pos (Finset.mem_insert_self _ _), hvc]
                · rw [if_neg hr, hv q]
                  simp only [out, heq, Finset.mem_insert, hr, false_or]
                  rfl
          have hin : (fun j => u (Fin.cast (hiΘ.trans h0Ψ) j)) =
              (fun j => x (Fin.cast hiΘ j)) := by
            funext j; rfl
          have hmid : (fun q => Ψ.eval x (Fin.cast h12.symm q)) =
              (fun j => v (Fin.cast h0K j)) := by
            funext q; rfl
          rw [hin]
          have ho : Fin.cast (hoΘ.trans hoK).symm i = Fin.cast hoΘ.symm (Fin.cast hoK.symm i) := Fin.ext rfl
          rw [ho, hvΘ x (Fin.cast hoK.symm i), hmid]
          exact hh i
      · have hSE : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
        subst S
        obtain ⟨K, h0K, hoK, hdK, hwK, hnK, hvK⟩ := coordNet k
        refine ⟨K, h0K, hoK, ?_, hwK, ?_, ?_⟩
        · simpa using hdK
        · simpa using hnK
        · intro u hu hc ht i
          rw [hvK u hu (hc k) (ht k 0) (ht k 1) i]
          dsimp [out]
          cases heq : e i with
          | inl a => rfl
          | inr a =>
            cases a with
            | inr r => rfl
            | inl rg =>
              obtain ⟨r, gam⟩ := rg
              simp only [Finset.mem_insert, Finset.notMem_empty, or_false]
              by_cases h : r = k
              · subst r; simp
              · simp [h]
  have hTI : (Finset.univ : Finset TI).Nonempty := by
    let k1 : Fin d := ⟨1, by omega⟩
    have hne : k1 ≠ i0 := by intro h; have := congrArg Fin.val h; dsimp [k1] at this; omega
    exact ⟨⟨k1,hne⟩, Finset.mem_univ _⟩
  obtain ⟨Θ, hi, ho, hd', hw, hn, hv⟩ := many Finset.univ hTI
  refine ⟨Θ, hi, ho, ?_, hw, ?_, ?_⟩
  · simpa using hd'
  · simpa using hn
  · intro u hu hc ht i
    rw [hv u hu hc ht i]
    cases heq : e i with
    | inl a => simp only [out, heq]
    | inr a =>
      cases a with
      | inr r => simp only [out, heq]
      | inl kg =>
        obtain ⟨k,gam⟩ := kg
        simp [out, heq, coord]
  /- @proof-region region.target-node.session.72333f27dfa39fcd end -/

end
end Statlib.Imported

#print axioms Statlib.Imported.source_carry_geometry_core

