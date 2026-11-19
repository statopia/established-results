import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_50643542_73101b92_06704531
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
theorem statopia_math_node_1697526779_66a5f775 : (∀ (Theta1 Theta2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (hDepth2 : 1 ≤ Theta2.depth)
    (hDim : Theta2.dim 0 = Theta1.dim (Theta1.depth + 1)),
    ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (h0 : Theta.dim 0 = Theta1.dim 0)
      (hout : Theta.dim (Theta.depth + 1) = Theta2.dim (Theta2.depth + 1)),
      Theta.depth = Theta1.depth + Theta2.depth ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ Theta1.depth → Theta.dim j = Theta1.dim j) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ Theta2.depth + 1 →
        Theta.dim (Theta1.depth + j) = Theta2.dim j) ∧
      (∀ x : Fin (Theta1.dim 0) → ℝ, ∀ i : Fin (Theta.dim (Theta.depth + 1)),
        Theta.eval (fun k => x (Fin.cast h0 k)) i =
          Theta2.eval (fun k => Theta1.eval x (Fin.cast hDim k)) (Fin.cast hout i)) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta1 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta2) ∧
(∀ (k : ℕ) (hk : 2 ≤ k) (D : ℕ) (hD : 1 ≤ D),
    ∃ φ : (Fin k → ℝ) → ℝ,
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.InSSNNClass k (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd k D) (10 * k)
        ((6 * Real.sqrt (2 * Real.exp 1)) ^ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k)) φ ∧
        ∀ x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube k,
          |φ x - ∏ j : Fin k, x j| ≤
            9 * ((2.1 : ℝ) ^ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k) - 1) * (2 : ℝ) ^ (-(2 * (D : ℤ)))) ∧
(∀ (m : ℕ) (hm : 1 ≤ m) (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
        { depth := Theta.depth
          dim := fun l => ∑ _b : Fin m, Theta.dim l
          weight := fun n r c =>
            if h : ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))).symm r).1 =
                   ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c).1 then
              Theta.weight n
                ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))).symm r).2
                (Fin.cast (congrArg (fun _ : Fin m => Theta.dim n) h.symm)
                  ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c).2)
            else 0
          bias := fun n r =>
            Theta.bias n
              ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))).symm r).2 } ≤
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta) ∧
(∀ (m D dd : ℕ) (hm : 1 ≤ m) (hD : 1 ≤ D) (hdd : 1 ≤ dd)
    (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hThetaDepth : Theta.depth = D) (hThetaDim : Theta.dim 0 = dd),
    ∃ (Pi : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hPiDepth : Pi.depth = D)
      (hPiDim : ∀ i : ℕ, i ≤ D + 1 → Pi.dim i = m * Theta.dim i),
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Pi ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ∧
        ∀ (x : Fin (m * dd) → ℝ) (j : Fin m) (i : Fin (Theta.dim (Theta.depth + 1))),
          Pi.eval
              (fun t : Fin (Pi.dim 0) =>
                x (Fin.cast (by rw [hPiDim 0 (Nat.zero_le (D + 1)), hThetaDim]) t))
              (Fin.cast (by rw [hPiDepth, hThetaDepth];
                            exact (hPiDim (D + 1) (le_refl (D + 1))).symm)
                (finProdFinEquiv (j, i)))
            = Theta.eval (fun k : Fin (Theta.dim 0) =>
                x (finProdFinEquiv (j, Fin.cast hThetaDim k))) i) ∧
(∀ (d : ℕ) (hd : 1 ≤ d) (ℓ : Fin d → ℕ) (k : Fin d) (a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)),
    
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
          (Set.Ioo (((b' : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ((((b' : ℕ) : ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)))) ∧
(∀ (d : ℕ) (hd : 2 ≤ d)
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
    (∀ (γ : Fin 2) (b : ℕ), b ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k → Y γ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) ((b : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) = 0)) ∧
(∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ),
    let i0 : Fin d := ⟨0, by omega⟩
    let TI := {k : Fin d // k ≠ i0}
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k'.1
    let dec : ℕ → (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1) := fun i k =>
      ⟨(i / pre k) % PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1, Nat.mod_lt _ (by simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]; positivity)⟩
    let Nblk : ℕ := ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
    (∀ i i' : ℕ, i < Nblk → i' < Nblk → i < i' →
      ∃ r : TI, (dec i r : ℕ) < (dec i' r : ℕ))) ∧
(∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ)
    (c : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ a : (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k), |c a| ≤ A),
    let i0 : Fin d := ⟨0, by omega⟩
    let Kp : ℕ := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ i0
    let TI := {k : Fin d // k ≠ i0}
    let TB := (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)
    let Eta := (k : TI) → Fin 2
    let cell : Fin Kp → TB → (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) :=
      fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩
    let cs : TB → Fin Kp → ℝ := fun ab b => c (cell b ab)
    let chi : TB → Eta := fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
    let Rfun : TB → (Fin d → ℝ) → ℝ := fun ab x =>
      ∑ k : TI, (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0
    let mfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x =>
      ∑ k : TI, (|cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0
    let qfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x =>
      (2 * |cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) *
        max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2 - |x i0 - ((b : ℝ) + 1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0|)
    let St := (Fin d → ℝ) → Eta → ℝ
    let reset : St → TB → St := fun P ab x eta =>
      if eta = chi ab then min (P x eta) (Rfun ab x) else P x eta
    let insP : St → TB → Fin Kp → St := fun P ab b x eta =>
      if eta = chi ab then
        (if 0 ≤ cs ab b then max (P x eta) (qfun ab b x - mfun ab b x) else P x eta)
      else P x eta
    let insN : St → TB → Fin Kp → St := fun N ab b x eta =>
      if eta = chi ab then
        (if cs ab b < 0 then max (N x eta) (qfun ab b x - mfun ab b x) else N x eta)
      else N x eta
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k'.1
    let dec : ℕ → TB := fun i k =>
      ⟨(i / pre k) % PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1, Nat.mod_lt _ (by simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]; positivity)⟩
    let Nblk : ℕ := ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
    let init : St × St := (fun _ _ => (0 : ℝ), fun _ _ => (0 : ℝ))
    let ops : List (ℕ × Option (Fin Kp)) :=
      (List.range Nblk).flatMap (fun i =>
        (i, none) :: (List.finRange Kp).map (fun b => (i, some b)))
    let oneStep : St × St → (ℕ × Option (Fin Kp)) → St × St := fun st p =>
      match p.2 with
      | none => (reset st.1 (dec p.1), reset st.2 (dec p.1))
      | some b => (insP st.1 (dec p.1) b, insN st.2 (dec p.1) b)
    let stage : ℕ → St × St := fun m => (ops.take m).foldl oneStep init
    let Pterm : St := (ops.foldl oneStep init).1
    let Nterm : St := (ops.foldl oneStep init).2
    let Pprof : TB → ℝ → ℝ := fun ab y =>
      ∑ b : Fin Kp, max (2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b y
    let Nprof : TB → ℝ → ℝ := fun ab y =>
      ∑ b : Fin Kp, max (-(2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0)) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b y
    (∀ (ab : TB) (x : Fin d → ℝ), x i0 ∈ Set.Icc (0 : ℝ) 1 →
      (∀ k : TI,
          x k.1 ∈ Set.Icc ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) (((ab k : ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1)) →
        Pterm x (chi ab) = Pprof ab (x i0) ∧ Nterm x (chi ab) = Nprof ab (x i0))) := by
  /- @proof-region region.target-node.session.852c49d57a7b535f begin -/
  have native_cross_statopia_math_node_1697061030_a59862ca : ∀ (m : ℕ) (hm : 1 ≤ m) (p q : Fin m → ℕ)
    (A : (j : Fin m) → Matrix (Fin (p j)) (Fin (q j)) ℝ)
    (I : Finset (Fin (∑ j : Fin m, p j))) (J : Finset (Fin (∑ j : Fin m, q j))),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
        (fun (r : Fin (∑ j : Fin m, p j)) (c : Fin (∑ j : Fin m, q j)) =>
          if h : ((finSigmaFinEquiv (m := m) (n := p)).symm r).1
              = ((finSigmaFinEquiv (m := m) (n := q)).symm c).1 then
            A (((finSigmaFinEquiv (m := m) (n := p)).symm r).1)
              (((finSigmaFinEquiv (m := m) (n := p)).symm r).2)
              (Fin.cast (congrArg q h.symm)
                (((finSigmaFinEquiv (m := m) (n := q)).symm c).2))
          else 0) I J ≤
      ⨆ j : Fin m,
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (A j)
          (Finset.univ.filter (fun t : Fin (p j) =>
            (finSigmaFinEquiv (m := m) (n := p)
              (⟨j, t⟩ : Sigma fun i : Fin m => Fin (p i))) ∈ I))
          (Finset.univ.filter (fun t : Fin (q j) =>
            (finSigmaFinEquiv (m := m) (n := q)
              (⟨j, t⟩ : Sigma fun i : Fin m => Fin (q i))) ∈ J)) := statopia_math_node_918316665_a0e3b392.2.2.1
  have native_cross_statopia_math_node_1957021541_ef30e247 : ∀ {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin b) (Fin c) ℝ)
    (I : Finset (Fin a)) (J : Finset (Fin c)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (A * B) I J ≤
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm A I Finset.univ * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm B Finset.univ J := statopia_math_node_50643542_73101b92.2.2.2.2.2.2.2
  have native_cross_statopia_math_node_3894018995_d717a934 : ∀ (Theta1 Theta2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (hDepth2 : 1 ≤ Theta2.depth)
    (hDim : Theta2.dim 0 = Theta1.dim (Theta1.depth + 1)),
    ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (h0 : Theta.dim 0 = Theta1.dim 0)
      (hout : Theta.dim (Theta.depth + 1) = Theta2.dim (Theta2.depth + 1)),
      Theta.depth = Theta1.depth + Theta2.depth ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ Theta1.depth → Theta.dim j = Theta1.dim j) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ Theta2.depth + 1 →
        Theta.dim (Theta1.depth + j) = Theta2.dim j) ∧
      (∀ x : Fin (Theta1.dim 0) → ℝ, ∀ i : Fin (Theta.dim (Theta.depth + 1)),
        Theta.eval (fun k => x (Fin.cast h0 k)) i =
          Theta2.eval (fun k => Theta1.eval x (Fin.cast hDim k)) (Fin.cast hout i)) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta1 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta2 := by
    classical
    intro Theta1 Theta2 hDepth2 hDim
    let dimF : ℕ → ℕ := fun j =>
      if j ≤ Theta1.depth then Theta1.dim j else Theta2.dim (j - Theta1.depth)
    have hdimF : dimF = fun j =>
        if j ≤ Theta1.depth then Theta1.dim j else Theta2.dim (j - Theta1.depth) := rfl
    have hlow : ∀ j, j ≤ Theta1.depth → dimF j = Theta1.dim j := by
      intro j hj
      rw [hdimF]
      exact if_pos hj
    have hup : ∀ k, 1 ≤ k → dimF (Theta1.depth + k) = Theta2.dim k := by
      intro k hk
      have h1 : ¬ (Theta1.depth + k ≤ Theta1.depth) := by omega
      rw [hdimF]
      simp only [if_neg h1]
      congr 1
      omega
    have hge : ∀ j, Theta1.depth < j → dimF j = Theta2.dim (j - Theta1.depth) := by
      intro j hj
      rw [hdimF]
      exact if_neg (by omega)
    have hge' : ∀ j, Theta1.depth < j → dimF (j + 1) = Theta2.dim (j - Theta1.depth + 1) := by
      intro j hj
      rw [hge (j + 1) (by omega)]
      congr 1
      omega
    have hmid_row : dimF (Theta1.depth + 1) = Theta2.dim 1 := hup 1 le_rfl
    have hmid_col : dimF Theta1.depth = Theta1.dim Theta1.depth := hlow _ le_rfl
    let Bmat : Matrix (Fin (Theta2.dim 0)) (Fin (Theta1.dim Theta1.depth)) ℝ :=
      fun p q => Theta1.weight Theta1.depth (Fin.cast hDim p) q
    let weightF : (j : ℕ) → Matrix (Fin (dimF (j + 1))) (Fin (dimF j)) ℝ := fun j =>
      fun i q =>
        if hj : j < Theta1.depth then
          Theta1.weight j (Fin.cast (hlow (j + 1) (by omega)) i) (Fin.cast (hlow j (by omega)) q)
        else if hj2 : j = Theta1.depth then
          (Theta2.weight 0 * Bmat) (Fin.cast (by rw [hj2]; exact hmid_row) i)
            (Fin.cast (by rw [hj2]; exact hmid_col) q)
        else
          Theta2.weight (j - Theta1.depth) (Fin.cast (hge' j (by omega)) i)
            (Fin.cast (hge j (by omega)) q)
    let biasF : (j : ℕ) → Fin (dimF (j + 1)) → ℝ := fun j =>
      fun i =>
        if hj : j < Theta1.depth then
          Theta1.bias j (Fin.cast (hlow (j + 1) (by omega)) i)
        else if hj2 : j = Theta1.depth then
          (∑ p : Fin (Theta2.dim 0), Theta2.weight 0 (Fin.cast (by rw [hj2]; exact hmid_row) i) p *
            Theta1.bias Theta1.depth (Fin.cast hDim p)) +
            Theta2.bias 0 (Fin.cast (by rw [hj2]; exact hmid_row) i)
        else
          Theta2.bias (j - Theta1.depth) (Fin.cast (hge' j (by omega)) i)
    let Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN :=
      { depth := Theta1.depth + Theta2.depth
        dim := dimF
        weight := weightF
        bias := biasF }
    have h0 : Theta.dim 0 = Theta1.dim 0 := hlow 0 (Nat.zero_le _)
    have hdepth : Theta.depth = Theta1.depth + Theta2.depth := rfl
    have hlowdim : ∀ j : ℕ, 1 ≤ j → j ≤ Theta1.depth → Theta.dim j = Theta1.dim j :=
      fun j _ hj => hlow j hj
    have hupdim : ∀ j : ℕ, 1 ≤ j → j ≤ Theta2.depth + 1 →
        Theta.dim (Theta1.depth + j) = Theta2.dim j :=
      fun j hj _ => hup j hj
    have hout : Theta.dim (Theta.depth + 1) = Theta2.dim (Theta2.depth + 1) := by
      have h1 : Theta.dim (Theta.depth + 1) = dimF (Theta1.depth + (Theta2.depth + 1)) := by
        show dimF (Theta1.depth + Theta2.depth + 1) = dimF (Theta1.depth + (Theta2.depth + 1))
        rw [Nat.add_assoc]
      rw [h1, hup (Theta2.depth + 1) (by omega)]
    refine ⟨Theta, h0, hout, hdepth, hlowdim, hupdim, ?_, ?_⟩
    · intro x i
      let z' : Fin (Theta.dim 0) → ℝ := fun k => x (Fin.cast h0 k)
      have hcirr : ∀ {n m : ℕ} (h h' : n = m) (y : Fin n), Fin.cast h y = Fin.cast h' y := by
        intro n m h h' y
        cases h
        cases h'
        rfl
      have hsum_cast : ∀ {n m : ℕ} (h : n = m) (f : Fin n → ℝ),
          (∑ y : Fin n, f y) = ∑ y : Fin m, f (Fin.cast h.symm y) := by
        intro n m h f
        subst h
        simp
      have hunfold : ∀ (P : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (j : ℕ) (z : Fin (P.dim 0) → ℝ) (y : Fin (P.dim (j + 1))),
          P.evalAux (j + 1) z y =
            (if j < P.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
              ((∑ q : Fin (P.dim j), P.weight j y q * P.evalAux j z q) + P.bias j y) := by
        intro P j z y
        rfl
      have hcast_cancel : ∀ {n m : ℕ} (h h' : n = m) (y : Fin m),
          Fin.cast h' (Fin.cast h.symm y) = y := by
        intro n m h h' y
        cases h
        cases h'
        simp
      have hW_low : ∀ (j : ℕ) (hj : j < Theta1.depth) (y : Fin (dimF (j + 1))) (q : Fin (dimF j))
          (e1 : dimF (j + 1) = Theta1.dim (j + 1)) (e2 : dimF j = Theta1.dim j),
          Theta.weight j y q = Theta1.weight j (Fin.cast e1 y) (Fin.cast e2 q) := by
        intro j hj y q e1 e2
        simp only [Theta, weightF, dif_pos hj]
      have hb_low : ∀ (j : ℕ) (hj : j < Theta1.depth) (y : Fin (dimF (j + 1)))
          (e1 : dimF (j + 1) = Theta1.dim (j + 1)),
          Theta.bias j y = Theta1.bias j (Fin.cast e1 y) := by
        intro j hj y e1
        simp only [Theta, biasF, dif_pos hj]
      have hLow : ∀ (j : ℕ) (hj : j ≤ Theta1.depth) (y : Fin (dimF j)),
          Theta.evalAux j z' y = Theta1.evalAux j x (Fin.cast (hlow j hj) y) := by
        intro j
        induction j with
        | zero =>
          intro hj y
          show x (Fin.cast h0 y) = x (Fin.cast (hlow 0 hj) y)
          rw [hcirr h0 (hlow 0 hj) y]
        | succ j ih =>
          intro hj y
          have hjr : j < Theta1.depth := by omega
          have hjle : j ≤ Theta1.depth := by omega
          have hjd : j < Theta.depth := by
            show j < Theta1.depth + Theta2.depth
            omega
          rw [hunfold Theta j z' y, hunfold Theta1 j x (Fin.cast (hlow (j + 1) hj) y)]
          rw [if_pos hjd, if_pos hjr]
          have hAB : (∑ q : Fin (Theta.dim j), Theta.weight j y q * Theta.evalAux j z' q)
                + Theta.bias j y
              = (∑ q' : Fin (Theta1.dim j), Theta1.weight j (Fin.cast (hlow (j + 1) hj) y) q' *
                  Theta1.evalAux j x q') + Theta1.bias j (Fin.cast (hlow (j + 1) hj) y) := by
            rw [hsum_cast (hlow j hjle)]
            congr 1
            · refine Finset.sum_congr rfl ?_
              intro q' _
              rw [hW_low j hjr y (Fin.cast (hlow j hjle).symm q') (hlow (j + 1) hj) (hlow j hjle)]
              rw [ih hjle (Fin.cast (hlow j hjle).symm q')]
              rw [hcast_cancel (hlow j hjle) (hlow j hjle) q']
            · rw [hb_low j hjr y (hlow (j + 1) hj)]
          rw [hAB]
      let z1 : Fin (Theta2.dim 0) → ℝ := fun k => Theta1.eval x (Fin.cast hDim k)
      have hcast_id : ∀ {m n : ℕ} (h : m = n) (h' : n = m) (y : Fin m),
          Fin.cast h' (Fin.cast h y) = y := by
        intro m n h h' y
        cases h
        cases h'
        simp
      have hW_mid : ∀ (hh : Theta2.dim 1 = dimF (Theta1.depth + 1))
          (e2 : dimF Theta1.depth = Theta1.dim Theta1.depth) (i : Fin (Theta2.dim 1))
          (q : Fin (dimF Theta1.depth)),
          Theta.weight Theta1.depth (Fin.cast hh i) q = (Theta2.weight 0 * Bmat) i (Fin.cast e2 q) := by
        intro hh e2 i q
        simp only [Theta, weightF]
        split_ifs
        · exfalso; omega
        · rw [hcast_id hh _ i, hcirr _ e2 q]
      have hb_mid : ∀ (hh : Theta2.dim 1 = dimF (Theta1.depth + 1)) (i : Fin (Theta2.dim 1)),
          Theta.bias Theta1.depth (Fin.cast hh i)
            = (∑ p : Fin (Theta2.dim 0),
                Theta2.weight 0 i p * Theta1.bias Theta1.depth (Fin.cast hDim p)) + Theta2.bias 0 i := by
        intro hh i
        simp only [Theta, biasF]
        split_ifs
        · exfalso; omega
        · rw [hcast_id hh _ i]
      let E' : Fin (Theta1.dim Theta1.depth) → ℝ := fun q => Theta1.evalAux Theta1.depth x q
      have hz1 : ∀ p : Fin (Theta2.dim 0),
          z1 p = Matrix.mulVec Bmat E' p + Theta1.bias Theta1.depth (Fin.cast hDim p) := by
        intro p
        show Theta1.evalAux (Theta1.depth + 1) x (Fin.cast hDim p)
          = Matrix.mulVec Bmat E' p + Theta1.bias Theta1.depth (Fin.cast hDim p)
        rw [hunfold Theta1 Theta1.depth x (Fin.cast hDim p)]
        rw [if_neg (show ¬ (Theta1.depth < Theta1.depth) from by omega)]
        rfl
      have hHigh0 : ∀ (hh : Theta2.dim 1 = dimF (Theta1.depth + 1)) (i : Fin (Theta2.dim 1)),
          Theta.evalAux (Theta1.depth + 1) z' (Fin.cast hh i) = Theta2.evalAux 1 z1 i := by
        intro hh i
        have hD : Theta1.depth < Theta.depth := by
          show Theta1.depth < Theta1.depth + Theta2.depth
          omega
        rw [hunfold Theta Theta1.depth z' (Fin.cast hh i), hunfold Theta2 0 z1 i]
        rw [if_pos hD, if_pos (show (0:ℕ) < Theta2.depth from by omega)]
        congr 1
        have hA : (∑ q : Fin (Theta.dim Theta1.depth),
              Theta.weight Theta1.depth (Fin.cast hh i) q * Theta.evalAux Theta1.depth z' q)
            = ∑ p : Fin (Theta2.dim 0), Theta2.weight 0 i p * Matrix.mulVec Bmat E' p := by
          have step1 : (∑ q : Fin (Theta.dim Theta1.depth),
              Theta.weight Theta1.depth (Fin.cast hh i) q * Theta.evalAux Theta1.depth z' q)
              = ∑ q : Fin (dimF Theta1.depth),
                ((Theta2.weight 0 * Bmat) i (Fin.cast (hlow Theta1.depth le_rfl) q)) *
                  (E' (Fin.cast (hlow Theta1.depth le_rfl) q)) := by
            refine Finset.sum_congr rfl ?_
            intro q _
            rw [hW_mid hh (hlow Theta1.depth le_rfl) i q, hLow Theta1.depth le_rfl q]
          rw [step1, hsum_cast (hlow Theta1.depth le_rfl)]
          have step2 : (∑ q' : Fin (Theta1.dim Theta1.depth),
                ((Theta2.weight 0 * Bmat) i
                    (Fin.cast (hlow Theta1.depth le_rfl) (Fin.cast (hlow Theta1.depth le_rfl).symm q'))) *
                  (E' (Fin.cast (hlow Theta1.depth le_rfl) (Fin.cast (hlow Theta1.depth le_rfl).symm q'))))
              = ∑ q' : Fin (Theta1.dim Theta1.depth), ((Theta2.weight 0 * Bmat) i q') * E' q' := by
            refine Finset.sum_congr rfl ?_
            intro q' _
            rw [hcast_cancel (hlow Theta1.depth le_rfl) (hlow Theta1.depth le_rfl) q']
          rw [step2]
          show Matrix.mulVec (Theta2.weight 0 * Bmat) E' i
            = Matrix.mulVec (Theta2.weight 0) (Matrix.mulVec Bmat E') i
          rw [Matrix.mulVec_mulVec]
        have hB : (∑ p : Fin (Theta2.dim 0), Theta2.weight 0 i p * z1 p)
            = (∑ p : Fin (Theta2.dim 0), Theta2.weight 0 i p * Matrix.mulVec Bmat E' p)
              + ∑ p : Fin (Theta2.dim 0),
                  Theta2.weight 0 i p * Theta1.bias Theta1.depth (Fin.cast hDim p) := by
          have hpt : ∀ p : Fin (Theta2.dim 0), Theta2.weight 0 i p * z1 p
              = Theta2.weight 0 i p * Matrix.mulVec Bmat E' p
                + Theta2.weight 0 i p * Theta1.bias Theta1.depth (Fin.cast hDim p) := by
            intro p
            rw [hz1 p, mul_add]
          rw [Finset.sum_congr rfl (fun p _ => hpt p), Finset.sum_add_distrib]
        have hz10 : (∑ q : Fin (Theta2.dim 0),
              Theta2.weight 0 i q * Theta2.evalAux 0 z1 q)
            = ∑ q : Fin (Theta2.dim 0), Theta2.weight 0 i q * z1 q :=
          Finset.sum_congr rfl (fun q _ => rfl)
        rw [hz10, hb_mid hh i, hA, hB]
        ring
      have hval_cast : ∀ {n m : ℕ} (h : n = m) (y : Fin n), (Fin.cast h y).val = y.val := by
        intro n m h y
        cases h
        rfl
      have hM_shift : ∀ (a b : ℕ) (hab : a = b)
          (v : Fin (Theta2.dim (a + 1))) (w : Fin (Theta2.dim a))
          (v' : Fin (Theta2.dim (b + 1))) (w' : Fin (Theta2.dim b)),
          v'.val = v.val → w'.val = w.val → Theta2.weight a v w = Theta2.weight b v' w' := by
        intro a b hab v w v' w' hv hw
        cases hab
        rw [Fin.ext hv, Fin.ext hw]
      have hb_shift : ∀ (a b : ℕ) (hab : a = b) (v : Fin (Theta2.dim (a + 1)))
          (v' : Fin (Theta2.dim (b + 1))),
          v'.val = v.val → Theta2.bias a v = Theta2.bias b v' := by
        intro a b hab v v' hv
        cases hab
        rw [Fin.ext hv]
      have hk : ∀ k : ℕ, dimF (Theta1.depth + 1 + k) = Theta2.dim (1 + k) := by
        intro k
        induction k with
        | zero => simpa using hmid_row
        | succ k ih =>
          have h1 := hge' (Theta1.depth + 1 + k) (by omega)
          have h2 : (Theta1.depth + 1 + k) - Theta1.depth + 1 = 1 + (k + 1) := by omega
          rw [h2] at h1
          exact h1
      have hW_high : ∀ (k : ℕ) (hh : Theta2.dim (1 + (k + 1)) = dimF (Theta1.depth + 1 + (k + 1)))
          (i : Fin (Theta2.dim (1 + (k + 1)))) (q : Fin (dimF (Theta1.depth + 1 + k))),
          Theta.weight (Theta1.depth + 1 + k) (Fin.cast hh i) q
            = Theta2.weight (1 + k) i (Fin.cast (hk k) q) := by
        intro k hh i q
        have hsub : (Theta1.depth + 1 + k) - Theta1.depth = 1 + k := by omega
        simp only [Theta, weightF]
        split_ifs with h1 h2
        · exfalso; omega
        · exfalso; omega
        · exact hM_shift _ _ hsub _ _ i (Fin.cast (hk k) q)
            (by rw [hval_cast, hval_cast]) (by rw [hval_cast, hval_cast])
      have hb_high : ∀ (k : ℕ) (hh : Theta2.dim (1 + (k + 1)) = dimF (Theta1.depth + 1 + (k + 1)))
          (i : Fin (Theta2.dim (1 + (k + 1)))),
          Theta.bias (Theta1.depth + 1 + k) (Fin.cast hh i) = Theta2.bias (1 + k) i := by
        intro k hh i
        have hsub : (Theta1.depth + 1 + k) - Theta1.depth = 1 + k := by omega
        simp only [Theta, biasF]
        split_ifs with h1 h2
        · exfalso; omega
        · exfalso; omega
        · exact hb_shift _ _ hsub _ i (by rw [hval_cast, hval_cast])
      have hHigh : ∀ (k : ℕ) (hh : Theta2.dim (1 + k) = dimF (Theta1.depth + 1 + k))
          (i : Fin (Theta2.dim (1 + k))),
          Theta.evalAux (Theta1.depth + 1 + k) z' (Fin.cast hh i) = Theta2.evalAux (1 + k) z1 i := by
        intro k
        induction k with
        | zero =>
          intro hh i
          exact hHigh0 hh i
        | succ k ih =>
          intro hh i
          show Theta.evalAux (Theta1.depth + 1 + k + 1) z' (Fin.cast hh i)
            = Theta2.evalAux (1 + k + 1) z1 i
          rw [hunfold Theta (Theta1.depth + 1 + k) z' (Fin.cast hh i),
            hunfold Theta2 (1 + k) z1 i]
          have hsumeq : (∑ q : Fin (Theta.dim (Theta1.depth + 1 + k)),
                Theta.weight (Theta1.depth + 1 + k) (Fin.cast hh i) q *
                  Theta.evalAux (Theta1.depth + 1 + k) z' q)
                + Theta.bias (Theta1.depth + 1 + k) (Fin.cast hh i)
              = (∑ p : Fin (Theta2.dim (1 + k)),
                  Theta2.weight (1 + k) i p * Theta2.evalAux (1 + k) z1 p)
                + Theta2.bias (1 + k) i := by
            have step1 : (∑ q : Fin (Theta.dim (Theta1.depth + 1 + k)),
                Theta.weight (Theta1.depth + 1 + k) (Fin.cast hh i) q *
                  Theta.evalAux (Theta1.depth + 1 + k) z' q)
                = ∑ q : Fin (dimF (Theta1.depth + 1 + k)),
                    Theta2.weight (1 + k) i (Fin.cast (hk k) q) *
                      Theta2.evalAux (1 + k) z1 (Fin.cast (hk k) q) := by
              refine Finset.sum_congr rfl ?_
              intro q _
              have h1 : Theta.evalAux (Theta1.depth + 1 + k) z' q
                  = Theta2.evalAux (1 + k) z1 (Fin.cast (hk k) q) := by
                have h2 := ih (hk k).symm (Fin.cast (hk k) q)
                rwa [hcast_id (hk k) (hk k).symm q] at h2
              rw [hW_high k hh i q, h1]
            rw [step1, hsum_cast (hk k), hb_high k hh i]
            congr 1
          by_cases hc : 1 + k < Theta2.depth
          · have hjd : Theta1.depth + 1 + k < Theta.depth := by
              show Theta1.depth + 1 + k < Theta1.depth + Theta2.depth
              omega
            rw [if_pos hjd, if_pos hc]
            congr 1
          · have hjd : ¬ (Theta1.depth + 1 + k < Theta.depth) := by
              show ¬ (Theta1.depth + 1 + k < Theta1.depth + Theta2.depth)
              omega
            rw [if_neg hjd, if_neg hc]
            congr 1
      have hcastAux : ∀ (P : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) {n m : ℕ} (h : n = m) (z : Fin (P.dim 0) → ℝ)
          (y : Fin (P.dim n)) (e : P.dim n = P.dim m),
          P.evalAux n z y = P.evalAux m z (Fin.cast e y) := by
        intro P n m h z y e
        subst h
        rw [show Fin.cast e y = y from Fin.ext (by rw [hval_cast])]
      have h1 : Theta.depth + 1 = Theta1.depth + 1 + Theta2.depth := by
        show Theta1.depth + Theta2.depth + 1 = Theta1.depth + 1 + Theta2.depth
        omega
      have h1e : Theta.dim (Theta.depth + 1) = Theta.dim (Theta1.depth + 1 + Theta2.depth) := by
        rw [h1]
      have hgoal1 : Theta.evalAux (Theta1.depth + 1 + Theta2.depth) z' (Fin.cast h1e i)
          = Theta2.evalAux (1 + Theta2.depth) z1 (Fin.cast (hk Theta2.depth) (Fin.cast h1e i)) := by
        have hh2 := hHigh Theta2.depth (hk Theta2.depth).symm (Fin.cast (hk Theta2.depth) (Fin.cast h1e i))
        rwa [hcast_id (hk Theta2.depth) (hk Theta2.depth).symm (Fin.cast h1e i)] at hh2
      have hgoal2 : Theta2.evalAux (1 + Theta2.depth) z1 (Fin.cast (hk Theta2.depth) (Fin.cast h1e i))
          = Theta2.evalAux (Theta2.depth + 1) z1 (Fin.cast hout i) := by
        rw [hcastAux Theta2 (show 1 + Theta2.depth = Theta2.depth + 1 from by omega) z1
          (Fin.cast (hk Theta2.depth) (Fin.cast h1e i))
          (by rw [show 1 + Theta2.depth = Theta2.depth + 1 from by omega])]
        congr 1
      calc Theta.eval z' i
          = Theta.evalAux (Theta.depth + 1) z' i := rfl
        _ = Theta.evalAux (Theta1.depth + 1 + Theta2.depth) z' (Fin.cast h1e i) :=
            hcastAux Theta h1 z' i h1e
        _ = Theta2.evalAux (1 + Theta2.depth) z1 (Fin.cast (hk Theta2.depth) (Fin.cast h1e i)) := hgoal1
        _ = Theta2.evalAux (Theta2.depth + 1) z1 (Fin.cast hout i) := hgoal2
        _ = Theta2.eval z1 (Fin.cast hout i) := rfl
  
  
    · have hsubN : ∀ {p q r s : ℕ} (hPQ : p = q) (hRS : r = s)
          (W : Matrix (Fin q) (Fin s) ℝ) (W' : Matrix (Fin p) (Fin r) ℝ),
          (∀ (i : Fin p) (j : Fin r), W' i j = W (Fin.cast hPQ i) (Fin.cast hRS j)) →
          ∀ (I : Finset (Fin p)) (J : Finset (Fin r)),
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm W' I J =
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm W (I.image (Fin.cast hPQ)) (J.image (Fin.cast hRS)) := by
        intro p q r s hPQ hRS W W' hrel I J
        subst hPQ
        subst hRS
        have hW' : W' = W := by
          funext i j
          rw [hrel i j]
          simp
        rw [hW']
        simp
      have hsub_nonneg : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (I : Finset (Fin p))
          (J : Finset (Fin q)), 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm W I J := by
        intro p q W I J
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
        split_ifs
        · exact norm_nonneg _
        · exact le_rfl
      have hadm_ne : ∀ (P : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (n : ℕ), (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet P n).Nonempty := by
        intro P n
        cases n with
        | zero => exact ⟨Finset.univ, rfl⟩
        | succ n =>
          show (if n = P.depth then {I : Finset (Fin (P.dim (n + 1))) | I = Finset.univ}
            else {I : Finset (Fin (P.dim (n + 1))) | ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair P n i ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair P n j)}).Nonempty
          split_ifs with h
          · exact ⟨Finset.univ, rfl⟩
          · exact ⟨∅, by simp⟩
      have hbdd_gen : ∀ (P : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (j : ℕ), BddAbove {c : ℝ |
          ∃ (I : Finset (Fin (P.dim (j + 1)))) (J : Finset (Fin (P.dim j))),
            I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet P (j + 1) ∧ J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet P j ∧ c = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (P.weight j) I J} := by
        intro P j
        have hEq : {c : ℝ | ∃ (I : Finset (Fin (P.dim (j + 1)))) (J : Finset (Fin (P.dim j))),
            I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet P (j + 1) ∧ J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet P j ∧ c = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (P.weight j) I J}
            = Set.range (fun p : {I : Finset (Fin (P.dim (j + 1))) // I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet P (j + 1)} ×
                {J : Finset (Fin (P.dim j)) // J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet P j} =>
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (P.weight j) p.1.1 p.2.1) := by
          ext c
          simp only [Set.mem_setOf_eq, Set.mem_range]
          constructor
          · rintro ⟨I, J, hI, hJ, rfl⟩
            exact ⟨(⟨I, hI⟩, ⟨J, hJ⟩), rfl⟩
          · rintro ⟨p, rfl⟩
            exact ⟨p.1.1, p.2.1, p.1.2, p.2.2, rfl⟩
        rw [hEq]
        exact Finite.bddAbove_range _
      have hssnp_nonneg : ∀ (P : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (j : ℕ), 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor P j := by
        intro P j
        obtain ⟨I, hI⟩ := hadm_ne P (j + 1)
        obtain ⟨J, hJ⟩ := hadm_ne P j
        exact Real.sSup_nonneg' ⟨PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (P.weight j) I J, ⟨I, J, hI, hJ, rfl⟩,
          hsub_nonneg (P.weight j) I J⟩
      have hW_low : ∀ (j : ℕ) (hj : j < Theta1.depth) (y : Fin (dimF (j + 1))) (q : Fin (dimF j))
          (e1 : dimF (j + 1) = Theta1.dim (j + 1)) (e2 : dimF j = Theta1.dim j),
          Theta.weight j y q = Theta1.weight j (Fin.cast e1 y) (Fin.cast e2 q) := by
        intro j hj y q e1 e2
        simp only [Theta, weightF, dif_pos hj]
      have hb_low : ∀ (j : ℕ) (hj : j < Theta1.depth) (y : Fin (dimF (j + 1)))
          (e1 : dimF (j + 1) = Theta1.dim (j + 1)),
          Theta.bias j y = Theta1.bias j (Fin.cast e1 y) := by
        intro j hj y e1
        simp only [Theta, biasF, dif_pos hj]
      have himg_univ : ∀ {n m : ℕ} (e : n = m),
          (Finset.univ : Finset (Fin n)).image (Fin.cast e) = Finset.univ := by
        intro n m e
        ext a
        constructor
        · intro _
          simp
        · intro _
          exact Finset.mem_image.mpr ⟨Fin.cast e.symm a, Finset.mem_univ _, Fin.ext rfl⟩
      have hnegL : ∀ (j : ℕ) (hj : j < Theta1.depth) (e1 : dimF (j + 1) = Theta1.dim (j + 1))
          (e2 : dimF j = Theta1.dim j) (i i' : Fin (dimF (j + 1))),
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta1 j (Fin.cast e1 i) = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta1 j (Fin.cast e1 i')) →
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta j i = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta j i') := by
        intro j hj e1 e2 i i' h
        have hfst : ∀ q' : Fin (Theta1.dim j),
            Theta1.weight j (Fin.cast e1 i) q' = -(Theta1.weight j (Fin.cast e1 i') q') := by
          intro q'
          exact congrArg (fun g => g q') (congrArg Prod.fst h)
        have hsnd : Theta1.bias j (Fin.cast e1 i) = -(Theta1.bias j (Fin.cast e1 i')) :=
          congrArg Prod.snd h
        refine Prod.ext ?_ ?_
        · funext q
          show Theta.weight j i q = -(Theta.weight j i' q)
          rw [hW_low j hj i q e1 e2, hW_low j hj i' q e1 e2]
          exact hfst (Fin.cast e2 q)
        · show Theta.bias j i = -(Theta.bias j i')
          rw [hb_low j hj i e1, hb_low j hj i' e1]
          exact hsnd
      have hAdmL0 : ∀ (e : dimF 0 = Theta1.dim 0) (I : Finset (Fin (dimF 0))),
          I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta 0 → I.image (Fin.cast e) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta1 0 := by
        intro e I hI
        rw [show I = Finset.univ from hI]
        exact himg_univ e
      have hAdmL_succ : ∀ (j : ℕ) (hj : j < Theta1.depth)
          (e1 : dimF (j + 1) = Theta1.dim (j + 1)) (I : Finset (Fin (dimF (j + 1)))),
          I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta (j + 1) → I.image (Fin.cast e1) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta1 (j + 1) := by
        intro j hj e1 I hI
        have hd1 : ¬ (j = Theta.depth) := by
          show ¬ (j = Theta1.depth + Theta2.depth)
          omega
        have hd2 : ¬ (j = Theta1.depth) := by omega
        have e2 : dimF j = Theta1.dim j := hlow j (by omega)
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet] at hI
        rw [if_neg hd1] at hI
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
        rw [if_neg hd2]
        intro a ha a' ha' hne hcontra
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp ha'
        exact hI i hi i' hi' (fun h => hne (by rw [h])) (hnegL j hj e1 e2 i i' hcontra)
      have hAdmL_j : ∀ (j : ℕ) (hj : j ≤ Theta1.depth) (e : dimF j = Theta1.dim j)
          (J : Finset (Fin (dimF j))),
          J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta j → J.image (Fin.cast e) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta1 j := by
        intro j hj e J hJ
        cases j with
        | zero =>
          rw [show J = Finset.univ from hJ]
          exact himg_univ e
        | succ m =>
          have hd1 : ¬ (m = Theta.depth) := by
            show ¬ (m = Theta1.depth + Theta2.depth)
            omega
          have hd2 : ¬ (m = Theta1.depth) := by omega
          have e2 : dimF m = Theta1.dim m := hlow m (by omega)
          simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet] at hJ
          rw [if_neg hd1] at hJ
          simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
          rw [if_neg hd2]
          intro a ha a' ha' hne hcontra
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp ha'
          exact hJ i hi i' hi' (fun h => hne (by rw [h]))
            (hnegL m (by omega) e e2 i i' hcontra)
      have hlow_factor : ∀ j : ℕ, j < Theta1.depth → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta j ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 j := by
        intro j hj
        have hne : ({c : ℝ | ∃ (I : Finset (Fin (Theta.dim (j + 1))))
            (J : Finset (Fin (Theta.dim j))),
            I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta (j + 1) ∧ J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta j ∧
              c = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta.weight j) I J}).Nonempty := by
          obtain ⟨I, hI⟩ := hadm_ne Theta (j + 1)
          obtain ⟨J, hJ⟩ := hadm_ne Theta j
          exact ⟨PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta.weight j) I J, I, J, hI, hJ, rfl⟩
        refine csSup_le hne ?_
        rintro c ⟨I, J, hI, hJ, rfl⟩
        have e1 : dimF (j + 1) = Theta1.dim (j + 1) := hlow (j + 1) (by omega)
        have e2 : dimF j = Theta1.dim j := hlow j (by omega)
        have hI' : I.image (Fin.cast e1) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta1 (j + 1) := hAdmL_succ j hj e1 I hI
        have hJ' : J.image (Fin.cast e2) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta1 j := hAdmL_j j (by omega) e2 J hJ
        have heq : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta.weight j) I J =
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta1.weight j) (I.image (Fin.cast e1)) (J.image (Fin.cast e2)) :=
          hsubN e1 e2 (Theta1.weight j) (Theta.weight j)
            (fun i q => hW_low j hj i q e1 e2) I J
        rw [heq]
        exact le_csSup (hbdd_gen Theta1 j)
          ⟨I.image (Fin.cast e1), J.image (Fin.cast e2), hI', hJ', rfl⟩
      have hval_cast : ∀ {n m : ℕ} (h : n = m) (y : Fin n), (Fin.cast h y).val = y.val := by
        intro n m h y
        cases h
        rfl
      have hM_shift : ∀ (a b : ℕ) (hab : a = b)
          (v : Fin (Theta2.dim (a + 1))) (w : Fin (Theta2.dim a))
          (v' : Fin (Theta2.dim (b + 1))) (w' : Fin (Theta2.dim b)),
          v'.val = v.val → w'.val = w.val → Theta2.weight a v w = Theta2.weight b v' w' := by
        intro a b hab v w v' w' hv hw
        cases hab
        rw [Fin.ext hv, Fin.ext hw]
      have hb_shift : ∀ (a b : ℕ) (hab : a = b) (v : Fin (Theta2.dim (a + 1)))
          (v' : Fin (Theta2.dim (b + 1))),
          v'.val = v.val → Theta2.bias a v = Theta2.bias b v' := by
        intro a b hab v v' hv
        cases hab
        rw [Fin.ext hv]
      have hadm_succ_elim : ∀ (P : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (n : ℕ) (I : Finset (Fin (P.dim (n + 1)))),
          I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet P (n + 1) →
          (n = P.depth ∧ I = Finset.univ) ∨
            (n ≠ P.depth ∧ ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair P n i ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair P n j)) := by
        intro P n I hI
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet] at hI
        by_cases h : n = P.depth
        · refine Or.inl ⟨h, ?_⟩
          rw [if_pos h] at hI
          exact hI
        · refine Or.inr ⟨h, ?_⟩
          rw [if_neg h] at hI
          exact hI
      have hadm_succ_of_univ : ∀ (P : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (n : ℕ) (I : Finset (Fin (P.dim (n + 1)))),
          n = P.depth → I = Finset.univ → I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet P (n + 1) := by
        intro P n I h hI
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
        rw [if_pos h]
        exact hI
      have hadm_succ_of_pair : ∀ (P : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (n : ℕ) (I : Finset (Fin (P.dim (n + 1)))),
          n ≠ P.depth →
          (∀ i ∈ I, ∀ j ∈ I, i ≠ j → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair P n i ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair P n j)) →
          I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet P (n + 1) := by
        intro P n I h hI
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
        rw [if_neg h]
        exact hI
      have hkd : ∀ k : ℕ, 1 ≤ k → dimF (Theta1.depth + k) = Theta2.dim k := by
        intro k hk1
        rw [hge (Theta1.depth + k) (by omega)]
        congr 1
        omega
      have hkd' : ∀ k : ℕ, 1 ≤ k → dimF (Theta1.depth + k + 1) = Theta2.dim (k + 1) := by
        intro k hk1
        rw [hge' (Theta1.depth + k) (by omega)]
        congr 1
        omega
      have hW_hi : ∀ (k : ℕ) (hk1 : 1 ≤ k) (y : Fin (dimF (Theta1.depth + k + 1)))
          (q : Fin (dimF (Theta1.depth + k)))
          (e1 : dimF (Theta1.depth + k + 1) = Theta2.dim (k + 1))
          (e2 : dimF (Theta1.depth + k) = Theta2.dim k),
          Theta.weight (Theta1.depth + k) y q
            = Theta2.weight k (Fin.cast e1 y) (Fin.cast e2 q) := by
        intro k hk1 y q e1 e2
        have hsub : (Theta1.depth + k) - Theta1.depth = k := by omega
        simp only [Theta, weightF]
        split_ifs with h1 h2
        · exfalso; omega
        · exfalso; omega
        · exact hM_shift _ _ hsub _ _ (Fin.cast e1 y) (Fin.cast e2 q)
            (by rw [hval_cast, hval_cast]) (by rw [hval_cast, hval_cast])
      have hb_hi : ∀ (k : ℕ) (hk1 : 1 ≤ k) (y : Fin (dimF (Theta1.depth + k + 1)))
          (e1 : dimF (Theta1.depth + k + 1) = Theta2.dim (k + 1)),
          Theta.bias (Theta1.depth + k) y = Theta2.bias k (Fin.cast e1 y) := by
        intro k hk1 y e1
        have hsub : (Theta1.depth + k) - Theta1.depth = k := by omega
        simp only [Theta, biasF]
        split_ifs with h1 h2
        · exfalso; omega
        · exfalso; omega
        · exact hb_shift _ _ hsub _ (Fin.cast e1 y) (by rw [hval_cast, hval_cast])
      have hnegH : ∀ (k : ℕ) (hk1 : 1 ≤ k)
          (e1 : dimF (Theta1.depth + k + 1) = Theta2.dim (k + 1))
          (e2 : dimF (Theta1.depth + k) = Theta2.dim k)
          (y y' : Fin (dimF (Theta1.depth + k + 1))),
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta2 k (Fin.cast e1 y) = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta2 k (Fin.cast e1 y')) →
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta (Theta1.depth + k) y = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta (Theta1.depth + k) y') := by
        intro k hk1 e1 e2 y y' h
        have hfst : ∀ q' : Fin (Theta2.dim k),
            Theta2.weight k (Fin.cast e1 y) q' = -(Theta2.weight k (Fin.cast e1 y') q') := by
          intro q'
          exact congrArg (fun g => g q') (congrArg Prod.fst h)
        have hsnd : Theta2.bias k (Fin.cast e1 y) = -(Theta2.bias k (Fin.cast e1 y')) :=
          congrArg Prod.snd h
        refine Prod.ext ?_ ?_
        · funext q
          show Theta.weight (Theta1.depth + k) y q = -(Theta.weight (Theta1.depth + k) y' q)
          rw [hW_hi k hk1 y q e1 e2, hW_hi k hk1 y' q e1 e2]
          exact hfst (Fin.cast e2 q)
        · show Theta.bias (Theta1.depth + k) y = -(Theta.bias (Theta1.depth + k) y')
          rw [hb_hi k hk1 y e1, hb_hi k hk1 y' e1]
          exact hsnd
      have hcirr : ∀ {n m : ℕ} (h h' : n = m) (y : Fin n), Fin.cast h y = Fin.cast h' y := by
        intro n m h h' y
        cases h
        cases h'
        rfl
      have hW_mid : ∀ (hh : dimF (Theta1.depth + 1) = Theta2.dim 1)
          (y : Fin (dimF (Theta1.depth + 1)))
          (e2 : dimF Theta1.depth = Theta1.dim Theta1.depth) (q : Fin (dimF Theta1.depth)),
          Theta.weight Theta1.depth y q
            = (Theta2.weight 0 * Bmat) (Fin.cast hh y) (Fin.cast e2 q) := by
        intro hh y e2 q
        simp only [Theta, weightF]
        split_ifs
        · exfalso; omega
        · rw [hcirr _ hh y, hcirr _ e2 q]
      have hb_mid : ∀ (hh : dimF (Theta1.depth + 1) = Theta2.dim 1)
          (y : Fin (dimF (Theta1.depth + 1))),
          Theta.bias Theta1.depth y =
            (∑ p : Fin (Theta2.dim 0),
              Theta2.weight 0 (Fin.cast hh y) p * Theta1.bias Theta1.depth (Fin.cast hDim p))
            + Theta2.bias 0 (Fin.cast hh y) := by
        intro hh y
        simp only [Theta, biasF]
        split_ifs
        · exfalso; omega
        · rw [hcirr _ hh y]
      have hnegS : ∀ (e : dimF (Theta1.depth + 1) = Theta2.dim 1)
          (y y' : Fin (dimF (Theta1.depth + 1))),
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta2 0 (Fin.cast e y) = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta2 0 (Fin.cast e y')) →
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta Theta1.depth y = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta Theta1.depth y') := by
        intro e y y' h
        have hA : ∀ p : Fin (Theta2.dim 0),
            Theta2.weight 0 (Fin.cast e y) p = -(Theta2.weight 0 (Fin.cast e y') p) := by
          intro p
          exact congrArg (fun g => g p) (congrArg Prod.fst h)
        have hbA : Theta2.bias 0 (Fin.cast e y) = -(Theta2.bias 0 (Fin.cast e y')) :=
          congrArg Prod.snd h
        have hcol : dimF Theta1.depth = Theta1.dim Theta1.depth := hlow Theta1.depth le_rfl
        refine Prod.ext ?_ ?_
        · funext q
          show Theta.weight Theta1.depth y q = -(Theta.weight Theta1.depth y' q)
          rw [hW_mid e y hcol q, hW_mid e y' hcol q]
          show (∑ p : Fin (Theta2.dim 0),
                Theta2.weight 0 (Fin.cast e y) p * Bmat p (Fin.cast hcol q))
              = -(∑ p : Fin (Theta2.dim 0),
                Theta2.weight 0 (Fin.cast e y') p * Bmat p (Fin.cast hcol q))
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl (fun p _ => by rw [hA p]; ring)
        · show Theta.bias Theta1.depth y = -(Theta.bias Theta1.depth y')
          rw [hb_mid e y, hb_mid e y']
          have hsum : (∑ p : Fin (Theta2.dim 0),
                Theta2.weight 0 (Fin.cast e y) p * Theta1.bias Theta1.depth (Fin.cast hDim p))
              = -(∑ p : Fin (Theta2.dim 0),
                Theta2.weight 0 (Fin.cast e y') p * Theta1.bias Theta1.depth (Fin.cast hDim p)) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl (fun p _ => by rw [hA p]; ring)
          rw [hsum, hbA]
          ring
      have hneg_row : ∀ (m : ℕ) (e : dimF (Theta1.depth + (m + 1)) = Theta2.dim (m + 1))
          (y y' : Fin (dimF (Theta1.depth + (m + 1)))),
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta2 m (Fin.cast e y) = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta2 m (Fin.cast e y')) →
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta (Theta1.depth + m) y = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta (Theta1.depth + m) y') := by
        intro m e y y' h
        cases m with
        | zero => exact hnegS e y y' h
        | succ m' =>
          exact hnegH (m' + 1) (by omega) e (hkd (m' + 1) (by omega)) y y' h
      have hAdmH_row : ∀ (k : ℕ) (hk1 : 1 ≤ k)
          (e1 : dimF (Theta1.depth + k + 1) = Theta2.dim (k + 1))
          (I : Finset (Fin (dimF (Theta1.depth + k + 1)))),
          I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta (Theta1.depth + k + 1) →
            I.image (Fin.cast e1) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta2 (k + 1) := by
        intro k hk1 e1 I hI
        rcases hadm_succ_elim Theta (Theta1.depth + k) I hI with ⟨h, hu⟩ | ⟨h, hp⟩
        · have hk2 : k = Theta2.depth := by
            have h' : Theta1.depth + k = Theta1.depth + Theta2.depth := h
            omega
          exact hadm_succ_of_univ Theta2 k _ hk2 (by rw [hu, himg_univ e1])
        · have hk2 : k ≠ Theta2.depth := by
            intro hh
            exact h (by show Theta1.depth + k = Theta1.depth + Theta2.depth; omega)
          refine hadm_succ_of_pair Theta2 k _ hk2 ?_
          intro a ha a' ha' hne hcontra
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp ha'
          exact hp y hy y' hy' (fun hh => hne (by rw [hh]))
            (hnegH k hk1 e1 (hkd k hk1) y y' hcontra)
      have hAdmH_col : ∀ (k : ℕ) (hk1 : 1 ≤ k)
          (e : dimF (Theta1.depth + k) = Theta2.dim k)
          (J : Finset (Fin (dimF (Theta1.depth + k)))),
          J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta (Theta1.depth + k) → J.image (Fin.cast e) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta2 k := by
        intro k hk1 e J hJ
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        have hJ' : J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta ((Theta1.depth + m) + 1) := hJ
        rcases hadm_succ_elim Theta (Theta1.depth + m) J hJ' with ⟨h, hu⟩ | ⟨h, hp⟩
        · have hm2 : m = Theta2.depth := by
            have h' : Theta1.depth + m = Theta1.depth + Theta2.depth := h
            omega
          exact hadm_succ_of_univ Theta2 m _ hm2 (by rw [hu, himg_univ e])
        · have hm2 : m ≠ Theta2.depth := by
            intro hh
            exact h (by show Theta1.depth + m = Theta1.depth + Theta2.depth; omega)
          refine hadm_succ_of_pair Theta2 m _ hm2 ?_
          intro a ha a' ha' hne hcontra
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp ha'
          exact hp y hy y' hy' (fun hh => hne (by rw [hh])) (hneg_row m e y y' hcontra)
      have hhigh_factor : ∀ (k : ℕ), 1 ≤ k → k ≤ Theta2.depth →
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta (Theta1.depth + k) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 k := by
        intro k hk1 hk2
        have hne : ({c : ℝ | ∃ (I : Finset (Fin (Theta.dim (Theta1.depth + k + 1))))
            (J : Finset (Fin (Theta.dim (Theta1.depth + k)))),
            I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta (Theta1.depth + k + 1) ∧ J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta (Theta1.depth + k) ∧
              c = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta.weight (Theta1.depth + k)) I J}).Nonempty := by
          obtain ⟨I, hI⟩ := hadm_ne Theta (Theta1.depth + k + 1)
          obtain ⟨J, hJ⟩ := hadm_ne Theta (Theta1.depth + k)
          exact ⟨PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta.weight (Theta1.depth + k)) I J, I, J, hI, hJ, rfl⟩
        refine csSup_le hne ?_
        rintro c ⟨I, J, hI, hJ, rfl⟩
        have e1 : dimF (Theta1.depth + k + 1) = Theta2.dim (k + 1) := hkd' k hk1
        have e2 : dimF (Theta1.depth + k) = Theta2.dim k := hkd k hk1
        have hI' : I.image (Fin.cast e1) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta2 (k + 1) := hAdmH_row k hk1 e1 I hI
        have hJ' : J.image (Fin.cast e2) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta2 k := hAdmH_col k hk1 e2 J hJ
        have heq : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta.weight (Theta1.depth + k)) I J =
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta2.weight k) (I.image (Fin.cast e1)) (J.image (Fin.cast e2)) :=
          hsubN e1 e2 (Theta2.weight k) (Theta.weight (Theta1.depth + k))
            (fun i q => hW_hi k hk1 i q e1 e2) I J
        rw [heq]
        exact le_csSup (hbdd_gen Theta2 k)
          ⟨I.image (Fin.cast e1), J.image (Fin.cast e2), hI', hJ', rfl⟩
      have himage_refl : ∀ {n : ℕ} (h : n = n) (s : Finset (Fin n)), s.image (Fin.cast h) = s := by
        intro n h s
        cases h
        simp
      have hsplice_factor : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta Theta1.depth ≤
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 Theta1.depth := by
        have hne : ({c : ℝ | ∃ (I : Finset (Fin (Theta.dim (Theta1.depth + 1))))
            (J : Finset (Fin (Theta.dim Theta1.depth))),
            I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta (Theta1.depth + 1) ∧ J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta Theta1.depth ∧
              c = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta.weight Theta1.depth) I J}).Nonempty := by
          obtain ⟨I, hI⟩ := hadm_ne Theta (Theta1.depth + 1)
          obtain ⟨J, hJ⟩ := hadm_ne Theta Theta1.depth
          exact ⟨PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta.weight Theta1.depth) I J, I, J, hI, hJ, rfl⟩
        refine csSup_le hne ?_
        rintro c ⟨I, J, hI, hJ, rfl⟩
        have hI' : I.image (Fin.cast hmid_row) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta2 1 :=
          hAdmH_col 1 le_rfl hmid_row I hI
        have hJ' : J.image (Fin.cast hmid_col) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta1 Theta1.depth :=
          hAdmL_j Theta1.depth le_rfl hmid_col J hJ
        have heq : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta.weight Theta1.depth) I J =
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta2.weight 0 * Bmat) (I.image (Fin.cast hmid_row))
              (J.image (Fin.cast hmid_col)) :=
          hsubN hmid_row hmid_col (Theta2.weight 0 * Bmat) (Theta.weight Theta1.depth)
            (fun i q => hW_mid hmid_row i hmid_col q) I J
        rw [heq]
        have hchild := native_cross_statopia_math_node_1957021541_ef30e247 (Theta2.weight 0) Bmat
          (I.image (Fin.cast hmid_row)) (J.image (Fin.cast hmid_col))
        have hfac1 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta2.weight 0) (I.image (Fin.cast hmid_row))
              (Finset.univ : Finset (Fin (Theta2.dim 0))) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 0 :=
          le_csSup (hbdd_gen Theta2 0)
            ⟨I.image (Fin.cast hmid_row), Finset.univ, hI', rfl, rfl⟩
        have hfac2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm Bmat (Finset.univ : Finset (Fin (Theta2.dim 0)))
              (J.image (Fin.cast hmid_col)) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 Theta1.depth := by
          have heqB : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm Bmat (Finset.univ : Finset (Fin (Theta2.dim 0)))
              (J.image (Fin.cast hmid_col)) =
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta1.weight Theta1.depth)
                (Finset.univ.image (Fin.cast hDim))
                ((J.image (Fin.cast hmid_col)).image
                  (Fin.cast (rfl : Theta1.dim Theta1.depth = Theta1.dim Theta1.depth))) :=
            hsubN hDim rfl (Theta1.weight Theta1.depth) Bmat (fun i j => rfl) Finset.univ
              (J.image (Fin.cast hmid_col))
          rw [heqB, himage_refl rfl (J.image (Fin.cast hmid_col))]
          have hrow : Finset.univ.image (Fin.cast hDim) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta1 (Theta1.depth + 1) := by
            rw [himg_univ hDim]
            exact hadm_succ_of_univ Theta1 Theta1.depth _ rfl rfl
          exact le_csSup (hbdd_gen Theta1 Theta1.depth)
            ⟨Finset.univ.image (Fin.cast hDim), J.image (Fin.cast hmid_col), hrow, hJ', rfl⟩
        exact le_trans hchild
          (mul_le_mul hfac1 hfac2 (hsub_nonneg Bmat Finset.univ _) (hssnp_nonneg Theta2 0))
      have hnnP : ∀ (P : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (s : Finset ℕ), 0 ≤ ∏ j ∈ s, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor P j :=
        fun P s => Finset.prod_nonneg (fun j _ => hssnp_nonneg P j)
      have hA : (∏ j ∈ Finset.range Theta1.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta j)
          ≤ ∏ j ∈ Finset.range Theta1.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 j :=
        Finset.prod_le_prod (fun j _ => hssnp_nonneg Theta j)
          (fun j hj => hlow_factor j (Finset.mem_range.mp hj))
      have hC : (∏ j ∈ Finset.range Theta2.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta (Theta1.depth + (j + 1)))
          ≤ ∏ j ∈ Finset.range Theta2.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 (j + 1) :=
        Finset.prod_le_prod (fun k _ => hssnp_nonneg Theta (Theta1.depth + (k + 1)))
          (fun j hj => hhigh_factor (j + 1) (by omega)
            (by have := Finset.mem_range.mp hj; omega))
      have hnnC : 0 ≤ ∏ j ∈ Finset.range Theta2.depth,
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta (Theta1.depth + (j + 1)) :=
        Finset.prod_nonneg (fun k _ => hssnp_nonneg Theta (Theta1.depth + (k + 1)))
      have hinner : (∏ j ∈ Finset.range Theta2.depth,
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta (Theta1.depth + (j + 1))) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta Theta1.depth
          ≤ (∏ j ∈ Finset.range Theta2.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 (j + 1)) *
            (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 Theta1.depth) :=
        mul_le_mul_of_nonneg' hC hsplice_factor (hssnp_nonneg Theta Theta1.depth)
          (Finset.prod_nonneg (fun k _ => hssnp_nonneg Theta2 (k + 1)))
      have hLG : Theta.splitNormProduct
          = (∏ j ∈ Finset.range Theta1.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta j) *
            ((∏ j ∈ Finset.range Theta2.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta (Theta1.depth + (j + 1))) *
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta Theta1.depth) := by
        show (∏ j ∈ Finset.range ((Theta1.depth + Theta2.depth) + 1), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta j) =
          (∏ j ∈ Finset.range Theta1.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta j) *
            ((∏ j ∈ Finset.range Theta2.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta (Theta1.depth + (j + 1))) *
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta Theta1.depth)
        rw [show (Theta1.depth + Theta2.depth) + 1 = Theta1.depth + (Theta2.depth + 1) from by omega,
          Finset.prod_range_add (fun j => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta j) Theta1.depth (Theta2.depth + 1),
          Finset.prod_range_succ' (fun j => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta (Theta1.depth + j)) Theta2.depth]
        simp only [Nat.add_zero]
      have hR1 : Theta1.splitNormProduct
          = (∏ j ∈ Finset.range Theta1.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 j) *
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 Theta1.depth :=
        Finset.prod_range_succ (fun j => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 j) Theta1.depth
      have hR2 : Theta2.splitNormProduct
          = (∏ j ∈ Finset.range Theta2.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 (j + 1)) *
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 0 :=
        Finset.prod_range_succ' (fun j => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 j) Theta2.depth
      rw [hLG, hR1, hR2]
      calc (∏ j ∈ Finset.range Theta1.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta j) *
            ((∏ j ∈ Finset.range Theta2.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta (Theta1.depth + (j + 1))) *
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta Theta1.depth)
          ≤ (∏ j ∈ Finset.range Theta1.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 j) *
            ((∏ j ∈ Finset.range Theta2.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 (j + 1)) *
              (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 Theta1.depth)) :=
            mul_le_mul_of_nonneg' hA hinner
              (mul_nonneg hnnC (hssnp_nonneg Theta Theta1.depth))
              (hnnP Theta1 (Finset.range Theta1.depth))
        _ = (∏ j ∈ Finset.range Theta1.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 j) *
                PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 Theta1.depth *
              ((∏ j ∈ Finset.range Theta2.depth, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 (j + 1)) *
                PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 0) := by ring
  have native_cross_statopia_math_node_2458608351_cad156b5 : ∀ (k : ℕ) (hk : 2 ≤ k) (D : ℕ) (hD : 1 ≤ D),
    ∃ φ : (Fin k → ℝ) → ℝ,
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.InSSNNClass k (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd k D) (10 * k)
        ((6 * Real.sqrt (2 * Real.exp 1)) ^ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k)) φ ∧
        ∀ x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube k,
          |φ x - ∏ j : Fin k, x j| ≤
            9 * ((2.1 : ℝ) ^ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k) - 1) * (2 : ℝ) ^ (-(2 * (D : ℤ))) := by
    intro k hk D hD
    classical
    have hDd : 1 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd k D := by
      have h : D ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd k D := by
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd
        omega
      omega
    have hmonoClass : ∀ (D' W' : ℕ) (G G' : ℝ) (f : (Fin k → ℝ) → ℝ),
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.InSSNNClass k D' W' G f → G ≤ G' → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.InSSNNClass k D' W' G' f := by
      rintro D' W' G G' f ⟨Θ, hd, hin, hout, hw, hρ, hev⟩ hGG
      exact ⟨Θ, hd, hin, hout, hw, le_trans hρ hGG, hev⟩
    have hm : PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.mOf k = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k := by
      have hk0 : 0 < k := by omega
      have hk1 : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk0
      have hlt : (1:ℝ) < 2 := by norm_num
      unfold PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.mOf PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md
      refine Nat.le_antisymm ?_ ?_
      · rw [Nat.ceil_le]
        have hkpow : k ≤ 2 ^ Nat.clog 2 k := Nat.le_pow_clog (by norm_num : 1 < 2) k
        have hle' : (k:ℝ) ≤ (2:ℝ) ^ ((Nat.clog 2 k : ℕ) : ℝ) := by
          have h2 : (k:ℝ) ≤ ((2 ^ Nat.clog 2 k : ℕ) : ℝ) := by exact_mod_cast hkpow
          simpa using h2
        exact (Real.logb_le_iff_le_rpow hlt hk1).mpr hle'
      · rw [Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)]
        have hlog : Real.logb 2 (k:ℝ) ≤ ((⌈Real.logb 2 (k:ℝ)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
        have hkm : (k:ℝ) ≤ (2:ℝ) ^ ((⌈Real.logb 2 (k:ℝ)⌉₊ : ℕ) : ℝ) :=
          (Real.logb_le_iff_le_rpow hlt hk1).mp hlog
        rw [Real.rpow_natCast] at hkm
        exact_mod_cast hkm
    have hbridge : ∀ (H W : ℕ) (G : ℝ) (φ : (Fin k → ℝ) → ℝ),
        PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.SSNN H W k G φ →
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.InSSNNClass k H W G φ := by
      intro H W G φ h
      obtain ⟨N, h0, h1, hFNN, hrho, hfun⟩ := h
      obtain ⟨-, hwidth, -⟩ := hFNN
      set wt : (j : ℕ) → Matrix (Fin (N.dims (j + 1))) (Fin (N.dims j)) ℝ :=
        fun j => if hj : j < H + 1 then N.W ⟨j, hj⟩ else 0 with hwt
      set bt : (j : ℕ) → Fin (N.dims (j + 1)) → ℝ :=
        fun j => if hj : j < H + 1 then N.b ⟨j, hj⟩ else 0 with hbt
      refine ⟨⟨H, N.dims, wt, bt⟩, rfl, h0, h1, hwidth, ?_, ?_⟩
      · have hrows : ∀ (j : ℕ) (hj : j ≤ H),
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet ⟨H, N.dims, wt, bt⟩ (j + 1) =
              PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Irows N j hj := by
          intro j hj
          have hj' : j < H + 1 := by omega
          ext I
          by_cases h : j = H
          · simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Irows,
              h, ite_true, dif_pos, Set.mem_setOf_eq, Set.mem_singleton_iff]
          · simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Irows,
              h, ite_false, Set.mem_setOf_eq,
              PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.admissible,
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair, hwt, hbt, dif_pos hj']
            simp only [dif_neg (show ¬False from fun x => x), Set.mem_setOf_eq]
        have hcols : ∀ (j : ℕ) (hj : j ≤ H),
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet ⟨H, N.dims, wt, bt⟩ j =
              PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Icols N j hj := by
          intro j hj
          cases j with
          | zero =>
            ext I
            simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Icols,
              Set.mem_setOf_eq, Set.mem_singleton_iff]
          | succ k =>
            have hkH : k ≠ H := by omega
            have hk' : k < H + 1 := by omega
            ext I
            simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Icols,
              hkH, ite_false, Set.mem_setOf_eq,
              PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.admissible,
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair, hwt, hbt, dif_pos hk']
        have hfac : ∀ (j : ℕ) (hj : j ≤ H),
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor ⟨H, N.dims, wt, bt⟩ j =
              PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt N ⟨j, by omega⟩ := by
          intro j hj
          have hje : j < H + 1 := by omega
          have hR := hrows j hj
          have hC := hcols j hj
          have hsub : ∀ (I : Finset (Fin (N.dims (j + 1)))) (J : Finset (Fin (N.dims j))),
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (wt j) I J =
                PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.matOpNorm
                  ((N.W ⟨j, hje⟩).submatrix (fun (i : ↥I) => ↑i) (fun (q : ↥J) => ↑q)) := by
            intro I J
            have hwtj : wt j = N.W ⟨j, hje⟩ := by
              simp only [hwt, dif_pos hje]
            rw [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm, hwtj]
            by_cases hIJ : I.Nonempty ∧ J.Nonempty
            · rw [if_pos hIJ]
              have hmat : ((fun (i : ↥I) (j' : ↥J) => N.W ⟨j, hje⟩ i j') : Matrix ↥I ↥J ℝ)
                  = (N.W ⟨j, hje⟩).submatrix (fun (i : ↥I) => ↑i) (fun (q : ↥J) => ↑q) := by
                ext i j'
                simp [Matrix.submatrix]
              rw [hmat]
              simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm,
                PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.matOpNorm]
            · rw [if_neg hIJ]
              symm
              simp only [PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.matOpNorm]
              rcases not_and_or.mp hIJ with hI | hJ
              · have hIf : ∀ x, x ∉ I := fun x hx => hI ⟨x, hx⟩
                have hz : LinearMap.toContinuousLinearMap
                    (Matrix.toEuclideanLin ((N.W ⟨j, hje⟩).submatrix (fun (i : ↥I) => ↑i) (fun (q : ↥J) => ↑q))) = 0 := by
                  ext y i
                  exact absurd i.2 (hIf i.1)
                rw [hz]
                simp
              · have hJf : ∀ x, x ∉ J := fun x hx => hJ ⟨x, hx⟩
                have hz : LinearMap.toContinuousLinearMap
                    (Matrix.toEuclideanLin ((N.W ⟨j, hje⟩).submatrix (fun (i : ↥I) => ↑i) (fun (q : ↥J) => ↑q))) = 0 := by
                  ext y i
                  have hy : y = 0 := by
                    ext jj
                    exact absurd jj.2 (hJf jj.1)
                  rw [hy]
                  simp
                rw [hz]
                simp
          simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor,
            PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt]
          congr 1
          ext c
          constructor
          · rintro ⟨I, J, hI, hJ, rfl⟩
            exact ⟨I, by rw [← hR]; exact hI, J, by rw [← hC]; exact hJ, hsub I J⟩
          · rintro ⟨I, hI, J, hJ, rfl⟩
            exact ⟨I, J, by rw [hR]; exact hI, by rw [hC]; exact hJ, (hsub I J).symm⟩
        have hprod : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct ⟨H, N.dims, wt, bt⟩ =
            PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.rho N := by
          set f : ℕ → ℝ := fun j => if h : j < H + 1 then
            PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt N ⟨j, h⟩
            else 0 with hf
          have hL : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct ⟨H, N.dims, wt, bt⟩
              = ∏ j ∈ Finset.range (H + 1), f j := by
            simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct]
            refine Finset.prod_congr rfl ?_
            intro j hj
            have hj' : j < H + 1 := Finset.mem_range.mp hj
            rw [hfac j (by omega)]
            simp only [hf, dif_pos hj']
          have hR : PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.rho N
              = ∏ j ∈ Finset.range (H + 1), f j := by
            simp only [PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.rho]
            have hR1 : (∏ t : Fin (H + 1),
                PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt N t)
                = ∏ t : Fin (H + 1), f ↑t := by
              refine Finset.prod_congr rfl ?_
              intro t _
              simp only [hf, dif_pos t.isLt]
            rw [hR1]
            simpa using Fin.prod_univ_eq_prod_range f (H + 1)
          rw [hL, hR]
        rw [hprod]
        exact hrho
      · intro x
        have hcast : ∀ (n : ℕ) (h : N.dims 0 = n) (z : Fin n → ℝ),
            (Eq.rec (motive := fun t _ => Fin t → ℝ) z h.symm : Fin (N.dims 0) → ℝ)
              = fun i => z (Fin.cast h i) := by
          intro n h z
          cases h
          rfl
        have hcmp : ∀ (j : ℕ) (hj : j ≤ H + 1) (y : Fin (N.dims 0) → ℝ),
            PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux N j hj y
              = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux ⟨H, N.dims, wt, bt⟩ j y := by
          intro j
          induction j with
          | zero =>
            intro hj y
            simp only [PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux,
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux]
          | succ t ih =>
            intro hj y
            have ht : t < H + 1 := by omega
            have hprev : PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux N t (by omega) y
                = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux ⟨H, N.dims, wt, bt⟩ t y := ih (by omega) y
            simp only [PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux,
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux, hprev]
            by_cases hc : t + 1 = H + 1
            · have hnot : ¬ t < H := by omega
              simp only [hc, if_true, hnot, if_false, hwt, hbt, dif_pos ht,
                PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.layerMap,
                Matrix.mulVec, dotProduct]
            · have hlt : t < H := by omega
              simp only [hc, if_false, hlt, if_true, hwt, hbt, dif_pos ht,
                PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.layerMap,
                Matrix.mulVec, dotProduct]
        have hcmpH := hcmp (H + 1) (by omega) (fun i => x (Fin.cast h0 i))
        rw [hfun x]
        simp only [PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalScalar,
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.eval]
        rw [hcast k h0 x, hcmpH]
        rfl
    obtain ⟨φ, hSSNN, hbddφ, hzφ, hsup⟩ :=
      (PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.paper_d74d92e956af485fba4679cc0a460516 k (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd k D) hk hDd).2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd k D) hDd
    refine ⟨φ, ?_, ?_⟩
    · have h1 := hbridge (PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.mOf k * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd k D) (10 * k)
        ((3 * Real.sqrt (2 * Real.exp 1)) ^ (PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.mOf k)) φ hSSNN
      rw [hm] at h1
      refine hmonoClass _ _ _ _ _ h1 ?_
      have h3 : (3 * Real.sqrt (2 * Real.exp 1)) ≤ (6 * Real.sqrt (2 * Real.exp 1)) := by
        have h : (0:ℝ) ≤ Real.sqrt (2 * Real.exp 1) := by positivity
        linarith
      exact pow_le_pow_left₀ (by positivity) h3 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k)
    · intro x hx
      have hx' : ∀ j, x j ∈ Set.Icc (0:ℝ) 1 := by
        simpa [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube] using hx
      have hxI : x ∈ Set.Icc (0 : Fin k → ℝ) 1 := by
        rw [Set.mem_Icc]
        exact ⟨fun j => (Set.mem_Icc.mp (hx' j)).1, fun j => (Set.mem_Icc.mp (hx' j)).2⟩
      have hmd1 : 1 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k := by
        have hkpow : k ≤ 2 ^ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k := by
          have h := Nat.le_pow_clog (by norm_num : 1 < 2) k
          simpa [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md] using h
        by_contra hc
        have h0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k = 0 := by omega
        rw [h0] at hkpow
        simp at hkpow
        omega
      have hpt : ∀ y : Fin k → ℝ, y ∈ Set.Icc (0 : Fin k → ℝ) 1 → ∀ j, y j ∈ Set.Icc (0:ℝ) 1 := by
        intro y hy j
        refine Set.mem_Icc.mpr ⟨?_, ?_⟩
        · simpa using (Set.mem_Icc.mp hy).1 j
        · simpa using (Set.mem_Icc.mp hy).2 j
      have hprod : ∀ y : Fin k → ℝ, y ∈ Set.Icc (0 : Fin k → ℝ) 1 →
          (0:ℝ) ≤ ∏ j : Fin k, y j ∧ ∏ j : Fin k, y j ≤ 1 := by
        intro y hy
        have hp := hpt y hy
        refine ⟨?_, ?_⟩
        · exact Finset.prod_nonneg (fun j _ => (Set.mem_Icc.mp (hp j)).1)
        · have h := Finset.prod_le_prod (s := Finset.univ) (f := fun j : Fin k => y j)
              (g := fun _ => (1:ℝ)) (fun j _ => (Set.mem_Icc.mp (hp j)).1)
              (fun j _ => (Set.mem_Icc.mp (hp j)).2)
          simpa using h
      have habs : ∀ y : Fin k → ℝ, y ∈ Set.Icc (0 : Fin k → ℝ) 1 →
          |φ y - ∏ j : Fin k, y j| ≤ 1 := by
        intro y hy
        have hb := hbddφ y hy
        have hp := hprod y hy
        rw [abs_le]
        constructor <;> linarith [hb.1, hb.2, hp.1, hp.2]
      have hbdd1 : BddAbove ((fun y : Fin k → ℝ => |φ y - ∏ j : Fin k, y j|) '' (Set.Icc (0 : Fin k → ℝ) 1)) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        exact habs y hy
      have hle1 : |φ x - ∏ j : Fin k, x j| ≤
          6 * ((2:ℝ) ^ (PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.mOf k) - 1) *
            PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.twoPowNeg (2 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd k D) := by
        have hmem : |φ x - ∏ j : Fin k, x j| ∈
            ((fun y : Fin k → ℝ => |φ y - ∏ j : Fin k, y j|) '' (Set.Icc (0 : Fin k → ℝ) 1)) :=
          ⟨x, hxI, rfl⟩
        exact le_trans (le_csSup hbdd1 hmem) hsup
      have hbody : ∀ n : ℕ, PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.twoPowNeg n
          = ((2:ℝ) ^ n)⁻¹ := by
        intro n
        simp [PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.twoPowNeg]
      have hcoef : 6 * ((2:ℝ) ^ (PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.mOf k) - 1)
          ≤ 9 * ((2.1:ℝ) ^ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k) - 1) := by
        rw [hm]
        have hone : (1:ℝ) ≤ (2.1:ℝ) ^ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k) := by
          have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2.1) hmd1
          linarith
        have h2 : (2:ℝ) ^ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k) ≤ (2.1:ℝ) ^ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k)
        linarith
      have htwo : PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.twoPowNeg (2 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd k D)
          ≤ (2:ℝ) ^ (-(2 * (D:ℤ))) := by
        have hDle : D ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd k D := by
          unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd
          omega
        have hmono : (2:ℝ) ^ (2 * D) ≤ (2:ℝ) ^ (2 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd k D) :=
          pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)
        have hpos : (0:ℝ) < (2:ℝ) ^ (2 * D) := by positivity
        have hinv : ((2:ℝ) ^ (2 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd k D))⁻¹ ≤ ((2:ℝ) ^ (2 * D))⁻¹ := by
          simpa [one_div] using one_div_le_one_div_of_le hpos hmono
        have hz : ((2:ℝ) ^ (2 * D))⁻¹ = (2:ℝ) ^ (-(2 * (D:ℤ))) := by
          rw [show -(2 * (D:ℤ)) = -((2 * D : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
        calc PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.twoPowNeg (2 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd k D)
            = ((2:ℝ) ^ (2 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd k D))⁻¹ := hbody _
          _ ≤ ((2:ℝ) ^ (2 * D))⁻¹ := hinv
          _ = (2:ℝ) ^ (-(2 * (D:ℤ))) := hz
      have hc0 : (0:ℝ) ≤ PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.twoPowNeg (2 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd k D) := by
        rw [hbody]
        positivity
      have hb0 : (0:ℝ) ≤ 9 * ((2.1:ℝ) ^ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k) - 1) := by
        have hone : (1:ℝ) ≤ (2.1:ℝ) ^ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k) := by
          have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2.1) hmd1
          linarith
        nlinarith
      exact le_trans hle1 (mul_le_mul hcoef htwo hc0 hb0)
  have native_cross_statopia_math_node_4035449227_f3d83bb5 : ∀ (m : ℕ) (hm : 1 ≤ m) (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
        { depth := Theta.depth
          dim := fun l => ∑ _b : Fin m, Theta.dim l
          weight := fun n r c =>
            if h : ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))).symm r).1 =
                   ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c).1 then
              Theta.weight n
                ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))).symm r).2
                (Fin.cast (congrArg (fun _ : Fin m => Theta.dim n) h.symm)
                  ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c).2)
            else 0
          bias := fun n r =>
            Theta.bias n
              ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))).symm r).2 } ≤
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta := by
    intro m hm Theta
    set Pi : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN :=
      { depth := Theta.depth
        dim := fun l => ∑ _b : Fin m, Theta.dim l
        weight := fun n r c =>
          if h : ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))).symm r).1 =
                 ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c).1 then
            Theta.weight n
              ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))).symm r).2
              (Fin.cast (congrArg (fun _ : Fin m => Theta.dim n) h.symm)
                ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c).2)
          else 0
        bias := fun n r =>
          Theta.bias n
            ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))).symm r).2 } with hPi
    have hdepth : Pi.depth = Theta.depth := rfl
    have hcast : ∀ {N : ℕ} (p : N = N) (a : Fin N), Fin.cast p a = a := by
      intro N p a
      cases p
      exact Fin.cast_eq_self a
    have hsub_nonneg : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (I : Finset (Fin p))
        (J : Finset (Fin q)), 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm W I J := by
      intro p q W I J
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      split_ifs with h
      · simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm]
        exact norm_nonneg _
      · exact le_refl 0
    have hadm_zero : ∀ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (I : Finset (Fin (Θ.dim 0))),
        I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ 0 ↔ I = Finset.univ := by
      intro Θ I
      exact Iff.rfl
    have hadm_succ_univ : ∀ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (k : ℕ) (I : Finset (Fin (Θ.dim (k + 1)))),
        k = Θ.depth → (I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ (k + 1) ↔ I = Finset.univ) := by
      intro Θ k I h
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
      rw [if_pos h]
      exact Iff.rfl
    have hadm_succ_gen : ∀ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (k : ℕ) (I : Finset (Fin (Θ.dim (k + 1)))),
        ¬ k = Θ.depth →
          (I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ (k + 1) ↔
            (∀ i ∈ I, ∀ j ∈ I, i ≠ j → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ k i ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ k j))) := by
      intro Θ k I h
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
      rw [if_neg h]
      exact Iff.rfl
    have hweight_eval : ∀ (n : ℕ) (b : Fin m) (i : Fin (Theta.dim (n + 1)))
        (z : Sigma fun x : Fin m => Fin (Theta.dim n)),
        Pi.weight n
            (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))
              (⟨b, i⟩ : Sigma fun x : Fin m => Fin (Theta.dim (n + 1))))
            (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n) z)
          = (if _h : b = z.1 then
              Theta.weight n i (Fin.cast (congrArg (fun _ : Fin m => Theta.dim n) _h.symm) z.2)
            else 0) := by
      intro n b i z
      dsimp only [Pi]
      by_cases hbb : b = z.1
      · have hcond : ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))).symm
            (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))
              (⟨b, i⟩ : Sigma fun x : Fin m => Fin (Theta.dim (n + 1))))).1 =
            ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm
              (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n) z)).1 := by
          simp only [Equiv.symm_apply_apply]
          exact hbb
        rw [dif_pos hcond]
        rw [dif_pos hbb]
        simp only [Equiv.symm_apply_apply, hcast]
      · have hcond : ¬ (((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))).symm
            (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))
              (⟨b, i⟩ : Sigma fun x : Fin m => Fin (Theta.dim (n + 1))))).1 =
            ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm
              (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n) z)).1) := by
          simp only [Equiv.symm_apply_apply]
          exact hbb
        rw [dif_neg hcond]
        rw [dif_neg hbb]
    have hrowTransfer : ∀ (n : ℕ) (b : Fin m) (i j : Fin (Theta.dim (n + 1))),
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta n i = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta n j) →
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Pi n
              (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))
                (⟨b, i⟩ : Sigma fun x : Fin m => Fin (Theta.dim (n + 1))))
            = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Pi n
              (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))
                (⟨b, j⟩ : Sigma fun x : Fin m => Fin (Theta.dim (n + 1))))) := by
      intro n b i j h
      have hW : ∀ c : Fin (Theta.dim n), Theta.weight n i c = -(Theta.weight n j c) :=
        fun c => congrFun (congrArg Prod.fst h) c
      have hB : Theta.bias n i = -(Theta.bias n j) := congrArg Prod.snd h
      refine Prod.ext ?_ ?_
      · funext c
        show Pi.weight n
              (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))
                (⟨b, i⟩ : Sigma fun x : Fin m => Fin (Theta.dim (n + 1)))) c
            = -(Pi.weight n
              (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))
                (⟨b, j⟩ : Sigma fun x : Fin m => Fin (Theta.dim (n + 1)))) c)
        have hc : finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)
            ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c) = c :=
          Equiv.apply_symm_apply _ c
        rw [← hc]
        by_cases hbb : b
            = ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c).1
        · have h1 : Pi.weight n
                (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))
                  (⟨b, i⟩ : Sigma fun x : Fin m => Fin (Theta.dim (n + 1))))
                (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)
                  ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c))
              = Theta.weight n i
                  (Fin.cast (congrArg (fun _ : Fin m => Theta.dim n) hbb.symm)
                    ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c).2) := by
            rw [hweight_eval n b i
              ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c)]
            rw [dif_pos hbb]
          have h2 : Pi.weight n
                (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))
                  (⟨b, j⟩ : Sigma fun x : Fin m => Fin (Theta.dim (n + 1))))
                (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)
                  ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c))
              = Theta.weight n j
                  (Fin.cast (congrArg (fun _ : Fin m => Theta.dim n) hbb.symm)
                    ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c).2) := by
            rw [hweight_eval n b j
              ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c)]
            rw [dif_pos hbb]
          rw [h1, h2]
          exact hW _
        · have h1 : Pi.weight n
                (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))
                  (⟨b, i⟩ : Sigma fun x : Fin m => Fin (Theta.dim (n + 1))))
                (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)
                  ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c)) = 0 := by
            rw [hweight_eval n b i
              ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c)]
            rw [dif_neg hbb]
          have h2 : Pi.weight n
                (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))
                  (⟨b, j⟩ : Sigma fun x : Fin m => Fin (Theta.dim (n + 1))))
                (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)
                  ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c)) = 0 := by
            rw [hweight_eval n b j
              ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c)]
            rw [dif_neg hbb]
          rw [h1, h2]
          simp
      · show Pi.bias n
              (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))
                (⟨b, i⟩ : Sigma fun x : Fin m => Fin (Theta.dim (n + 1))))
            = -(Pi.bias n
              (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))
                (⟨b, j⟩ : Sigma fun x : Fin m => Fin (Theta.dim (n + 1)))))
        dsimp only [Pi]
        simp only [Equiv.symm_apply_apply]
        exact hB
    have hadm : ∀ (n : ℕ) (I : Finset (Fin (Pi.dim n))), I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Pi n → ∀ b : Fin m,
        (Finset.univ.filter (fun t : Fin (Theta.dim n) =>
          finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)
            (⟨b, t⟩ : Sigma fun x : Fin m => Fin (Theta.dim n)) ∈ I)) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta n := by
      intro n I hI b
      cases n with
      | zero =>
        show (Finset.univ.filter (fun t : Fin (Theta.dim 0) =>
          finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim 0)
            (⟨b, t⟩ : Sigma fun x : Fin m => Fin (Theta.dim 0)) ∈ I)) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta 0
        have hIu : I = Finset.univ := (hadm_zero Pi I).1 hI
        have hfil : (Finset.univ.filter (fun t : Fin (Theta.dim 0) =>
            finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim 0)
              (⟨b, t⟩ : Sigma fun x : Fin m => Fin (Theta.dim 0)) ∈ I)) = Finset.univ := by
          rw [hIu]
          simp
        rw [hfil]
        exact (hadm_zero Theta Finset.univ).2 rfl
      | succ k =>
        show (Finset.univ.filter (fun t : Fin (Theta.dim (k + 1)) =>
          finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (k + 1))
            (⟨b, t⟩ : Sigma fun x : Fin m => Fin (Theta.dim (k + 1))) ∈ I)) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta (k + 1)
        by_cases hk : k = Theta.depth
        · have hkPi : k = Pi.depth := hk.trans hdepth.symm
          have hIu : I = Finset.univ := (hadm_succ_univ Pi k I hkPi).1 hI
          have hfil : (Finset.univ.filter (fun t : Fin (Theta.dim (k + 1)) =>
              finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (k + 1))
                (⟨b, t⟩ : Sigma fun x : Fin m => Fin (Theta.dim (k + 1))) ∈ I)) = Finset.univ := by
            rw [hIu]
            simp
          rw [hfil]
          exact (hadm_succ_univ Theta k Finset.univ hk).2 rfl
        · have hkPi : ¬ k = Pi.depth := fun h => hk (h.trans hdepth)
          have hgen : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Pi k i ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Pi k j) :=
            (hadm_succ_gen Pi k I hkPi).1 hI
          refine (hadm_succ_gen Theta k _ hk).2 ?_
          intro i hi j hj hij hrow
          have hiI : finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (k + 1))
              (⟨b, i⟩ : Sigma fun x : Fin m => Fin (Theta.dim (k + 1))) ∈ I :=
            (Finset.mem_filter.mp hi).2
          have hjI : finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (k + 1))
              (⟨b, j⟩ : Sigma fun x : Fin m => Fin (Theta.dim (k + 1))) ∈ I :=
            (Finset.mem_filter.mp hj).2
          have hne : finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (k + 1))
                (⟨b, i⟩ : Sigma fun x : Fin m => Fin (Theta.dim (k + 1)))
              ≠ finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (k + 1))
                (⟨b, j⟩ : Sigma fun x : Fin m => Fin (Theta.dim (k + 1))) := by
            intro huv
            apply hij
            have h2 : (⟨b, i⟩ : Sigma fun x : Fin m => Fin (Theta.dim (k + 1))) = ⟨b, j⟩ := by
              rw [← Equiv.symm_apply_apply
                  (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (k + 1)))
                  (⟨b, i⟩ : Sigma fun x : Fin m => Fin (Theta.dim (k + 1))),
                ← Equiv.symm_apply_apply
                  (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (k + 1)))
                  (⟨b, j⟩ : Sigma fun x : Fin m => Fin (Theta.dim (k + 1)))]
              rw [huv]
            exact congrArg Sigma.snd h2
          exact hgen _ hiI _ hjI hne (hrowTransfer k b i j hrow)
    have hbdd_theta : ∀ n : ℕ,
        BddAbove {c : ℝ | ∃ (I : Finset (Fin (Theta.dim (n + 1))))
          (J : Finset (Fin (Theta.dim n))),
          I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta (n + 1) ∧ J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta n ∧
            c = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta.weight n) I J} := by
      intro n
      refine Set.Finite.bddAbove ?_
      refine Set.Finite.subset
        (Set.finite_range (fun z : Finset (Fin (Theta.dim (n + 1))) × Finset (Fin (Theta.dim n)) =>
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta.weight n) z.1 z.2)) ?_
      rintro c ⟨I, J, -, -, rfl⟩
      exact ⟨(I, J), rfl⟩
    have hfactor : ∀ n : ℕ, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Pi n ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta n := by
      intro n
      refine Real.sSup_le ?_ ?_
      · rintro c ⟨I, J, hI, hJ, rfl⟩
        have hblk : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Pi.weight n) I J ≤
            ⨆ b : Fin m,
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta.weight n)
                (Finset.univ.filter (fun t : Fin (Theta.dim (n + 1)) =>
                  (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))
                    (⟨b, t⟩ : Sigma fun x : Fin m => Fin (Theta.dim (n + 1)))) ∈ I))
                (Finset.univ.filter (fun t : Fin (Theta.dim n) =>
                  (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)
                    (⟨b, t⟩ : Sigma fun x : Fin m => Fin (Theta.dim n))) ∈ J)) :=
          native_cross_statopia_math_node_1697061030_a59862ca m hm
            (fun _ : Fin m => Theta.dim (n + 1)) (fun _ : Fin m => Theta.dim n)
            (fun _ : Fin m => Theta.weight n) I J
        refine le_trans hblk ?_
        refine Real.iSup_le ?_ ?_
        · intro b
          have hmem : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta.weight n)
                (Finset.univ.filter (fun t : Fin (Theta.dim (n + 1)) =>
                  (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))
                    (⟨b, t⟩ : Sigma fun x : Fin m => Fin (Theta.dim (n + 1)))) ∈ I))
                (Finset.univ.filter (fun t : Fin (Theta.dim n) =>
                  (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)
                    (⟨b, t⟩ : Sigma fun x : Fin m => Fin (Theta.dim n))) ∈ J)) ∈
              {c : ℝ | ∃ (I' : Finset (Fin (Theta.dim (n + 1))))
                (J' : Finset (Fin (Theta.dim n))),
                I' ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta (n + 1) ∧ J' ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta n ∧
                  c = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta.weight n) I' J'} :=
            ⟨_, _, hadm (n + 1) I hI b, hadm n J hJ b, rfl⟩
          exact (Real.isLUB_sSup ⟨_, hmem⟩ (hbdd_theta n)).1 hmem
        · exact Real.sSup_nonneg (fun x hx => by
            obtain ⟨I', J', -, -, rfl⟩ := hx
            exact hsub_nonneg _ _ _)
      · exact Real.sSup_nonneg (fun x hx => by
          obtain ⟨I', J', -, -, rfl⟩ := hx
          exact hsub_nonneg _ _ _)
    have hfinal : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Pi ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta := by
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct, hdepth]
      refine Finset.prod_le_prod ?_ ?_
      · intro j hj
        exact Real.sSup_nonneg (fun x hx => by
          obtain ⟨I, J, -, -, rfl⟩ := hx
          exact hsub_nonneg _ _ _)
      · intro j hj
        exact hfactor j
    exact hfinal
  have native_cross_statopia_math_node_1704191734_1da17f98 : ∀ (m D dd : ℕ) (hm : 1 ≤ m) (hD : 1 ≤ D) (hdd : 1 ≤ dd)
    (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hThetaDepth : Theta.depth = D) (hThetaDim : Theta.dim 0 = dd),
    ∃ (Pi : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hPiDepth : Pi.depth = D)
      (hPiDim : ∀ i : ℕ, i ≤ D + 1 → Pi.dim i = m * Theta.dim i),
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Pi ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ∧
        ∀ (x : Fin (m * dd) → ℝ) (j : Fin m) (i : Fin (Theta.dim (Theta.depth + 1))),
          Pi.eval
              (fun t : Fin (Pi.dim 0) =>
                x (Fin.cast (by rw [hPiDim 0 (Nat.zero_le (D + 1)), hThetaDim]) t))
              (Fin.cast (by rw [hPiDepth, hThetaDepth];
                            exact (hPiDim (D + 1) (le_refl (D + 1))).symm)
                (finProdFinEquiv (j, i)))
            = Theta.eval (fun k : Fin (Theta.dim 0) =>
                x (finProdFinEquiv (j, Fin.cast hThetaDim k))) i := by
    intro m D dd hm hD hdd Theta hThetaDepth hThetaDim
    classical
    have h1 : ∀ (N : ℕ) (b : Fin m) (k : Fin N),
        ((finProdFinEquiv (m := m) (n := N) (b, k) : Fin (m * N)) : ℕ)
          = b.val * N + k.val := by
      intro N b k
      simp [finProdFinEquiv]
      ring
    have h2 : ∀ (N : ℕ) (b : Fin m) (k : Fin N),
        ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => N)
            (Sigma.mk b k) : Fin (∑ _b : Fin m, N)) : ℕ)
          = b.val * N + k.val := by
      intro N b k
      simp [finSigmaFinEquiv_apply, Finset.sum_const]
    have hdx : ∀ l : ℕ, (∑ _b : Fin m, Theta.dim l) = m * Theta.dim l := by
      intro l
      simp
    let Pi : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN :=
      { depth := Theta.depth
        dim := fun k => ∑ _b : Fin m, Theta.dim k
        weight := fun n r c =>
          if h : ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))).symm r).1 =
                 ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c).1 then
            Theta.weight n
              ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))).symm r).2
              (Fin.cast (congrArg (fun _ : Fin m => Theta.dim n) h.symm)
                ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c).2)
          else 0
        bias := fun n r =>
          Theta.bias n ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))).symm r).2 }
    refine ⟨Pi, hThetaDepth, fun i _ => ?_, ?_, ?_⟩
    · exact hdx i
    · exact native_cross_statopia_math_node_4035449227_f3d83bb5 m hm Theta
    · intro x j i
      have h0 : Pi.dim 0 = m * dd := by
        show (∑ _b : Fin m, Theta.dim 0) = m * dd
        rw [hdx 0, hThetaDim]
      let sl : Fin m → Fin (Theta.dim 0) → ℝ := fun b q =>
        x (Fin.cast h0 (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim 0) (Sigma.mk b q)))
      have key : ∀ (n : ℕ) (b : Fin m) (k : Fin (Theta.dim n)),
          Pi.evalAux n (fun t : Fin (Pi.dim 0) => x (Fin.cast h0 t))
              (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n) (Sigma.mk b k))
            = Theta.evalAux n (sl b) k := by
        intro n
        induction n with
        | zero =>
          intro b k
          rfl
        | succ n ih =>
          intro b k
          set xf := fun t : Fin (Pi.dim 0) => x (Fin.cast h0 t) with hxf
          set ri := finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1)) (Sigma.mk b k) with hri
          show (if n < Pi.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
              ((∑ q : Fin (Pi.dim n), Pi.weight n ri q * Pi.evalAux n xf q) + Pi.bias n ri)
            = (if n < Theta.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
                ((∑ q : Fin (Theta.dim n), Theta.weight n k q * Theta.evalAux n (sl b) q) + Theta.bias n k)
          have hbias : Pi.bias n ri = Theta.bias n k := by
            simp only [Pi, hri, Equiv.symm_apply_apply]
          have hweight : ∀ k' : Fin (Theta.dim n),
              Pi.weight n ri (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n) (Sigma.mk b k'))
                = Theta.weight n k k' := by
            intro k'
            simp only [Pi, hri, Equiv.symm_apply_apply]
            rw [dif_pos trivial]
            simp only [Fin.cast_eq_self]
          have hzero : ∀ q : Fin (Pi.dim n),
              (∀ k' : Fin (Theta.dim n),
                finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n) (Sigma.mk b k') ≠ q) →
              Pi.weight n ri q = 0 := by
            intro q hq
            have hne : ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm q).1 ≠ b := by
              intro hc
              refine hq ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm q).2 ?_
              have h1 : finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)
                  (Sigma.mk ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm q).1
                    ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm q).2) = q :=
                Equiv.apply_symm_apply _ q
              rw [hc] at h1
              exact h1
            simp only [Pi, hri, Equiv.symm_apply_apply, dif_neg (fun hc : b = ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm q).fst => hne hc.symm)]
          have hsum : (∑ q : Fin (Pi.dim n), Pi.weight n ri q * Pi.evalAux n xf q)
              = ∑ k' : Fin (Theta.dim n), Theta.weight n k k' * Theta.evalAux n (sl b) k' := by
            calc (∑ q : Fin (Pi.dim n), Pi.weight n ri q * Pi.evalAux n xf q)
                = ∑ q ∈ Finset.univ.image
                      (fun k' : Fin (Theta.dim n) =>
                        finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n) (Sigma.mk b k')),
                    Pi.weight n ri q * Pi.evalAux n xf q := by
                    refine (Finset.sum_subset ?_ ?_).symm
                    · intro y _
                      exact Finset.mem_univ y
                    · intro y _ hy
                      rw [hzero y (fun k' hc => hy (Finset.mem_image.mpr ⟨k', Finset.mem_univ k', hc⟩))]
                      exact zero_mul _
                _ = ∑ k' : Fin (Theta.dim n),
                      Pi.weight n ri (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n) (Sigma.mk b k'))
                        * Pi.evalAux n xf (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n) (Sigma.mk b k')) := by
                    refine Finset.sum_image ?_
                    intro y _ z _ hyz
                    have h2 : (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm
                          (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n) (Sigma.mk b y))
                        = (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm
                          (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n) (Sigma.mk b z)) :=
                      congrArg (fun w =>
                        (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm w) hyz
                    simp only [Equiv.symm_apply_apply] at h2
                    exact congrArg Sigma.snd h2
                _ = ∑ k' : Fin (Theta.dim n), Theta.weight n k k' * Theta.evalAux n (sl b) k' := by
                    refine Finset.sum_congr rfl ?_
                    intro k' _
                    rw [hweight k']
                    exact congrArg (fun u => Theta.weight n k k' * u) (ih b k')
          have hd : Pi.depth = Theta.depth := rfl
          simp only [hbias, hsum, hd]
      have hk : m * Theta.dim (Theta.depth + 1) = Pi.dim (Theta.depth + 1) := by
        show m * Theta.dim (Theta.depth + 1) = ∑ _b : Fin m, Theta.dim (Theta.depth + 1)
        rw [hdx (Theta.depth + 1)]
      have hidx : (Fin.cast hk (finProdFinEquiv (m := m) (n := Theta.dim (Theta.depth + 1)) (j, i)))
          = finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (Theta.depth + 1)) (Sigma.mk j i) := by
        have hc : ((Fin.cast hk (finProdFinEquiv (m := m) (n := Theta.dim (Theta.depth + 1)) (j, i)) :
              Fin (Pi.dim (Theta.depth + 1))) : ℕ)
            = ((finProdFinEquiv (m := m) (n := Theta.dim (Theta.depth + 1)) (j, i) :
                Fin (m * Theta.dim (Theta.depth + 1))) : ℕ) := rfl
        refine Fin.ext ?_
        rw [hc, h1, h2]
      have hsl : (fun k : Fin (Theta.dim 0) => x (finProdFinEquiv (m := m) (n := dd) (j, Fin.cast hThetaDim k)))
          = sl j := by
        funext q
        show x (finProdFinEquiv (m := m) (n := dd) (j, Fin.cast hThetaDim q))
          = x (Fin.cast h0 (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim 0) (Sigma.mk j q)))
        congr 1
        have hcq : ((Fin.cast hThetaDim q : Fin dd) : ℕ) = (q : ℕ) := rfl
        have hc : ((Fin.cast h0 (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim 0) (Sigma.mk j q)) :
              Fin (m * dd)) : ℕ)
            = ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim 0) (Sigma.mk j q) :
                Fin (∑ _b : Fin m, Theta.dim 0)) : ℕ) := rfl
        refine Fin.ext ?_
        rw [hc, h1, hcq, h2, ← hThetaDim]
      rw [hidx, hsl]
      exact key (Theta.depth + 1) j i
  have native_cross_statopia_math_node_4105825865_994503f7 : ∀ (d : ℕ) (hd : 1 ≤ d) (ℓ : Fin d → ℕ) (k : Fin d) (a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)),
    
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
          (Set.Ioo (((b' : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ((((b' : ℕ) : ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k))) := by
    intro d hd ℓ k a
    have hpos : (0:ℝ) < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k := by
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh
      rw [inv_pos]
      have h1 : (0:ℕ) < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k := by
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK
        exact pow_pos (by norm_num) (ℓ k)
      exact_mod_cast h1
    have hz1 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.neg := by
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord]; ring
    have hz2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.pos := by
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord]; ring
    have habs_max : ∀ y : ℝ, max y 0 + max (-y) 0 = |y| := by
      intro y
      by_cases hy : (0:ℝ) ≤ y
      · rw [max_eq_left hy, max_eq_right (by linarith : -y ≤ 0), abs_of_nonneg hy]; ring
      · have hy' : y < 0 := not_le.mp hy
        rw [max_eq_right (le_of_lt hy'), max_eq_left (by linarith : (0:ℝ) ≤ -y), abs_of_neg hy']; ring
    have hpart1 : ∀ x : ℝ, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0
        - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - x) 0
        = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - |x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero| := by
      intro x
      have h := habs_max (x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero)
      have hneg : -(x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - x := by ring
      rw [hneg] at h
      linarith
    have htent : ∀ c : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k), ∀ x : ℝ,
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k c x = max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - |x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k c PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero|) := by
      intro c x
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord]
      have hz : ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) - ((c:ℕ):ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 := by ring
      have hp : ((((c:ℕ):ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 := by ring
      by_cases h1 : x ∈ Set.Icc (((c:ℕ):ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)
      · rw [if_pos h1]
        obtain ⟨hx1, hx2⟩ := h1
        have habs : |x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)| = ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) - x := by
          rw [abs_of_nonpos (by linarith : x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ≤ 0)]; ring
        rw [habs, max_eq_right (by linarith [hz] : (0:ℝ) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k - x))]
        linarith [hz]
      · by_cases h2 : x ∈ Set.Icc ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ((((c:ℕ):ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)
        · rw [if_neg h1, if_pos h2]
          obtain ⟨hx1, hx2⟩ := h2
          have habs : |x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)| = x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) := by
            rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k))]
          rw [habs, max_eq_right (by linarith [hp] : (0:ℝ) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - (x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)))]
          linarith [hp]
        · rw [if_neg h1, if_neg h2]
          have h1' : x < ((c:ℕ):ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k ∨ ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) < x := by
            simpa only [Set.mem_Icc, not_and_or, not_le] using h1
          have h2' : x < ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ∨ ((((c:ℕ):ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) < x := by
            simpa only [Set.mem_Icc, not_and_or, not_le] using h2
          have hoff : x < ((c:ℕ):ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k ∨ ((((c:ℕ):ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) < x := by
            rcases h1' with hh | hh
            · exact Or.inl hh
            · rcases h2' with hh2 | hh2
              · exact absurd hh2 (by linarith)
              · exact Or.inr hh2
          have hle : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - |x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)| ≤ 0 := by
            rcases hoff with hlt | hgt
            · have habs : |x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)| = ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) - x := by
                rw [abs_of_neg (by linarith : x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) < 0)]; ring
              rw [habs]; linarith [hz]
            · have habs : |x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)| = x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) := by
                rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ x - ((((c:ℕ):ℝ) + 1/2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k))]
              rw [habs]; linarith [hp]
          rw [max_eq_left hle]
    have hsupp : ∀ c : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k), ∀ x : ℝ, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k c x > 0 →
        x ∈ Set.Ioo (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k c PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.neg) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k c PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.pos) := by
      intro c x hx
      have hx0 : (0:ℝ) < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k c x := hx
      rw [htent c x, lt_max_iff] at hx0
      rcases hx0 with h | h
      · linarith
      · rw [sub_pos, abs_lt] at h
        obtain ⟨h1, h2⟩ := h
        have e1 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k c PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k c PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.neg := by
          simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord]; ring
        have e2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k c PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k c PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.pos := by
          simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord]; ring
        rw [Set.mem_Ioo]
        constructor <;> linarith
    have hdisj : ∀ b b' : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k), b ≠ b' →
        Disjoint (Set.Ioo (((b:ℕ):ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ((((b:ℕ):ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k))
          (Set.Ioo (((b':ℕ):ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ((((b':ℕ):ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)) := by
      intro b b' hne
      rw [Set.disjoint_left]
      intro x hx hx'
      simp only [Set.mem_Ioo] at hx hx'
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨hx1', hx2'⟩ := hx'
      have hne' : (b:ℕ) ≠ (b':ℕ) := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · have hcast : ((b:ℕ):ℝ) + 1 ≤ ((b':ℕ):ℝ) := by
          have h1 : (b:ℕ) + 1 ≤ (b':ℕ) := Nat.succ_le_of_lt hlt
          exact_mod_cast h1
        have hle : (((b:ℕ):ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k ≤ ((b':ℕ):ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k :=
          mul_le_mul_of_nonneg_right hcast (le_of_lt hpos)
        linarith
      · have hcast : ((b':ℕ):ℝ) + 1 ≤ ((b:ℕ):ℝ) := by
          have h1 : (b':ℕ) + 1 ≤ (b:ℕ) := Nat.succ_le_of_lt hlt
          exact_mod_cast h1
        have hle : (((b':ℕ):ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k ≤ ((b:ℕ):ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k :=
          mul_le_mul_of_nonneg_right hcast (le_of_lt hpos)
        linarith
    have hpart3 : ∀ x : ℝ, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.neg ≤ x → x ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.pos →
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0 - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - x) 0 := by
      intro x hx1 hx2
      rw [htent a x, hpart1 x]
      have habs : |x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero| ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 := by
        rw [abs_le]
        constructor
        · linarith [hz1]
        · linarith [hz2]
      rw [max_eq_right (by linarith : (0:ℝ) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - |x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero|)]
    have hpart4 : ∀ x : ℝ, x ∉ Set.Icc (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.neg) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.pos) →
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x = 0 := by
      intro x hx
      rw [htent a x]
      have hmem : x < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.neg ∨ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.pos < x := by
        simpa only [Set.mem_Icc, not_and_or, not_le] using hx
      have hle : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - |x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero| ≤ 0 := by
        rcases hmem with h | h
        · have habs : |x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero| = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - x := by
            rw [abs_of_nonpos (by linarith [hz1] : x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero ≤ 0)]; ring
          rw [habs]; linarith [hz1]
        · have habs : |x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero| = x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero := by
            rw [abs_of_nonneg (by linarith [hz2] : (0:ℝ) ≤ x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero)]
          rw [habs]; linarith [hz2]
      rw [max_eq_left hle]
    have hpart5 : ∀ x : ℝ, x ∉ Set.Ioo (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.neg) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.pos) →
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0 - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - x) 0 ≤ 0 := by
      intro x hx
      rw [hpart1 x]
      have hmem : x ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.neg ∨ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.pos ≤ x := by
        simpa only [Set.mem_Ioo, not_and_or, not_lt] using hx
      rcases hmem with h | h
      · have habs : |x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero| = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - x := by
          rw [abs_of_nonpos (by linarith [hz1] : x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero ≤ 0)]; ring
        rw [habs]; linarith [hz1]
      · have habs : |x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero| = x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero := by
          rw [abs_of_nonneg (by linarith [hz2] : (0:ℝ) ≤ x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero)]
        rw [habs]; linarith [hz2]
    have hpart6 : ∀ x : ℝ, 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x := by
      intro x
      rw [htent a x]
      exact le_max_left _ _
    have hpart7 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 := by
      rw [htent a (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero)]
      rw [sub_self, abs_zero, sub_zero]
      rw [max_eq_right (by linarith : (0:ℝ) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2)]
    have hpart8 : {x : ℝ | PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x > 0} = Set.Ioo (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.neg) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.pos) := by
      ext x
      simp only [Set.mem_setOf_eq]
      rw [htent a x]
      change (0:ℝ) < max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - |x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero|) ↔ x ∈ Set.Ioo (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.neg) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.pos)
      rw [show (0:ℝ) < max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - |x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero|) ↔ 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - |x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero| by
        rw [lt_max_iff]; simp]
      rw [sub_pos, abs_lt, Set.mem_Ioo]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by linarith [hz1], by linarith [hz2]⟩
      · rintro ⟨h1, h2⟩; exact ⟨by linarith [hz1], by linarith [hz2]⟩
    have hpart9 : Continuous (fun x : ℝ => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x) := by
      have heq : (fun x : ℝ => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x) = (fun x : ℝ => max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - |x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero|)) := funext (fun x => htent a x)
      rw [heq]
      have h1 : Continuous (fun x : ℝ => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - |x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero|) :=
        continuous_const.sub (continuous_abs.comp (continuous_id.sub continuous_const))
      exact continuous_const.max h1
    have hpart10 : ∀ x : ℝ, ∀ b b' : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k b x > 0 → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k b' x > 0 → b = b' := by
      intro x b b' hb hb'
      by_cases heq : b = b'
      · exact heq
      · exfalso
        have hb1 := hsupp b x hb
        have hb2 := hsupp b' x hb'
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord] at hb1 hb2
        exact Set.disjoint_left.mp (hdisj b b' heq) hb1 hb2
    have hpart11 : ∀ b b' : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k), b ≠ b' → (b:ℕ) % 2 = (b':ℕ) % 2 →
        Disjoint (Set.Ioo (((b:ℕ):ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ((((b:ℕ):ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k))
          (Set.Ioo (((b':ℕ):ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ((((b':ℕ):ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)) := by
      intro b b' hne _
      exact hdisj b b' hne
    exact ⟨hpart1, htent a, hpart3, hpart4, hpart5, hpart6, hpart7, hpart8, hpart9, hpart10, hpart11⟩
  have native_cross_statopia_math_node_223618666_151d41a5 : ∀ (d : ℕ) (hd : 2 ≤ d)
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
    (∀ (γ : Fin 2) (b : ℕ), b ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k → Y γ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) ((b : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) = 0) := by
    intro d hd ℓ k Y hY0 hYstep
    have hd1 : 1 ≤ d := by omega
    have H := fun (a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) => native_cross_statopia_math_node_4105825865_994503f7 d hd1 ℓ k a
    have hK1 : 1 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k := by
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]
      exact Nat.one_le_two_pow
    have hKpos : (0 : ℝ) < ((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k : ℕ) : ℝ) := by
      have h : (0 : ℕ) < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k := by omega
      exact_mod_cast h
    have hhpos : 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k := by
      rw [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh]
      exact inv_pos.mpr hKpos
    have hwpos : 0 < Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) := Real.rpow_pos_of_pos hhpos _
    have htent_eq : ∀ (a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (x : ℝ),
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x = max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - |x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero|) := by
      intro a x
      obtain ⟨_, h2, _, _, _, _, _, _, _, _, _⟩ := H a
      exact h2 x
    have htau_eq : ∀ (a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (x : ℝ),
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0
          - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - x) 0
          = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - |x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero| := by
      intro a x
      obtain ⟨h1, _, _, _, _, _, _, _, _, _, _⟩ := H a
      exact h1 x
    have htent_nonneg : ∀ (a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (x : ℝ), 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x := by
      intro a x
      obtain ⟨_, _, _, _, _, h6, _, _, _, _, _⟩ := H a
      exact h6 x
    have htent_le : ∀ (a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (x : ℝ), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 := by
      intro a x
      rw [htent_eq a x]
      refine max_le (div_nonneg (le_of_lt hhpos) (by norm_num)) ?_
      linarith [abs_nonneg (x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero)]
    have htent_pos : ∀ (a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (x : ℝ),
        0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x ↔
          x ∈ Set.Ioo (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.neg) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.pos) := by
      intro a x
      obtain ⟨_, _, _, _, _, _, _, h8, _, _, _⟩ := H a
      rw [← h8]
      simp
    have huniq : ∀ (x : ℝ) (b b' : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)),
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k b x > 0 → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k b' x > 0 → b = b' := by
      intro x b b' hb hb'
      obtain ⟨_, _, _, _, _, _, _, _, _, h10, _⟩ := H b
      exact h10 x b b' hb hb'
    have htau_le_tent : ∀ (a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (x : ℝ),
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0
          - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - x) 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x := by
      intro a x
      rw [htau_eq a x, htent_eq a x]
      exact le_max_right 0 _
    have htau_off : ∀ (a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (x : ℝ),
        x ∉ Set.Ioo (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.neg) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.pos) →
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0
          - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - x) 0 ≤ 0 := by
      intro a x hx
      obtain ⟨_, _, _, _, h5, _, _, _, _, _, _⟩ := H a
      exact h5 x hx
    have htau_eq_of_pos : ∀ (a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (x : ℝ), 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x →
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0
          - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - x) 0 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x := by
      intro a x hpos
      obtain ⟨_, _, h3, _, _, _, _, _, _, _, _⟩ := H a
      have hx := (htent_pos a x).mp hpos
      exact (h3 x (le_of_lt hx.1) (le_of_lt hx.2)).symm
    have hsum_le : ∀ (f : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) → ℝ), (∀ b, 0 ≤ f b) →
        (∀ b, f b ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2) → (∀ b b', 0 < f b → 0 < f b' → b = b') →
        (∑ b, f b) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 := by
      intro f hf0 hfM hfu
      by_cases hex : ∃ b, 0 < f b
      · obtain ⟨b0, hb0⟩ := hex
        have hsingle : (∑ b, f b) = f b0 := by
          apply Finset.sum_eq_single b0
          · intro b _ hb
            refine le_antisymm ?_ (hf0 b)
            by_contra hcon
            push_neg at hcon
            exact hb (hfu b b0 hcon hb0)
          · intro hmem
            exact absurd (Finset.mem_univ b0) hmem
        rw [hsingle]
        exact hfM b0
      · push_neg at hex
        have hzero : ∀ b, f b = 0 := fun b => le_antisymm (hex b) (hf0 b)
        rw [Finset.sum_eq_zero (fun b _ => hzero b)]
        exact div_nonneg (le_of_lt hhpos) (by norm_num)
    have main : ∀ (m : ℕ), m ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k → ∀ (γ : Fin 2) (x : ℝ),
        Y γ m x = Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) *
          ∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k),
            (if (b : ℕ) < m ∧ (b : ℕ) % 2 = (γ : ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k b x else 0) := by
      intro m
      induction m with
      | zero =>
        intro _ γ x
        rw [hY0 γ x]
        simp
      | succ m ih =>
        intro hm γ x
        have hmK : m < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k := by omega
        have hgoal : Y γ (m + 1) x = Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) *
            ∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k),
              (if (b : ℕ) < m + 1 ∧ (b : ℕ) % 2 = (γ : ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k b x else 0) := by
          have hstep : Y γ (m + 1) x = if m % 2 = (γ : ℕ) then
              max (Y γ m x) (Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) *
                (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k (⟨m, hmK⟩ : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0
                  - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k (⟨m, hmK⟩ : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - x) 0))
            else Y γ m x := hYstep ⟨m, hmK⟩ γ x
          have hsingle : (∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k), (if b = (⟨m, hmK⟩ : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) then
              (if m % 2 = (γ : ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k (⟨m, hmK⟩ : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) x else 0) else 0))
              = (if m % 2 = (γ : ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k (⟨m, hmK⟩ : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) x else 0) := by
            simp
          have hSsplit : (∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k),
                (if (b : ℕ) < m + 1 ∧ (b : ℕ) % 2 = (γ : ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k b x else 0))
              = (∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k),
                  (if (b : ℕ) < m ∧ (b : ℕ) % 2 = (γ : ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k b x else 0))
                + (if m % 2 = (γ : ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k (⟨m, hmK⟩ : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) x else 0) := by
            rw [← hsingle, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl ?_
            intro b _
            by_cases hbm : b = (⟨m, hmK⟩ : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k))
            · subst hbm
              simp
            · have hne : (b : ℕ) ≠ m := fun h => hbm (Fin.ext h)
              have hlt : ((b : ℕ) < m + 1) ↔ ((b : ℕ) < m) := by omega
              rw [if_neg hbm]
              simp only [add_zero, hlt]
          by_cases hpar : m % 2 = (γ : ℕ)
          · have hsp : (if m % 2 = (γ : ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k (⟨m, hmK⟩ : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) x else 0)
                = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k (⟨m, hmK⟩ : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) x := by
              rw [if_pos hpar]
            have hstepP : Y γ (m + 1) x = max (Y γ m x)
                (Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) *
                  (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k (⟨m, hmK⟩ : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0
                    - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k (⟨m, hmK⟩ : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - x) 0)) := by
              rw [hstep, if_pos hpar]
            rw [hstepP, hSsplit, hsp]
            rw [ih (by omega) γ x]
            by_cases hpos : 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k (⟨m, hmK⟩ : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) x
            · have hSe : (∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k),
                  (if (b : ℕ) < m ∧ (b : ℕ) % 2 = (γ : ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k b x else 0)) = 0 := by
                apply Finset.sum_eq_zero
                intro b _
                by_cases hc : (b : ℕ) < m ∧ (b : ℕ) % 2 = (γ : ℕ)
                · rw [if_pos hc]
                  have hle : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k b x ≤ 0 := by
                    by_contra hcon
                    push_neg at hcon
                    have hbeq : b = (⟨m, hmK⟩ : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) :=
                      huniq x b (⟨m, hmK⟩ : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) hcon hpos
                    have hval : (b : ℕ) = m := by rw [hbeq]
                    omega
                  exact le_antisymm hle (htent_nonneg b x)
                · rw [if_neg hc]
              have hTe : (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 -
                    max (x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k (⟨m, hmK⟩ : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0
                  - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k (⟨m, hmK⟩ : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - x) 0)
                  = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k (⟨m, hmK⟩ : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) x :=
                htau_eq_of_pos (⟨m, hmK⟩ : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) x hpos
              rw [hSe, hTe]
              simp only [mul_zero, zero_add]
              exact le_antisymm (max_le (mul_nonneg (le_of_lt hwpos) (le_of_lt hpos)) le_rfl)
                (le_max_right _ _)
            · have hte0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k (⟨m, hmK⟩ : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) x = 0 :=
                le_antisymm (not_lt.mp hpos) (htent_nonneg _ x)
              have hSnn : 0 ≤ (∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k),
                  (if (b : ℕ) < m ∧ (b : ℕ) % 2 = (γ : ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k b x else 0)) := by
                apply Finset.sum_nonneg
                intro b _
                by_cases hc : (b : ℕ) < m ∧ (b : ℕ) % 2 = (γ : ℕ)
                · rw [if_pos hc]; exact htent_nonneg b x
                · rw [if_neg hc]
              have hTle : (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 -
                    max (x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k (⟨m, hmK⟩ : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0
                  - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k (⟨m, hmK⟩ : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - x) 0) ≤ 0 := by
                have hh := htau_le_tent (⟨m, hmK⟩ : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) x
                rwa [hte0] at hh
              rw [hte0, add_zero]
              exact le_antisymm
                (max_le le_rfl (mul_le_mul_of_nonneg_left (le_trans hTle hSnn) (le_of_lt hwpos)))
                (le_max_left _ _)
          · have hsn : (if m % 2 = (γ : ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k (⟨m, hmK⟩ : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) x else 0) = 0 := by
              rw [if_neg hpar]
            have hstepN : Y γ (m + 1) x = Y γ m x := by
              rw [hstep, if_neg hpar]
            rw [hstepN, hSsplit, hsn, ih (by omega) γ x, add_zero]
        exact hgoal
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n γ x
      have hn : ((n : ℕ) + 1) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k := by
        have := n.isLt
        omega
      rw [main ((n : ℕ) + 1) hn γ x]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro b _
      have hbl : ((b : ℕ) < (n : ℕ) + 1) ↔ ((b : ℕ) ≤ (n : ℕ)) := by omega
      simp only [hbl]
    · intro n γ x
      have hn : ((n : ℕ) + 1) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k := by
        have := n.isLt
        omega
      have hY := main ((n : ℕ) + 1) hn γ x
      constructor
      · rw [hY]
        refine mul_nonneg (le_of_lt hwpos) (Finset.sum_nonneg ?_)
        intro b _
        by_cases hc : (b : ℕ) < (n : ℕ) + 1 ∧ (b : ℕ) % 2 = (γ : ℕ)
        · rw [if_pos hc]; exact htent_nonneg b x
        · rw [if_neg hc]
      · rw [hY, show Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2
            = Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2) by ring]
        refine mul_le_mul_of_nonneg_left (hsum_le _ ?_ ?_ ?_) (le_of_lt hwpos)
        · intro b
          by_cases hc : (b : ℕ) < (n : ℕ) + 1 ∧ (b : ℕ) % 2 = (γ : ℕ)
          · rw [if_pos hc]; exact htent_nonneg b x
          · rw [if_neg hc]
        · intro b
          by_cases hc : (b : ℕ) < (n : ℕ) + 1 ∧ (b : ℕ) % 2 = (γ : ℕ)
          · rw [if_pos hc]; exact htent_le b x
          · rw [if_neg hc]; exact div_nonneg (le_of_lt hhpos) (by norm_num)
        · intro b b' hb hb'
          by_cases hc : (b : ℕ) < (n : ℕ) + 1 ∧ (b : ℕ) % 2 = (γ : ℕ)
          · by_cases hc' : (b' : ℕ) < (n : ℕ) + 1 ∧ (b' : ℕ) % 2 = (γ : ℕ)
            · rw [if_pos hc] at hb
              rw [if_pos hc'] at hb'
              exact huniq x b b' hb hb'
            · rw [if_neg hc'] at hb'
              exact absurd hb' (lt_irrefl 0)
          · rw [if_neg hc] at hb
            exact absurd hb (lt_irrefl 0)
    · intro a γ x hx1 hx2
      have hmain := main (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) (le_refl _) γ x
      have hxIoo : x ∈ Set.Ioo (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.neg) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.pos) := by
        constructor
        · simpa [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord] using hx1
        · simpa [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord] using hx2
      have hpos : 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x := (htent_pos a x).mpr hxIoo
      have hsumval : (∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k),
            (if (b : ℕ) < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k ∧ (b : ℕ) % 2 = (γ : ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k b x else 0))
          = (if (a : ℕ) % 2 = (γ : ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x else 0) := by
        have hsingle : (∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k),
              (if b = a then (if (a : ℕ) % 2 = (γ : ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x else 0) else 0))
            = (if (a : ℕ) % 2 = (γ : ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x else 0) := by simp
        rw [← hsingle]
        refine Finset.sum_congr rfl ?_
        intro b _
        by_cases hbm : b = a
        · subst hbm
          have hlt4 : (b : ℕ) < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k := b.isLt
          simp [hlt4]
        · have hb0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k b x = 0 := by
            refine le_antisymm ?_ (htent_nonneg b x)
            by_contra hcon
            push_neg at hcon
            exact hbm (huniq x b a hcon hpos)
          rw [if_neg hbm]
          by_cases hc : (b : ℕ) < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k ∧ (b : ℕ) % 2 = (γ : ℕ)
          · rw [if_pos hc, hb0]
          · rw [if_neg hc]
      rw [hmain, hsumval]
      by_cases hγ : (a : ℕ) % 2 = (γ : ℕ)
      · simp [hγ]
      · simp [hγ]
    · intro γ b hb
      have hmain := main (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) (le_refl _) γ ((b : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)
      have hzero : ∀ c : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k c ((b : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) = 0 := by
        intro c
        have hnot : ((b : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ∉
            Set.Ioo (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k c PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.neg) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k c PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.pos) := by
          by_cases hbc : b ≤ (c : ℕ)
          · have h1 : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast hbc
            have h2 : (b : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k ≤ (c : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k :=
              mul_le_mul_of_nonneg_right h1 (le_of_lt hhpos)
            intro hmem
            have h3 : (c : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k < (b : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k := by
              simpa [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord] using hmem.1
            linarith
          · push_neg at hbc
            have h1 : ((c : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by
              have hlt : (c : ℕ) + 1 ≤ b := by omega
              exact_mod_cast hlt
            have h2 : (((c : ℕ) : ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k ≤ (b : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k :=
              mul_le_mul_of_nonneg_right h1 (le_of_lt hhpos)
            intro hmem
            have h3 : (b : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k < (((c : ℕ) : ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k := by
              simpa [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord] using hmem.2
            linarith
        have hT0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - |((b : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k c PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero| ≤ 0 := by
          have hh := htau_off c ((b : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) hnot
          rwa [htau_eq c ((b : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)] at hh
        rw [htent_eq c ((b : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)]
        exact le_antisymm (max_le le_rfl hT0) (le_max_left _ _)
      have hsum0 : (∑ c : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k),
            (if (c : ℕ) < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k ∧ (c : ℕ) % 2 = (γ : ℕ) then
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k c ((b : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro c _
        by_cases hc : (c : ℕ) < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k ∧ (c : ℕ) % 2 = (γ : ℕ)
        · rw [if_pos hc, hzero c]
        · rw [if_neg hc]
      rw [hmain, hsum0, mul_zero]
  have native_cross_statopia_math_node_1318490083_25ca0857 : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ),
    let i0 : Fin d := ⟨0, by omega⟩
    let TI := {k : Fin d // k ≠ i0}
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k'.1
    let dec : ℕ → (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1) := fun i k =>
      ⟨(i / pre k) % PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1, Nat.mod_lt _ (by simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]; positivity)⟩
    let Nblk : ℕ := ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
    (∀ i i' : ℕ, i < Nblk → i' < Nblk → i < i' →
      ∃ r : TI, (dec i r : ℕ) < (dec i' r : ℕ)) := by
    intro d hd ℓ
    let i0 : Fin d := ⟨0, by omega⟩
    let K : Fin d → ℕ := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ
    let TI := {k : Fin d // k ≠ i0}
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), K k'.1
    let dec : ℕ → (k : TI) → Fin (K k.1) := fun i k =>
      ⟨(i / pre k) % K k.1, Nat.mod_lt _ (by simp only [K, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]; positivity)⟩
    let Nblk : ℕ := ∏ k : TI, K k.1
    show ∀ i i' : ℕ, i < Nblk → i' < Nblk → i < i' → ∃ r : TI, (dec i r : ℕ) < (dec i' r : ℕ)
    intro i i' hi hi' hlt
    let κ : ℕ → ℕ := fun t => if h : t + 1 < d then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ ⟨t + 1, h⟩ else 1
    have hκpos : ∀ t, 0 < κ t := by
      intro t
      dsimp only [κ]
      split_ifs with h
      · simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]; positivity
      · norm_num
    have hκeq : ∀ (t : ℕ) (h : t + 1 < d), κ t = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ ⟨t + 1, h⟩ := by
      intro t h
      dsimp only [κ]
      rw [dif_pos h]
    have key : ∀ (n : ℕ) (κ : ℕ → ℕ), (∀ t, 0 < κ t) → ∀ i i' : ℕ,
        i < ∏ t ∈ Finset.range n, κ t →
        i' < ∏ t ∈ Finset.range n, κ t →
        i < i' →
        ∃ j : Fin n,
          (i / ∏ t ∈ Finset.range j.1, κ t) % κ j.1 <
          (i' / ∏ t ∈ Finset.range j.1, κ t) % κ j.1 := by
      intro n
      induction n with
      | zero =>
          intro κ hκ i i' hi hi' hlt
          exfalso
          have h1 : (∏ t ∈ Finset.range 0, κ t) = 1 := by simp
          rw [h1] at hi hi'
          omega
      | succ n ih =>
          intro κ hκ i i' hi hi' hlt
          set P : ℕ := ∏ t ∈ Finset.range n, κ t with hP
          have hPpos : 0 < P := by
            rw [hP]; exact Finset.prod_pos (fun t _ => hκ t)
          have hN : (∏ t ∈ Finset.range (n + 1), κ t) = P * κ n := by
            rw [Finset.prod_range_succ, hP]
          have hi2 : i < P * κ n := by rw [← hN]; exact hi
          have hi2' : i' < P * κ n := by rw [← hN]; exact hi'
          have hqn : i / P < κ n := Nat.div_lt_of_lt_mul hi2
          have hqn' : i' / P < κ n := Nat.div_lt_of_lt_mul hi2'
          have hdig : ∀ (m : ℕ), m < n → ∀ x : ℕ,
              (x / ∏ t ∈ Finset.range m, κ t) % κ m =
                ((x % P) / ∏ t ∈ Finset.range m, κ t) % κ m := by
            intro m hmn x
            set Q : ℕ := ∏ t ∈ Finset.range m, κ t with hQ
            have hQpos : 0 < Q := by
              rw [hQ]; exact Finset.prod_pos (fun t _ => hκ t)
            have hdvd : Q * κ m ∣ P := by
              have h1 : P = ∏ t ∈ Finset.range ((m + 1) + (n - (m + 1))), κ t := by
                rw [hP, show (m + 1) + (n - (m + 1)) = n from by omega]
              rw [h1, Finset.prod_range_add (f := κ) (n := m + 1) (m := n - (m + 1)),
                Finset.prod_range_succ, hQ]
              exact dvd_mul_right _ _
            obtain ⟨M, hM⟩ := hdvd
            have hx1 : x = Q * (κ m * (M * (x / P))) + x % P := by
              have e1 : x = P * (x / P) + x % P := by
                have h := Nat.mod_add_div x P
                omega
              have e2 : P * (x / P) = Q * (κ m * (M * (x / P))) := by
                rw [hM]; ring
              conv_lhs => rw [e1, e2]
            have hdiv : x / Q = κ m * (M * (x / P)) + (x % P) / Q := by
              conv_lhs => rw [hx1]
              exact Nat.mul_add_div hQpos _ _
            have hmod : (x / Q) % κ m = ((x % P) / Q) % κ m := by
              rw [hdiv, Nat.mul_add_mod]
            exact hmod
          by_cases hcase : i / P < i' / P
          · refine ⟨⟨n, Nat.lt_succ_self n⟩, ?_⟩
            show (i / ∏ t ∈ Finset.range n, κ t) % κ n <
              (i' / ∏ t ∈ Finset.range n, κ t) % κ n
            rw [← hP, Nat.mod_eq_of_lt hqn, Nat.mod_eq_of_lt hqn']
            exact hcase
          · have hge : i' / P ≤ i / P := by omega
            have hr : i % P < i' % P := by
              have e1 : i = P * (i / P) + i % P := by
                have h := Nat.mod_add_div i P
                omega
              have e2 : i' = P * (i' / P) + i' % P := by
                have h := Nat.mod_add_div i' P
                omega
              have e3 : P * (i' / P) ≤ P * (i / P) := by
                have h := Nat.mul_le_mul_left P hge
                simpa only [mul_comm] using h
              omega
            have hb1 : i % P < ∏ t ∈ Finset.range n, κ t := by
              rw [hP]; exact Nat.mod_lt i hPpos
            have hb2 : i' % P < ∏ t ∈ Finset.range n, κ t := by
              rw [hP]; exact Nat.mod_lt i' hPpos
            obtain ⟨j, hj⟩ := ih κ hκ (i % P) (i' % P) hb1 hb2 hr
            refine ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, ?_⟩
            show (i / ∏ t ∈ Finset.range j.1, κ t) % κ j.1 <
              (i' / ∏ t ∈ Finset.range j.1, κ t) % κ j.1
            rw [hdig j.1 j.2 i, hdig j.1 j.2 i']
            exact hj
    have hpos : ∀ k : TI, 1 ≤ (k.1 : ℕ) := by
      intro k
      have h0 : (k.1 : ℕ) ≠ 0 := by
        intro h
        exact k.2 (Fin.ext h)
      omega
    have hprod : ∀ (B : ℕ), B ≤ d →
        (∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < B), K k'.1) =
          ∏ t ∈ Finset.range (B - 1), κ t := by
      intro B hB
      refine Finset.prod_bij (fun (k' : TI) (_ : k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < B)) => k'.1 - 1) ?_ ?_ ?_ ?_
      · intro k' hk'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hk' ⊢
        have h1 := hpos k'
        omega
      · intro k1 hk1 k2 hk2 heq
        have h1 := hpos k1
        have h2 := hpos k2
        have h3 : (k1.1 : ℕ) = (k2.1 : ℕ) := by
          have heq' : (k1.1 : ℕ) - 1 = (k2.1 : ℕ) - 1 := heq
          omega
        exact Subtype.ext (Fin.ext h3)
      · intro t ht
        simp only [Finset.mem_range] at ht
        refine ⟨⟨⟨t + 1, by omega⟩, ?_⟩, ?_, ?_⟩
        · intro hh
          have h2 : (⟨t + 1, by omega⟩ : Fin d).1 = i0.1 := by rw [hh]
          simp only [i0] at h2
          omega
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · show t + 1 - 1 = t
          omega
      · intro k' hk'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
        have h1 := hpos k'
        rw [hκeq (k'.1 - 1) (by omega : k'.1 - 1 + 1 < d)]
        show PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k'.1 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ ⟨k'.1 - 1 + 1, _⟩
        have hfin : (⟨(k'.1 : ℕ) - 1 + 1, (by omega : (k'.1 : ℕ) - 1 + 1 < d)⟩ : Fin d) = k'.1 := by
          apply Fin.ext
          show ((k'.1 : ℕ) - 1 + 1) = (k'.1 : ℕ)
          omega
        rw [hfin]
    have hprek : ∀ k : TI, pre k = ∏ t ∈ Finset.range (k.1 - 1), κ t := by
      intro k
      exact hprod (k.1 : ℕ) k.1.2.le
    have hNblk : Nblk = ∏ t ∈ Finset.range (d - 1), κ t := by
      have hf : (Finset.univ.filter (fun k' : TI => k'.1 < d)) = (Finset.univ : Finset TI) := by
        ext k'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact k'.1.2
      show (∏ k : TI, K k.1) = ∏ t ∈ Finset.range (d - 1), κ t
      rw [← hf]
      exact hprod d le_rfl
    have hbi : i < ∏ t ∈ Finset.range (d - 1), κ t := by rw [← hNblk]; exact hi
    have hbi' : i' < ∏ t ∈ Finset.range (d - 1), κ t := by rw [← hNblk]; exact hi'
    obtain ⟨j, hj⟩ := key (d - 1) κ hκpos i i' hbi hbi' hlt
    have hjlt : j.1 + 1 < d := by omega
    have hne : (⟨j.1 + 1, hjlt⟩ : Fin d) ≠ i0 := by
      intro hh
      have h2 : (⟨j.1 + 1, hjlt⟩ : Fin d).1 = i0.1 := by rw [hh]
      simp only [i0] at h2
      omega
    let r : TI := ⟨⟨j.1 + 1, hjlt⟩, hne⟩
    have hr1 : r.1 = (⟨j.1 + 1, hjlt⟩ : Fin d) := rfl
    have hpre_r : pre r = ∏ t ∈ Finset.range j.1, κ t := by
      rw [hprek r, hr1]
      show (∏ t ∈ Finset.range ((j.1 + 1) - 1), κ t) = ∏ t ∈ Finset.range j.1, κ t
      rw [show (j.1 + 1) - 1 = j.1 from by omega]
    have hK_r : K r.1 = κ j.1 := by
      rw [hr1]
      exact (hκeq j.1 hjlt).symm
    refine ⟨r, ?_⟩
    show (i / pre r) % K r.1 < (i' / pre r) % K r.1
    rw [hpre_r, hK_r]
    exact hj
  have native_cross_statopia_math_node_3527482168_3ecc9a7b : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ)
    (c : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ a : (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k), |c a| ≤ A),
    let i0 : Fin d := ⟨0, by omega⟩
    let Kp : ℕ := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ i0
    let TI := {k : Fin d // k ≠ i0}
    let TB := (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)
    let Eta := (k : TI) → Fin 2
    let cell : Fin Kp → TB → (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) :=
      fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩
    let cs : TB → Fin Kp → ℝ := fun ab b => c (cell b ab)
    let chi : TB → Eta := fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
    let Rfun : TB → (Fin d → ℝ) → ℝ := fun ab x =>
      ∑ k : TI, (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0
    let mfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x =>
      ∑ k : TI, (|cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0
    let qfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x =>
      (2 * |cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) *
        max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2 - |x i0 - ((b : ℝ) + 1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0|)
    let St := (Fin d → ℝ) → Eta → ℝ
    let reset : St → TB → St := fun P ab x eta =>
      if eta = chi ab then min (P x eta) (Rfun ab x) else P x eta
    let insP : St → TB → Fin Kp → St := fun P ab b x eta =>
      if eta = chi ab then
        (if 0 ≤ cs ab b then max (P x eta) (qfun ab b x - mfun ab b x) else P x eta)
      else P x eta
    let insN : St → TB → Fin Kp → St := fun N ab b x eta =>
      if eta = chi ab then
        (if cs ab b < 0 then max (N x eta) (qfun ab b x - mfun ab b x) else N x eta)
      else N x eta
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k'.1
    let dec : ℕ → TB := fun i k =>
      ⟨(i / pre k) % PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1, Nat.mod_lt _ (by simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]; positivity)⟩
    let Nblk : ℕ := ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
    let init : St × St := (fun _ _ => (0 : ℝ), fun _ _ => (0 : ℝ))
    let ops : List (ℕ × Option (Fin Kp)) :=
      (List.range Nblk).flatMap (fun i =>
        (i, none) :: (List.finRange Kp).map (fun b => (i, some b)))
    let oneStep : St × St → (ℕ × Option (Fin Kp)) → St × St := fun st p =>
      match p.2 with
      | none => (reset st.1 (dec p.1), reset st.2 (dec p.1))
      | some b => (insP st.1 (dec p.1) b, insN st.2 (dec p.1) b)
    let stage : ℕ → St × St := fun m => (ops.take m).foldl oneStep init
    let Pterm : St := (ops.foldl oneStep init).1
    let Nterm : St := (ops.foldl oneStep init).2
    let Pprof : TB → ℝ → ℝ := fun ab y =>
      ∑ b : Fin Kp, max (2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b y
    let Nprof : TB → ℝ → ℝ := fun ab y =>
      ∑ b : Fin Kp, max (-(2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0)) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b y
    (∀ (ab : TB) (x : Fin d → ℝ), x i0 ∈ Set.Icc (0 : ℝ) 1 →
      (∀ k : TI,
          x k.1 ∈ Set.Icc ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) (((ab k : ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1)) →
        Pterm x (chi ab) = Pprof ab (x i0) ∧ Nterm x (chi ab) = Nprof ab (x i0)) := by
    intro d hd ℓ c A hA hc
    let i0 : Fin d := ⟨0, by omega⟩
    let Kp : ℕ := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ i0
    let TI := {k : Fin d // k ≠ i0}
    let TB := (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)
    let Eta := (k : TI) → Fin 2
    let cell : Fin Kp → TB → (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) :=
      fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩
    let cs : TB → Fin Kp → ℝ := fun ab b => c (cell b ab)
    let chi : TB → Eta := fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
    let Rfun : TB → (Fin d → ℝ) → ℝ := fun ab x =>
      ∑ k : TI, (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0
    let mfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x =>
      ∑ k : TI, (|cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0
    let qfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x =>
      (2 * |cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) *
        max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2 - |x i0 - ((b : ℝ) + 1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0|)
    let St := (Fin d → ℝ) → Eta → ℝ
    let reset : St → TB → St := fun P ab x eta =>
      if eta = chi ab then min (P x eta) (Rfun ab x) else P x eta
    let insP : St → TB → Fin Kp → St := fun P ab b x eta =>
      if eta = chi ab then
        (if 0 ≤ cs ab b then max (P x eta) (qfun ab b x - mfun ab b x) else P x eta)
      else P x eta
    let insN : St → TB → Fin Kp → St := fun N ab b x eta =>
      if eta = chi ab then
        (if cs ab b < 0 then max (N x eta) (qfun ab b x - mfun ab b x) else N x eta)
      else N x eta
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k'.1
    let dec : ℕ → TB := fun i k =>
      ⟨(i / pre k) % PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1, Nat.mod_lt _ (by simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]; positivity)⟩
    let Nblk : ℕ := ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
    let init : St × St := (fun _ _ => (0 : ℝ), fun _ _ => (0 : ℝ))
    let ops : List (ℕ × Option (Fin Kp)) :=
      (List.range Nblk).flatMap (fun i =>
        (i, none) :: (List.finRange Kp).map (fun b => (i, some b)))
    let oneStep : St × St → (ℕ × Option (Fin Kp)) → St × St := fun st p =>
      match p.2 with
      | none => (reset st.1 (dec p.1), reset st.2 (dec p.1))
      | some b => (insP st.1 (dec p.1) b, insN st.2 (dec p.1) b)
    let stage : ℕ → St × St := fun m => (ops.take m).foldl oneStep init
    let Pterm : St := (ops.foldl oneStep init).1
    let Nterm : St := (ops.foldl oneStep init).2
    let Pprof : TB → ℝ → ℝ := fun ab y =>
      ∑ b : Fin Kp, max (2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b y
    let Nprof : TB → ℝ → ℝ := fun ab y =>
      ∑ b : Fin Kp, max (-(2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0)) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b y
    change ∀ (ab : TB) (x : Fin d → ℝ), x i0 ∈ Set.Icc (0 : ℝ) 1 →
        (∀ k : TI,
            x k.1 ∈ Set.Icc ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) (((ab k : ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1)) →
          Pterm x (chi ab) = Pprof ab (x i0) ∧ Nterm x (chi ab) = Nprof ab (x i0)
    intro ab x hx1 hx2
    have hKpos : ∀ k : Fin d, 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k := by
      intro k
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]
      positivity
    have hmesh_pos : ∀ k : Fin d, 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k := by
      intro k
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh]
      exact inv_pos.mpr (Nat.cast_pos.mpr (hKpos k))
    have hR_nonneg : ∀ (ab : TB) (x : Fin d → ℝ), 0 ≤ Rfun ab x := by
      intro ab x
      show 0 ≤ ∑ k : TI, (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0
      exact Finset.sum_nonneg (fun k _ =>
        mul_nonneg (div_nonneg hA (le_of_lt (hmesh_pos k.1))) (le_max_right _ _))
    have hmf_nonneg : ∀ (ab : TB) (b : Fin Kp) (x : Fin d → ℝ), 0 ≤ mfun ab b x := by
      intro ab b x
      show 0 ≤ ∑ k : TI, (|cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0
      exact Finset.sum_nonneg (fun k _ =>
        mul_nonneg (div_nonneg (abs_nonneg _) (le_of_lt (hmesh_pos k.1))) (le_max_right _ _))
    have hq_le : ∀ (ab : TB) (b : Fin Kp) (x : Fin d → ℝ), qfun ab b x ≤ |cs ab b| := by
      intro ab b x
      have hm : (0 : ℝ) < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 := hmesh_pos i0
      have h1 : max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2 - |x i0 - ((b : ℝ) + 1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0|)
          ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2 := by
        apply max_le
        · linarith
        · have := abs_nonneg (x i0 - ((b : ℝ) + 1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0)
          linarith
      have h2 : (0 : ℝ) ≤ 2 * |cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 :=
        div_nonneg (by positivity) (le_of_lt hm)
      have h3 : (2 * |cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2) = |cs ab b| := by
        calc (2 * |cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2)
            = (2 * |cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2 := (mul_div_assoc _ _ _).symm
          _ = (2 * |cs ab b|) / 2 := by rw [div_mul_cancel₀ _ (ne_of_gt hm)]
          _ = |cs ab b| := by ring
      calc qfun ab b x
          = (2 * |cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) *
              max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2 - |x i0 - ((b : ℝ) + 1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0|) := rfl
        _ ≤ (2 * |cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2) :=
              mul_le_mul_of_nonneg_left h1 h2
        _ = |cs ab b| := h3
    have hcand_le : ∀ (ab : TB) (b : Fin Kp) (x : Fin d → ℝ),
        qfun ab b x - mfun ab b x ≤ A := by
      intro ab b x
      have h1 : qfun ab b x ≤ |cs ab b| := hq_le ab b x
      have h2 : |cs ab b| ≤ A := hc (cell b ab)
      have h3 : 0 ≤ mfun ab b x := hmf_nonneg ab b x
      linarith
    have hR_cell : ∀ (ab : TB) (x : Fin d → ℝ),
        (∀ k : TI, ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ≤ x k.1) → Rfun ab x = 0 := by
      intro ab x hx
      show (∑ k : TI, (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0) = 0
      exact Finset.sum_eq_zero (fun k _ => by
        rw [max_eq_right (by linarith [hx k]), mul_zero])
    have hmf_cell : ∀ (ab : TB) (b : Fin Kp) (x : Fin d → ℝ),
        (∀ k : TI, ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ≤ x k.1) → mfun ab b x = 0 := by
      intro ab b x hx
      show (∑ k : TI, (|cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0) = 0
      exact Finset.sum_eq_zero (fun k _ => by
        rw [max_eq_right (by linarith [hx k]), mul_zero])
    have hxlo : ∀ k : TI, ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ≤ x k.1 := fun k => (hx2 k).1
    have hxhi : ∀ k : TI, x k.1 ≤ ((ab k : ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 := fun k => (hx2 k).2
    have hR_here : Rfun ab x = 0 := hR_cell ab x hxlo
    have hmf_here : ∀ b : Fin Kp, mfun ab b x = 0 := fun b => hmf_cell ab b x hxlo
    have hstep : ∀ (ab' : TB) (r : TI), (ab r : ℕ) + 2 ≤ (ab' r : ℕ) →
        x r.1 ≤ ((ab' r : ℝ) - 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ r.1 := by
      intro ab' r hr
      have hm : (0 : ℝ) < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ r.1 := hmesh_pos r.1
      have hcast : ((ab r : ℕ) : ℝ) + 2 ≤ ((ab' r : ℕ) : ℝ) := by exact_mod_cast hr
      have h2 : ((ab r : ℝ) + 1) ≤ ((ab' r : ℝ) - 1) := by linarith [hcast]
      calc x r.1 ≤ ((ab r : ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ r.1 := hxhi r
        _ ≤ ((ab' r : ℝ) - 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ r.1 := mul_le_mul_of_nonneg_right h2 (le_of_lt hm)
    have hterm_kill : ∀ (ab' : TB) (r : TI), (ab r : ℕ) + 2 ≤ (ab' r : ℕ) →
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ r.1 ≤ max ((ab' r : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ r.1 - x r.1) 0 := by
      intro ab' r hr
      have h := hstep ab' r hr
      have hval : ((ab' r : ℝ) - 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ r.1
          = (ab' r : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ r.1 - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ r.1 := by ring
      have hgoal : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ r.1 ≤ (ab' r : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ r.1 - x r.1 := by linarith [h, hval]
      exact le_trans hgoal (le_max_left _ _)
    have hR_kill : ∀ (ab' : TB) (r : TI), (ab r : ℕ) + 2 ≤ (ab' r : ℕ) → A ≤ Rfun ab' x := by
      intro ab' r hr
      have hm : (0 : ℝ) < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ r.1 := hmesh_pos r.1
      have hc1 : (0 : ℝ) ≤ A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ r.1 := div_nonneg hA (le_of_lt hm)
      have key : (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ r.1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ r.1 ≤
          (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ r.1) * max ((ab' r : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ r.1 - x r.1) 0 :=
        mul_le_mul_of_nonneg_left (hterm_kill ab' r hr) hc1
      have hAeq : (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ r.1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ r.1 = A := div_mul_cancel₀ A (ne_of_gt hm)
      have hle : (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ r.1) * max ((ab' r : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ r.1 - x r.1) 0 ≤ Rfun ab' x := by
        show _ ≤ ∑ k : TI,
          (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab' k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0
        exact Finset.single_le_sum (s := Finset.univ)
          (f := fun k : TI => (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab' k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0)
          (fun i _ => mul_nonneg (div_nonneg hA (le_of_lt (hmesh_pos i.1))) (le_max_right _ _))
          (Finset.mem_univ r)
      rw [← hAeq]
      exact le_trans key hle
    have hmf_kill : ∀ (ab' : TB) (b : Fin Kp) (r : TI),
        (ab r : ℕ) + 2 ≤ (ab' r : ℕ) → |cs ab' b| ≤ mfun ab' b x := by
      intro ab' b r hr
      have hm : (0 : ℝ) < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ r.1 := hmesh_pos r.1
      have hc1 : (0 : ℝ) ≤ |cs ab' b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ r.1 := div_nonneg (abs_nonneg _) (le_of_lt hm)
      have key := mul_le_mul_of_nonneg_left (hterm_kill ab' r hr) hc1
      have hAeq : (|cs ab' b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ r.1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ r.1 = |cs ab' b| :=
        div_mul_cancel₀ _ (ne_of_gt hm)
      have hle : (|cs ab' b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ r.1) * max ((ab' r : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ r.1 - x r.1) 0
          ≤ mfun ab' b x := by
        show _ ≤ ∑ k : TI,
          (|cs ab' b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab' k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0
        exact Finset.single_le_sum (s := Finset.univ)
          (f := fun k : TI =>
            (|cs ab' b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab' k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0)
          (fun i _ => mul_nonneg (div_nonneg (abs_nonneg _) (le_of_lt (hmesh_pos i.1)))
            (le_max_right _ _))
          (Finset.mem_univ r)
      rw [← hAeq]
      exact le_trans key hle
    have hcand_zero : ∀ (ab' : TB) (b : Fin Kp) (r : TI),
        (ab r : ℕ) + 2 ≤ (ab' r : ℕ) → qfun ab' b x - mfun ab' b x ≤ 0 := by
      intro ab' b r hr
      have h1 : qfun ab' b x ≤ |cs ab' b| := hq_le ab' b x
      have h2 : |cs ab' b| ≤ mfun ab' b x := hmf_kill ab' b r hr
      linarith
    let stepList : ℕ → List (ℕ × Option (Fin Kp)) := fun i =>
      (i, none) :: (List.finRange Kp).map (fun b => (i, some b))
    let blk : St × St → ℕ → St × St := fun st m => (stepList m).foldl oneStep st
    let G : ℕ → St × St := fun m => (List.range m).foldl blk init
    have honeStep_none : ∀ (m : ℕ) (st : St × St),
        oneStep st (m, none) = (reset st.1 (dec m), reset st.2 (dec m)) := fun m st => rfl
    have hblk_unfold : ∀ (m : ℕ) (st : St × St),
        blk st m = (List.finRange Kp).foldl (fun st b => oneStep st (m, some b))
          (reset st.1 (dec m), reset st.2 (dec m)) := by
      intro m st
      simp only [blk, stepList, List.foldl_cons, List.foldl_map, honeStep_none]
    have foldl_flatMap : ∀ (l : List ℕ) (a : St × St),
        (l.flatMap stepList).foldl oneStep a = l.foldl blk a := by
      intro l
      induction l with
      | nil => intro a; rfl
      | cons i l ih =>
        intro a
        simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, blk]
        exact ih _
    have hG_succ : ∀ m : ℕ, G (m+1) = blk (G m) m := by
      intro m
      show (List.range (m+1)).foldl blk init = blk ((List.range m).foldl blk init) m
      rw [List.range_succ, List.foldl_append]
      rfl
    have hPterm : Pterm = (G Nblk).1 := by
      show (((List.range Nblk).flatMap stepList).foldl oneStep init).1
        = ((List.range Nblk).foldl blk init).1
      exact congrArg Prod.fst (foldl_flatMap (List.range Nblk) init)
    have hNterm : Nterm = (G Nblk).2 := by
      show (((List.range Nblk).flatMap stepList).foldl oneStep init).2
        = ((List.range Nblk).foldl blk init).2
      exact congrArg Prod.snd (foldl_flatMap (List.range Nblk) init)
    have hcardT : Fintype.card TB = Nblk := by
      show Fintype.card ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)) = ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
      rw [Fintype.card_pi]
      exact Finset.prod_congr rfl (fun k _ => Fintype.card_fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1))
    have hmono : ∀ i j : ℕ, i < Nblk → j < Nblk → i < j →
        ∃ r : TI, (dec i r : ℕ) < (dec j r : ℕ) :=
      native_cross_statopia_math_node_1318490083_25ca0857 d hd ℓ
    have hinj : ∀ i j : ℕ, i < Nblk → j < Nblk → dec i = dec j → i = j := by
      intro i j hi hj heq
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · obtain ⟨r, hr⟩ := hmono i j hi hj hlt
        rw [heq] at hr
        exact absurd hr (lt_irrefl _)
      · obtain ⟨r, hr⟩ := hmono j i hj hi hlt
        rw [heq] at hr
        exact absurd hr (lt_irrefl _)
    have hsurj : ∀ ab : TB, ∃ i : Fin Nblk, dec i.1 = ab := by
      intro ab
      have hbij : Function.Bijective (fun i : Fin Nblk => dec i.1) := by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨?_, ?_⟩
        · intro i j hij
          exact Fin.ext (hinj i.1 j.1 i.2 j.2 hij)
        · show Fintype.card (Fin Nblk) = Fintype.card TB
          rw [Fintype.card_fin, hcardT]
      exact hbij.2 ab
    let idx : TB → ℕ := fun ab => (Classical.choose (hsurj ab)).1
    have hidx_lt : ∀ ab : TB, idx ab < Nblk := fun ab => (Classical.choose (hsurj ab)).2
    have hidx_dec : ∀ ab : TB, dec (idx ab) = ab := fun ab => Classical.choose_spec (hsurj ab)
    have hidx_unique : ∀ (ab : TB) (j : ℕ), j < Nblk → dec j = ab → j = idx ab := by
      intro ab j hj hdec
      exact hinj j (idx ab) hj (hidx_lt ab) (by rw [hdec, hidx_dec])
    have hlater : ∀ (ab ab' : TB) (m : ℕ), m < Nblk → idx ab < m → chi ab = chi ab' →
        dec m = ab' → ∃ r : TI, (ab r : ℕ) + 2 ≤ (ab' r : ℕ) := by
      intro ab ab' m hm hlt hchi hdec
      obtain ⟨r, hr⟩ := hmono (idx ab) m (hidx_lt ab) hm hlt
      rw [hidx_dec ab, hdec] at hr
      refine ⟨r, ?_⟩
      have hpar : (ab r : ℕ) % 2 = (ab' r : ℕ) % 2 := by
        have h2 := congrArg (fun (e : Eta) => (e r : ℕ)) hchi
        simpa [chi] using h2
      omega
    have htentG := fun (a : Fin Kp) =>
      native_cross_statopia_math_node_4105825865_994503f7 d (by omega) ℓ i0 a
    have hcoord : ∀ (a : Fin Kp), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ i0 a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero = ((a : ℝ) + 1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 :=
      fun a => rfl
    have htent_id : ∀ (a : Fin Kp) (y : ℝ),
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 a y = max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2 - |y - ((a : ℝ) + 1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0|) := by
      intro a y
      rw [(htentG a).2.1 y, hcoord a]
    have htent_nonneg : ∀ (a : Fin Kp) (y : ℝ), 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 a y :=
      fun a => (htentG a).2.2.2.2.2.1
    have htent_le : ∀ (a : Fin Kp) (y : ℝ), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 a y ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2 := by
      intro a y
      rw [htent_id a y]
      exact max_le (by linarith [hmesh_pos i0])
        (by linarith [abs_nonneg (y - ((a : ℝ) + 1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0)])
    have htent_unique : ∀ (y : ℝ) (b b' : Fin Kp),
        0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b y → 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b' y → b = b' := by
      intro y b b' hb hb'
      exact (htentG ⟨0, hKpos i0⟩).2.2.2.2.2.2.2.2.2.1 y b b' hb hb'
    have hh2 : (0 : ℝ) < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 := hmesh_pos i0
    have hcoef : (2 * A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2) = A := by
      calc (2 * A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2)
          = (2 * A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2 := (mul_div_assoc _ _ _).symm
        _ = (2 * A) / 2 := by rw [div_mul_cancel₀ _ (ne_of_gt hh2)]
        _ = A := by ring
    have hcoef0 : (0 : ℝ) ≤ 2 * A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 := div_nonneg (by linarith) (le_of_lt hh2)
    have hsum_le_A : ∀ (lam : Fin Kp → ℝ), (∀ b, 0 ≤ lam b) →
        (∀ b, lam b ≤ 2 * A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) → ∀ y : ℝ,
        (∑ b : Fin Kp, lam b * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b y) ≤ A := by
      intro lam hlam0 hlamA y
      by_cases hex : ∃ b : Fin Kp, 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b y
      · obtain ⟨b₀, hb₀⟩ := hex
        have hsingle : ∀ b ∈ (Finset.univ : Finset (Fin Kp)), b ≠ b₀ →
            lam b * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b y = 0 := by
          intro b _ hb
          have hle0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b y ≤ 0 := by
            by_contra hpos
            exact hb (htent_unique y b b₀ (lt_of_not_ge hpos) hb₀)
          rw [le_antisymm hle0 (htent_nonneg b y), mul_zero]
        rw [Finset.sum_eq_single (f := fun b : Fin Kp => lam b * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b y) (a := b₀)
          hsingle (fun h => absurd (Finset.mem_univ b₀) h)]
        calc lam b₀ * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b₀ y
            ≤ (2 * A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2) :=
              mul_le_mul (hlamA b₀) (htent_le b₀ y) (htent_nonneg b₀ y) hcoef0
          _ = A := hcoef
      · push_neg at hex
        have hzero : ∀ b : Fin Kp, lam b * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b y = 0 := by
          intro b
          rw [le_antisymm (hex b) (htent_nonneg b y), mul_zero]
        rw [Finset.sum_eq_zero (f := fun b : Fin Kp => lam b * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b y)
          (fun b _ => hzero b)]
        linarith
    have hlam_le : ∀ (ab' : TB) (b : Fin Kp),
        max (2 * cs ab' b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) 0 ≤ 2 * A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 := by
      intro ab' b
      refine max_le ?_ hcoef0
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hh2)
      linarith [hc (cell b ab'), le_abs_self (cs ab' b)]
    have hlamN_le : ∀ (ab' : TB) (b : Fin Kp),
        max (-(2 * cs ab' b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0)) 0 ≤ 2 * A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 := by
      intro ab' b
      refine max_le ?_ hcoef0
      have h3 : -(2 * cs ab' b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) = 2 * (-(cs ab' b)) / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 := by ring
      rw [h3]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hh2)
      linarith [hc (cell b ab'), neg_abs_le (cs ab' b)]
    have hPprof_le : ∀ (ab' : TB) (y : ℝ), Pprof ab' y ≤ A := by
      intro ab' y
      exact hsum_le_A (fun b => max (2 * cs ab' b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) 0)
        (fun b => le_max_right _ _) (hlam_le ab') y
    have hNprof_le : ∀ (ab' : TB) (y : ℝ), Nprof ab' y ≤ A := by
      intro ab' y
      exact hsum_le_A (fun b => max (-(2 * cs ab' b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0)) 0)
        (fun b => le_max_right _ _) (hlamN_le ab') y
    have hfold_up : ∀ (G : Fin Kp → ℝ) (l : List (Fin Kp)) (a v : ℝ), a ≤ v →
        (∀ b ∈ l, G b ≤ v) → l.foldl (fun a b => max a (G b)) a ≤ v := by
      intro G l
      induction l with
      | nil => intro a v hav _; exact hav
      | cons b l ih =>
        intro a v hav hb
        rw [List.foldl_cons]
        exact ih (max a (G b)) v (max_le hav (hb b (by simp))) (fun x hx => hb x (by simp [hx]))
    have hfold_low : ∀ (G : Fin Kp → ℝ) (l : List (Fin Kp)) (a : ℝ),
        a ≤ l.foldl (fun a b => max a (G b)) a := by
      intro G l
      induction l with
      | nil => intro a; exact le_refl a
      | cons b l ih =>
        intro a
        rw [List.foldl_cons]
        exact le_trans (le_max_left _ _) (ih (max a (G b)))
    have hfold_mem : ∀ (G : Fin Kp → ℝ) (l : List (Fin Kp)) (a v : ℝ),
        (∃ b ∈ l, v ≤ G b) → v ≤ l.foldl (fun a b => max a (G b)) a := by
      intro G l
      induction l with
      | nil => intro a v h; obtain ⟨b, hb, _⟩ := h; simp at hb
      | cons c l ih =>
        intro a v h
        obtain ⟨b, hb, hvb⟩ := h
        rw [List.foldl_cons]
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact le_trans hvb (le_trans (le_max_right _ _) (hfold_low G l (max a (G b))))
        · exact ih (max a (G c)) v ⟨b, hb', hvb⟩
    have hinsP_step : ∀ (P : St) (b : Fin Kp), 0 ≤ P x (chi ab) →
        insP P ab b x (chi ab) = max (P x (chi ab))
          (max (2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b (x i0)) := by
      intro P b hP
      by_cases hcs : 0 ≤ cs ab b
      · have hcs2 : (0 : ℝ) ≤ 2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 := div_nonneg (by linarith) (le_of_lt hh2)
        have hq : qfun ab b x = (2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b (x i0) := by
          simp only [qfun]
          rw [abs_of_nonneg hcs, ← htent_id b (x i0)]
        have hcand : qfun ab b x - mfun ab b x
            = (2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b (x i0) := by
          rw [hq, hmf_here b, sub_zero]
        have hone : insP P ab b x (chi ab)
            = max (P x (chi ab)) (qfun ab b x - mfun ab b x) := by
          simp only [insP]
          rw [if_pos hcs]
          simp
        rw [hone, hcand, max_eq_left hcs2]
      · have hone : insP P ab b x (chi ab) = P x (chi ab) := by
          simp only [insP]
          rw [if_neg hcs]
          simp
  
        rw [hone]
        have hneg : 2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 ≤ 0 := by
          refine div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hh2)
        have hz : max (2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) 0 = 0 := max_eq_right hneg
        rw [hz, zero_mul, max_eq_left hP]
    have hfold_state_P : ∀ (l : List (Fin Kp)) (P : St) (Q : ℝ), 0 ≤ Q → P x (chi ab) = Q →
        ((l.foldl (fun P b => insP P ab b) P) x (chi ab))
          = l.foldl
              (fun a b => max a (max (2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b (x i0))) Q := by
      intro l
      induction l with
      | nil => intro P Q _ hPQ; exact hPQ
      | cons b l ih =>
        intro P Q hQ hPQ
        rw [List.foldl_cons, List.foldl_cons]
        have hQ0 : 0 ≤ P x (chi ab) := by rw [hPQ]; exact hQ
        have hstep : (insP P ab b) x (chi ab)
            = max (P x (chi ab))
                (max (2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b (x i0)) :=
          hinsP_step P b hQ0
        rw [ih (insP P ab b)
          (max (P x (chi ab)) (max (2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b (x i0)))
          (le_trans hQ0 (le_max_left _ _)) hstep, ← hPQ]
    have hfold_fst : ∀ (m : ℕ) (l : List (Fin Kp)) (s : St × St),
        (l.foldl (fun st b => oneStep st (m, some b)) s).1
          = l.foldl (fun P b => insP P (dec m) b) s.1 := by
      intro m l
      induction l with
      | nil => intro s; rfl
      | cons b l ih =>
        intro s
        rw [List.foldl_cons, List.foldl_cons]
        exact ih _
    have hfold_snd : ∀ (m : ℕ) (l : List (Fin Kp)) (s : St × St),
        (l.foldl (fun st b => oneStep st (m, some b)) s).2
          = l.foldl (fun N b => insN N (dec m) b) s.2 := by
      intro m l
      induction l with
      | nil => intro s; rfl
      | cons b l ih =>
        intro s
        rw [List.foldl_cons, List.foldl_cons]
        exact ih _
    have hfold_eq_sum : ∀ (G : Fin Kp → ℝ), (∀ b, 0 ≤ G b) →
        (∀ b b' : Fin Kp, 0 < G b → 0 < G b' → b = b') →
        (List.finRange Kp).foldl (fun a b => max a (G b)) 0 = ∑ b : Fin Kp, G b := by
      intro G hG0 huniq
      by_cases hex : ∃ b : Fin Kp, 0 < G b
      · obtain ⟨b₀, hb₀⟩ := hex
        have hother : ∀ b : Fin Kp, b ≠ b₀ → G b = 0 := by
          intro b hb
          by_contra hne
          have hpos : 0 < G b := lt_of_le_of_ne (hG0 b) (Ne.symm hne)
          exact hb (huniq b b₀ hpos hb₀)
        have hS : (∑ b : Fin Kp, G b) = G b₀ :=
          Finset.sum_eq_single (f := G) (a := b₀) (fun b _ hb => hother b hb)
            (fun h => absurd (Finset.mem_univ b₀) h)
        rw [hS]
        refine le_antisymm ?_ ?_
        · refine hfold_up G (List.finRange Kp) 0 (G b₀) (hG0 b₀) ?_
          intro b _
          rcases eq_or_ne b b₀ with rfl | hb
          · exact le_refl _
          · rw [hother b hb]; exact hG0 b₀
        · refine hfold_mem G (List.finRange Kp) 0 (G b₀) ⟨b₀, ?_, le_refl _⟩
          simp
      · push_neg at hex
        have hzero : ∀ b : Fin Kp, G b = 0 := fun b => le_antisymm (hex b) (hG0 b)
        have hS : (∑ b : Fin Kp, G b) = 0 := Finset.sum_eq_zero (f := G) (fun b _ => hzero b)
        rw [hS]
        refine le_antisymm ?_ ?_
        · refine hfold_up G (List.finRange Kp) 0 0 (le_refl 0) ?_
          intro b _; rw [hzero b]
        · exact hfold_low G (List.finRange Kp) 0
    have hreset_self : ∀ (P : St) (Q : TB), reset P Q x (chi Q) = min (P x (chi Q)) (Rfun Q x) := by
      intro P Q
      dsimp only [reset]
      exact if_pos rfl
    have hblk_self_P : ∀ (st : St × St), 0 ≤ st.1 x (chi ab) →
        (blk st (idx ab)).1 x (chi ab) = Pprof ab (x i0) := by
      intro st hst
      have h1 : (blk st (idx ab)).1
          = (List.finRange Kp).foldl (fun P b => insP P (dec (idx ab)) b)
              (reset st.1 (dec (idx ab))) := by
        rw [hblk_unfold]
        exact hfold_fst (idx ab) (List.finRange Kp)
          (reset st.1 (dec (idx ab)), reset st.2 (dec (idx ab)))
      rw [h1, hidx_dec]
      have h2 : (reset st.1 ab) x (chi ab) = 0 := by
        rw [hreset_self, hR_here]
        exact min_eq_right hst
      have h3 := hfold_state_P (List.finRange Kp) (reset st.1 ab) 0 (le_refl 0) h2
      rw [h3]
      refine hfold_eq_sum (fun b => max (2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b (x i0)) ?_ ?_
      · intro b
        exact mul_nonneg (le_max_right _ _) (htent_nonneg b (x i0))
      · intro b b' hb hb'
        change 0 < max (2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b (x i0) at hb
        change 0 < max (2 * cs ab b' / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b' (x i0) at hb'
        refine htent_unique (x i0) b b' ?_ ?_
        · by_contra hle
          have hz : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b (x i0) = 0 :=
            le_antisymm (le_of_not_gt hle) (htent_nonneg b (x i0))
          rw [hz, mul_zero] at hb
          exact absurd hb (lt_irrefl 0)
        · by_contra hle
          have hz : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b' (x i0) = 0 :=
            le_antisymm (le_of_not_gt hle) (htent_nonneg b' (x i0))
          rw [hz, mul_zero] at hb'
          exact absurd hb' (lt_irrefl 0)
    have hinsN_step : ∀ (P : St) (b : Fin Kp), 0 ≤ P x (chi ab) →
        insN P ab b x (chi ab) = max (P x (chi ab))
          (max (-(2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0)) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b (x i0)) := by
      intro P b hP
      by_cases hcs : cs ab b < 0
      · have hcs2 : (0 : ℝ) ≤ -(2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) := by
          have h3 : -(2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) = 2 * (-(cs ab b)) / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 := by ring
          rw [h3]
          exact div_nonneg (by linarith) (le_of_lt hh2)
        have hq : qfun ab b x = (-(2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0)) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b (x i0) := by
          simp only [qfun]
          rw [abs_of_neg hcs]
          rw [show 2 * -cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 = -(2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) by ring]
          rw [← htent_id b (x i0)]
        have hcand : qfun ab b x - mfun ab b x
            = (-(2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0)) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b (x i0) := by
          rw [hq, hmf_here b, sub_zero]
        have hone : insN P ab b x (chi ab)
            = max (P x (chi ab)) (qfun ab b x - mfun ab b x) := by
          simp only [insN]
          rw [if_pos hcs]
          simp
        rw [hone, hcand, max_eq_left hcs2]
      · have hone : insN P ab b x (chi ab) = P x (chi ab) := by
          simp only [insN]
          rw [if_neg hcs]
          simp
        rw [hone]
        have hneg : -(2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ≤ 0 := by
          have h3 : -(2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) = 2 * (-(cs ab b)) / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 := by ring
          rw [h3]
          refine div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hh2)
        have hz : max (-(2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0)) 0 = 0 := max_eq_right hneg
        rw [hz, zero_mul, max_eq_left hP]
    have hfold_state_N : ∀ (l : List (Fin Kp)) (P : St) (Q : ℝ), 0 ≤ Q → P x (chi ab) = Q →
        ((l.foldl (fun P b => insN P ab b) P) x (chi ab))
          = l.foldl
              (fun a b => max a (max (-(2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0)) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b (x i0))) Q := by
      intro l
      induction l with
      | nil => intro P Q _ hPQ; exact hPQ
      | cons b l ih =>
        intro P Q hQ hPQ
        rw [List.foldl_cons, List.foldl_cons]
        have hQ0 : 0 ≤ P x (chi ab) := by rw [hPQ]; exact hQ
        have hstep : (insN P ab b) x (chi ab)
            = max (P x (chi ab))
                (max (-(2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0)) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b (x i0)) :=
          hinsN_step P b hQ0
        rw [ih (insN P ab b)
          (max (P x (chi ab)) (max (-(2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0)) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b (x i0)))
          (le_trans hQ0 (le_max_left _ _)) hstep, ← hPQ]
    have hblk_self_N : ∀ (st : St × St), 0 ≤ st.2 x (chi ab) →
        (blk st (idx ab)).2 x (chi ab) = Nprof ab (x i0) := by
      intro st hst
      have h1 : (blk st (idx ab)).2
          = (List.finRange Kp).foldl (fun N b => insN N (dec (idx ab)) b)
              (reset st.2 (dec (idx ab))) := by
        rw [hblk_unfold]
        exact hfold_snd (idx ab) (List.finRange Kp)
          (reset st.1 (dec (idx ab)), reset st.2 (dec (idx ab)))
      rw [h1, hidx_dec]
      have h2 : (reset st.2 ab) x (chi ab) = 0 := by
        rw [hreset_self, hR_here]
        exact min_eq_right hst
      have h3 := hfold_state_N (List.finRange Kp) (reset st.2 ab) 0 (le_refl 0) h2
      rw [h3]
      refine hfold_eq_sum (fun b => max (-(2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0)) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b (x i0)) ?_ ?_
      · intro b
        exact mul_nonneg (le_max_right _ _) (htent_nonneg b (x i0))
      · intro b b' hb hb'
        change 0 < max (-(2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0)) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b (x i0) at hb
        change 0 < max (-(2 * cs ab b' / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0)) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b' (x i0) at hb'
        refine htent_unique (x i0) b b' ?_ ?_
        · by_contra hle
          have hz : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b (x i0) = 0 :=
            le_antisymm (le_of_not_gt hle) (htent_nonneg b (x i0))
          rw [hz, mul_zero] at hb
          exact absurd hb (lt_irrefl 0)
        · by_contra hle
          have hz : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b' (x i0) = 0 :=
            le_antisymm (le_of_not_gt hle) (htent_nonneg b' (x i0))
          rw [hz, mul_zero] at hb'
          exact absurd hb' (lt_irrefl 0)
    have hprofP_nonneg : ∀ (ab' : TB) (y : ℝ), 0 ≤ Pprof ab' y := by
      intro ab' y
      show 0 ≤ ∑ b : Fin Kp, max (2 * cs ab' b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b y
      exact Finset.sum_nonneg (fun b _ => mul_nonneg (le_max_right _ _) (htent_nonneg b y))
    have hprofN_nonneg : ∀ (ab' : TB) (y : ℝ), 0 ≤ Nprof ab' y := by
      intro ab' y
      show 0 ≤ ∑ b : Fin Kp, max (-(2 * cs ab' b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0)) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b y
      exact Finset.sum_nonneg (fun b _ => mul_nonneg (le_max_right _ _) (htent_nonneg b y))
    have hreset_bnd : ∀ (P : St) (Q : TB), 0 ≤ P x (chi ab) → P x (chi ab) ≤ A →
        0 ≤ reset P Q x (chi ab) ∧ reset P Q x (chi ab) ≤ A := by
      intro P Q h0 h1
      by_cases hq : chi ab = chi Q
      · have hv : reset P Q x (chi ab) = min (P x (chi ab)) (Rfun Q x) := by
          dsimp only [reset]
          exact if_pos hq
        rw [hv]
        exact ⟨le_min h0 (hR_nonneg Q x), le_trans (min_le_left _ _) h1⟩
      · have hv : reset P Q x (chi ab) = P x (chi ab) := by
          dsimp only [reset]
          exact if_neg hq
        rw [hv]
        exact ⟨h0, h1⟩
    have hinsP_bnd : ∀ (P : St) (Q : TB) (b : Fin Kp), 0 ≤ P x (chi ab) → P x (chi ab) ≤ A →
        0 ≤ insP P Q b x (chi ab) ∧ insP P Q b x (chi ab) ≤ A := by
      intro P Q b h0 h1
      by_cases hq : chi ab = chi Q
      · by_cases hc : 0 ≤ cs Q b
        · have hv : insP P Q b x (chi ab) = max (P x (chi ab)) (qfun Q b x - mfun Q b x) := by
            simp only [insP]
            rw [if_pos hq, if_pos hc]
          rw [hv]
          exact ⟨le_trans h0 (le_max_left _ _), max_le h1 (hcand_le Q b x)⟩
        · have hv : insP P Q b x (chi ab) = P x (chi ab) := by
            simp only [insP]
            rw [if_pos hq, if_neg hc]
          rw [hv]
          exact ⟨h0, h1⟩
      · have hv : insP P Q b x (chi ab) = P x (chi ab) := by
          simp only [insP]
          rw [if_neg hq]
        rw [hv]
        exact ⟨h0, h1⟩
    have hinsN_bnd : ∀ (P : St) (Q : TB) (b : Fin Kp), 0 ≤ P x (chi ab) → P x (chi ab) ≤ A →
        0 ≤ insN P Q b x (chi ab) ∧ insN P Q b x (chi ab) ≤ A := by
      intro P Q b h0 h1
      by_cases hq : chi ab = chi Q
      · by_cases hc : cs Q b < 0
        · have hv : insN P Q b x (chi ab) = max (P x (chi ab)) (qfun Q b x - mfun Q b x) := by
            simp only [insN]
            rw [if_pos hq, if_pos hc]
          rw [hv]
          exact ⟨le_trans h0 (le_max_left _ _), max_le h1 (hcand_le Q b x)⟩
        · have hv : insN P Q b x (chi ab) = P x (chi ab) := by
            simp only [insN]
            rw [if_pos hq, if_neg hc]
          rw [hv]
          exact ⟨h0, h1⟩
      · have hv : insN P Q b x (chi ab) = P x (chi ab) := by
          simp only [insN]
          rw [if_neg hq]
        rw [hv]
        exact ⟨h0, h1⟩
    have hfoldP_bnd : ∀ (m : ℕ) (l : List (Fin Kp)) (P : St),
        0 ≤ P x (chi ab) → P x (chi ab) ≤ A →
        0 ≤ (l.foldl (fun P b => insP P (dec m) b) P) x (chi ab) ∧
          (l.foldl (fun P b => insP P (dec m) b) P) x (chi ab) ≤ A := by
      intro m l
      induction l with
      | nil => intro P h0 h1; exact ⟨h0, h1⟩
      | cons b l ih =>
        intro P h0 h1
        rw [List.foldl_cons]
        exact ih (insP P (dec m) b) (hinsP_bnd P (dec m) b h0 h1).1
          (hinsP_bnd P (dec m) b h0 h1).2
    have hfoldN_bnd : ∀ (m : ℕ) (l : List (Fin Kp)) (P : St),
        0 ≤ P x (chi ab) → P x (chi ab) ≤ A →
        0 ≤ (l.foldl (fun P b => insN P (dec m) b) P) x (chi ab) ∧
          (l.foldl (fun P b => insN P (dec m) b) P) x (chi ab) ≤ A := by
      intro m l
      induction l with
      | nil => intro P h0 h1; exact ⟨h0, h1⟩
      | cons b l ih =>
        intro P h0 h1
        rw [List.foldl_cons]
        exact ih (insN P (dec m) b) (hinsN_bnd P (dec m) b h0 h1).1
          (hinsN_bnd P (dec m) b h0 h1).2
    have hblk_bnd : ∀ (m : ℕ) (st : St × St), 0 ≤ st.1 x (chi ab) → st.1 x (chi ab) ≤ A →
        0 ≤ st.2 x (chi ab) → st.2 x (chi ab) ≤ A →
        0 ≤ (blk st m).1 x (chi ab) ∧ (blk st m).1 x (chi ab) ≤ A ∧
          0 ≤ (blk st m).2 x (chi ab) ∧ (blk st m).2 x (chi ab) ≤ A := by
      intro m st h0 h1 h2 h3
      have hp : (blk st m).1 x (chi ab)
          = ((List.finRange Kp).foldl (fun P b => insP P (dec m) b) (reset st.1 (dec m)))
              x (chi ab) := by
        rw [hblk_unfold]
        exact congrArg (fun P : St => P x (chi ab))
          (hfold_fst m (List.finRange Kp) (reset st.1 (dec m), reset st.2 (dec m)))
      have hn : (blk st m).2 x (chi ab)
          = ((List.finRange Kp).foldl (fun P b => insN P (dec m) b) (reset st.2 (dec m)))
              x (chi ab) := by
        rw [hblk_unfold]
        exact congrArg (fun P : St => P x (chi ab))
          (hfold_snd m (List.finRange Kp) (reset st.1 (dec m), reset st.2 (dec m)))
      have hr1 := hreset_bnd st.1 (dec m) h0 h1
      have hr2 := hreset_bnd st.2 (dec m) h2 h3
      have hp0 := hfoldP_bnd m (List.finRange Kp) (reset st.1 (dec m)) hr1.1 hr1.2
      have hn0 := hfoldN_bnd m (List.finRange Kp) (reset st.2 (dec m)) hr2.1 hr2.2
      rw [hp, hn]
      exact ⟨hp0.1, hp0.2, hn0.1, hn0.2⟩
    have hreset_other : ∀ (P : St) (Q : TB), chi ab ≠ chi Q → reset P Q x (chi ab) = P x (chi ab) := by
      intro P Q hq
      dsimp only [reset]
      exact if_neg hq
    have hinsP_other : ∀ (P : St) (Q : TB) (b : Fin Kp), chi ab ≠ chi Q →
        insP P Q b x (chi ab) = P x (chi ab) := by
      intro P Q b hq
      simp only [insP]
      rw [if_neg hq]
    have hinsN_other : ∀ (P : St) (Q : TB) (b : Fin Kp), chi ab ≠ chi Q →
        insN P Q b x (chi ab) = P x (chi ab) := by
      intro P Q b hq
      simp only [insN]
      rw [if_neg hq]
    have hfold_other_P : ∀ (m : ℕ) (l : List (Fin Kp)) (P : St), chi ab ≠ chi (dec m) →
        ((l.foldl (fun P b => insP P (dec m) b) P) x (chi ab)) = P x (chi ab) := by
      intro m l
      induction l with
      | nil => intro P _; rfl
      | cons b l ih =>
        intro P hq
        rw [List.foldl_cons, ih (insP P (dec m) b) hq, hinsP_other P (dec m) b hq]
    have hfold_other_N : ∀ (m : ℕ) (l : List (Fin Kp)) (P : St), chi ab ≠ chi (dec m) →
        ((l.foldl (fun P b => insN P (dec m) b) P) x (chi ab)) = P x (chi ab) := by
      intro m l
      induction l with
      | nil => intro P _; rfl
      | cons b l ih =>
        intro P hq
        rw [List.foldl_cons, ih (insN P (dec m) b) hq, hinsN_other P (dec m) b hq]
    have hblk_other_P : ∀ (m : ℕ) (st : St × St), chi ab ≠ chi (dec m) →
        (blk st m).1 x (chi ab) = st.1 x (chi ab) := by
      intro m st hq
      have hp : (blk st m).1 x (chi ab)
          = ((List.finRange Kp).foldl (fun P b => insP P (dec m) b) (reset st.1 (dec m)))
              x (chi ab) := by
        rw [hblk_unfold]
        exact congrArg (fun P : St => P x (chi ab))
          (hfold_fst m (List.finRange Kp) (reset st.1 (dec m), reset st.2 (dec m)))
      rw [hp, hfold_other_P m (List.finRange Kp) (reset st.1 (dec m)) hq,
        hreset_other st.1 (dec m) hq]
    have hblk_other_N : ∀ (m : ℕ) (st : St × St), chi ab ≠ chi (dec m) →
        (blk st m).2 x (chi ab) = st.2 x (chi ab) := by
      intro m st hq
      have hp : (blk st m).2 x (chi ab)
          = ((List.finRange Kp).foldl (fun P b => insN P (dec m) b) (reset st.2 (dec m)))
              x (chi ab) := by
        rw [hblk_unfold]
        exact congrArg (fun P : St => P x (chi ab))
          (hfold_snd m (List.finRange Kp) (reset st.1 (dec m), reset st.2 (dec m)))
      rw [hp, hfold_other_N m (List.finRange Kp) (reset st.2 (dec m)) hq,
        hreset_other st.2 (dec m) hq]
    have hreset_id : ∀ (P : St) (Q : TB), chi ab = chi Q → P x (chi ab) ≤ A → A ≤ Rfun Q x →
        reset P Q x (chi ab) = P x (chi ab) := by
      intro P Q hq h1 h2
      have hv : reset P Q x (chi ab) = min (P x (chi ab)) (Rfun Q x) := by
        dsimp only [reset]
        exact if_pos hq
      rw [hv]
      exact min_eq_left (le_trans h1 h2)
    have hinsP_id : ∀ (P : St) (Q : TB) (b : Fin Kp), chi ab = chi Q → 0 ≤ P x (chi ab) →
        qfun Q b x - mfun Q b x ≤ 0 → insP P Q b x (chi ab) = P x (chi ab) := by
      intro P Q b hq h0 hc
      by_cases hcs : 0 ≤ cs Q b
      · have hv : insP P Q b x (chi ab) = max (P x (chi ab)) (qfun Q b x - mfun Q b x) := by
          simp only [insP]
          rw [if_pos hq, if_pos hcs]
        rw [hv]
        exact max_eq_left (le_trans hc h0)
      · exact (show insP P Q b x (chi ab) = P x (chi ab) from by
          simp only [insP]
          rw [if_pos hq, if_neg hcs])
    have hinsN_id : ∀ (P : St) (Q : TB) (b : Fin Kp), chi ab = chi Q → 0 ≤ P x (chi ab) →
        qfun Q b x - mfun Q b x ≤ 0 → insN P Q b x (chi ab) = P x (chi ab) := by
      intro P Q b hq h0 hc
      by_cases hcs : cs Q b < 0
      · have hv : insN P Q b x (chi ab) = max (P x (chi ab)) (qfun Q b x - mfun Q b x) := by
          simp only [insN]
          rw [if_pos hq, if_pos hcs]
        rw [hv]
        exact max_eq_left (le_trans hc h0)
      · exact (show insN P Q b x (chi ab) = P x (chi ab) from by
          simp only [insN]
          rw [if_pos hq, if_neg hcs])
    have hfold_id_P : ∀ (m : ℕ) (l : List (Fin Kp)) (P : St), chi ab = chi (dec m) →
        0 ≤ P x (chi ab) → (∀ b : Fin Kp, qfun (dec m) b x - mfun (dec m) b x ≤ 0) →
        ((l.foldl (fun P b => insP P (dec m) b) P) x (chi ab)) = P x (chi ab) := by
      intro m l
      induction l with
      | nil => intro P _ _ _; rfl
      | cons b l ih =>
        intro P hq h0 hc
        rw [List.foldl_cons]
        have hstp := hinsP_id P (dec m) b hq h0 (hc b)
        rw [ih (insP P (dec m) b) hq (by rw [hstp]; exact h0) hc]
        exact hstp
    have hfold_id_N : ∀ (m : ℕ) (l : List (Fin Kp)) (P : St), chi ab = chi (dec m) →
        0 ≤ P x (chi ab) → (∀ b : Fin Kp, qfun (dec m) b x - mfun (dec m) b x ≤ 0) →
        ((l.foldl (fun P b => insN P (dec m) b) P) x (chi ab)) = P x (chi ab) := by
      intro m l
      induction l with
      | nil => intro P _ _ _; rfl
      | cons b l ih =>
        intro P hq h0 hc
        rw [List.foldl_cons]
        have hstp := hinsN_id P (dec m) b hq h0 (hc b)
        rw [ih (insN P (dec m) b) hq (by rw [hstp]; exact h0) hc]
        exact hstp
    have hblk_id_P : ∀ (m : ℕ) (st : St × St), m < Nblk → chi ab = chi (dec m) → idx ab < m →
        0 ≤ st.1 x (chi ab) → st.1 x (chi ab) ≤ A →
        (blk st m).1 x (chi ab) = st.1 x (chi ab) := by
      intro m st hm hq hidx h0 h1
      obtain ⟨r, hr⟩ := hlater ab (dec m) m hm hidx hq rfl
      have hR := hR_kill (dec m) r hr
      have hcz : ∀ b : Fin Kp, qfun (dec m) b x - mfun (dec m) b x ≤ 0 :=
        fun b => hcand_zero (dec m) b r hr
      have hr0 := hreset_bnd st.1 (dec m) h0 h1
      have hp : (blk st m).1 x (chi ab)
          = ((List.finRange Kp).foldl (fun P b => insP P (dec m) b) (reset st.1 (dec m)))
              x (chi ab) := by
        rw [hblk_unfold]
        exact congrArg (fun P : St => P x (chi ab))
          (hfold_fst m (List.finRange Kp) (reset st.1 (dec m), reset st.2 (dec m)))
      rw [hp, hfold_id_P m (List.finRange Kp) (reset st.1 (dec m)) hq hr0.1 hcz,
        hreset_id st.1 (dec m) hq h1 hR]
    have hblk_id_N : ∀ (m : ℕ) (st : St × St), m < Nblk → chi ab = chi (dec m) → idx ab < m →
        0 ≤ st.2 x (chi ab) → st.2 x (chi ab) ≤ A →
        (blk st m).2 x (chi ab) = st.2 x (chi ab) := by
      intro m st hm hq hidx h0 h1
      obtain ⟨r, hr⟩ := hlater ab (dec m) m hm hidx hq rfl
      have hR := hR_kill (dec m) r hr
      have hcz : ∀ b : Fin Kp, qfun (dec m) b x - mfun (dec m) b x ≤ 0 :=
        fun b => hcand_zero (dec m) b r hr
      have hr0 := hreset_bnd st.2 (dec m) h0 h1
      have hp : (blk st m).2 x (chi ab)
          = ((List.finRange Kp).foldl (fun P b => insN P (dec m) b) (reset st.2 (dec m)))
              x (chi ab) := by
        rw [hblk_unfold]
        exact congrArg (fun P : St => P x (chi ab))
          (hfold_snd m (List.finRange Kp) (reset st.1 (dec m), reset st.2 (dec m)))
      rw [hp, hfold_id_N m (List.finRange Kp) (reset st.2 (dec m)) hq hr0.1 hcz,
        hreset_id st.2 (dec m) hq h1 hR]
    have hmain : ∀ m : ℕ, m ≤ Nblk →
        0 ≤ (G m).1 x (chi ab) ∧ (G m).1 x (chi ab) ≤ A ∧
          0 ≤ (G m).2 x (chi ab) ∧ (G m).2 x (chi ab) ≤ A ∧
          (idx ab < m → (G m).1 x (chi ab) = Pprof ab (x i0)) ∧
          (idx ab < m → (G m).2 x (chi ab) = Nprof ab (x i0)) := by
      intro m
      induction m with
      | zero =>
        intro _
        have hG0 : G 0 = init := rfl
        rw [hG0]
        exact ⟨le_refl 0, hA, le_refl 0, hA, fun h => absurd h (by omega),
          fun h => absurd h (by omega)⟩
      | succ m ih =>
        intro hm1
        have hm : m < Nblk := by omega
        obtain ⟨b0, b1, b2, b3, b4, b5⟩ := ih (by omega)
        rw [hG_succ m]
        have hbnd := hblk_bnd m (G m) b0 b1 b2 b3
        refine ⟨hbnd.1, hbnd.2.1, hbnd.2.2.1, hbnd.2.2.2, ?_, ?_⟩
        · intro hidx
          by_cases hchi : chi ab = chi (dec m)
          · by_cases hlt : idx ab < m
            · rw [hblk_id_P m (G m) hm hchi hlt b0 b1]
              exact b4 hlt
            · have heq : idx ab = m := by omega
              exact heq ▸ hblk_self_P (G m) b0
          · have hlt : idx ab < m := by
              rcases Nat.lt_or_ge (idx ab) m with h | h
              · exact h
              · exfalso
                have heq : idx ab = m := by omega
                have hdec : dec m = ab := by rw [← heq]; exact hidx_dec ab
                exact hchi (by rw [hdec])
            rw [hblk_other_P m (G m) hchi]
            exact b4 hlt
        · intro hidx
          by_cases hchi : chi ab = chi (dec m)
          · by_cases hlt : idx ab < m
            · rw [hblk_id_N m (G m) hm hchi hlt b2 b3]
              exact b5 hlt
            · have heq : idx ab = m := by omega
              exact heq ▸ hblk_self_N (G m) b2
          · have hlt : idx ab < m := by
              rcases Nat.lt_or_ge (idx ab) m with h | h
              · exact h
              · exfalso
                have heq : idx ab = m := by omega
                have hdec : dec m = ab := by rw [← heq]; exact hidx_dec ab
                exact hchi (by rw [hdec])
            rw [hblk_other_N m (G m) hchi]
            exact b5 hlt
    obtain ⟨-, -, -, -, hfinP, hfinN⟩ := hmain Nblk (le_refl Nblk)
    refine ⟨?_, ?_⟩
    · rw [hPterm]
      exact hfinP (hidx_lt ab)
    · rw [hNterm]
      exact hfinN (hidx_lt ab)
  exact ⟨native_cross_statopia_math_node_3894018995_d717a934,native_cross_statopia_math_node_2458608351_cad156b5,native_cross_statopia_math_node_4035449227_f3d83bb5,native_cross_statopia_math_node_1704191734_1da17f98,native_cross_statopia_math_node_4105825865_994503f7,native_cross_statopia_math_node_223618666_151d41a5,native_cross_statopia_math_node_1318490083_25ca0857,native_cross_statopia_math_node_3527482168_3ecc9a7b⟩
  /- @proof-region region.target-node.session.852c49d57a7b535f end -/

end

end Statlib.Imported

