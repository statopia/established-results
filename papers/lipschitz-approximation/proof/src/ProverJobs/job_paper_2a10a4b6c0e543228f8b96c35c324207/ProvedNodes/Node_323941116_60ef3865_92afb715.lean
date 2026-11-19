import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3421482201_5d36318c_85d34649
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_50643542_73101b92_06704531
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
theorem statopia_math_node_323941116_60ef3865 : (∀ (n : ℕ) (c t h : ℝ) (M alpha beta : Fin n → ℝ)
    (hc : 0 ≤ c) (hh : 0 < h) (hM : ∀ k : Fin n, 0 ≤ M k)
    (hnd : ¬ (c = 0 ∧ ∀ k : Fin n, M k = 0))
    (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (s Ms K : ℝ)
    (hs : s = Real.sqrt (1 / 2))
    (hMs : Ms = Real.sqrt (c ^ 2 + ∑ k : Fin n, (M k) ^ 2))
    (hK : K = c * (|t| + 1) + ∑ k : Fin n, M k * max 0 (beta k))
    (hdepth : Theta.depth = 2)
    (hd0 : n + 2 = Theta.dim 0)
    (hd1 : 2 * n + 4 = Theta.dim 1)
    (hd2 : n + 4 = Theta.dim 2)
    (hd3 : n + 2 = Theta.dim 3)
    (hW0 : ∀ (i : Fin (2 * n + 4)) (q : Fin (n + 2)),
      Theta.weight 0 (Fin.cast hd1 i) (Fin.cast hd0 q) =
        if q = (if hh1 : i.val < n + 2 then (⟨i.val, hh1⟩ : Fin (n + 2))
                else if hh2 : i.val < n + 4 then (⟨1, by omega⟩ : Fin (n + 2))
                else (⟨i.val - (n + 2), by have hi := i.isLt; omega⟩ : Fin (n + 2)))
          then (if i.val < n + 2 then (1 : ℝ)
                else if i.val = n + 2 then Ms
                else if i.val = n + 3 then -Ms else -Ms)
          else 0)
    (hb0 : ∀ (i : Fin (2 * n + 4)),
      Theta.bias 0 (Fin.cast hd1 i) =
        if hh1 : i.val < n + 2 then (0 : ℝ)
        else if hh2 : i.val = n + 2 then -(Ms * t)
        else if hh3 : i.val = n + 3 then Ms * t
        else Ms * beta (⟨i.val - (n + 4), by have hi := i.isLt; omega⟩ : Fin n))
    (hW1 : ∀ (i : Fin (n + 4)) (q : Fin (2 * n + 4)),
      Theta.weight 1 (Fin.cast hd2 i) (Fin.cast hd1 q) =
        if i.val = 0 then
          ((if q.val = 0 then s else 0) - (if q.val = n + 2 then s * c / Ms else 0)
            - (if q.val = n + 3 then s * c / Ms else 0)
            - ∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0))
        else if i.val = 1 then
          ((if q.val = 0 then s else 0) + (if q.val = n + 2 then s * c / Ms else 0)
            + (if q.val = n + 3 then s * c / Ms else 0)
            + ∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0))
        else if i.val = 2 then
          (-(if q.val = 0 then s else 0) - (if q.val = n + 2 then s * c / Ms else 0)
            - (if q.val = n + 3 then s * c / Ms else 0)
            - ∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0))
        else if i.val = 3 then (if q.val = 1 then (1 : ℝ) else 0)
        else (if q.val = 2 + (i.val - 4) then (1 : ℝ) else 0))
    (hb1 : ∀ (i : Fin (n + 4)),
      Theta.bias 1 (Fin.cast hd2 i) =
        if i.val = 0 then s * (c * (h / 2) + K)
        else if i.val = 1 then -(s * (c * (h / 2)))
        else if i.val = 2 then s * (c * (h / 2)) else 0)
    (hW2 : ∀ (i : Fin (n + 2)) (q : Fin (n + 4)),
      Theta.weight 2 (Fin.cast hd3 i) (Fin.cast hd2 q) =
        if i.val = 0 then
          (s * (if q.val = 0 then (1 : ℝ) else 0) + s * (if q.val = 1 then 1 else 0)
            + s * (if q.val = 2 then 1 else 0))
        else if i.val = 1 then (if q.val = 3 then (1 : ℝ) else 0)
        else (if q.val = (i.val - 2) + 4 then (1 : ℝ) else 0))
    (hb2 : ∀ (i : Fin (n + 2)),
      Theta.bias 2 (Fin.cast hd3 i) = (if i.val = 0 then -(K / 2) else 0)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ Real.sqrt (1 + c ^ 2 + ∑ k : Fin n, (M k) ^ 2)) ∧
(∀ (n : ℕ) (c t h : ℝ)
    (M alpha beta : Fin n → ℝ) (hc : 0 ≤ c) (hh : 0 < h)
    (hab : ∀ k, alpha k < beta k) (hM : ∀ k, 0 ≤ M k),
    ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Theta.depth = 2) (h0 : Theta.dim 0 = n + 2)
      (h3 : Theta.dim 3 = n + 2) (hout : Theta.dim (Theta.depth + 1) = n + 2),
      (∀ j, j ≤ 3 → Theta.dim j ≤ 2 * n + 4) ∧
      (∀ (H y : ℝ) (z : Fin n → ℝ), 0 ≤ H → y ∈ Set.Icc (0 : ℝ) 1 →
        (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
        (fun i : Fin (n + 2) =>
          Theta.eval (fun j : Fin (Theta.dim 0) =>
            @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H
              (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) (Fin.cast h0 j))
            (Fin.cast hout.symm i)) =
        @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ)
          (max H (c * max 0 (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (beta k - z k) 0))
          (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z)) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ Real.sqrt (1 + c ^ 2 + ∑ k : Fin n, (M k) ^ 2)) ∧
(∀ (n : ℕ) (B : ℝ) (α β : Fin n → ℝ)
    (hR : (∑ k : Fin n, (B / (β k - α k)) ^ 2) ≠ 0),
    (let R : Fin n → ℝ := fun k => B / (β k - α k)
     let Rs : ℝ := Real.sqrt (∑ k : Fin n, R k ^ 2)
     let s : ℝ := Real.sqrt (1 / 2)
     let M1 : Fin (n + n + 1) → ℝ :=
       Fin.cons s (Fin.append (fun _ : Fin n => (0 : ℝ)) (fun k => s * (R k / Rs)))
     let M2 : Fin (n + n + 1) → ℝ :=
       Fin.cons s (Fin.append (fun _ : Fin n => (0 : ℝ)) (fun k => -(s * (R k / Rs))))
     let M3 : Fin (n + n + 1) → ℝ := fun q => -(M2 q)
     let carry : Fin n → Fin (n + n + 1) → ℝ :=
       fun k q => if q = Fin.succ (Fin.castAdd n k) then (1 : ℝ) else 0
     let W1 : Matrix (Fin (3 + n)) (Fin (n + n + 1)) ℝ :=
       Fin.append (fun i : Fin 3 => if i = 0 then M1 else if i = 1 then M2 else M3) carry
     ∀ (I : Finset (Fin (3 + n))) (x : Fin (n + n + 1) → ℝ),
       (∀ i ∈ I, ∀ j ∈ I, i ≠ j → W1 i ≠ -W1 j) →
       ∑ i ∈ I, (∑ j : Fin (n + n + 1), W1 i j * x j) ^ 2 ≤
         ∑ j : Fin (n + n + 1), (x j) ^ 2)) ∧
(∀ (n : ℕ)
    (J : Finset (Fin (3 + n))) (x : Fin (3 + n) → ℝ)
    (h : Fin.castAdd n (1 : Fin 3) ∈ J → Fin.castAdd n (2 : Fin 3) ∈ J → False),
    let s : ℝ := Real.sqrt (1 / 2)
    let Orow : Fin (3 + n) → ℝ := fun q =>
      s * (if q = Fin.castAdd n (0 : Fin 3) then (1 : ℝ) else 0) +
      (-s) * (if q = Fin.castAdd n (1 : Fin 3) then (1 : ℝ) else 0) +
      (-s) * (if q = Fin.castAdd n (2 : Fin 3) then (1 : ℝ) else 0)
    let W2 : Matrix (Fin (n + 1)) (Fin (3 + n)) ℝ :=
      Fin.cons Orow (fun k q => if q = Fin.natAdd 3 k then (1 : ℝ) else 0)
    ∑ i : Fin (n + 1), (∑ j ∈ J, W2 i j * x j) ^ 2 ≤ ∑ j ∈ J, (x j) ^ 2) := by
  /- @proof-region region.target-node.session.3aa97be407ef8ada begin -/
  have native_cross_statopia_math_node_154337137_0d6ae6e6 : ∀ (p q : ℕ) (M : Matrix (Fin p) (Fin q) ℝ)
    (h01 : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hrow : ∀ i, ∀ j j', M i j ≠ 0 → M i j' ≠ 0 → j = j')
    (hcol : ∀ j, ∀ i i', M i j ≠ 0 → M i' j ≠ 0 → i = i')
    (I : Finset (Fin p)) (J : Finset (Fin q)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm M I J ≤ 1 := statopia_math_node_50643542_73101b92.2.1
  have native_cross_statopia_math_node_2731678451_1cc6629d : ∀ (n : ℕ) (c t h : ℝ) (M beta : Fin n → ℝ) (hc : 0 ≤ c) (hh : 0 < h)
    (hM : ∀ k : Fin n, 0 ≤ M k)
    (hnd : ¬ (c = 0 ∧ ∀ k : Fin n, M k = 0))
    (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (s Ms K : ℝ) (hs : s = Real.sqrt (1 / 2))
    (hMs : Ms = Real.sqrt (c ^ 2 + ∑ k : Fin n, (M k) ^ 2))
    (hdepth : Theta.depth = 2) (hd0 : n + 2 = Theta.dim 0) (hd1 : 2 * n + 4 = Theta.dim 1)
    (hW0 : ∀ (i : Fin (2 * n + 4)) (q : Fin (n + 2)),
      Theta.weight 0 (Fin.cast hd1 i) (Fin.cast hd0 q) =
        if q = (if hh1 : i.val < n + 2 then (⟨i.val, hh1⟩ : Fin (n + 2))
                else if hh2 : i.val < n + 4 then (⟨1, by omega⟩ : Fin (n + 2))
                else (⟨i.val - (n + 2), by have hi := i.isLt; omega⟩ : Fin (n + 2)))
        then (if i.val < n + 2 then (1 : ℝ) else if i.val = n + 2 then Ms
              else if i.val = n + 3 then -Ms else -Ms)
        else 0)
    (hb0 : ∀ (i : Fin (2 * n + 4)),
      Theta.bias 0 (Fin.cast hd1 i) =
        if hh1 : i.val < n + 2 then (0 : ℝ)
        else if hh2 : i.val = n + 2 then -(Ms * t)
        else if hh3 : i.val = n + 3 then Ms * t
        else Ms * beta (⟨i.val - (n + 4), by have hi := i.isLt; omega⟩ : Fin n)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta 0 ≤ Real.sqrt (1 + Ms ^ 2) := statopia_math_node_3421482201_5d36318c.2.1
  have native_cross_statopia_math_node_3295828213_248db081 : ∀ (n : ℕ) (c h : ℝ) (M : Fin n → ℝ)
    (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (s Ms K : ℝ) (hs : s = Real.sqrt (1 / 2)) (hdepth : Theta.depth = 2)
    (hd1 : 2 * n + 4 = Theta.dim 1) (hd2 : n + 4 = Theta.dim 2)
    (hd3 : n + 2 = Theta.dim 3)
    (hW1 : ∀ (i : Fin (n + 4)) (q : Fin (2 * n + 4)),
      Theta.weight 1 (Fin.cast hd2 i) (Fin.cast hd1 q) =
        if i.val = 0 then
          ((if q.val = 0 then s else 0) - (if q.val = n + 2 then s * c / Ms else 0)
            - (if q.val = n + 3 then s * c / Ms else 0)
            - ∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0))
        else if i.val = 1 then
          ((if q.val = 0 then s else 0) + (if q.val = n + 2 then s * c / Ms else 0)
            + (if q.val = n + 3 then s * c / Ms else 0)
            + ∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0))
        else if i.val = 2 then
          (-(if q.val = 0 then s else 0) - (if q.val = n + 2 then s * c / Ms else 0)
            - (if q.val = n + 3 then s * c / Ms else 0)
            - ∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0))
        else if i.val = 3 then (if q.val = 1 then (1 : ℝ) else 0)
        else (if q.val = 2 + (i.val - 4) then (1 : ℝ) else 0))
    (hb1 : ∀ (i : Fin (n + 4)),
      Theta.bias 1 (Fin.cast hd2 i) =
        if i.val = 0 then s * (c * (h / 2) + K)
        else if i.val = 1 then -(s * (c * (h / 2)))
        else if i.val = 2 then s * (c * (h / 2)) else 0)
    (hW2 : ∀ (i : Fin (n + 2)) (q : Fin (n + 4)),
      Theta.weight 2 (Fin.cast hd3 i) (Fin.cast hd2 q) =
        if i.val = 0 then
          (s * (if q.val = 0 then (1 : ℝ) else 0) + s * (if q.val = 1 then 1 else 0)
            + s * (if q.val = 2 then 1 else 0))
        else if i.val = 1 then (if q.val = 3 then (1 : ℝ) else 0)
        else (if q.val = (i.val - 2) + 4 then (1 : ℝ) else 0))
    (J : Finset (Fin (Theta.dim 2))) (hJ : J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta 2) (y : ↥J → ℝ),
    ∑ i : ↥(Finset.univ : Finset (Fin (Theta.dim (2 + 1)))),
        (∑ j : ↥J, Theta.weight 2 (↑i) (↑j) * y j) ^ 2 ≤
      ∑ j : ↥J, (y j) ^ 2 := statopia_math_node_3421482201_5d36318c.2.2.1
  have native_cross_statopia_math_node_679077374_5a703882 : ∀ (n : ℕ) (c t h : ℝ) (M beta : Fin n → ℝ)
    (hc : 0 ≤ c) (hh : 0 < h) (hM : ∀ k : Fin n, 0 ≤ M k)
    (hnd : ¬ (c = 0 ∧ ∀ k : Fin n, M k = 0))
    (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (s Ms K : ℝ)
    (hs : s = Real.sqrt (1 / 2))
    (hMs : Ms = Real.sqrt (c ^ 2 + ∑ k : Fin n, (M k) ^ 2))
    (hdepth : Theta.depth = 2)
    (hd0 : n + 2 = Theta.dim 0)
    (hd1 : 2 * n + 4 = Theta.dim 1)
    (hd2 : n + 4 = Theta.dim 2)
    (hW0 : ∀ (i : Fin (2 * n + 4)) (q : Fin (n + 2)),
      Theta.weight 0 (Fin.cast hd1 i) (Fin.cast hd0 q) =
        if q = (if hh1 : i.val < n + 2 then (⟨i.val, hh1⟩ : Fin (n + 2))
                else if hh2 : i.val < n + 4 then (⟨1, by omega⟩ : Fin (n + 2))
                else (⟨i.val - (n + 2), by have hi := i.isLt; omega⟩ : Fin (n + 2)))
        then (if i.val < n + 2 then (1 : ℝ)
              else if i.val = n + 2 then Ms
              else if i.val = n + 3 then -Ms else -Ms)
        else 0)
    (hb0 : ∀ (i : Fin (2 * n + 4)),
      Theta.bias 0 (Fin.cast hd1 i) =
        if hh1 : i.val < n + 2 then (0 : ℝ)
        else if hh2 : i.val = n + 2 then -(Ms * t)
        else if hh3 : i.val = n + 3 then Ms * t
        else Ms * beta (⟨i.val - (n + 4), by have hi := i.isLt; omega⟩ : Fin n))
    (hW1 : ∀ (i : Fin (n + 4)) (q : Fin (2 * n + 4)),
      Theta.weight 1 (Fin.cast hd2 i) (Fin.cast hd1 q) =
        if i.val = 0 then
          ((if q.val = 0 then s else 0)
            - (if q.val = n + 2 then s * c / Ms else 0)
            - (if q.val = n + 3 then s * c / Ms else 0)
            - (∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0)))
        else if i.val = 1 then
          ((if q.val = 0 then s else 0)
            + (if q.val = n + 2 then s * c / Ms else 0)
            + (if q.val = n + 3 then s * c / Ms else 0)
            + (∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0)))
        else if i.val = 2 then
          (-(if q.val = 0 then s else 0)
            - (if q.val = n + 2 then s * c / Ms else 0)
            - (if q.val = n + 3 then s * c / Ms else 0)
            - (∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0)))
        else if i.val = 3 then (if q.val = 1 then (1 : ℝ) else 0)
        else (if q.val = 2 + (i.val - 4) then (1 : ℝ) else 0))
    (hb1 : ∀ (i : Fin (n + 4)),
      Theta.bias 1 (Fin.cast hd2 i) =
        if i.val = 0 then s * (c * (h / 2) + K)
        else if i.val = 1 then -(s * (c * (h / 2)))
        else if i.val = 2 then s * (c * (h / 2))
        else 0),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta 1 ≤ 1 := statopia_math_node_3421482201_5d36318c.2.2.2
  have native_cross_statopia_math_node_392879283_d56da29a : ∀ (n : ℕ) (c t h : ℝ) (M alpha beta : Fin n → ℝ)
    (hc : 0 ≤ c) (hh : 0 < h) (hM : ∀ k : Fin n, 0 ≤ M k)
    (hnd : ¬ (c = 0 ∧ ∀ k : Fin n, M k = 0))
    (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (s Ms K : ℝ)
    (hs : s = Real.sqrt (1 / 2))
    (hMs : Ms = Real.sqrt (c ^ 2 + ∑ k : Fin n, (M k) ^ 2))
    (hK : K = c * (|t| + 1) + ∑ k : Fin n, M k * max 0 (beta k))
    (hdepth : Theta.depth = 2)
    (hd0 : n + 2 = Theta.dim 0)
    (hd1 : 2 * n + 4 = Theta.dim 1)
    (hd2 : n + 4 = Theta.dim 2)
    (hd3 : n + 2 = Theta.dim 3)
    (hW0 : ∀ (i : Fin (2 * n + 4)) (q : Fin (n + 2)),
      Theta.weight 0 (Fin.cast hd1 i) (Fin.cast hd0 q) =
        if q = (if hh1 : i.val < n + 2 then (⟨i.val, hh1⟩ : Fin (n + 2))
                else if hh2 : i.val < n + 4 then (⟨1, by omega⟩ : Fin (n + 2))
                else (⟨i.val - (n + 2), by have hi := i.isLt; omega⟩ : Fin (n + 2)))
          then (if i.val < n + 2 then (1 : ℝ)
                else if i.val = n + 2 then Ms
                else if i.val = n + 3 then -Ms else -Ms)
          else 0)
    (hb0 : ∀ (i : Fin (2 * n + 4)),
      Theta.bias 0 (Fin.cast hd1 i) =
        if hh1 : i.val < n + 2 then (0 : ℝ)
        else if hh2 : i.val = n + 2 then -(Ms * t)
        else if hh3 : i.val = n + 3 then Ms * t
        else Ms * beta (⟨i.val - (n + 4), by have hi := i.isLt; omega⟩ : Fin n))
    (hW1 : ∀ (i : Fin (n + 4)) (q : Fin (2 * n + 4)),
      Theta.weight 1 (Fin.cast hd2 i) (Fin.cast hd1 q) =
        if i.val = 0 then
          ((if q.val = 0 then s else 0) - (if q.val = n + 2 then s * c / Ms else 0)
            - (if q.val = n + 3 then s * c / Ms else 0)
            - ∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0))
        else if i.val = 1 then
          ((if q.val = 0 then s else 0) + (if q.val = n + 2 then s * c / Ms else 0)
            + (if q.val = n + 3 then s * c / Ms else 0)
            + ∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0))
        else if i.val = 2 then
          (-(if q.val = 0 then s else 0) - (if q.val = n + 2 then s * c / Ms else 0)
            - (if q.val = n + 3 then s * c / Ms else 0)
            - ∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0))
        else if i.val = 3 then (if q.val = 1 then (1 : ℝ) else 0)
        else (if q.val = 2 + (i.val - 4) then (1 : ℝ) else 0))
    (hb1 : ∀ (i : Fin (n + 4)),
      Theta.bias 1 (Fin.cast hd2 i) =
        if i.val = 0 then s * (c * (h / 2) + K)
        else if i.val = 1 then -(s * (c * (h / 2)))
        else if i.val = 2 then s * (c * (h / 2)) else 0)
    (hW2 : ∀ (i : Fin (n + 2)) (q : Fin (n + 4)),
      Theta.weight 2 (Fin.cast hd3 i) (Fin.cast hd2 q) =
        if i.val = 0 then
          (s * (if q.val = 0 then (1 : ℝ) else 0) + s * (if q.val = 1 then 1 else 0)
            + s * (if q.val = 2 then 1 else 0))
        else if i.val = 1 then (if q.val = 3 then (1 : ℝ) else 0)
        else (if q.val = (i.val - 2) + 4 then (1 : ℝ) else 0))
    (hb2 : ∀ (i : Fin (n + 2)),
      Theta.bias 2 (Fin.cast hd3 i) = (if i.val = 0 then -(K / 2) else 0)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ Real.sqrt (1 + c ^ 2 + ∑ k : Fin n, (M k) ^ 2) := by
    intro n c t h M alpha beta hc hh hM hnd Theta s Ms K hs hMs hK hdepth hd0 hd1 hd2 hd3 hW0 hb0 hW1 hb1 hW2 hb2
    have hs2 : s ^ 2 = 1 / 2 := by rw [hs, Real.sq_sqrt (by norm_num)]
    have hMsq : Ms ^ 2 = c ^ 2 + ∑ k : Fin n, (M k) ^ 2 := by
      rw [hMs, Real.sq_sqrt (by positivity)]
    have hMsq2 : 0 < c ^ 2 + ∑ k : Fin n, (M k) ^ 2 := by
      have hSnn : 0 ≤ ∑ k : Fin n, (M k) ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg (M k))
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ c ^ 2 + ∑ k : Fin n, (M k) ^ 2 by positivity) with h | h
      · exfalso
        apply hnd
        have hc2 : c ^ 2 = 0 := by linarith [sq_nonneg c]
        have hS0 : ∑ k : Fin n, (M k) ^ 2 = 0 := by linarith
        refine ⟨?_, ?_⟩
        · have hcc : c * c = 0 := by rw [← pow_two]; exact hc2
          exact mul_self_eq_zero.mp hcc
        · intro k
          have hle : (M k) ^ 2 ≤ ∑ i : Fin n, (M i) ^ 2 := by
            have h1 : (∑ i : Fin n, (if i = k then (M i) ^ 2 else 0)) ≤ ∑ i : Fin n, (M i) ^ 2 :=
              Finset.sum_le_sum (fun i _ => by
                split_ifs with hh
                · simp
                · positivity)
            have h2 : (∑ i : Fin n, (if i = k then (M i) ^ 2 else 0)) = (M k) ^ 2 := by
              rw [Finset.sum_ite_eq']
              simp
            rwa [h2] at h1
          have h0 : (M k) ^ 2 = 0 := by linarith [hle, hS0, sq_nonneg (M k)]
          have hcc : M k * M k = 0 := by rw [← pow_two]; exact h0
          exact mul_self_eq_zero.mp hcc
      · exact h
    have hMs_nonneg : 0 ≤ Ms := by
      rw [hMs]; exact Real.sqrt_nonneg _
    have hMs_ne : Ms ≠ 0 := by
      intro h0
      have hzero : c ^ 2 + ∑ k : Fin n, (M k) ^ 2 = 0 := by
        rw [← hMsq, h0]; ring
      linarith
    have hMs_pos : 0 < Ms := lt_of_le_of_ne hMs_nonneg (Ne.symm hMs_ne)
    have hsub_nn : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (I : Finset (Fin p)) (J : Finset (Fin q)),
        0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm W I J := by
      intro p q W I J
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm]
      split_ifs with h
      · simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm]; exact norm_nonneg _
      · exact le_rfl
    have hf_nn : ∀ j, 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta j := by
      intro j
      rw [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor]
      apply Real.sSup_nonneg
      rintro x ⟨I, J, hI, hJ, rfl⟩
      exact hsub_nn _ I J
    have hsum_attach : ∀ {k : ℕ} (sq : Finset (Fin k)) (F : Fin k → ℝ),
        (∑ x : ↥sq, F ↑x) = ∑ x ∈ sq, F x := by
      intro k sq F
      simpa using Finset.sum_attach sq F
    have sum_cast : ∀ {k l : ℕ} (h : k = l) (G : Fin l → ℝ),
        (∑ i : Fin k, G (Fin.cast h i)) = ∑ i : Fin l, G i := by
      intro k l h G
      refine Finset.sum_bij (fun (a : Fin k) (_ : a ∈ Finset.univ) => Fin.cast h a) ?_ ?_ ?_ ?_
      · intro a _
        exact Finset.mem_univ _
      · intro a _ b _ hab
        exact (Fin.cast_inj h).mp hab
      · intro b _
        exact ⟨Fin.cast h.symm b, Finset.mem_univ _, Fin.ext rfl⟩
      · intro a _
        rfl
    have sum_single : ∀ {k : ℕ} (J : Finset (Fin k)) (y : ↥J → ℝ) (c : ℕ) (hc : c < k),
        (∑ j : ↥J, (if (↑j : Fin k).val = c then (1 : ℝ) else 0) * y j)
          = if h : (⟨c, hc⟩ : Fin k) ∈ J then y ⟨⟨c, hc⟩, h⟩ else 0 := by
      intro k J y c hc
      by_cases hmem : (⟨c, hc⟩ : Fin k) ∈ J
      · rw [dif_pos hmem]
        have hcongr : ∀ j : ↥J, (if (↑j : Fin k).val = c then (1 : ℝ) else 0) * y j
            = (if j = (⟨⟨c, hc⟩, hmem⟩ : ↥J) then y j else 0) := by
          intro j
          by_cases hj : j = (⟨⟨c, hc⟩, hmem⟩ : ↥J)
          · have hA : (↑(⟨⟨c, hc⟩, hmem⟩ : ↥J) : Fin k).val = c := rfl
            have hB : (⟨⟨c, hc⟩, hmem⟩ : ↥J) = (⟨⟨c, hc⟩, hmem⟩ : ↥J) := rfl
            rw [hj, if_pos hA, if_pos hB, one_mul]
          · have hval : (↑j : Fin k).val ≠ c := by
              intro he
              have hfin : (↑j : Fin k) = (⟨c, hc⟩ : Fin k) := by
                apply Fin.ext
                exact he
              exact hj (Subtype.ext hfin)
            rw [if_neg hj, if_neg hval, zero_mul]
        calc (∑ j : ↥J, (if (↑j : Fin k).val = c then (1 : ℝ) else 0) * y j)
            = (∑ j : ↥J, (if j = (⟨⟨c, hc⟩, hmem⟩ : ↥J) then y j else 0)) :=
              Finset.sum_congr rfl (fun j _ => hcongr j)
          _ = y (⟨⟨c, hc⟩, hmem⟩ : ↥J) := by
              rw [Finset.sum_ite_eq' Finset.univ (⟨⟨c, hc⟩, hmem⟩ : ↥J) y]
              simp
      · rw [dif_neg hmem]
        refine Finset.sum_eq_zero ?_
        intro b _
        have hval : (↑b : Fin k).val ≠ c := by
          intro he
          have hfin : (↑b : Fin k) = (⟨c, hc⟩ : Fin k) := by
            apply Fin.ext
            exact he
          exact hmem (hfin ▸ b.2)
        rw [if_neg hval, zero_mul]
    have hrow12w : ∀ q : Fin (Theta.dim 1),
        Theta.weight 1 (Fin.cast hd2 (⟨1, by omega⟩ : Fin (n + 4))) q
          = -(Theta.weight 1 (Fin.cast hd2 (⟨2, by omega⟩ : Fin (n + 4))) q) := by
      intro q
      obtain ⟨q', rfl⟩ : ∃ q' : Fin (2 * n + 4), Fin.cast hd1 q' = q :=
        ⟨Fin.cast hd1.symm q, Fin.ext rfl⟩
      have h1 := hW1 (⟨1, by omega⟩ : Fin (n + 4)) q'
      have h2 := hW1 (⟨2, by omega⟩ : Fin (n + 4)) q'
      rw [show (⟨1, by omega⟩ : Fin (n + 4)).val = 1 from rfl] at h1
      rw [show (⟨2, by omega⟩ : Fin (n + 4)).val = 2 from rfl] at h2
      rw [if_neg (by norm_num : ¬ ((1 : ℕ) = 0)), if_pos (by norm_num : (1 : ℕ) = 1)] at h1
      rw [if_neg (by norm_num : ¬ ((2 : ℕ) = 0)), if_neg (by norm_num : ¬ ((2 : ℕ) = 1)),
        if_pos (by norm_num : (2 : ℕ) = 2)] at h2
      rw [h1, h2]
      ring
    have hrow12b : Theta.bias 1 (Fin.cast hd2 (⟨1, by omega⟩ : Fin (n + 4)))
        = -(Theta.bias 1 (Fin.cast hd2 (⟨2, by omega⟩ : Fin (n + 4)))) := by
      have h1 := hb1 (⟨1, by omega⟩ : Fin (n + 4))
      have h2 := hb1 (⟨2, by omega⟩ : Fin (n + 4))
      rw [show (⟨1, by omega⟩ : Fin (n + 4)).val = 1 from rfl] at h1
      rw [show (⟨2, by omega⟩ : Fin (n + 4)).val = 2 from rfl] at h2
      rw [if_neg (by norm_num : ¬ ((1 : ℕ) = 0)), if_pos (by norm_num : (1 : ℕ) = 1)] at h1
      rw [if_neg (by norm_num : ¬ ((2 : ℕ) = 0)), if_neg (by norm_num : ¬ ((2 : ℕ) = 1)),
        if_pos (by norm_num : (2 : ℕ) = 2)] at h2
      rw [h1, h2]
    have hrow12 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta 1 (Fin.cast hd2 (⟨1, by omega⟩ : Fin (n + 4)))
        = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta 1 (Fin.cast hd2 (⟨2, by omega⟩ : Fin (n + 4)))) := by
      refine Prod.ext ?_ ?_
      · funext q
        simpa only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair] using hrow12w q
      · simpa only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair] using hrow12b
    have hexcl12 : ∀ J : Finset (Fin (Theta.dim 2)), J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta 2 →
        ¬ ((Fin.cast hd2 (⟨1, by omega⟩ : Fin (n + 4))) ∈ J ∧
            (Fin.cast hd2 (⟨2, by omega⟩ : Fin (n + 4))) ∈ J) := by
      intro J hJ hcon
      have hJ' : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta 1 i ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta 1 j) := by
        simpa [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, hdepth] using hJ
      have hne : (Fin.cast hd2 (⟨1, by omega⟩ : Fin (n + 4)))
          ≠ (Fin.cast hd2 (⟨2, by omega⟩ : Fin (n + 4))) := by
        intro h
        have h' : (⟨1, by omega⟩ : Fin (n + 4)) = (⟨2, by omega⟩ : Fin (n + 4)) :=
          (Fin.cast_inj hd2).mp h
        have h2 : (1 : ℕ) = 2 := congrArg Fin.val h'
        omega
      exact hJ' _ hcon.1 _ hcon.2 hne hrow12
    have hrow0w : ∀ q : Fin (Theta.dim 0),
        Theta.weight 0 (Fin.cast hd1 (⟨n + 2, by omega⟩ : Fin (2 * n + 4))) q
          = -(Theta.weight 0 (Fin.cast hd1 (⟨n + 3, by omega⟩ : Fin (2 * n + 4))) q) := by
      intro q
      obtain ⟨q', rfl⟩ : ∃ q' : Fin (n + 2), Fin.cast hd0 q' = q :=
        ⟨Fin.cast hd0.symm q, Fin.ext rfl⟩
      have h1 := hW0 (⟨n + 2, by omega⟩ : Fin (2 * n + 4)) q'
      have h2 := hW0 (⟨n + 3, by omega⟩ : Fin (2 * n + 4)) q'
      rw [dif_neg (by omega : ¬ ((n + 2) < n + 2)), dif_pos (by omega : (n + 2) < n + 4),
        if_neg (by omega : ¬ ((n + 2) < n + 2)), if_pos (by rfl : (n + 2) = (n + 2))] at h1
      rw [dif_neg (by omega : ¬ ((n + 3) < n + 2)), dif_pos (by omega : (n + 3) < n + 4),
        if_neg (by omega : ¬ ((n + 3) < n + 2)), if_neg (by omega : ¬ ((n + 3) = n + 2)),
        if_pos (by rfl : (n + 3) = (n + 3))] at h2
      rw [h1, h2]
      split_ifs <;> ring
    have hrow0b : Theta.bias 0 (Fin.cast hd1 (⟨n + 2, by omega⟩ : Fin (2 * n + 4)))
        = -(Theta.bias 0 (Fin.cast hd1 (⟨n + 3, by omega⟩ : Fin (2 * n + 4)))) := by
      have h1 := hb0 (⟨n + 2, by omega⟩ : Fin (2 * n + 4))
      have h2 := hb0 (⟨n + 3, by omega⟩ : Fin (2 * n + 4))
      rw [dif_neg (by omega : ¬ ((n + 2) < n + 2)), dif_pos (by rfl : (n + 2) = (n + 2))] at h1
      rw [dif_neg (by omega : ¬ ((n + 3) < n + 2)), dif_neg (by omega : ¬ ((n + 3) = n + 2)),
        dif_pos (by rfl : (n + 3) = (n + 3))] at h2
      rw [h1, h2]
    have matOpNorm_le_of_rowsum : ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
        (A : Matrix m n ℝ) (C : ℝ), 0 ≤ C →
        (∀ y : n → ℝ, ∑ i, (∑ j, A i j * y j) ^ 2 ≤ C ^ 2 * ∑ j, (y j) ^ 2) →
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A ≤ C := by
      intro m n _ _ _ A C hC h
      rw [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm]
      refine ContinuousLinearMap.opNorm_le_bound _ hC ?_
      intro x
      rw [LinearMap.coe_toContinuousLinearMap']
      set y : EuclideanSpace ℝ m := (Matrix.toEuclideanLin A) x with hydef
      have hy : y.ofLp = A.mulVec x.ofLp := Matrix.ofLp_toEuclideanLin_apply A x
      have hy2 : ‖y‖ ^ 2 = ∑ i : m, (A.mulVec x.ofLp i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, hy]
        simp [Real.norm_eq_abs, sq_abs]
      have hx2 : ‖x‖ ^ 2 = ∑ j : n, (x.ofLp j) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]
      have h3 : ∑ i : m, (A.mulVec x.ofLp i) ^ 2 ≤ C ^ 2 * ∑ j : n, (x.ofLp j) ^ 2 := by
        have hmv : ∀ i : m, A.mulVec x.ofLp i = ∑ j : n, A i j * x.ofLp j := fun i => rfl
        simpa only [hmv] using h x.ofLp
      have h4 : ‖y‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
        rw [hy2, mul_pow, hx2]
        exact h3
      have hb : 0 ≤ C * ‖x‖ := mul_nonneg hC (norm_nonneg x)
      have e1 : ‖y‖ = Real.sqrt (‖y‖ * ‖y‖) := (Real.sqrt_mul_self (norm_nonneg y)).symm
      have e2 : C * ‖x‖ = Real.sqrt ((C * ‖x‖) * (C * ‖x‖)) := (Real.sqrt_mul_self hb).symm
      rw [e1, e2]
      rw [← pow_two, ← pow_two]
      exact Real.sqrt_le_sqrt h4
    have hf0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta 0 ≤ Real.sqrt (1 + Ms ^ 2) :=
      native_cross_statopia_math_node_2731678451_1cc6629d n c t h M beta hc hh hM hnd Theta s Ms K hs hMs hdepth hd0 hd1 hW0 hb0
    have hf1 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta 1 ≤ 1 :=
      native_cross_statopia_math_node_679077374_5a703882 n c t h M beta hc hh hM hnd Theta s Ms K hs hMs hdepth hd0 hd1 hd2 hW0 hb0 hW1 hb1
    have hf2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta 2 ≤ 1 := by
      rw [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor]
      refine Real.sSup_le ?_ (by norm_num)
      rintro x ⟨I, J, hI, hJ, rfl⟩
      have hIu : I = Finset.univ := by
        simpa [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, hdepth] using hI
      rw [hIu, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm]
      split_ifs with hne
      · have hrow0 : ∀ (i : Fin (Theta.dim (2 + 1))) (j : ↥J), i.val = 0 →
            Theta.weight 2 i (↑j)
              = s * (if (↑j : Fin (Theta.dim 2)).val = 0 then (1 : ℝ) else 0)
                + s * (if (↑j : Fin (Theta.dim 2)).val = 1 then 1 else 0)
                + s * (if (↑j : Fin (Theta.dim 2)).val = 2 then 1 else 0) := by
          intro i j hi
          have hcast1 : Fin.cast hd3 (Fin.cast hd3.symm i) = i := Fin.ext rfl
          have hcast2 : Fin.cast hd2 (Fin.cast hd2.symm ((↑j : Fin (Theta.dim 2)))) = (↑j : Fin (Theta.dim 2)) := Fin.ext rfl
          have hv1 : (Fin.cast hd3.symm i).val = i.val := rfl
          have hv2 : (Fin.cast hd2.symm ((↑j : Fin (Theta.dim 2)))).val = (↑j : Fin (Theta.dim 2)).val := rfl
          have h := hW2 (Fin.cast hd3.symm i) (Fin.cast hd2.symm ((↑j : Fin (Theta.dim 2))))
          rw [hcast1, hcast2] at h
          simp only [hv1, hv2, hi] at h
          simpa using h
        have hrow1 : ∀ (i : Fin (Theta.dim (2 + 1))) (j : ↥J), i.val = 1 →
            Theta.weight 2 i (↑j)
              = (if (↑j : Fin (Theta.dim 2)).val = 3 then (1 : ℝ) else 0) := by
          intro i j hi
          have hcast1 : Fin.cast hd3 (Fin.cast hd3.symm i) = i := Fin.ext rfl
          have hcast2 : Fin.cast hd2 (Fin.cast hd2.symm ((↑j : Fin (Theta.dim 2)))) = (↑j : Fin (Theta.dim 2)) := Fin.ext rfl
          have hv1 : (Fin.cast hd3.symm i).val = i.val := rfl
          have hv2 : (Fin.cast hd2.symm ((↑j : Fin (Theta.dim 2)))).val = (↑j : Fin (Theta.dim 2)).val := rfl
          have h := hW2 (Fin.cast hd3.symm i) (Fin.cast hd2.symm ((↑j : Fin (Theta.dim 2))))
          rw [hcast1, hcast2] at h
          simp only [hv1, hv2, hi] at h
          simpa using h
        have hrowk : ∀ (i : Fin (Theta.dim (2 + 1))) (j : ↥J), 2 ≤ i.val →
            Theta.weight 2 i (↑j)
              = (if (↑j : Fin (Theta.dim 2)).val = (i.val - 2) + 4 then (1 : ℝ) else 0) := by
          intro i j hi
          have hcast1 : Fin.cast hd3 (Fin.cast hd3.symm i) = i := Fin.ext rfl
          have hcast2 : Fin.cast hd2 (Fin.cast hd2.symm ((↑j : Fin (Theta.dim 2)))) = (↑j : Fin (Theta.dim 2)) := Fin.ext rfl
          have hv1 : (Fin.cast hd3.symm i).val = i.val := rfl
          have hv2 : (Fin.cast hd2.symm ((↑j : Fin (Theta.dim 2)))).val = (↑j : Fin (Theta.dim 2)).val := rfl
          have h := hW2 (Fin.cast hd3.symm i) (Fin.cast hd2.symm ((↑j : Fin (Theta.dim 2))))
          rw [hcast1, hcast2] at h
          simp only [hv1, hv2] at h
          rw [if_neg (by omega : ¬ (i.val = 0)), if_neg (by omega : ¬ (i.val = 1))] at h
          simpa using h
        refine matOpNorm_le_of_rowsum _ 1 (by norm_num) ?_
        intro y
        simp only [one_pow, one_mul]
        have hA : ∀ (c : ℕ) (hc : c < Theta.dim 2),
            (∑ j : ↥J, (if (↑j : Fin (Theta.dim 2)).val = c then (1 : ℝ) else 0) * y j)
              = if h : (⟨c, hc⟩ : Fin (Theta.dim 2)) ∈ J then y ⟨⟨c, hc⟩, h⟩ else 0 :=
          fun c hc => sum_single J y c hc
        have hrow0sum : ∀ (i : Fin (n + 2)), i.val = 0 →
            (∑ j : ↥J, Theta.weight 2 (Fin.cast hd3 i) (↑j) * y j)
              = s * (∑ j : ↥J, (if (↑j : Fin (Theta.dim 2)).val = 0 then (1 : ℝ) else 0) * y j)
                + s * (∑ j : ↥J, (if (↑j : Fin (Theta.dim 2)).val = 1 then (1 : ℝ) else 0) * y j)
                + s * (∑ j : ↥J, (if (↑j : Fin (Theta.dim 2)).val = 2 then (1 : ℝ) else 0) * y j) := by
          intro i hi
          have h1 : ∀ j : ↥J, Theta.weight 2 (Fin.cast hd3 i) (↑j) * y j
              = (s * ((if (↑j : Fin (Theta.dim 2)).val = 0 then (1 : ℝ) else 0) * y j)
                  + s * ((if (↑j : Fin (Theta.dim 2)).val = 1 then (1 : ℝ) else 0) * y j)
                  + s * ((if (↑j : Fin (Theta.dim 2)).val = 2 then (1 : ℝ) else 0) * y j)) := by
            intro j
            rw [hrow0 (Fin.cast hd3 i) j hi]
            ring
          rw [Finset.sum_congr rfl (fun j _ => h1 j)]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        have hrow1sum : ∀ (i : Fin (n + 2)), i.val = 1 →
            (∑ j : ↥J, Theta.weight 2 (Fin.cast hd3 i) (↑j) * y j)
              = (∑ j : ↥J, (if (↑j : Fin (Theta.dim 2)).val = 3 then (1 : ℝ) else 0) * y j) := by
          intro i hi
          have h1 : ∀ j : ↥J, Theta.weight 2 (Fin.cast hd3 i) (↑j) * y j
              = (if (↑j : Fin (Theta.dim 2)).val = 3 then (1 : ℝ) else 0) * y j := by
            intro j
            rw [hrow1 (Fin.cast hd3 i) j hi]
          rw [Finset.sum_congr rfl (fun j _ => h1 j)]
        have hrowksum : ∀ (i : Fin (n + 2)), 2 ≤ i.val →
            (∑ j : ↥J, Theta.weight 2 (Fin.cast hd3 i) (↑j) * y j)
              = (∑ j : ↥J, (if (↑j : Fin (Theta.dim 2)).val = (i.val - 2) + 4 then (1 : ℝ) else 0) * y j) := by
          intro i hi
          have h1 : ∀ j : ↥J, Theta.weight 2 (Fin.cast hd3 i) (↑j) * y j
              = (if (↑j : Fin (Theta.dim 2)).val = (i.val - 2) + 4 then (1 : ℝ) else 0) * y j := by
            intro j
            have hv : (Fin.cast hd3 i).val = i.val := rfl
            rw [hrowk (Fin.cast hd3 i) j hi, hv]
          rw [Finset.sum_congr rfl (fun j _ => h1 j)]
        exact native_cross_statopia_math_node_3295828213_248db081 n c h M Theta s Ms K hs hdepth hd1 hd2 hd3 hW1 hb1 hW2 J hJ y
      · norm_num
    have hprod3 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta
        = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta 1 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta 2 := by
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
      rw [hdepth, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
      simp only [Finset.prod_range_zero]
      ring
    have hsqrt : Real.sqrt (1 + Ms ^ 2) = Real.sqrt (1 + c ^ 2 + ∑ k : Fin n, (M k) ^ 2) := by
      congr 1
      rw [hMsq]; ring
    have hmul1 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta 1 ≤ Real.sqrt (1 + Ms ^ 2) * 1 :=
      mul_le_mul hf0 hf1 (hf_nn 1) (Real.sqrt_nonneg _)
    have hmul2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta 1 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta 2
        ≤ Real.sqrt (1 + Ms ^ 2) * 1 * 1 :=
      mul_le_mul hmul1 hf2 (hf_nn 2) (by positivity)
    rw [hprod3]
    calc PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta 1 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta 2
        ≤ Real.sqrt (1 + Ms ^ 2) * 1 * 1 := hmul2
      _ = Real.sqrt (1 + Ms ^ 2) := by ring
      _ = Real.sqrt (1 + c ^ 2 + ∑ k : Fin n, (M k) ^ 2) := hsqrt
  have native_cross_statopia_math_node_3514953829_7ded9cf3 : ∀ (n : ℕ) (c t h : ℝ)
    (M alpha beta : Fin n → ℝ) (hc : 0 ≤ c) (hh : 0 < h)
    (hab : ∀ k, alpha k < beta k) (hM : ∀ k, 0 ≤ M k),
    ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Theta.depth = 2) (h0 : Theta.dim 0 = n + 2)
      (h3 : Theta.dim 3 = n + 2) (hout : Theta.dim (Theta.depth + 1) = n + 2),
      (∀ j, j ≤ 3 → Theta.dim j ≤ 2 * n + 4) ∧
      (∀ (H y : ℝ) (z : Fin n → ℝ), 0 ≤ H → y ∈ Set.Icc (0 : ℝ) 1 →
        (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
        (fun i : Fin (n + 2) =>
          Theta.eval (fun j : Fin (Theta.dim 0) =>
            @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H
              (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) (Fin.cast h0 j))
            (Fin.cast hout.symm i)) =
        @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ)
          (max H (c * max 0 (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (beta k - z k) 0))
          (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z)) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ Real.sqrt (1 + c ^ 2 + ∑ k : Fin n, (M k) ^ 2) := by
    intro n c t h M alpha beta hc hh hab hM
    classical
    have hcast : ∀ {m : ℕ} (e : m = m) (i : Fin m), Fin.cast e i = i := by
      intro m e i
      exact Fin.ext rfl
    have hsum_id : ∀ {m : ℕ} (v : Fin m → ℝ) (i : Fin m),
        (∑ q : Fin m, (if i = q then (1 : ℝ) else 0) * v q) = v i := by
      intro m v i
      refine (Finset.sum_eq_single i ?_ ?_).trans (by simp)
      · intro q _ hq
        have h1 : ¬ (i = q) := fun h => hq h.symm
        simp [h1]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hnonneg : ∀ (H y : ℝ) (z : Fin n → ℝ), 0 ≤ H → y ∈ Set.Icc (0 : ℝ) 1 →
        (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
        ∀ i : Fin (n + 2),
          0 ≤ (@Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H
                (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z)) i := by
      intro H y z hH hy hz i
      refine Fin.cases ?_ (fun k => ?_) i
      · simpa only [Fin.cons_zero] using hH
      · refine Fin.cases ?_ (fun j => ?_) k
        · simpa only [Fin.cons_succ, Fin.cons_zero] using hy.1
        · simpa only [Fin.cons_succ] using (hz j).1
    by_cases hdeg : c = 0 ∧ ∀ k, M k = 0
    · obtain ⟨hc0, hM0⟩ := hdeg
      let D : ℕ → ℕ := fun _ => n + 2
      let W : (j : ℕ) → Matrix (Fin (D (j + 1))) (Fin (D j)) ℝ := fun j i q => if i = q then 1 else 0
      let b : (j : ℕ) → Fin (D (j + 1)) → ℝ := fun j _ => 0
      let Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN := ⟨2, D, W, b⟩
      refine ⟨Θ, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · intro j _
        show n + 2 ≤ 2 * n + 4
        omega
      · intro H y z hH hy hz
        have hev : Θ.eval (@Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H
                (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z))
              = (@Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H
                (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z)) := by
          have hx := hnonneg H y z hH hy hz
          have hsum : ∀ (j : ℕ) (i : Fin (Θ.dim (j + 1))) (v : Fin (Θ.dim j) → ℝ),
              (∑ q : Fin (Θ.dim j), Θ.weight j i q * v q) = v i := by
            intro j i v
            exact hsum_id v i
          have hbias : ∀ (j : ℕ) (i : Fin (Θ.dim (j + 1))), Θ.bias j i = 0 := by
            intro j i
            rfl
          have hall : ∀ j : ℕ, Θ.evalAux j (@Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H
                (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z))
              = (@Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H
                (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z)) := by
            intro j
            induction j with
            | zero => rfl
            | succ k ih =>
              funext i
              simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux, ih, hsum k i, hbias k i, add_zero]
              by_cases hk : k < Θ.depth
              · simp only [if_pos hk]
                exact le_antisymm (max_le (le_refl _) (hx i)) (le_max_left _ 0)
              · simp only [if_neg hk]
          exact hall (Θ.depth + 1)
        have hq : c * max 0 (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (beta k - z k) 0 = 0 := by
          rw [hc0, Finset.sum_eq_zero (fun k _ => by rw [hM0 k, zero_mul])]
          simp
        have hmH : max H 0 = H := le_antisymm (max_le (le_refl H) hH) (le_max_left H 0)
        funext i
        simp only [hcast, hev, hq, hmH]
      · have hsqrt : Real.sqrt (1 + c ^ 2 + ∑ k : Fin n, (M k) ^ 2) = 1 := by
          simp [hc0, hM0]
        rw [hsqrt]
        have hW : ∀ (j : ℕ) (i : Fin (Θ.dim (j + 1))) (c : Fin (Θ.dim j)),
            Θ.weight j i c = if i = c then (1 : ℝ) else 0 := fun j i c => rfl
        have hid : ∀ (j : ℕ) (I : Finset (Fin (Θ.dim (j + 1)))) (J : Finset (Fin (Θ.dim j))),
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Θ.weight j) I J ≤ 1 := by
          intro j I J
          refine native_cross_statopia_math_node_154337137_0d6ae6e6 (Θ.dim (j + 1)) (Θ.dim j) (Θ.weight j)
            ?_ ?_ ?_ I J
          · intro i c
            by_cases h : i = c
            · exact Or.inr (by rw [hW j i c, if_pos h])
            · exact Or.inl (by rw [hW j i c, if_neg h])
          · intro i c c' hc hc'
            have h1 : i = c := by
              by_contra h
              exact hc (by rw [hW j i c, if_neg h])
            have h2 : i = c' := by
              by_contra h
              exact hc' (by rw [hW j i c', if_neg h])
            exact h1.symm.trans h2
          · intro c i i' hi hi'
            have h1 : i = c := by
              by_contra h
              exact hi (by rw [hW j i c, if_neg h])
            have h2 : i' = c := by
              by_contra h
              exact hi' (by rw [hW j i' c, if_neg h])
            exact h1.trans h2.symm
        have hfac : ∀ j, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ j ≤ 1 := by
          intro j
          refine Real.sSup_le ?_ (by norm_num)
          rintro x ⟨I, J, hI, hJ, rfl⟩
          exact hid j I J
        rw [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct]
        refine Finset.prod_le_one ?_ ?_
        · intro j _
          refine Real.sSup_nonneg ?_
          rintro x ⟨I, J, hI, hJ, rfl⟩
          by_cases hne : I.Nonempty ∧ J.Nonempty
          · rw [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm, if_pos hne]
            exact norm_nonneg _
          · rw [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm, if_neg hne]
        · intro j _
          exact hfac j
    · let s : ℝ := Real.sqrt (1 / 2)
      let Ms : ℝ := Real.sqrt (c ^ 2 + ∑ k : Fin n, (M k) ^ 2)
      let K : ℝ := c * (|t| + 1) + ∑ k : Fin n, M k * max 0 (beta k)
      let D : ℕ → ℕ := fun j =>
        match j with
        | 0 => n + 2
        | 1 => 2 * n + 4
        | 2 => n + 4
        | _ => n + 2
      let src0 : Fin (D 1) → Fin (D 0) := fun i =>
        if h : i.val < n + 2 then ⟨i.val, h⟩
        else if i.val < n + 4 then ⟨1, by show (1 : ℕ) < n + 2; omega⟩
        else ⟨i.val - (n + 2), by
          have hi : i.val < 2 * n + 4 := i.isLt
          show i.val - (n + 2) < n + 2
          omega⟩
      let coef0 : Fin (D 1) → ℝ := fun i =>
        if i.val < n + 2 then 1
        else if i.val = n + 2 then Ms
        else if i.val = n + 3 then -Ms
        else -Ms
      let b0 : Fin (D 1) → ℝ := fun i =>
        if h : i.val < n + 2 then 0
        else if h : i.val = n + 2 then -(Ms * t)
        else if h : i.val = n + 3 then Ms * t
        else Ms * beta ⟨i.val - (n + 4), by
          have hi : i.val < 2 * n + 4 := i.isLt
          show i.val - (n + 4) < n
          omega⟩
      let W0 : Matrix (Fin (D 1)) (Fin (D 0)) ℝ := fun i q =>
        if q = src0 i then coef0 i else 0
      let W1 : Matrix (Fin (D 2)) (Fin (D 1)) ℝ := fun i q =>
        if i.val = 0 then
          ((if q.val = 0 then s else 0)
           - (if q.val = n + 2 then s * c / Ms else 0)
           - (if q.val = n + 3 then s * c / Ms else 0)
           - ∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0))
        else if i.val = 1 then
          ((if q.val = 0 then s else 0)
           + (if q.val = n + 2 then s * c / Ms else 0)
           + (if q.val = n + 3 then s * c / Ms else 0)
           + ∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0))
        else if i.val = 2 then
          (-(if q.val = 0 then s else 0)
           - (if q.val = n + 2 then s * c / Ms else 0)
           - (if q.val = n + 3 then s * c / Ms else 0)
           - ∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0))
        else if i.val = 3 then (if q.val = 1 then 1 else 0)
        else (if q.val = 2 + (i.val - 4) then 1 else 0)
      let b1 : Fin (D 2) → ℝ := fun i =>
        if i.val = 0 then s * (c * (h / 2) + K)
        else if i.val = 1 then -(s * (c * (h / 2)))
        else if i.val = 2 then s * (c * (h / 2))
        else 0
      let W2 : Matrix (Fin (D 3)) (Fin (D 2)) ℝ := fun i q =>
        if i.val = 0 then
          (s * (if q.val = 0 then 1 else 0) + s * (if q.val = 1 then 1 else 0)
            + s * (if q.val = 2 then 1 else 0))
        else if i.val = 1 then (if q.val = 3 then 1 else 0)
        else (if q.val = (i.val - 2) + 4 then 1 else 0)
      let b2 : Fin (D 3) → ℝ := fun i => if i.val = 0 then -(K / 2) else 0
      let Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN := ⟨2, D,
        fun j => match j with
          | 0 => W0
          | 1 => W1
          | 2 => W2
          | _ => 0,
        fun j => match j with
          | 0 => b0
          | 1 => b1
          | 2 => b2
          | _ => 0⟩
      refine ⟨Θ, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · intro j hj
        interval_cases j
        · show n + 2 ≤ 2 * n + 4
          omega
        · show 2 * n + 4 ≤ 2 * n + 4
          omega
        · show n + 4 ≤ 2 * n + 4
          omega
        · show n + 2 ≤ 2 * n + 4
          omega
      · intro H y z hH hy hz
        have hs2 : s * s = 1 / 2 := by
          have h := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num)
          simpa [s, pow_two] using h
        have hMs2 : Ms * Ms = c ^ 2 + ∑ k : Fin n, (M k) ^ 2 := by
          have h := Real.sq_sqrt (show (0 : ℝ) ≤ c ^ 2 + ∑ k : Fin n, (M k) ^ 2 from by positivity)
          simpa [Ms, pow_two] using h
        have hpos : 0 < c ^ 2 + ∑ k : Fin n, (M k) ^ 2 := by
          have hnn : 0 ≤ ∑ k : Fin n, (M k) ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
          rcases lt_or_eq_of_le
            (show (0 : ℝ) ≤ c ^ 2 + ∑ k : Fin n, (M k) ^ 2 by positivity) with h | h
          · exact h
          · exfalso
            apply hdeg
            refine ⟨?_, ?_⟩
            · have hc2 : c ^ 2 = 0 := by nlinarith [sq_nonneg c]
              exact sq_eq_zero_iff.mp hc2
            · intro k
              have hmem : (M k) ^ 2 ≤ ∑ j : Fin n, (M j) ^ 2 :=
                Finset.single_le_sum (fun j _ => sq_nonneg (M j)) (Finset.mem_univ k)
              have hk : (M k) ^ 2 = 0 := by nlinarith
              exact sq_eq_zero_iff.mp hk
        have hMs : 0 < Ms := by
          have hnn : 0 ≤ Ms := by
            show 0 ≤ Real.sqrt (c ^ 2 + ∑ k : Fin n, (M k) ^ 2)
            exact Real.sqrt_nonneg _
          have hne : Ms ≠ 0 := by
            intro h0
            rw [h0, mul_zero] at hMs2
            linarith
          exact lt_of_le_of_ne hnn (Ne.symm hne)
        have hK : 0 ≤ K := by
          have h1 : 0 ≤ c * (|t| + 1) := mul_nonneg hc (by positivity)
          have h2 : 0 ≤ ∑ k : Fin n, M k * max 0 (beta k) :=
            Finset.sum_nonneg (fun k _ => mul_nonneg (hM k) (le_max_left 0 (beta k)))
          show 0 ≤ c * (|t| + 1) + ∑ k : Fin n, M k * max 0 (beta k)
          linarith
        set x : Fin (n + 2) → ℝ := @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H
          (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) with hx
        have hcol : ∀ {m : ℕ} (v : Fin m → ℝ) (s0 : Fin m) (cc : ℝ),
            (∑ q : Fin m, (if q = s0 then cc else 0) * v q) = cc * v s0 := by
          intro m v s0 cc
          refine (Finset.sum_eq_single s0 ?_ ?_).trans ?_
          · intro q _ hq
            rw [if_neg hq, zero_mul]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
          · simp
        have hx0 : x ⟨0, by omega⟩ = H := by
          rw [hx]
          exact Fin.cons_zero _ _
        have hx1 : x (⟨1, by omega⟩ : Fin (n + 2)) = y := by
          rw [hx]
          exact (@Fin.cons_succ (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H
            (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) (0 : Fin (n + 1))).trans
            (@Fin.cons_zero n (fun _ : Fin (n + 1) => ℝ) y z)
        have hxk : ∀ k : Fin n, x (⟨k.val + 2, by omega⟩ : Fin (n + 2)) = z k := by
          intro k
          rw [hx]
          exact (@Fin.cons_succ (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H
            (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) k.succ).trans
            (@Fin.cons_succ n (fun _ : Fin (n + 1) => ℝ) y z k)
        have hL0 : ∀ (i : Fin (Θ.dim 1)),
            Θ.evalAux 1 x i = max (coef0 i * x (src0 i) + b0 i) 0 := by
          intro i
          have hstep : Θ.evalAux 1 x i
              = max ((∑ q : Fin (Θ.dim 0), Θ.weight 0 i q * x q) + Θ.bias 0 i) 0 := rfl
          have h2 : (∑ q : Fin (Θ.dim 0), Θ.weight 0 i q * x q) = coef0 i * x (src0 i) :=
            hcol x (src0 i) (coef0 i)
          rw [hstep, h2]
        have hH1 : Θ.evalAux 1 x (⟨0, by omega⟩ : Fin (2 * n + 4)) = H := by
          rw [hL0]
          have hs : src0 (⟨0, by omega⟩ : Fin (2 * n + 4)) = (⟨0, by omega⟩ : Fin (n + 2)) := by
            dsimp only [src0]
            exact dif_pos (by omega : (0 : ℕ) < n + 2)
          have hc : coef0 (⟨0, by omega⟩ : Fin (2 * n + 4)) = 1 := by
            dsimp only [coef0]
            exact if_pos (by omega : (0 : ℕ) < n + 2)
          have hb : b0 (⟨0, by omega⟩ : Fin (2 * n + 4)) = 0 := by
            dsimp only [b0]
            exact dif_pos (by omega : (0 : ℕ) < n + 2)
          rw [hs, hc, hb, hx0, one_mul, add_zero]
          exact le_antisymm (max_le (le_refl H) hH) (le_max_left H 0)
        have hmulmax : ∀ (a b : ℝ), 0 ≤ a → a * max b 0 = max (a * b) 0 := by
          intro a b ha
          rcases le_total 0 b with hb | hb
          · have h1 : max b 0 = b := le_antisymm (max_le (le_refl b) hb) (le_max_left b 0)
            have h2 : max (a * b) 0 = a * b :=
              le_antisymm (max_le (le_refl (a * b)) (mul_nonneg ha hb)) (le_max_left (a * b) 0)
            rw [h1, h2]
          · have h1 : max b 0 = 0 := le_antisymm (max_le hb (le_refl 0)) (le_max_right b 0)
            have h2 : max (a * b) 0 = 0 :=
              le_antisymm (max_le (mul_nonpos_of_nonneg_of_nonpos ha hb) (le_refl 0))
                (le_max_right (a * b) 0)
            rw [h1, h2, mul_zero]
        have hY1 : Θ.evalAux 1 x (⟨1, by omega⟩ : Fin (2 * n + 4)) = y := by
          rw [hL0]
          have hs : src0 (⟨1, by omega⟩ : Fin (2 * n + 4)) = (⟨1, by omega⟩ : Fin (n + 2)) := by
            dsimp only [src0]
            exact dif_pos (by omega : (1 : ℕ) < n + 2)
          have hc : coef0 (⟨1, by omega⟩ : Fin (2 * n + 4)) = 1 := by
            dsimp only [coef0]
            exact if_pos (by omega : (1 : ℕ) < n + 2)
          have hb : b0 (⟨1, by omega⟩ : Fin (2 * n + 4)) = 0 := by
            dsimp only [b0]
            exact dif_pos (by omega : (1 : ℕ) < n + 2)
          rw [hs, hc, hb, hx1, one_mul, add_zero]
          exact le_antisymm (max_le (le_refl y) hy.1) (le_max_left y 0)
        have hZ : ∀ k : Fin n,
            Θ.evalAux 1 x (⟨k.val + 2, by omega⟩ : Fin (2 * n + 4)) = z k := by
          intro k
          rw [hL0]
          have hs : src0 (⟨k.val + 2, by omega⟩ : Fin (2 * n + 4))
              = (⟨k.val + 2, by omega⟩ : Fin (n + 2)) := by
            dsimp only [src0]
            exact dif_pos (by omega : k.val + 2 < n + 2)
          have hc : coef0 (⟨k.val + 2, by omega⟩ : Fin (2 * n + 4)) = 1 := by
            dsimp only [coef0]
            exact if_pos (by omega : k.val + 2 < n + 2)
          have hb : b0 (⟨k.val + 2, by omega⟩ : Fin (2 * n + 4)) = 0 := by
            dsimp only [b0]
            exact dif_pos (by omega : k.val + 2 < n + 2)
          rw [hs, hc, hb, hxk k, one_mul, add_zero]
          exact le_antisymm (max_le (le_refl (z k)) (hz k).1) (le_max_left (z k) 0)
        have hUp : Θ.evalAux 1 x (⟨n + 2, by omega⟩ : Fin (2 * n + 4)) = Ms * max (y - t) 0 := by
          rw [hL0]
          have hs : src0 (⟨n + 2, by omega⟩ : Fin (2 * n + 4)) = (⟨1, by omega⟩ : Fin (n + 2)) := by
            dsimp only [src0]
            rw [dif_neg (by omega : ¬ ((n + 2 : ℕ) < n + 2)),
              if_pos (by omega : (n + 2 : ℕ) < n + 4)]
          have hc : coef0 (⟨n + 2, by omega⟩ : Fin (2 * n + 4)) = Ms := by
            dsimp only [coef0]
            rw [if_neg (by omega : ¬ ((n + 2 : ℕ) < n + 2)), if_pos rfl]
          have hb : b0 (⟨n + 2, by omega⟩ : Fin (2 * n + 4)) = -(Ms * t) := by
            dsimp only [b0]
            rw [dif_neg (by omega : ¬ ((n + 2 : ℕ) < n + 2)), dif_pos rfl]
          rw [hs, hc, hb, hx1]
          have he : Ms * y + -(Ms * t) = Ms * (y - t) := by ring
          rw [he, ← hmulmax Ms (y - t) hMs.le]
        have hUm : Θ.evalAux 1 x (⟨n + 3, by omega⟩ : Fin (2 * n + 4)) = Ms * max (t - y) 0 := by
          rw [hL0]
          have hs : src0 (⟨n + 3, by omega⟩ : Fin (2 * n + 4)) = (⟨1, by omega⟩ : Fin (n + 2)) := by
            dsimp only [src0]
            rw [dif_neg (by omega : ¬ ((n + 3 : ℕ) < n + 2)),
              if_pos (by omega : (n + 3 : ℕ) < n + 4)]
          have hc : coef0 (⟨n + 3, by omega⟩ : Fin (2 * n + 4)) = -Ms := by
            dsimp only [coef0]
            rw [if_neg (by omega : ¬ ((n + 3 : ℕ) < n + 2)),
              if_neg (by omega : ¬ ((n + 3 : ℕ) = n + 2)), if_pos rfl]
          have hb : b0 (⟨n + 3, by omega⟩ : Fin (2 * n + 4)) = Ms * t := by
            dsimp only [b0]
            rw [dif_neg (by omega : ¬ ((n + 3 : ℕ) < n + 2)),
              dif_neg (by omega : ¬ ((n + 3 : ℕ) = n + 2)), dif_pos rfl]
          rw [hs, hc, hb, hx1]
          have he : -Ms * y + Ms * t = Ms * (t - y) := by ring
          rw [he, ← hmulmax Ms (t - y) hMs.le]
        have hV : ∀ k : Fin n,
            Θ.evalAux 1 x (⟨n + 4 + k.val, by omega⟩ : Fin (2 * n + 4))
              = Ms * max (beta k - z k) 0 := by
          intro k
          rw [hL0]
          have hs : src0 (⟨n + 4 + k.val, by omega⟩ : Fin (2 * n + 4))
              = (⟨k.val + 2, by omega⟩ : Fin (n + 2)) := by
            dsimp only [src0]
            rw [dif_neg (by omega : ¬ (n + 4 + k.val < n + 2)),
              if_neg (by omega : ¬ (n + 4 + k.val < n + 4))]
            refine Fin.ext ?_
            show n + 4 + k.val - (n + 2) = k.val + 2
            omega
          have hc : coef0 (⟨n + 4 + k.val, by omega⟩ : Fin (2 * n + 4)) = -Ms := by
            dsimp only [coef0]
            rw [if_neg (by omega : ¬ (n + 4 + k.val < n + 2)),
              if_neg (by omega : ¬ (n + 4 + k.val = n + 2)),
              if_neg (by omega : ¬ (n + 4 + k.val = n + 3))]
          have hb : b0 (⟨n + 4 + k.val, by omega⟩ : Fin (2 * n + 4)) = Ms * beta k := by
            dsimp only [b0]
            rw [dif_neg (by omega : ¬ (n + 4 + k.val < n + 2)),
              dif_neg (by omega : ¬ (n + 4 + k.val = n + 2)),
              dif_neg (by omega : ¬ (n + 4 + k.val = n + 3))]
            rw [show (⟨n + 4 + k.val - (n + 4), by omega⟩ : Fin n) = k from by
              refine Fin.ext ?_
              show n + 4 + k.val - (n + 4) = k.val
              omega]
          rw [hs, hc, hb, hxk k]
          have he : -Ms * z k + Ms * beta k = Ms * (beta k - z k) := by ring
          rw [he, ← hmulmax Ms (beta k - z k) hMs.le]
        let qbar : ℝ := c * (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (beta k - z k) 0
        have hspos : 0 ≤ s := by
          show 0 ≤ Real.sqrt (1 / 2)
          exact Real.sqrt_nonneg _
        have habsty : |y - t| ≤ 1 + |t| := by
          have h3 : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
          refine abs_le.mpr ⟨?_, ?_⟩
          · linarith [le_abs_self t, neg_abs_le y, h3]
          · linarith [neg_abs_le t, le_abs_self y, h3]
        have hsum_le : (∑ k : Fin n, M k * max (beta k - z k) 0) ≤
            ∑ k : Fin n, M k * max 0 (beta k) :=
          Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left
            (max_le (le_trans (by linarith [(hz k).1]) (le_max_right 0 (beta k)))
              (le_max_left 0 (beta k))) (hM k))
        have hHqK : 0 ≤ H + qbar + K := by
          have hX : 0 ≤ h / 2 - |y - t| + (|t| + 1) := by linarith
          have hm := mul_nonneg hc hX
          have hcq : -c * (|t| + 1) ≤ c * (h / 2 - |y - t|) := by nlinarith [hm]
          show 0 ≤ H + (c * (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (beta k - z k) 0)
            + (c * (|t| + 1) + ∑ k : Fin n, M k * max 0 (beta k))
          linarith
        have hdim1 : Θ.dim 1 = 2 * n + 4 := rfl
        have hL1 : ∀ (i : Fin (n + 4)),
            Θ.evalAux 2 x i
              = max ((∑ q : Fin (2 * n + 4), W1 i q * Θ.evalAux 1 x q) + b1 i) 0 := by
          intro i
          have hstep : Θ.evalAux 2 x i
              = max ((∑ q : Fin (Θ.dim 1), Θ.weight 1 i q * Θ.evalAux 1 x q) + Θ.bias 1 i) 0 := rfl
          exact hstep
        have hcolv : ∀ {m : ℕ} (v : Fin m → ℝ) (c0 : ℕ) (hc0 : c0 < m) (cc : ℝ),
            (∑ q : Fin m, (if q.val = c0 then cc else 0) * v q) = cc * v ⟨c0, hc0⟩ := by
          intro m v c0 hc0 cc
          refine (Finset.sum_eq_single (⟨c0, hc0⟩ : Fin m) ?_ ?_).trans ?_
          · intro q _ hq
            have hqc : q.val ≠ c0 := by
              intro h
              exact hq (Fin.ext (by simpa using h))
            rw [if_neg hqc, zero_mul]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
          · simp
        have hcolvk : ∀ {m : ℕ} (v : Fin m → ℝ) (f : Fin n → ℕ) (hf : ∀ k, f k < m)
            (g : Fin n → ℝ),
            (∑ q : Fin m, (∑ k : Fin n, (if q.val = f k then g k else 0)) * v q)
              = ∑ k : Fin n, g k * v ⟨f k, hf k⟩ := by
          intro m v f hf g
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun k _ => hcolv v (f k) (hf k) (g k))
        have hYp : Θ.evalAux 2 x (⟨3, by omega⟩ : Fin (n + 4)) = y := by
          rw [hL1]
          have hW : ∀ q : Fin (2 * n + 4), W1 (⟨3, by omega⟩ : Fin (n + 4)) q
              = (if q.val = 1 then (1 : ℝ) else 0) := by
            intro q
            dsimp only [W1]
            rw [if_neg (by omega : ¬ ((3 : ℕ) = 0)), if_neg (by omega : ¬ ((3 : ℕ) = 1)),
              if_neg (by omega : ¬ ((3 : ℕ) = 2)), if_pos rfl]
          have hb : b1 (⟨3, by omega⟩ : Fin (n + 4)) = 0 := by
            dsimp only [b1]
            rw [if_neg (by omega : ¬ ((3 : ℕ) = 0)), if_neg (by omega : ¬ ((3 : ℕ) = 1)),
              if_neg (by omega : ¬ ((3 : ℕ) = 2))]
          have hsum : (∑ q : Fin (2 * n + 4),
              W1 (⟨3, by omega⟩ : Fin (n + 4)) q * Θ.evalAux 1 x q)
              = Θ.evalAux 1 x (⟨1, by omega⟩ : Fin (2 * n + 4)) := by
            rw [Finset.sum_congr rfl (fun q _ => by rw [hW q]),
              hcolv (Θ.evalAux 1 x) 1 (by rw [hdim1]; omega) 1, one_mul]
          rw [hsum, hb, hY1, add_zero]
          exact le_antisymm (max_le (le_refl y) hy.1) (le_max_left y 0)
        have hZp : ∀ k : Fin n,
            Θ.evalAux 2 x (⟨4 + k.val, by omega⟩ : Fin (n + 4)) = z k := by
          intro k
          rw [hL1]
          have hW : ∀ q : Fin (2 * n + 4), W1 (⟨4 + k.val, by omega⟩ : Fin (n + 4)) q
              = (if q.val = k.val + 2 then (1 : ℝ) else 0) := by
            intro q
            dsimp only [W1]
            rw [if_neg (by omega : ¬ (4 + k.val = 0)), if_neg (by omega : ¬ (4 + k.val = 1)),
              if_neg (by omega : ¬ (4 + k.val = 2)), if_neg (by omega : ¬ (4 + k.val = 3))]
            rw [show (4 + k.val) - 4 = k.val from by omega]
            rw [show 2 + k.val = k.val + 2 from by omega]
          have hb : b1 (⟨4 + k.val, by omega⟩ : Fin (n + 4)) = 0 := by
            dsimp only [b1]
            rw [if_neg (by omega : ¬ (4 + k.val = 0)), if_neg (by omega : ¬ (4 + k.val = 1)),
              if_neg (by omega : ¬ (4 + k.val = 2))]
          have hsum : (∑ q : Fin (2 * n + 4),
              W1 (⟨4 + k.val, by omega⟩ : Fin (n + 4)) q * Θ.evalAux 1 x q)
              = Θ.evalAux 1 x (⟨k.val + 2, by omega⟩ : Fin (2 * n + 4)) := by
            rw [Finset.sum_congr rfl (fun q _ => by rw [hW q]),
              hcolv (Θ.evalAux 1 x) (k.val + 2) (by rw [hdim1]; omega) 1, one_mul]
          rw [hsum, hb, hZ k, add_zero]
          exact le_antisymm (max_le (le_refl (z k)) (hz k).1) (le_max_left (z k) 0)
        have habsform : ∀ a : ℝ, max a 0 + max (-a) 0 = |a| := by
          intro a
          rcases le_total 0 a with ha | ha
          · have h1 : max a 0 = a := le_antisymm (max_le (le_refl a) ha) (le_max_left a 0)
            have h2 : max (-a) 0 = 0 :=
              le_antisymm (max_le (by linarith) (le_refl 0)) (le_max_right (-a) 0)
            rw [h1, h2, add_zero, abs_of_nonneg ha]
          · have h1 : max a 0 = 0 := le_antisymm (max_le ha (le_refl 0)) (le_max_right a 0)
            have h2 : max (-a) 0 = -a :=
              le_antisymm (max_le (le_refl (-a)) (by linarith)) (le_max_left (-a) 0)
            rw [h1, h2, zero_add, abs_of_nonpos ha]
        have hUU : Θ.evalAux 1 x (⟨n + 2, by omega⟩ : Fin (2 * n + 4))
            + Θ.evalAux 1 x (⟨n + 3, by omega⟩ : Fin (2 * n + 4)) = Ms * |y - t| := by
          rw [hUp, hUm]
          have h1 : max (y - t) 0 + max (t - y) 0 = |y - t| := by
            have h := habsform (y - t)
            rwa [show -(y - t) = t - y from by ring] at h
          have h2 : Ms * max (y - t) 0 + Ms * max (t - y) 0
              = Ms * (max (y - t) 0 + max (t - y) 0) := by ring
          rw [h2, h1]
        have hcancel : ∀ (a A : ℝ), (a / Ms) * (Ms * A) = a * A := by
          intro a A
          rw [← mul_assoc, div_mul_cancel₀ a (ne_of_gt hMs)]
        have hrow1 : ∀ q : Fin (2 * n + 4),
            W1 (⟨1, by omega⟩ : Fin (n + 4)) q * Θ.evalAux 1 x q
            = ((if q.val = 0 then s else 0) + (if q.val = n + 2 then s * c / Ms else 0)
                + (if q.val = n + 3 then s * c / Ms else 0)
                + ∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0))
              * Θ.evalAux 1 x q := by
          intro q
          dsimp only [W1]
          rw [if_neg (by omega : ¬ ((1 : ℕ) = 0)), if_pos rfl]
        have hsum1 : (∑ q : Fin (2 * n + 4), W1 (⟨1, by omega⟩ : Fin (n + 4)) q * Θ.evalAux 1 x q)
            = s * H + s * c * |y - t| + s * ∑ k : Fin n, M k * max (beta k - z k) 0 := by
          rw [Finset.sum_congr rfl (fun q _ => hrow1 q)]
          simp only [add_mul]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            hcolv (Θ.evalAux 1 x) 0 (by omega) s,
            hcolv (Θ.evalAux 1 x) (n + 2) (by omega) (s * c / Ms),
            hcolv (Θ.evalAux 1 x) (n + 3) (by omega) (s * c / Ms),
            hcolvk (Θ.evalAux 1 x) (fun k => n + 4 + k.val)
              (fun k => by show n + 4 + k.val < 2 * n + 4; omega)
              (fun k => s * M k / Ms)]
          rw [Finset.sum_congr rfl (fun k _ => by rw [hV k]), hH1]
          have hupd : s * H + (s * c / Ms) * Θ.evalAux 1 x (⟨n + 2, by omega⟩ : Fin (2 * n + 4))
              + (s * c / Ms) * Θ.evalAux 1 x (⟨n + 3, by omega⟩ : Fin (2 * n + 4))
              = s * H + s * c * |y - t| := by
            have h1 : s * H + (s * c / Ms) * Θ.evalAux 1 x (⟨n + 2, by omega⟩ : Fin (2 * n + 4))
                + (s * c / Ms) * Θ.evalAux 1 x (⟨n + 3, by omega⟩ : Fin (2 * n + 4))
                = s * H + ((s * c / Ms) * Θ.evalAux 1 x (⟨n + 2, by omega⟩ : Fin (2 * n + 4))
                  + (s * c / Ms) * Θ.evalAux 1 x (⟨n + 3, by omega⟩ : Fin (2 * n + 4))) := by ring
            rw [h1, ← mul_add, hUU, hcancel (s * c) (|y - t|)]
          have hst : (∑ k : Fin n, (s * M k / Ms) * (Ms * max (beta k - z k) 0))
              = s * ∑ k : Fin n, M k * max (beta k - z k) 0 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun k _ => by rw [hcancel (s * M k)]; ring)
          rw [hupd, hst]
        have hB2 : Θ.evalAux 2 x (⟨1, by omega⟩ : Fin (n + 4)) = s * max (H - qbar) 0 := by
          rw [hL1]
          have hb : b1 (⟨1, by omega⟩ : Fin (n + 4)) = -(s * (c * (h / 2))) := by
            dsimp only [b1]
            rw [if_neg (by omega : ¬ ((1 : ℕ) = 0)), if_pos rfl]
          rw [hsum1, hb]
          have harith : s * H + s * c * |y - t| + s * ∑ k : Fin n, M k * max (beta k - z k) 0
              + -(s * (c * (h / 2))) = s * (H - qbar) := by
            show s * H + s * c * |y - t| + s * ∑ k : Fin n, M k * max (beta k - z k) 0
                + -(s * (c * (h / 2)))
              = s * (H - (c * (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (beta k - z k) 0))
            ring
          rw [harith, ← hmulmax s (H - qbar) hspos]
        have hrow0 : ∀ q : Fin (2 * n + 4),
            W1 (⟨0, by omega⟩ : Fin (n + 4)) q * Θ.evalAux 1 x q
            = ((if q.val = 0 then s else 0) - (if q.val = n + 2 then s * c / Ms else 0)
                - (if q.val = n + 3 then s * c / Ms else 0)
                - ∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0))
              * Θ.evalAux 1 x q := by
          intro q
          dsimp only [W1]
          rw [if_pos rfl]
        have hsum0 : (∑ q : Fin (2 * n + 4), W1 (⟨0, by omega⟩ : Fin (n + 4)) q * Θ.evalAux 1 x q)
            = s * H - s * c * |y - t| - s * ∑ k : Fin n, M k * max (beta k - z k) 0 := by
          rw [Finset.sum_congr rfl (fun q _ => hrow0 q)]
          simp only [sub_mul]
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
            hcolv (Θ.evalAux 1 x) 0 (by omega) s,
            hcolv (Θ.evalAux 1 x) (n + 2) (by omega) (s * c / Ms),
            hcolv (Θ.evalAux 1 x) (n + 3) (by omega) (s * c / Ms),
            hcolvk (Θ.evalAux 1 x) (fun k => n + 4 + k.val)
              (fun k => by show n + 4 + k.val < 2 * n + 4; omega)
              (fun k => s * M k / Ms)]
          rw [Finset.sum_congr rfl (fun k _ => by rw [hV k]), hH1]
          have hupd : s * H - (s * c / Ms) * Θ.evalAux 1 x (⟨n + 2, by omega⟩ : Fin (2 * n + 4))
              - (s * c / Ms) * Θ.evalAux 1 x (⟨n + 3, by omega⟩ : Fin (2 * n + 4))
              = s * H - s * c * |y - t| := by
            have h1 : s * H - (s * c / Ms) * Θ.evalAux 1 x (⟨n + 2, by omega⟩ : Fin (2 * n + 4))
                - (s * c / Ms) * Θ.evalAux 1 x (⟨n + 3, by omega⟩ : Fin (2 * n + 4))
                = s * H - ((s * c / Ms) * Θ.evalAux 1 x (⟨n + 2, by omega⟩ : Fin (2 * n + 4))
                  + (s * c / Ms) * Θ.evalAux 1 x (⟨n + 3, by omega⟩ : Fin (2 * n + 4))) := by ring
            rw [h1, ← mul_add, hUU, hcancel (s * c) (|y - t|)]
          have hst : (∑ k : Fin n, (s * M k / Ms) * (Ms * max (beta k - z k) 0))
              = s * ∑ k : Fin n, M k * max (beta k - z k) 0 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun k _ => by rw [hcancel (s * M k)]; ring)
          rw [hupd, hst]
        have hB1 : Θ.evalAux 2 x (⟨0, by omega⟩ : Fin (n + 4)) = s * (H + qbar + K) := by
          rw [hL1]
          have hb : b1 (⟨0, by omega⟩ : Fin (n + 4)) = s * (c * (h / 2) + K) := by
            dsimp only [b1]
            rw [if_pos rfl]
          rw [hsum0, hb]
          have harith : s * H - s * c * |y - t| - s * ∑ k : Fin n, M k * max (beta k - z k) 0
              + s * (c * (h / 2) + K) = s * (H + qbar + K) := by
            show s * H - s * c * |y - t| - s * ∑ k : Fin n, M k * max (beta k - z k) 0
                + s * (c * (h / 2) + K)
              = s * (H + (c * (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (beta k - z k) 0)
                + (c * (|t| + 1) + ∑ k : Fin n, M k * max 0 (beta k)))
            ring
          rw [harith]
          exact le_antisymm (max_le (le_refl _) (mul_nonneg hspos hHqK)) (le_max_left _ 0)
        have hrow2 : ∀ q : Fin (2 * n + 4),
            W1 (⟨2, by omega⟩ : Fin (n + 4)) q = -W1 (⟨1, by omega⟩ : Fin (n + 4)) q := by
          intro q
          dsimp only [W1]
          rw [if_neg (by omega : ¬ ((2 : ℕ) = 0)), if_neg (by omega : ¬ ((2 : ℕ) = 1)),
            if_pos rfl, if_neg (by omega : ¬ ((1 : ℕ) = 0)), if_pos rfl]
          ring
        have hsum2 : (∑ q : Fin (2 * n + 4), W1 (⟨2, by omega⟩ : Fin (n + 4)) q * Θ.evalAux 1 x q)
            = -(∑ q : Fin (2 * n + 4),
                W1 (⟨1, by omega⟩ : Fin (n + 4)) q * Θ.evalAux 1 x q) := by
          rw [show (∑ q : Fin (2 * n + 4), W1 (⟨2, by omega⟩ : Fin (n + 4)) q * Θ.evalAux 1 x q)
              = ∑ q : Fin (2 * n + 4),
                  -(W1 (⟨1, by omega⟩ : Fin (n + 4)) q * Θ.evalAux 1 x q) from
            Finset.sum_congr rfl (fun q _ => by rw [hrow2 q]; ring)]
          rw [Finset.sum_neg_distrib]
        have hB3 : Θ.evalAux 2 x (⟨2, by omega⟩ : Fin (n + 4)) = s * max (qbar - H) 0 := by
          rw [hL1]
          have hb : b1 (⟨2, by omega⟩ : Fin (n + 4)) = s * (c * (h / 2)) := by
            dsimp only [b1]
            rw [if_neg (by omega : ¬ ((2 : ℕ) = 0)), if_neg (by omega : ¬ ((2 : ℕ) = 1)),
              if_pos rfl]
          rw [hsum2, hsum1, hb]
          have harith : -(s * H + s * c * |y - t| + s * ∑ k : Fin n, M k * max (beta k - z k) 0)
              + s * (c * (h / 2)) = s * (qbar - H) := by
            show -(s * H + s * c * |y - t| + s * ∑ k : Fin n, M k * max (beta k - z k) 0)
                + s * (c * (h / 2))
              = s * ((c * (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (beta k - z k) 0) - H)
            ring
          rw [harith, ← hmulmax s (qbar - H) hspos]
        have hdim2 : Θ.dim 2 = n + 4 := rfl
        have hL2 : ∀ (i : Fin (n + 2)),
            Θ.evalAux 3 x i
              = (∑ q : Fin (n + 4), W2 i q * Θ.evalAux 2 x q) + b2 i := by
          intro i
          have hstep : Θ.evalAux 3 x i
              = (∑ q : Fin (Θ.dim 2), Θ.weight 2 i q * Θ.evalAux 2 x q) + Θ.bias 2 i := rfl
          exact hstep
        have hmaxabs : ∀ a b : ℝ, (a + b) / 2 + |a - b| / 2 = max a b := by
          intro a b
          rcases le_total b a with h | h
          · have h1 : max a b = a := le_antisymm (max_le (le_refl a) h) (le_max_left a b)
            have h2 : |a - b| = a - b := abs_of_nonneg (by linarith)
            rw [h1, h2]
            ring
          · have h1 : max a b = b := le_antisymm (max_le h (le_refl b)) (le_max_right a b)
            have h2 : |a - b| = -(a - b) := abs_of_nonpos (by linarith)
            rw [h1, h2]
            ring
        have hout1 : Θ.evalAux 3 x (⟨1, by omega⟩ : Fin (n + 2)) = y := by
          rw [hL2]
          have hW : ∀ q : Fin (n + 4), W2 (⟨1, by omega⟩ : Fin (n + 2)) q
              = (if q.val = 3 then (1 : ℝ) else 0) := by
            intro q
            dsimp only [W2]
            rw [if_neg (by omega : ¬ ((1 : ℕ) = 0)), if_pos rfl]
          have hb : b2 (⟨1, by omega⟩ : Fin (n + 2)) = 0 := by
            dsimp only [b2]
            rw [if_neg (by omega : ¬ ((1 : ℕ) = 0))]
          have hsum : (∑ q : Fin (n + 4), W2 (⟨1, by omega⟩ : Fin (n + 2)) q * Θ.evalAux 2 x q)
              = Θ.evalAux 2 x (⟨3, by omega⟩ : Fin (n + 4)) := by
            rw [Finset.sum_congr rfl (fun q _ => by rw [hW q]),
              hcolv (Θ.evalAux 2 x) 3 (by rw [hdim2]; omega) 1, one_mul]
          rw [hsum, hb, hYp, add_zero]
        have houtk : ∀ k : Fin n,
            Θ.evalAux 3 x (⟨k.val + 2, by omega⟩ : Fin (n + 2)) = z k := by
          intro k
          rw [hL2]
          have hW : ∀ q : Fin (n + 4), W2 (⟨k.val + 2, by omega⟩ : Fin (n + 2)) q
              = (if q.val = 4 + k.val then (1 : ℝ) else 0) := by
            intro q
            dsimp only [W2]
            rw [if_neg (by omega : ¬ (k.val + 2 = 0)), if_neg (by omega : ¬ (k.val + 2 = 1))]
            rw [show (k.val + 2) - 2 + 4 = 4 + k.val from by omega]
          have hb : b2 (⟨k.val + 2, by omega⟩ : Fin (n + 2)) = 0 := by
            dsimp only [b2]
            rw [if_neg (by omega : ¬ (k.val + 2 = 0))]
          have hsum : (∑ q : Fin (n + 4),
              W2 (⟨k.val + 2, by omega⟩ : Fin (n + 2)) q * Θ.evalAux 2 x q)
              = Θ.evalAux 2 x (⟨4 + k.val, by omega⟩ : Fin (n + 4)) := by
            rw [Finset.sum_congr rfl (fun q _ => by rw [hW q]),
              hcolv (Θ.evalAux 2 x) (4 + k.val) (by rw [hdim2]; omega) 1, one_mul]
          rw [hsum, hb, hZp k, add_zero]
        have hrowW2 : ∀ q : Fin (n + 4),
            W2 (⟨0, by omega⟩ : Fin (n + 2)) q * Θ.evalAux 2 x q
            = ((if q.val = 0 then s else 0) + (if q.val = 1 then s else 0)
                + (if q.val = 2 then s else 0)) * Θ.evalAux 2 x q := by
          intro q
          dsimp only [W2]
          rw [if_pos rfl]
          congr 1
          by_cases h0 : q.val = 0 <;> by_cases h1 : q.val = 1 <;> by_cases h2 : q.val = 2 <;>
            simp [h0, h1, h2]
        have hout0 : Θ.evalAux 3 x (⟨0, by omega⟩ : Fin (n + 2))
            = max H (c * max 0 (h / 2 - |y - t|)
                - ∑ k : Fin n, M k * max (beta k - z k) 0) := by
          rw [hL2]
          have hb : b2 (⟨0, by omega⟩ : Fin (n + 2)) = -(K / 2) := by
            dsimp only [b2]
            rw [if_pos rfl]
          have hsum : (∑ q : Fin (n + 4), W2 (⟨0, by omega⟩ : Fin (n + 2)) q * Θ.evalAux 2 x q)
              = s * Θ.evalAux 2 x (⟨0, by omega⟩ : Fin (n + 4))
                + s * Θ.evalAux 2 x (⟨1, by omega⟩ : Fin (n + 4))
                + s * Θ.evalAux 2 x (⟨2, by omega⟩ : Fin (n + 4)) := by
            rw [Finset.sum_congr rfl (fun q _ => hrowW2 q)]
            simp only [add_mul]
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
              hcolv (Θ.evalAux 2 x) 0 (by rw [hdim2]; omega) s,
              hcolv (Θ.evalAux 2 x) 1 (by rw [hdim2]; omega) s,
              hcolv (Θ.evalAux 2 x) 2 (by rw [hdim2]; omega) s]
          rw [hsum, hb, hB1, hB2, hB3]
          have eabs : max (H - qbar) 0 + max (qbar - H) 0 = |H - qbar| := by
            have h := habsform (H - qbar)
            rwa [show -(H - qbar) = qbar - H from by ring] at h
          have key : s * (s * (H + qbar + K)) + s * (s * max (H - qbar) 0)
              + s * (s * max (qbar - H) 0) + -(K / 2) = max H qbar := by
            have h1 : s * (s * (H + qbar + K)) = (1 / 2) * (H + qbar + K) := by
              rw [← mul_assoc, hs2]
            have h2 : s * (s * max (H - qbar) 0) = (1 / 2) * max (H - qbar) 0 := by
              rw [← mul_assoc, hs2]
            have h3 : s * (s * max (qbar - H) 0) = (1 / 2) * max (qbar - H) 0 := by
              rw [← mul_assoc, hs2]
            rw [h1, h2, h3]
            rw [show (1 / 2) * (H + qbar + K) + (1 / 2) * max (H - qbar) 0
                  + (1 / 2) * max (qbar - H) 0 + -(K / 2)
                = (1 / 2) * (H + qbar + K)
                  + ((1 / 2) * max (H - qbar) 0 + (1 / 2) * max (qbar - H) 0)
                  + -(K / 2) from by ring]
            rw [show (1 / 2) * max (H - qbar) 0 + (1 / 2) * max (qbar - H) 0
                = (1 / 2) * |H - qbar| from by rw [← mul_add, eabs]]
            rw [← hmaxabs H qbar]
            ring
          rw [key]
          show max H (c * (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (beta k - z k) 0)
            = max H (c * max 0 (h / 2 - |y - t|)
                - ∑ k : Fin n, M k * max (beta k - z k) 0)
          rcases le_total 0 (h / 2 - |y - t|) with hτ | hτ
          · have h1 : max 0 (h / 2 - |y - t|) = h / 2 - |y - t| :=
              le_antisymm (max_le hτ (le_refl (h / 2 - |y - t|))) (le_max_right 0 _)
            rw [h1]
          · have h1 : max 0 (h / 2 - |y - t|) = 0 :=
              le_antisymm (max_le (le_refl 0) hτ) (le_max_left 0 _)
            rw [h1, mul_zero, zero_sub]
            have hτc : c * (h / 2 - |y - t|) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc hτ
            have hS : 0 ≤ ∑ k : Fin n, M k * max (beta k - z k) 0 :=
              Finset.sum_nonneg (fun k _ => mul_nonneg (hM k) (le_max_right _ 0))
            have hq1 : c * (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (beta k - z k) 0 ≤ H := by
              linarith
            have hm1 : max H (c * (h / 2 - |y - t|)
                - ∑ k : Fin n, M k * max (beta k - z k) 0) = H :=
              le_antisymm (max_le (le_refl H) hq1) (le_max_left H _)
            have hm2 : max H (-∑ k : Fin n, M k * max (beta k - z k) 0) = H :=
              le_antisymm (max_le (le_refl H) (by linarith)) (le_max_left H _)
            rw [hm1, hm2]
        funext i
        simp only [hcast]
        show Θ.evalAux 3 x i = (@Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ)
          (max H (c * max 0 (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (beta k - z k) 0))
          (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z)) i
        refine Fin.cases ?_ (fun j => ?_) i
        · refine hout0.trans ?_
          exact (@Fin.cons_zero (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ)
            (max H (c * max 0 (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (beta k - z k) 0))
            (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z)).symm
        · refine Fin.cases ?_ (fun k => ?_) j
          · refine hout1.trans ?_
            refine (@Fin.cons_zero n (fun _ : Fin (n + 1) => ℝ) y z).symm.trans ?_
            exact (@Fin.cons_succ (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ)
              (max H (c * max 0 (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (beta k - z k) 0))
              (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) (0 : Fin (n + 1))).symm
          · refine (houtk k).trans ?_
            refine (@Fin.cons_succ n (fun _ : Fin (n + 1) => ℝ) y z k).symm.trans ?_
            exact (@Fin.cons_succ (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ)
              (max H (c * max 0 (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (beta k - z k) 0))
              (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) k.succ).symm
      · refine native_cross_statopia_math_node_392879283_d56da29a n c t h M alpha beta hc hh hM hdeg Θ s Ms K
          rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_
        · intro i q
          simp only [hcast]
          dsimp only [Θ, W0, src0, coef0]
          rfl
        · intro i
          simp only [hcast]
          dsimp only [Θ, b0]
        · intro i q
          simp only [hcast]
          dsimp only [Θ, W1]
        · intro i
          simp only [hcast]
          dsimp only [Θ, b1]
        · intro i q
          simp only [hcast]
          dsimp only [Θ, W2]
        · intro i
          simp only [hcast]
          dsimp only [Θ, b2]
  have native_cross_statopia_math_node_345257967_9aa4331d : ∀ (n : ℕ) (B : ℝ) (α β : Fin n → ℝ)
    (hR : (∑ k : Fin n, (B / (β k - α k)) ^ 2) ≠ 0),
    (let R : Fin n → ℝ := fun k => B / (β k - α k)
     let Rs : ℝ := Real.sqrt (∑ k : Fin n, R k ^ 2)
     let s : ℝ := Real.sqrt (1 / 2)
     let M1 : Fin (n + n + 1) → ℝ :=
       Fin.cons s (Fin.append (fun _ : Fin n => (0 : ℝ)) (fun k => s * (R k / Rs)))
     let M2 : Fin (n + n + 1) → ℝ :=
       Fin.cons s (Fin.append (fun _ : Fin n => (0 : ℝ)) (fun k => -(s * (R k / Rs))))
     let M3 : Fin (n + n + 1) → ℝ := fun q => -(M2 q)
     let carry : Fin n → Fin (n + n + 1) → ℝ :=
       fun k q => if q = Fin.succ (Fin.castAdd n k) then (1 : ℝ) else 0
     let W1 : Matrix (Fin (3 + n)) (Fin (n + n + 1)) ℝ :=
       Fin.append (fun i : Fin 3 => if i = 0 then M1 else if i = 1 then M2 else M3) carry
     ∀ (I : Finset (Fin (3 + n))) (x : Fin (n + n + 1) → ℝ),
       (∀ i ∈ I, ∀ j ∈ I, i ≠ j → W1 i ≠ -W1 j) →
       ∑ i ∈ I, (∑ j : Fin (n + n + 1), W1 i j * x j) ^ 2 ≤
         ∑ j : Fin (n + n + 1), (x j) ^ 2) := by
    intro n B α β hR
    dsimp only
    set Rs : ℝ := Real.sqrt (∑ k : Fin n, (B / (β k - α k)) ^ 2) with hRs
    set s : ℝ := Real.sqrt (1 / 2) with hs
    set M1 : Fin (n + n + 1) → ℝ :=
      Fin.cons s (Fin.append (fun _ : Fin n => (0 : ℝ)) (fun k => s * ((B / (β k - α k)) / Rs))) with hM1
    set M2 : Fin (n + n + 1) → ℝ :=
      Fin.cons s (Fin.append (fun _ : Fin n => (0 : ℝ)) (fun k => -(s * ((B / (β k - α k)) / Rs)))) with hM2
    set M3 : Fin (n + n + 1) → ℝ := fun q => -(M2 q) with hM3
    set carry : Fin n → Fin (n + n + 1) → ℝ :=
      fun k q => if q = Fin.succ (Fin.castAdd n k) then (1 : ℝ) else 0 with hcarry
    set W1 : Matrix (Fin (3 + n)) (Fin (n + n + 1)) ℝ :=
      Fin.append (fun i : Fin 3 => if i = 0 then M1 else if i = 1 then M2 else M3) carry with hW1
    intro I x hI
    have hsq : s ^ 2 = 1 / 2 := by rw [hs, Real.sq_sqrt (by norm_num)]
    have h2sq : 2 * s ^ 2 = 1 := by rw [hsq]; norm_num
    have hRs_sq : Rs ^ 2 = ∑ k : Fin n, (B / (β k - α k)) ^ 2 := by
      rw [hRs, Real.sq_sqrt (Finset.sum_nonneg (fun k _ => sq_nonneg _))]
    have hRs_ne : Rs ≠ 0 := by
      intro h
      apply hR
      rw [← hRs_sq, h]; norm_num
    have hsum_div : ∑ k : Fin n, ((B / (β k - α k)) / Rs) ^ 2 = 1 := by
      have hstep : ∑ k : Fin n, ((B / (β k - α k)) / Rs) ^ 2
          = (∑ k : Fin n, (B / (β k - α k)) ^ 2) / Rs ^ 2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k _
        conv_lhs => rw [div_pow]
      rw [hstep, ← hRs_sq, div_self (pow_ne_zero 2 hRs_ne)]
    have hW1_0 : W1 (Fin.castAdd n (0 : Fin 3)) = M1 := by
      rw [hW1, Fin.append_left]; simp
    have hW1_1 : W1 (Fin.castAdd n (1 : Fin 3)) = M2 := by
      rw [hW1, Fin.append_left]; simp
    have hW1_2 : W1 (Fin.castAdd n (2 : Fin 3)) = M3 := by
      rw [hW1, Fin.append_left]; simp
    have hW1_carry : ∀ k : Fin n, W1 (Fin.natAdd 3 k) = carry k := by
      intro k; rw [hW1, Fin.append_right]
    have hM1dot : ∑ j : Fin (n + n + 1), M1 j * x j =
        s * (x 0 + ∑ k : Fin n, ((B / (β k - α k)) / Rs) * x (Fin.succ (Fin.natAdd n k))) := by
      rw [hM1, Fin.sum_univ_succ, Fin.sum_univ_add]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.append_left, Fin.append_right,
        zero_mul, Finset.sum_const_zero, zero_add]
      have h1 : ∑ k : Fin n, (s * ((B / (β k - α k)) / Rs)) * x (Fin.succ (Fin.natAdd n k))
          = s * ∑ k : Fin n, ((B / (β k - α k)) / Rs) * x (Fin.succ (Fin.natAdd n k)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [h1, mul_add]
    have hM2dot : ∑ j : Fin (n + n + 1), M2 j * x j =
        s * (x 0 - ∑ k : Fin n, ((B / (β k - α k)) / Rs) * x (Fin.succ (Fin.natAdd n k))) := by
      rw [hM2, Fin.sum_univ_succ, Fin.sum_univ_add]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.append_left, Fin.append_right,
        zero_mul, Finset.sum_const_zero, zero_add]
      have h1 : ∑ k : Fin n, (-(s * ((B / (β k - α k)) / Rs))) * x (Fin.succ (Fin.natAdd n k))
          = - (s * ∑ k : Fin n, ((B / (β k - α k)) / Rs) * x (Fin.succ (Fin.natAdd n k))) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [h1, mul_sub]
      ring
    have hM3dot : ∑ j : Fin (n + n + 1), M3 j * x j = - (∑ j : Fin (n + n + 1), M2 j * x j) := by
      rw [hM3, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      show -(M2 j) * x j = -(M2 j * x j)
      ring
    have hcarry_dot : ∀ k : Fin n, ∑ j : Fin (n + n + 1), carry k j * x j = x (Fin.succ (Fin.castAdd n k)) := by
      intro k
      rw [hcarry]
      simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq']
      simp
    have hne : ¬ (Fin.castAdd n (1 : Fin 3) ∈ I ∧ Fin.castAdd n (2 : Fin 3) ∈ I) := by
      rintro ⟨h1, h2⟩
      have hne12 : Fin.castAdd n (1 : Fin 3) ≠ Fin.castAdd n (2 : Fin 3) := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
      have h := hI _ h1 _ h2 hne12
      rw [hW1_1, hW1_2] at h
      apply h
      funext q
      simp [hM3]
    have hCS : (∑ k : Fin n, ((B / (β k - α k)) / Rs) * x (Fin.succ (Fin.natAdd n k))) ^ 2
        ≤ ∑ k : Fin n, (x (Fin.succ (Fin.natAdd n k))) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
        (f := fun k : Fin n => (B / (β k - α k)) / Rs)
        (g := fun k : Fin n => x (Fin.succ (Fin.natAdd n k)))
      rw [hsum_div, one_mul] at h
      exact h
    have hM12sum : (∑ j : Fin (n + n + 1), M1 j * x j) ^ 2 + (∑ j : Fin (n + n + 1), M2 j * x j) ^ 2
        ≤ (x 0) ^ 2 + ∑ k : Fin n, (x (Fin.succ (Fin.natAdd n k))) ^ 2 := by
      rw [hM1dot, hM2dot]
      have h2 : (s * (x 0 + ∑ k : Fin n, ((B / (β k - α k)) / Rs) * x (Fin.succ (Fin.natAdd n k)))) ^ 2
          + (s * (x 0 - ∑ k : Fin n, ((B / (β k - α k)) / Rs) * x (Fin.succ (Fin.natAdd n k)))) ^ 2
          = (x 0) ^ 2 + (∑ k : Fin n, ((B / (β k - α k)) / Rs) * x (Fin.succ (Fin.natAdd n k))) ^ 2 := by
        nlinarith [h2sq]
      rw [h2]
      linarith [hCS]
    have hpart : ∑ j : Fin (n + n + 1), (x j) ^ 2
        = (x 0) ^ 2 + ∑ i : Fin n, (x (Fin.succ (Fin.castAdd n i))) ^ 2
          + ∑ k : Fin n, (x (Fin.succ (Fin.natAdd n k))) ^ 2 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_add]
      ring
    have hFU : ∑ i : Fin (3 + n), (∑ j : Fin (n + n + 1), W1 i j * x j) ^ 2
        = (∑ j : Fin (n + n + 1), M1 j * x j) ^ 2 + (∑ j : Fin (n + n + 1), M2 j * x j) ^ 2
          + (∑ j : Fin (n + n + 1), M2 j * x j) ^ 2
          + ∑ k : Fin n, (x (Fin.succ (Fin.castAdd n k))) ^ 2 := by
      rw [Fin.sum_univ_add]
      have h3 : ∑ a : Fin 3, (∑ j : Fin (n + n + 1), W1 (Fin.castAdd n a) j * x j) ^ 2
          = (∑ j : Fin (n + n + 1), M1 j * x j) ^ 2 + (∑ j : Fin (n + n + 1), M2 j * x j) ^ 2
            + (∑ j : Fin (n + n + 1), M2 j * x j) ^ 2 := by
        rw [Fin.sum_univ_three, hW1_0, hW1_1, hW1_2, hM3dot]
        ring
      have hcar : ∑ k : Fin n, (∑ j : Fin (n + n + 1), W1 (Fin.natAdd 3 k) j * x j) ^ 2
          = ∑ k : Fin n, (x (Fin.succ (Fin.castAdd n k))) ^ 2 := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hW1_carry k, hcarry_dot k]
      rw [h3, hcar]
    have hbound : ∀ (i0 : Fin (3 + n)), i0 ∉ I →
        (∑ j : Fin (n + n + 1), W1 i0 j * x j) ^ 2 = (∑ j : Fin (n + n + 1), M2 j * x j) ^ 2 →
        ∑ i ∈ I, (∑ j : Fin (n + n + 1), W1 i j * x j) ^ 2
          ≤ (∑ j : Fin (n + n + 1), M1 j * x j) ^ 2 + (∑ j : Fin (n + n + 1), M2 j * x j) ^ 2
            + ∑ k : Fin n, (x (Fin.succ (Fin.castAdd n k))) ^ 2 := by
      intro i0 hi0 hfi0
      have hsub : I ⊆ Finset.univ.erase i0 := by
        intro i hi
        rw [Finset.mem_erase]
        exact ⟨fun h => hi0 (h ▸ hi), Finset.mem_univ i⟩
      have hle : ∑ i ∈ I, (∑ j : Fin (n + n + 1), W1 i j * x j) ^ 2
          ≤ ∑ i ∈ Finset.univ.erase i0, (∑ j : Fin (n + n + 1), W1 i j * x j) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sq_nonneg _)
      have herase := Finset.sum_erase_add (s := Finset.univ)
        (f := fun i : Fin (3 + n) => (∑ j : Fin (n + n + 1), W1 i j * x j) ^ 2)
        (Finset.mem_univ i0)
      linarith [hFU, herase, hfi0, hle]
    have hmain : ∑ i ∈ I, (∑ j : Fin (n + n + 1), W1 i j * x j) ^ 2
        ≤ (∑ j : Fin (n + n + 1), M1 j * x j) ^ 2 + (∑ j : Fin (n + n + 1), M2 j * x j) ^ 2
          + ∑ k : Fin n, (x (Fin.succ (Fin.castAdd n k))) ^ 2 := by
      rcases not_and_or.mp hne with h | h
      · exact hbound (Fin.castAdd n (1 : Fin 3)) h (by rw [hW1_1])
      · exact hbound (Fin.castAdd n (2 : Fin 3)) h (by rw [hW1_2, hM3dot]; ring)
    calc ∑ i ∈ I, (∑ j : Fin (n + n + 1), W1 i j * x j) ^ 2
        ≤ (∑ j : Fin (n + n + 1), M1 j * x j) ^ 2 + (∑ j : Fin (n + n + 1), M2 j * x j) ^ 2
            + ∑ k : Fin n, (x (Fin.succ (Fin.castAdd n k))) ^ 2 := hmain
      _ ≤ ((x 0) ^ 2 + ∑ k : Fin n, (x (Fin.succ (Fin.natAdd n k))) ^ 2)
            + ∑ k : Fin n, (x (Fin.succ (Fin.castAdd n k))) ^ 2 := by linarith [hM12sum]
      _ ≤ ∑ j : Fin (n + n + 1), (x j) ^ 2 := by rw [hpart]; linarith
  have native_cross_statopia_math_node_3874049028_3571afe4 : ∀ (n : ℕ)
    (J : Finset (Fin (3 + n))) (x : Fin (3 + n) → ℝ)
    (h : Fin.castAdd n (1 : Fin 3) ∈ J → Fin.castAdd n (2 : Fin 3) ∈ J → False),
    let s : ℝ := Real.sqrt (1 / 2)
    let Orow : Fin (3 + n) → ℝ := fun q =>
      s * (if q = Fin.castAdd n (0 : Fin 3) then (1 : ℝ) else 0) +
      (-s) * (if q = Fin.castAdd n (1 : Fin 3) then (1 : ℝ) else 0) +
      (-s) * (if q = Fin.castAdd n (2 : Fin 3) then (1 : ℝ) else 0)
    let W2 : Matrix (Fin (n + 1)) (Fin (3 + n)) ℝ :=
      Fin.cons Orow (fun k q => if q = Fin.natAdd 3 k then (1 : ℝ) else 0)
    ∑ i : Fin (n + 1), (∑ j ∈ J, W2 i j * x j) ^ 2 ≤ ∑ j ∈ J, (x j) ^ 2 := by
    intro n J x h
    dsimp only
    set s : ℝ := Real.sqrt (1 / 2) with hs
    have hs2 : s ^ 2 = 1 / 2 := by
      rw [hs]
      exact Real.sq_sqrt (by norm_num)
    set c0 : Fin (3 + n) := Fin.castAdd n (0 : Fin 3) with hc0
    set c1 : Fin (3 + n) := Fin.castAdd n (1 : Fin 3) with hc1
    set c2 : Fin (3 + n) := Fin.castAdd n (2 : Fin 3) with hc2
    have h01 : c0 ≠ c1 := by
      rw [hc0, hc1]
      intro he
      exact absurd (Fin.castAdd_inj.mp he) (by decide)
    have h02 : c0 ≠ c2 := by
      rw [hc0, hc2]
      intro he
      exact absurd (Fin.castAdd_inj.mp he) (by decide)
    have h12 : c1 ≠ c2 := by
      rw [hc1, hc2]
      intro he
      exact absurd (Fin.castAdd_inj.mp he) (by decide)
    let a : ℝ := if c0 ∈ J then x c0 else 0
    let b : ℝ := if c1 ∈ J then x c1 else 0
    let d : ℝ := if c2 ∈ J then x c2 else 0
    have ha : (if c0 ∈ J then x c0 else 0) = a := rfl
    have hb : (if c1 ∈ J then x c1 else 0) = b := rfl
    have hd : (if c2 ∈ J then x c2 else 0) = d := rfl
    have hrow0 : (∑ j ∈ J, (s * (if j = c0 then (1 : ℝ) else 0) + (-s) * (if j = c1 then (1 : ℝ) else 0) + (-s) * (if j = c2 then (1 : ℝ) else 0)) * x j) = s * a - s * b - s * d := by
      have hpt : ∀ j : Fin (3 + n), (s * (if j = c0 then (1 : ℝ) else 0) + (-s) * (if j = c1 then (1 : ℝ) else 0) + (-s) * (if j = c2 then (1 : ℝ) else 0)) * x j = s * (if j = c0 then x j else 0) + (-s) * (if j = c1 then x j else 0) + (-s) * (if j = c2 then x j else 0) := by
        intro j
        by_cases e0 : j = c0 <;> by_cases e1 : j = c1 <;> by_cases e2 : j = c2 <;>
          simp [e0, e1, e2, h01, h02, h12, Ne.symm h01, Ne.symm h02, Ne.symm h12] <;> ring
      have hs0 : (∑ j ∈ J, s * (if j = c0 then x j else 0)) = s * a := by
        rw [← Finset.mul_sum, Finset.sum_ite_eq', ha]
      have hs1 : (∑ j ∈ J, (-s) * (if j = c1 then x j else 0)) = -s * b := by
        rw [← Finset.mul_sum, Finset.sum_ite_eq', hb]
      have hs2 : (∑ j ∈ J, (-s) * (if j = c2 then x j else 0)) = -s * d := by
        rw [← Finset.mul_sum, Finset.sum_ite_eq', hd]
      rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_add_distrib, Finset.sum_add_distrib,
        hs0, hs1, hs2]
      ring
    have hrowk : ∀ k : Fin n, (∑ j ∈ J, (if j = Fin.natAdd 3 k then (1 : ℝ) else 0) * x j) = (if Fin.natAdd 3 k ∈ J then x (Fin.natAdd 3 k) else 0) := by
      intro k
      have hpt : ∀ j : Fin (3 + n), (if j = Fin.natAdd 3 k then (1 : ℝ) else 0) * x j = (if j = Fin.natAdd 3 k then x j else 0) := by
        intro j
        by_cases e : j = Fin.natAdd 3 k
        · simp [e]
        · simp [e]
      rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_ite_eq']
    have hrowk2 : ∀ k : Fin n, (∑ j ∈ J, (if j = Fin.natAdd 3 k then (1 : ℝ) else 0) * x j) ^ 2 = (if Fin.natAdd 3 k ∈ J then (x (Fin.natAdd 3 k)) ^ 2 else 0) := by
      intro k
      rw [hrowk k]
      by_cases hk : Fin.natAdd 3 k ∈ J
      · simp [hk]
      · simp [hk]
    have h3 : (∑ i : Fin 3, (if Fin.castAdd n i ∈ J then (x (Fin.castAdd n i)) ^ 2 else 0)) = a ^ 2 + b ^ 2 + d ^ 2 := by
      rw [Fin.sum_univ_three, ← hc0, ← hc1, ← hc2]
      have e0 : (if c0 ∈ J then (x c0) ^ 2 else 0) = a ^ 2 := by
        rw [← ha]
        by_cases h0 : c0 ∈ J <;> simp [h0]
      have e1 : (if c1 ∈ J then (x c1) ^ 2 else 0) = b ^ 2 := by
        rw [← hb]
        by_cases h1 : c1 ∈ J <;> simp [h1]
      have e2 : (if c2 ∈ J then (x c2) ^ 2 else 0) = d ^ 2 := by
        rw [← hd]
        by_cases h2 : c2 ∈ J <;> simp [h2]
      rw [e0, e1, e2]
  
    have hRHS : ∑ j ∈ J, (x j) ^ 2 = a ^ 2 + b ^ 2 + d ^ 2 + ∑ k : Fin n, (if Fin.natAdd 3 k ∈ J then (x (Fin.natAdd 3 k)) ^ 2 else 0) := by
      have hstep1 : (∑ j ∈ J, (x j) ^ 2) = ∑ j : Fin (3 + n), (if j ∈ J then (x j) ^ 2 else 0) := by
        have hsub := Finset.sum_subset (f := fun j : Fin (3 + n) => if j ∈ J then (x j) ^ 2 else 0) (Finset.subset_univ J) (fun j _ hj => by simp [hj])
        rw [← hsub]
        exact Finset.sum_congr rfl (fun j hj => by simp [hj])
      rw [hstep1, Fin.sum_univ_add, h3]
    have hstep : (s * a - s * b - s * d) ^ 2 ≤ a ^ 2 + b ^ 2 + d ^ 2 := by
      have heq : s * a - s * b - s * d = s * (a - b - d) := by ring
      rw [heq]
      rcases Classical.em (c1 ∈ J) with h1 | h1
      · have h2 : c2 ∉ J := fun h2 => h h1 h2
        have hd0 : d = 0 := by
          rw [← hd]
          simp [h2]
        rw [hd0]
        have hsq : (s * (a - b - 0)) ^ 2 = (1 / 2) * (a - b) ^ 2 := by
          rw [← hs2]
          ring
        rw [hsq]
        nlinarith [sq_nonneg (a + b)]
      · have hb0 : b = 0 := by
          rw [← hb]
          simp [h1]
        rw [hb0]
        have hsq : (s * (a - 0 - d)) ^ 2 = (1 / 2) * (a - d) ^ 2 := by
          rw [← hs2]
          ring
        rw [hsq]
        nlinarith [sq_nonneg (a + d)]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hrow0, Finset.sum_congr rfl (fun k _ => hrowk2 k), hRHS]
    linarith [hstep]
  exact ⟨native_cross_statopia_math_node_392879283_d56da29a,native_cross_statopia_math_node_3514953829_7ded9cf3,native_cross_statopia_math_node_345257967_9aa4331d,native_cross_statopia_math_node_3874049028_3571afe4⟩
  /- @proof-region region.target-node.session.3aa97be407ef8ada end -/

end

end Statlib.Imported

