import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_c23e38b59a9142ed90d0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.InputCrossPort.Node_1533997102_41e09a54_30e193d4
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.InputCrossPort.Node_2512882933_50a21a56_53af7548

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

set_option autoImplicit false in
theorem input_cross_statopia_math_node_3599193743_cde832a2 : ∀ (Theta1 Theta2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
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
  /- @proof-region region.target-node.session.2f18be6784ab91b9 begin -/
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
  · exact input_cross_statopia_math_node_1533997102_41e09a54 Theta1 Theta2 h12 Theta hdepth hdim1 hdim2
      hW1 hB1 hWf hBf hW2 hB2
  · intro x i
    exact input_cross_statopia_math_node_2512882933_50a21a56 Theta1 Theta2 h12 Theta hdepth hdim1 hdim2
      hW1 hB1 hWf hBf hW2 hB2 hin hout x i
  /- @proof-region region.target-node.session.2f18be6784ab91b9 end -/

end
end Statlib.Imported

