import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1165050838_854ffd9a_2b203bfa

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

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
theorem statopia_math_node_437206155_62f3b0f2 : ∀ (n : ℕ) (R β : Fin n → ℝ),
    let c : ℝ := (Real.sqrt 2)⁻¹
    let mcf : Fin ((n + 1) + n) → ℝ :=
      fun q => if hq : (q : ℕ) = 0 then 1
        else if hq2 : (q : ℕ) ≤ n then R ⟨(q : ℕ) - 1, by omega⟩ else 0
    let mcfm : Fin ((n + 1) + n) → ℝ :=
      fun q => if hq : (q : ℕ) = 0 then 1
        else if hq2 : (q : ℕ) ≤ n then -(R ⟨(q : ℕ) - 1, by omega⟩) else 0
    let Θ : SSNN :=
      { depth := 2
        dim := fun j => match j with
          | 0 => n + 1
          | 1 => (n + 1) + n
          | 2 => 4 + n
          | _ => n + 1
        weight := fun j => match j with
          | 0 => fun (i : Fin ((n + 1) + n)) (q : Fin (n + 1)) =>
              if h0 : (i : ℕ) = 0 then (if (q : ℕ) = 0 then (1 : ℝ) else 0)
              else if h1 : (i : ℕ) ≤ n then (if (q : ℕ) = (i : ℕ) then (-1 : ℝ) else 0)
              else (if (q : ℕ) = (i : ℕ) - n then (1 : ℝ) else 0)
          | 1 => fun (i : Fin (4 + n)) (q : Fin ((n + 1) + n)) =>
              if (i : ℕ) = 0 then c * mcf q
              else if (i : ℕ) = 1 then -(c * mcf q)
              else if (i : ℕ) = 2 then c * mcfm q
              else if (i : ℕ) = 3 then -(c * mcfm q)
              else if (q : ℕ) = (i : ℕ) - 3 then (-1 : ℝ)
              else if (q : ℕ) = (i : ℕ) - 4 + (n + 1) then (1 : ℝ) else 0
          | 2 => fun (i : Fin (n + 1)) (q : Fin (4 + n)) =>
              if (i : ℕ) = 0 then (if (q : ℕ) = 0 then c else if (q : ℕ) = 1 then -c
                else if (q : ℕ) = 2 then -c else if (q : ℕ) = 3 then -c else 0)
              else (if (q : ℕ) = (i : ℕ) + 3 then (1 : ℝ) else 0)
          | _ => 0
        bias := fun j => match j with
          | 0 => fun (i : Fin ((n + 1) + n)) =>
              if h0 : (i : ℕ) = 0 then 0
              else if h1 : (i : ℕ) ≤ n then β ⟨(i : ℕ) - 1, by omega⟩
              else -β ⟨(i : ℕ) - (n + 1), by have h := i.isLt; omega⟩
          | 1 => fun (i : Fin (4 + n)) =>
              if h4 : 4 ≤ (i : ℕ) then β ⟨(i : ℕ) - 4, by have h := i.isLt; omega⟩ else 0
          | _ => 0 }
    0 ≤ ssnpFactor Θ 1 ∧ ssnpFactor Θ 1 ≤ Real.sqrt (1 + ∑ k : Fin n, R k ^ 2) := by
  /- @proof-region region.target-node.session.78ce9acec9cf9535 begin -/
  intro n R β
  let c : ℝ := (Real.sqrt 2)⁻¹
  let mcf : Fin ((n + 1) + n) → ℝ :=
    fun q => if hq : (q : ℕ) = 0 then 1
      else if hq2 : (q : ℕ) ≤ n then R ⟨(q : ℕ) - 1, by omega⟩ else 0
  let mcfm : Fin ((n + 1) + n) → ℝ :=
    fun q => if hq : (q : ℕ) = 0 then 1
      else if hq2 : (q : ℕ) ≤ n then -(R ⟨(q : ℕ) - 1, by omega⟩) else 0
  let Θ : SSNN :=
    { depth := 2
      dim := fun j => match j with
        | 0 => n + 1
        | 1 => (n + 1) + n
        | 2 => 4 + n
        | _ => n + 1
      weight := fun j => match j with
        | 0 => fun (i : Fin ((n + 1) + n)) (q : Fin (n + 1)) =>
            if h0 : (i : ℕ) = 0 then (if (q : ℕ) = 0 then (1 : ℝ) else 0)
            else if h1 : (i : ℕ) ≤ n then (if (q : ℕ) = (i : ℕ) then (-1 : ℝ) else 0)
            else (if (q : ℕ) = (i : ℕ) - n then (1 : ℝ) else 0)
        | 1 => fun (i : Fin (4 + n)) (q : Fin ((n + 1) + n)) =>
            if (i : ℕ) = 0 then c * mcf q
            else if (i : ℕ) = 1 then -(c * mcf q)
            else if (i : ℕ) = 2 then c * mcfm q
            else if (i : ℕ) = 3 then -(c * mcfm q)
            else if (q : ℕ) = (i : ℕ) - 3 then (-1 : ℝ)
            else if (q : ℕ) = (i : ℕ) - 4 + (n + 1) then (1 : ℝ) else 0
        | 2 => fun (i : Fin (n + 1)) (q : Fin (4 + n)) =>
            if (i : ℕ) = 0 then (if (q : ℕ) = 0 then c else if (q : ℕ) = 1 then -c
              else if (q : ℕ) = 2 then -c else if (q : ℕ) = 3 then -c else 0)
            else (if (q : ℕ) = (i : ℕ) + 3 then (1 : ℝ) else 0)
        | _ => 0
      bias := fun j => match j with
        | 0 => fun (i : Fin ((n + 1) + n)) =>
            if h0 : (i : ℕ) = 0 then 0
            else if h1 : (i : ℕ) ≤ n then β ⟨(i : ℕ) - 1, by omega⟩
            else -β ⟨(i : ℕ) - (n + 1), by have h := i.isLt; omega⟩
        | 1 => fun (i : Fin (4 + n)) =>
            if h4 : 4 ≤ (i : ℕ) then β ⟨(i : ℕ) - 4, by have h := i.isLt; omega⟩ else 0
        | _ => 0 }
  let W : Matrix (Fin (4 + n)) (Fin ((n + 1) + n)) ℝ := fun i q =>
    if (i : ℕ) = 0 then c * mcf q
    else if (i : ℕ) = 1 then -(c * mcf q)
    else if (i : ℕ) = 2 then c * mcfm q
    else if (i : ℕ) = 3 then -(c * mcfm q)
    else if (q : ℕ) = (i : ℕ) - 3 then (-1 : ℝ)
    else if (q : ℕ) = (i : ℕ) - 4 + (n + 1) then (1 : ℝ) else 0
  have hW : Θ.weight 1 = W := rfl
  show 0 ≤ ssnpFactor Θ 1 ∧ ssnpFactor Θ 1 ≤ Real.sqrt (1 + ∑ k : Fin n, R k ^ 2)
  have hMnn : (0 : ℝ) ≤ Real.sqrt (1 + ∑ k : Fin n, R k ^ 2) := Real.sqrt_nonneg _
  have hsub_nonneg : ∀ (I : Finset (Fin (4 + n))) (J : Finset (Fin ((n + 1) + n))),
      (0 : ℝ) ≤ submatrixNorm W I J := by
    intro I J
    unfold submatrixNorm
    split_ifs with h
    · exact norm_nonneg _
    · exact le_refl 0
  have hkey : ∀ (I : Finset (Fin (4 + n))) (J : Finset (Fin ((n + 1) + n))),
      I ∈ admSet Θ 2 → J ∈ admSet Θ 1 →
        submatrixNorm W I J ≤ Real.sqrt (1 + ∑ k : Fin n, R k ^ 2) := by
    intro I J hI hJ
    have hMnn : (0 : ℝ) ≤ Real.sqrt (1 + ∑ k : Fin n, R k ^ 2) := Real.sqrt_nonneg _
    have hM2 : Real.sqrt (1 + ∑ k : Fin n, R k ^ 2) ^ 2 = 1 + ∑ k : Fin n, R k ^ 2 := by
      rw [Real.sq_sqrt]
      positivity
    have hIpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → rowPair Θ 1 i ≠ -rowPair Θ 1 j := hI
    have hJpair : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → rowPair Θ 0 i ≠ -rowPair Θ 0 j := hJ
    have hneg01 : rowPair Θ 1 (⟨0, by omega⟩ : Fin (4 + n)) =
        -rowPair Θ 1 (⟨1, by omega⟩ : Fin (4 + n)) := by
      apply Prod.ext
      · funext q
        show c * mcf q = -(-(c * mcf q))
        ring
      · show (0 : ℝ) = -(0 : ℝ)
        ring
    have hneg23 : rowPair Θ 1 (⟨2, by omega⟩ : Fin (4 + n)) =
        -rowPair Θ 1 (⟨3, by omega⟩ : Fin (4 + n)) := by
      apply Prod.ext
      · funext q
        show c * mcfm q = -(-(c * mcfm q))
        ring
      · show (0 : ℝ) = -(0 : ℝ)
        ring
    have h01 : ¬ ((⟨0, by omega⟩ : Fin (4 + n)) ∈ I ∧
        (⟨1, by omega⟩ : Fin (4 + n)) ∈ I) := by
      rintro ⟨h0, h1⟩
      exact hIpair _ h0 _ h1 (by
        intro h
        have h2 : (0 : ℕ) = 1 := congrArg Fin.val h
        omega) hneg01
    have h23 : ¬ ((⟨2, by omega⟩ : Fin (4 + n)) ∈ I ∧
        (⟨3, by omega⟩ : Fin (4 + n)) ∈ I) := by
      rintro ⟨h0, h1⟩
      exact hIpair _ h0 _ h1 (by
        intro h
        have h2 : (2 : ℕ) = 3 := congrArg Fin.val h
        omega) hneg23
    have hku : ∀ k : Fin n,
        rowPair Θ 0 (⟨k.val + 1, by have h := k.isLt; omega⟩ : Fin ((n + 1) + n)) =
          -rowPair Θ 0
            (⟨(n + 1) + k.val, by have h := k.isLt; omega⟩ : Fin ((n + 1) + n)) := by
      intro k
      have hk : k.val < n := k.isLt
      apply Prod.ext
      · funext q
        show Θ.weight 0 (⟨k.val + 1, by omega⟩ : Fin ((n + 1) + n)) q
            = -(Θ.weight 0 (⟨(n + 1) + k.val, by omega⟩ : Fin ((n + 1) + n)) q)
        simp only [Θ]
        split_ifs
        all_goals first | omega | contradiction | ring | norm_num | simp_all | simp
      · show Θ.bias 0 (⟨k.val + 1, by omega⟩ : Fin ((n + 1) + n))
            = -(Θ.bias 0 (⟨(n + 1) + k.val, by omega⟩ : Fin ((n + 1) + n)))
        simp only [Θ]
        split_ifs
        all_goals first
          | omega
          | contradiction
          | (rw [neg_neg]
             congr 1
             apply Fin.ext
             first
               | omega
               | simp
               | (show 1 + k.val - 1 = 1 + n + k.val - (1 + n); omega))
          | ring
          | norm_num
          | simp_all
    have huv : ∀ k : Fin n,
        ¬ ((⟨k.val + 1, by have h := k.isLt; omega⟩ : Fin ((n + 1) + n)) ∈ J ∧
           (⟨(n + 1) + k.val, by have h := k.isLt; omega⟩ : Fin ((n + 1) + n)) ∈ J) := by
      intro k hk
      exact hJpair _ hk.1 _ hk.2 (by
        intro h
        have h2 : k.val + 1 = (n + 1) + k.val := congrArg Fin.val h
        omega) (hku k)
    have core : ∀ v : ↥J → ℝ,
        ∑ i : ↥I, (∑ j : ↥J, W (i : Fin (4 + n)) (j : Fin ((n + 1) + n)) * v j) ^ 2
          ≤ (1 + ∑ k : Fin n, R k ^ 2) * ∑ j : ↥J, v j ^ 2 :=
      fun v => statopia_math_node_1165050838_854ffd9a n R I J h01 h23 huv v
    have hop : matOpNorm (fun (i : ↥I) (j : ↥J) =>
        W (i : Fin (4 + n)) (j : Fin ((n + 1) + n)))
        ≤ Real.sqrt (1 + ∑ k : Fin n, R k ^ 2) := by
      have hnorm : ∀ x : EuclideanSpace ℝ ↥J, ‖x‖ ^ 2 = ∑ j : ↥J, x.ofLp j ^ 2 := by
        intro x
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
      unfold matOpNorm
      refine ContinuousLinearMap.opNorm_le_bound _ hMnn (fun x => ?_)
      show ‖(Matrix.toEuclideanLin (fun (i : ↥I) (j : ↥J) =>
        W (i : Fin (4 + n)) (j : Fin ((n + 1) + n)))) x‖
        ≤ Real.sqrt (1 + ∑ k : Fin n, R k ^ 2) * ‖x‖
      have hsq : ‖(Matrix.toEuclideanLin (fun (i : ↥I) (j : ↥J) =>
          W (i : Fin (4 + n)) (j : Fin ((n + 1) + n)))) x‖ ^ 2
          ≤ (Real.sqrt (1 + ∑ k : Fin n, R k ^ 2) * ‖x‖) ^ 2 := by
        have hcore := core x.ofLp
        have hy : ‖(Matrix.toEuclideanLin (fun (i : ↥I) (j : ↥J) =>
            W (i : Fin (4 + n)) (j : Fin ((n + 1) + n)))) x‖ ^ 2
            = ∑ i : ↥I, (∑ j : ↥J,
                W (i : Fin (4 + n)) (j : Fin ((n + 1) + n)) * x.ofLp j) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.ofLp_toEuclideanLin_apply, Real.norm_eq_abs, sq_abs]
          rfl
        calc ‖(Matrix.toEuclideanLin (fun (i : ↥I) (j : ↥J) =>
            W (i : Fin (4 + n)) (j : Fin ((n + 1) + n)))) x‖ ^ 2
            = ∑ i : ↥I, (∑ j : ↥J,
                W (i : Fin (4 + n)) (j : Fin ((n + 1) + n)) * x.ofLp j) ^ 2 := hy
          _ ≤ (1 + ∑ k : Fin n, R k ^ 2) * ∑ j : ↥J, x.ofLp j ^ 2 := hcore
          _ = (1 + ∑ k : Fin n, R k ^ 2) * ‖x‖ ^ 2 := by rw [hnorm x]
          _ = (Real.sqrt (1 + ∑ k : Fin n, R k ^ 2) * ‖x‖) ^ 2 := by
              rw [mul_pow, hM2]
      have h2 : (0 : ℝ) ≤ Real.sqrt (1 + ∑ k : Fin n, R k ^ 2) * ‖x‖ :=
        mul_nonneg hMnn (norm_nonneg x)
      nlinarith [hsq, h2, norm_nonneg ((Matrix.toEuclideanLin (fun (i : ↥I) (j : ↥J) =>
        W (i : Fin (4 + n)) (j : Fin ((n + 1) + n)))) x)]
    by_cases hIJ : I.Nonempty ∧ J.Nonempty
    · unfold submatrixNorm
      rw [if_pos hIJ]
      exact hop
    · unfold submatrixNorm
      rw [if_neg hIJ]
      exact hMnn
  have hmem : ∀ x ∈ {y : ℝ | ∃ (I : Finset (Fin (4 + n))) (J : Finset (Fin ((n + 1) + n))),
      I ∈ admSet Θ 2 ∧ J ∈ admSet Θ 1 ∧ y = submatrixNorm W I J},
      x ≤ Real.sqrt (1 + ∑ k : Fin n, R k ^ 2) := by
    rintro x ⟨I, J, hI, hJ, rfl⟩
    exact hkey I J hI hJ
  have hS : ssnpFactor Θ 1 = sSup {y : ℝ | ∃ (I : Finset (Fin (4 + n)))
      (J : Finset (Fin ((n + 1) + n))),
      I ∈ admSet Θ 2 ∧ J ∈ admSet Θ 1 ∧ y = submatrixNorm W I J} := by
    rw [show ssnpFactor Θ 1 = sSup {y : ℝ | ∃ (I : Finset (Fin (Θ.dim (1 + 1))))
        (J : Finset (Fin (Θ.dim 1))),
        I ∈ admSet Θ (1 + 1) ∧ J ∈ admSet Θ 1 ∧
          y = submatrixNorm (Θ.weight 1) I J} from rfl, hW]
  constructor
  · rw [hS]
    exact Real.sSup_nonneg (fun x hx => by
      rcases hx with ⟨I, J, hI, hJ, rfl⟩
      exact hsub_nonneg I J)
  · rw [hS]
    exact Real.sSup_le hmem hMnn
  /- @proof-region region.target-node.session.78ce9acec9cf9535 end -/

end
end Statlib.Imported

