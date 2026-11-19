import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base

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
theorem statopia_math_node_2336719844_605fa483 : ∀ (n : ℕ) (B : ℝ) (α β : Fin n → ℝ)
    (hB : 0 ≤ B) (hαβ : ∀ k, α k < β k),
    ∃ (Θ : SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = n + 1)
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
  /- @proof-region region.target-node.session.fe5e4b2593657847 begin -/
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
  let Θ : SSNN :=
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
  /- @proof-region region.target-node.session.fe5e4b2593657847 end -/

end
end Statlib.Imported

