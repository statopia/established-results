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
theorem statopia_math_node_720897307_ffe20c39 : ∀ (n : ℕ) (c t h : ℝ) (M α β : Fin n → ℝ)
    (hc : 0 ≤ c) (hh : 0 < h) (hαβ : ∀ k, α k < β k) (hM : ∀ k, 0 ≤ M k),
    ∃ (Θ : SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = n + 2) (h1 : Θ.dim 1 = 2 * n + 4)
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
  /- @proof-region region.target-node.session.20e98ebe57512b73 begin -/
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
  let Θ : SSNN :=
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
  /- @proof-region region.target-node.session.20e98ebe57512b73 end -/

end
end Statlib.Imported

