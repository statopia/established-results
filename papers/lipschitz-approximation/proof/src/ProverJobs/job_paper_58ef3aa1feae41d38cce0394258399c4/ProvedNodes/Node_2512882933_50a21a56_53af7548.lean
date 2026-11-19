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
theorem statopia_math_node_2512882933_50a21a56 : ∀ (Theta1 Theta2 : SSNN) (h12 : Theta1.dim (Theta1.depth + 1) = Theta2.dim 0)
    (Theta : SSNN)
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
  /- @proof-region region.target-node.session.60ff4c5253f254c8 begin -/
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
  /- @proof-region region.target-node.session.60ff4c5253f254c8 end -/

end
end Statlib.Imported

