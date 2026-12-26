import Mathlib

-- Shared append-only definitions for the root theorem and every Math node.
-- Node Formalize may add def/abbrev/structure/class/inductive declarations here.

/-- Vector-output extension of the scalar architecture, with `L` hidden layers.
Layer `k` maps width `p k` to width `p (k + 1)`, and the last map is affine. -/
structure Statlib.Imported.HolderApprox.VectorReLUNet (d q L : ℕ) where
  p : ℕ → ℕ
  inputWidth : p 0 = d
  outputWidth : p (L + 1) = q
  positiveWidth : ∀ k : Fin (L + 2), 0 < p k.val
  weight : (k : Fin (L + 1)) → Matrix (Fin (p (k.val + 1))) (Fin (p k.val)) ℝ
  bias : (k : Fin (L + 1)) → Fin (p (k.val + 1)) → ℝ

noncomputable def Statlib.Imported.HolderApprox.VectorReLUNet.affine {d q L : ℕ}
    (N : Statlib.Imported.HolderApprox.VectorReLUNet d q L)
    (k : Fin (L + 1)) (z : Fin (N.p k.val) → ℝ) : Fin (N.p (k.val + 1)) → ℝ :=
  fun i => Finset.univ.sum (fun j : Fin (N.p k.val) => N.weight k i j * z j) + N.bias k i

noncomputable def Statlib.Imported.HolderApprox.VectorReLUNet.hiddenEval {d q L : ℕ}
    (N : Statlib.Imported.HolderApprox.VectorReLUNet d q L) (x : Fin d → ℝ) :
    (k : ℕ) → k ≤ L → (Fin (N.p k) → ℝ)
  | 0, _ => fun i => x (Fin.cast N.inputWidth i)
  | k + 1, hk => fun i =>
      max (N.affine ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩
        (hiddenEval N x k (Nat.le_of_succ_le hk)) i) 0

noncomputable def Statlib.Imported.HolderApprox.VectorReLUNet.eval {d q L : ℕ}
    (N : Statlib.Imported.HolderApprox.VectorReLUNet d q L) (x : Fin d → ℝ) : Fin q → ℝ :=
  fun i => N.affine ⟨L, Nat.lt_succ_self L⟩ (N.hiddenEval x L le_rfl)
    (Fin.cast N.outputWidth.symm i)

/-- The selection convention excludes opposite affine rows only at hidden layers. -/
def Statlib.Imported.HolderApprox.VectorReLUNet.admissible {d q L : ℕ}
    (N : Statlib.Imported.HolderApprox.VectorReLUNet d q L) :
    (k : ℕ) → Finset (Fin (N.p k)) → Prop
  | 0, I => I = Finset.univ
  | k + 1, I =>
      if hk : k < L then
        ∀ i j : Fin (N.p (k + 1)), i ∈ I → j ∈ I → i ≠ j →
          (N.weight ⟨k, Nat.lt_succ_of_lt hk⟩ i, N.bias ⟨k, Nat.lt_succ_of_lt hk⟩ i) ≠
            (-N.weight ⟨k, Nat.lt_succ_of_lt hk⟩ j, -N.bias ⟨k, Nat.lt_succ_of_lt hk⟩ j)
      else I = Finset.univ

/-- Euclidean operator norm of a selected submatrix, with empty selections giving zero. -/
noncomputable def Statlib.Imported.HolderApprox.VectorReLUNet.submatrixNorm {d q L : ℕ}
    (N : Statlib.Imported.HolderApprox.VectorReLUNet d q L) (k : Fin (L + 1))
    (I : Finset (Fin (N.p (k.val + 1)))) (J : Finset (Fin (N.p k.val))) : ℝ :=
  if I = ∅ ∨ J = ∅ then 0 else
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
      ((N.weight k).submatrix (fun i : {i : Fin (N.p (k.val + 1)) // i ∈ I} => i.val)
        (fun j : {j : Fin (N.p k.val) // j ∈ J} => j.val)))‖

/-- The supremum is over a finite nonempty family, so it is the maximum. -/
noncomputable def Statlib.Imported.HolderApprox.VectorReLUNet.layerSSNP {d q L : ℕ}
    (N : Statlib.Imported.HolderApprox.VectorReLUNet d q L) (k : Fin (L + 1)) : ℝ :=
  sSup {a : ℝ | ∃ (I : Finset (Fin (N.p (k.val + 1)))) (J : Finset (Fin (N.p k.val))),
    N.admissible (k.val + 1) I ∧ N.admissible k.val J ∧ a = N.submatrixNorm k I J}

noncomputable def Statlib.Imported.HolderApprox.VectorReLUNet.ssnp {d q L : ℕ}
    (N : Statlib.Imported.HolderApprox.VectorReLUNet d q L) : ℝ :=
  Finset.univ.prod (fun k : Fin (L + 1) => N.layerSSNP k)
