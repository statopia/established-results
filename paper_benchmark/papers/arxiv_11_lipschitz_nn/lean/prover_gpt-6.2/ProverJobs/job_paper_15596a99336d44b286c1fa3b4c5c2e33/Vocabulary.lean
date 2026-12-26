import Mathlib

-- Shared append-only definitions for the root theorem and every Math node.
-- Node Formalize may add def/abbrev/structure/class/inductive declarations here.

/-- Vector-output extension of the scalar `ReLUNet` architecture. The first
    parameter is the input dimension, the second the output dimension, and the
    third the number of ReLU hidden layers. Depth zero gives one affine map. -/
structure Statlib.Imported.HolderApprox.VectorReLUNet (d e L : ℕ) where
  p : ℕ → ℕ
  inputWidth : p 0 = d
  outputWidth : p (L + 1) = e
  positiveWidth : ∀ k : Fin (L + 2), 0 < p k.val
  weight : (k : Fin (L + 1)) → Matrix (Fin (p (k.val + 1))) (Fin (p k.val)) ℝ
  bias : (k : Fin (L + 1)) → Fin (p (k.val + 1)) → ℝ

def Statlib.Imported.HolderApprox.VectorReLUNet.width {d e L : ℕ}
    (N : VectorReLUNet d e L) : ℕ :=
  Finset.univ.sup (fun k : Fin (L + 2) => N.p k.val)

noncomputable def Statlib.Imported.HolderApprox.VectorReLUNet.affine {d e L : ℕ}
    (N : VectorReLUNet d e L) (k : Fin (L + 1)) (z : Fin (N.p k.val) → ℝ) :
    Fin (N.p (k.val + 1)) → ℝ :=
  fun i => Finset.sum Finset.univ (fun j : Fin (N.p k.val) => N.weight k i j * z j) + N.bias k i

noncomputable def Statlib.Imported.HolderApprox.VectorReLUNet.hiddenEval {d e L : ℕ}
    (N : VectorReLUNet d e L) (x : Fin d → ℝ) :
    (k : ℕ) → k ≤ L → (Fin (N.p k) → ℝ)
  | 0, _ => fun i => x (Fin.cast N.inputWidth i)
  | k + 1, hk => fun i =>
    max (N.affine ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩
      (hiddenEval N x k (Nat.le_of_succ_le hk)) i) 0

noncomputable def Statlib.Imported.HolderApprox.VectorReLUNet.eval {d e L : ℕ}
    (N : VectorReLUNet d e L) (x : Fin d → ℝ) : Fin e → ℝ :=
  fun i => N.affine ⟨L, Nat.lt_succ_self L⟩ (N.hiddenEval x L le_rfl)
    (Fin.cast N.outputWidth.symm i)

/-- Only opposite affine rows constrain selection at a hidden layer. At each
    endpoint the admissible selection is the full set of coordinates. -/
def Statlib.Imported.HolderApprox.VectorReLUNet.admissible {d e L : ℕ}
    (N : VectorReLUNet d e L) : (k : ℕ) → Finset (Fin (N.p k)) → Prop
  | 0, I => I = Finset.univ
  | k + 1, I =>
    if hk : k < L then
      let a : Fin (L + 1) := ⟨k, Nat.lt_trans hk (Nat.lt_succ_self L)⟩
      ∀ i j : Fin (N.p (k + 1)), i ∈ I → j ∈ I → i ≠ j →
        (N.weight a i, N.bias a i) ≠ (-N.weight a j, -N.bias a j)
    else I = Finset.univ

/-- The restricted Euclidean operator norm, zero for empty selections. -/
noncomputable def Statlib.Imported.HolderApprox.VectorReLUNet.submatrixNorm {d e L : ℕ}
    (N : VectorReLUNet d e L) (k : Fin (L + 1))
    (I : Finset (Fin (N.p (k.val + 1)))) (J : Finset (Fin (N.p k.val))) : ℝ :=
  if I = ∅ ∨ J = ∅ then 0 else
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
      ((N.weight k).submatrix (fun i : {i : Fin (N.p (k.val + 1)) // i ∈ I} => i.val)
        (fun j : {j : Fin (N.p k.val) // j ∈ J} => j.val)))‖

/-- The maximum over the nonempty finite family of admissible submatrices. -/
noncomputable def Statlib.Imported.HolderApprox.VectorReLUNet.layerSSNP {d e L : ℕ}
    (N : VectorReLUNet d e L) (k : Fin (L + 1)) : ℝ :=
  sSup { a : ℝ | ∃ (I : Finset (Fin (N.p (k.val + 1)))) (J : Finset (Fin (N.p k.val))),
    N.admissible (k.val + 1) I ∧ N.admissible k.val J ∧ a = N.submatrixNorm k I J }

noncomputable def Statlib.Imported.HolderApprox.VectorReLUNet.ssnp {d e L : ℕ}
    (N : VectorReLUNet d e L) : ℝ :=
  Finset.prod Finset.univ (fun k : Fin (L + 1) => N.layerSSNP k)

abbrev TaylorDyadic.Active {d : ℕ} (α : Fin d → ℕ) := {i : Fin d // 0 < α i}

abbrev TaylorDyadic.Inactive {d : ℕ} (α : Fin d → ℕ) := {i : Fin d // α i = 0}

abbrev TaylorDyadic.Parity {d : ℕ} (α : Fin d → ℕ) :=
  {η : TaylorDyadic.Active α → Fin 2 // ∀ i : TaylorDyadic.Active α, α i.val = 1 → η i = 1}

/-- The detail coordinate set, its levels, and the endpoint bits on its complement. -/
abbrev TaylorDyadic.Group {d : ℕ} (α : Fin d → ℕ) (J : ℕ) :=
  Sigma fun S : Finset (TaylorDyadic.Inactive α) =>
    (S → Fin J) × ({j : TaylorDyadic.Inactive α // j ∉ S} → Fin 2)

abbrev TaylorDyadic.Cells {d J : ℕ} {α : Fin d → ℕ} (lam : TaylorDyadic.Group α J) :=
  (TaylorDyadic.Active α → Fin (2 ^ J)) × ((j : lam.1) → Fin (2 ^ (lam.2.1 j).val))

noncomputable def TaylorDyadic.mesh (ell : ℕ) : ℝ := ((2 : ℝ) ^ ell)⁻¹

noncomputable def TaylorDyadic.tent (t : ℝ) (b : ℕ) (u : ℝ) : ℝ :=
  max (t / 2 - abs (u - ((b : ℝ) + 1 / 2) * t)) 0

noncomputable def TaylorDyadic.nodalHat (J : ℕ) (bit : Fin 2) (u : ℝ) : ℝ :=
  Finset.sum ((Finset.range (2 ^ J + 1)).filter (fun j => j % 2 = bit.val))
    (fun j => max (1 - abs (u - (j : ℝ) * TaylorDyadic.mesh J) / TaylorDyadic.mesh J) 0)

noncomputable def TaylorDyadic.endpoint (bit : Fin 2) (u : ℝ) : ℝ :=
  if bit = 0 then 1 - u else u

noncomputable def TaylorDyadic.theta {d : ℕ} {α : Fin d → ℕ} (J : ℕ)
    (η : TaylorDyadic.Parity α) (x : TaylorDyadic.Active α → ℝ) : ℝ :=
  Finset.prod Finset.univ fun i : TaylorDyadic.Active α =>
    let H0 := TaylorDyadic.nodalHat J 0 (x i)
    let H1 := TaylorDyadic.nodalHat J 1 (x i)
    max H0 H1 * (H1 ^ (α i.val - 1) + (-1 : ℝ) ^ (α i.val + (η.val i).val) *
      H0 ^ (α i.val - 1)) / 2

/-- The signed active-vertex sum, retaining the original coordinate labels. -/
noncomputable def TaylorDyadic.activeCoefficient {d : ℕ} {α : Fin d → ℕ} (J : ℕ)
    (g : (Fin d → Set.Icc (0 : ℝ) 1) → ℝ) (η : TaylorDyadic.Parity α)
    (k : TaylorDyadic.Active α → Fin (2 ^ J))
    (z : TaylorDyadic.Inactive α → Set.Icc (0 : ℝ) 1) : ℝ :=
  (-1 : ℝ) ^ (Finset.sum Finset.univ fun i : TaylorDyadic.Active α =>
      (α i.val + (η.val i).val) * (k i).val) *
    (Finset.sum Finset.univ fun nu : TaylorDyadic.Active α → Fin 2 =>
      (-1 : ℝ) ^ (Finset.sum Finset.univ fun i : TaylorDyadic.Active α =>
        (η.val i).val * (nu i).val) *
      g (fun i : Fin d => if hi : 0 < α i then
        Set.projIcc 0 1 zero_le_one
          ((((k ⟨i, hi⟩).val : ℝ) + ((nu ⟨i, hi⟩).val : ℝ)) * TaylorDyadic.mesh J)
        else z ⟨i, Nat.eq_zero_of_not_pos hi⟩))

/-- The tensor centered difference expanded over left, middle, and right samples
    (indices 0, 1, 2 respectively). All samples lie in the cube. -/
noncomputable def TaylorDyadic.groupCoefficient {d J : ℕ} {α : Fin d → ℕ}
    (g : (Fin d → Set.Icc (0 : ℝ) 1) → ℝ) (η : TaylorDyadic.Parity α)
    (lam : TaylorDyadic.Group α J) (kb : TaylorDyadic.Cells lam) : ℝ :=
  Finset.sum Finset.univ fun nu : lam.1 → Fin 3 =>
    (Finset.prod Finset.univ fun j : lam.1 => if nu j = 1 then (1 : ℝ) else -1 / 2) *
      TaylorDyadic.activeCoefficient J g η kb.1
        (fun j : TaylorDyadic.Inactive α => if hj : j ∈ lam.1 then
          let i : lam.1 := ⟨j, hj⟩
          Set.projIcc 0 1 zero_le_one
            ((((kb.2 i).val : ℝ) + ((nu i).val : ℝ) / 2) * TaylorDyadic.mesh (lam.2.1 i).val)
          else Set.projIcc 0 1 zero_le_one ((lam.2.2 ⟨j, hj⟩).val : ℝ))

/-- The maximum absolute coefficient on the finite, nonempty cell index type. -/
noncomputable def TaylorDyadic.groupMax {d J : ℕ} {α : Fin d → ℕ}
    (g : (Fin d → Set.Icc (0 : ℝ) 1) → ℝ) (η : TaylorDyadic.Parity α)
    (lam : TaylorDyadic.Group α J) : ℝ :=
  sSup (Set.range (fun kb : TaylorDyadic.Cells lam => abs (TaylorDyadic.groupCoefficient g η lam kb)))

noncomputable def TaylorDyadic.component {d J : ℕ} {α : Fin d → ℕ}
    (g : (Fin d → Set.Icc (0 : ℝ) 1) → ℝ) (η : TaylorDyadic.Parity α)
    (lam : TaylorDyadic.Group α J) (x : Fin d → Set.Icc (0 : ℝ) 1) : ℝ :=
  let h := TaylorDyadic.mesh J
  let r : ℕ := Finset.sum Finset.univ α
  let q := Fintype.card (TaylorDyadic.Active α)
  h ^ (r - q) * TaylorDyadic.theta J η (fun i => (x i.val : ℝ)) *
    (Finset.prod Finset.univ fun j : {j : TaylorDyadic.Inactive α // j ∉ lam.1} =>
      TaylorDyadic.endpoint (lam.2.2 j) (x j.val.val : ℝ)) *
    (Finset.sum Finset.univ fun kb : TaylorDyadic.Cells lam =>
      TaylorDyadic.groupCoefficient g η lam kb *
        (Finset.prod Finset.univ fun i : TaylorDyadic.Active α =>
          TaylorDyadic.tent h (kb.1 i).val (x i.val : ℝ)) *
        (Finset.prod Finset.univ fun j : lam.1 =>
          let H := TaylorDyadic.mesh (lam.2.1 j).val
          (2 / H) * TaylorDyadic.tent H (kb.2 j).val (x j.val.val : ℝ)))
