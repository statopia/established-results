import ParallelAct
import Balanced
import Tight

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace Matrix

lemma norm_submatrix_mul_le {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ)
    (S : Finset (Fin m)) (T : Finset (Fin k)) :
    ‖(A * B).submatrix (fun i : {i // i ∈ S} => i.1)
      (fun j : {j // j ∈ T} => j.1)‖ ≤
      ‖A.submatrix (fun i : {i // i ∈ S} => i.1) id‖ *
        ‖B.submatrix id (fun j : {j // j ∈ T} => j.1)‖ := by
  classical
  let AS := A.submatrix (fun i : {i // i ∈ S} => i.1) id
  let BT := B.submatrix id (fun j : {j // j ∈ T} => j.1)
  have heq : (A * B).submatrix (fun i : {i // i ∈ S} => i.1)
      (fun j : {j // j ∈ T} => j.1) = AS * BT := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, AS, BT, id_eq]
  rw [heq]
  exact Matrix.l2_opNorm_mul AS BT

lemma norm_submatrix_col_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (T : Finset (Fin n)) :
    ‖A.submatrix id (fun j : {j // j ∈ T} => j.1)‖ =
      submatrixNorm A Finset.univ T := by
  classical
  let e : {i // i ∈ (Finset.univ : Finset (Fin m))} ≃ Fin m :=
    Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)
  let A0 : Matrix {i // i ∈ (Finset.univ : Finset (Fin m))} {j // j ∈ T} ℝ :=
    A.submatrix (fun i : {i // i ∈ Finset.univ} => i.1) (fun j => j.1)
  let A1 : Matrix (Fin m) {j // j ∈ T} ℝ := A.submatrix id (fun j => j.1)
  have hA1 : A1 = A0.reindex e (Equiv.refl _) := by
    ext i j
    simp [A1, A0, Matrix.reindex_apply, e]
  unfold submatrixNorm
  change ‖A1‖ = ‖A0‖
  rw [hA1, Matrix.norm_reindex_eq]

lemma norm_submatrix_row_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin m)) :
    ‖A.submatrix (fun i : {i // i ∈ S} => i.1) id‖ =
      submatrixNorm A S Finset.univ := by
  classical
  let e : {j // j ∈ (Finset.univ : Finset (Fin n))} ≃ Fin n :=
    Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)
  let A0 : Matrix {i // i ∈ S} {j // j ∈ (Finset.univ : Finset (Fin n))} ℝ :=
    A.submatrix (fun i : {i // i ∈ S} => i.1) (fun j : {j // j ∈ Finset.univ} => j.1)
  let A1 : Matrix {i // i ∈ S} (Fin n) ℝ := A.submatrix (fun i : {i // i ∈ S} => i.1) id
  have hA1 : A1 = A0.reindex (Equiv.refl _) e := by
    ext i j
    simp [A1, A0, Matrix.reindex_apply, e]
  unfold submatrixNorm
  change ‖A1‖ = ‖A0‖
  rw [hA1, Matrix.norm_reindex_eq]

end Matrix

namespace Layer

lemma admissibleSets_comp_subset {m n k : ℕ}
    (W : Layer m k) (C : Layer k n) :
    admissibleSets (W.comp C).W (W.comp C).b ⊆ admissibleSets W.W W.b := by
  classical
  intro S hS
  rw [admissibleSets] at hS
  rw [admissibleSets]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
  intro i hi j hj hij hop
  apply hS i hi j hj hij
  constructor
  · ext t
    change (W.W * C.W) i t = -((W.W * C.W) j t)
    simp only [Matrix.mul_apply, Pi.neg_apply]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro a _
    have hrow := congrFun hop.1 a
    simp only [Pi.neg_apply] at hrow
    rw [hrow]
    ring
  · simp only [Layer.comp, Pi.add_apply]
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply]
    have hsum : (∑ a : Fin k, W.W i a * C.b a) = -∑ a : Fin k, W.W j a * C.b a := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro a _
      have hrow' := congrFun hop.1 a
      simp only [Pi.neg_apply] at hrow'
      rw [hrow']
      ring
    have hb := hop.2
    rw [hsum, hb]
    ring

lemma comp_boundOn_of_row_col {m n k : ℕ}
    (W : Layer m k) (C : Layer k n) (prev : Finset (Finset (Fin n)))
    {gW gC : ℝ}
    (hW : BoundOn W.W W.b (Finset.univ : Finset (Finset (Fin k))) gW)
    (hC : ∀ T ∈ prev,
      ‖C.W.submatrix (_root_.id : Fin k → Fin k) (fun j : {j // j ∈ T} => j.1)‖ ≤ gC) :
    BoundOn (W.comp C).W (W.comp C).b prev (gW * gC) := by
  classical
  intro S T hS hT
  have hS_W : Admissible W.W W.b S := by
    have hmem : S ∈ admissibleSets (W.comp C).W (W.comp C).b := by
      rw [admissibleSets]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hS
    exact (Finset.mem_filter.mp (admissibleSets_comp_subset W C hmem)).2
  have hWrow : ‖W.W.submatrix (fun i : {i // i ∈ S} => i.1) (_root_.id : Fin k → Fin k)‖ ≤ gW := by
    have h := hW S Finset.univ hS_W (Finset.mem_univ _)
    rw [Matrix.norm_submatrix_row_eq]
    exact h
  have hCcol := hC T hT
  have hmul := Matrix.norm_submatrix_mul_le W.W C.W S T
  have hcomp : submatrixNorm (W.comp C).W S T =
      ‖(W.W * C.W).submatrix (fun i : {i // i ∈ S} => i.1)
        (fun j : {j // j ∈ T} => j.1)‖ := rfl
  rw [hcomp]
  have hgW : 0 ≤ gW :=
    Layer.boundOn_nonneg W.W W.b (Finset.univ : Finset (Finset (Fin k)))
      (by simp) hW
  exact hmul.trans (mul_le_mul hWrow hCcol (norm_nonneg _) hgW)

end Layer

end LipschitzNN
