import Algebra

set_option maxHeartbeats 1000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace Layer

/-- Previous-admissible-set certificate for a single layer. -/
def BoundOn {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (prevFam : Finset (Finset (Fin n))) (g : ℝ) : Prop :=
  ∀ S T, Admissible A b S → T ∈ prevFam →
    submatrixNorm A S T ≤ g

lemma layerFactor_le_of_boundOn {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (prev actualPrev : Finset (Finset (Fin n))) (hprev : actualPrev.Nonempty)
    (hsub : actualPrev ⊆ prev) {g : ℝ} (h : BoundOn A b prev g) :
    layerFactor A b actualPrev hprev ≤ g := by
  classical
  unfold layerFactor
  refine Finset.sup'_le _ _ ?_
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨⟨S, T⟩, hST, rfl⟩
  rcases Finset.mem_product.mp hST with ⟨hS, hT⟩
  have hSad : Admissible A b S := by simpa [admissibleSets] using hS
  exact h S T hSad (hsub hT)

lemma boundOn_row_orth {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (prevFam : Finset (Finset (Fin n))) {g : ℝ} (hg : 0 ≤ g)
    (horth : ∀ i j : Fin m, i ≠ j → ¬ OppositeRow A b i j →
      ∀ k : Fin n, A i k * A j k = 0)
    (hrow : ∀ i : Fin m, ∀ T ∈ prevFam, ∑ k ∈ T, (A i k) ^ 2 ≤ g ^ 2) :
    BoundOn A b prevFam g := by
  classical
  intro S T hS hT
  let B : Matrix {i // i ∈ S} {j // j ∈ T} ℝ := A.submatrix
    (fun i : {i // i ∈ S} => i.1) (fun j : {j // j ∈ T} => j.1)
  have hB : submatrixNorm A S T = ‖B‖ := rfl
  rw [hB]
  refine Matrix.norm_le_of_row_orth B hg ?_ ?_
  · intro i j hij
    have hval : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    have hnop : ¬ OppositeRow A b i.1 j.1 := hS i.1 i.2 j.1 j.2 hval
    have hzero := horth i.1 j.1 hval hnop
    change (∑ k : {k // k ∈ T}, A i.1 k.1 * A j.1 k.1) = 0
    apply Finset.sum_eq_zero
    intro k _
    exact hzero k.1
  · intro i
    have hsum := hrow i.1 T hT
    change (∑ k : {k // k ∈ T}, (A i.1 k.1) ^ 2) ≤ g ^ 2
    rw [Finset.sum_coe_sort T (fun k => (A i.1 k) ^ 2)]
    simpa [sq] using hsum

end Layer

end LipschitzNN
