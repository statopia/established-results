import Balance

set_option maxHeartbeats 1000000

open scoped Matrix Matrix.Norms.L2Operator
open Set BigOperators

namespace LipschitzNN

namespace Matrix

/-- A real matrix whose rows are orthogonal and have squared norm at most `g ^ 2`
has Euclidean operator norm at most `g`. -/
lemma norm_le_of_row_orth {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) {g : ℝ} (hg : 0 ≤ g)
    (horth : ∀ i j : m, i ≠ j → ∑ k : n, A i k * A j k = 0)
    (hrow : ∀ i : m, ∑ k : n, (A i k) ^ 2 ≤ g ^ 2) :
    ‖A‖ ≤ g := by
  classical
  let d : m → ℝ := fun i => ∑ k : n, (A i k) ^ 2
  have hdiag : A * Aᴴ = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [d, Matrix.mul_apply, sq]
    · rw [Matrix.diagonal_apply_ne d hij]
      simp [Matrix.mul_apply, horth i j hij]
  have hAA : ‖A * Aᴴ‖ = ‖A‖ * ‖A‖ := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self (Aᴴ)
    have h' : ‖Aᴴᴴ * Aᴴ‖ = ‖A * Aᴴ‖ := by rw [Matrix.conjTranspose_conjTranspose]
    have hnorm : ‖Aᴴ‖ = ‖A‖ := Matrix.l2_opNorm_conjTranspose A
    rw [h'] at h
    rw [h, hnorm]
  have hd : ‖Matrix.diagonal d‖ = ‖d‖ := Matrix.l2_opNorm_diagonal d
  have hdle : ‖d‖ ≤ g ^ 2 := by
    rw [pi_norm_le_iff_of_nonneg (sq_nonneg g)]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _)]
    exact hrow i
  have hsq : ‖A‖ * ‖A‖ ≤ g ^ 2 := by
    calc
      ‖A‖ * ‖A‖ = ‖A * Aᴴ‖ := hAA.symm
      _ = ‖Matrix.diagonal d‖ := by rw [hdiag]
      _ = ‖d‖ := hd
      _ ≤ g ^ 2 := hdle
  nlinarith [norm_nonneg A]

/-- A real matrix whose columns are orthogonal and have squared norm at most `g ^ 2`
has Euclidean operator norm at most `g`. -/
lemma norm_le_of_col_orth {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) {g : ℝ} (hg : 0 ≤ g)
    (horth : ∀ j k : n, j ≠ k → ∑ i : m, A i j * A i k = 0)
    (hcol : ∀ j : n, ∑ i : m, (A i j) ^ 2 ≤ g ^ 2) :
    ‖A‖ ≤ g := by
  classical
  let d : n → ℝ := fun j => ∑ i : m, (A i j) ^ 2
  have hdiag : Aᴴ * A = Matrix.diagonal d := by
    ext j k
    by_cases hjk : j = k
    · subst hjk
      simp [d, Matrix.mul_apply, sq]
    · rw [Matrix.diagonal_apply_ne d hjk]
      simp [Matrix.mul_apply, horth j k hjk]
  have hAA : ‖Aᴴ * A‖ = ‖A‖ * ‖A‖ := Matrix.l2_opNorm_conjTranspose_mul_self A
  have hd : ‖Matrix.diagonal d‖ = ‖d‖ := Matrix.l2_opNorm_diagonal d
  have hdle : ‖d‖ ≤ g ^ 2 := by
    rw [pi_norm_le_iff_of_nonneg (sq_nonneg g)]
    intro j
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    exact hcol j
  have hsq : ‖A‖ * ‖A‖ ≤ g ^ 2 := by
    calc
      ‖A‖ * ‖A‖ = ‖Aᴴ * A‖ := hAA.symm
      _ = ‖Matrix.diagonal d‖ := by rw [hdiag]
      _ = ‖d‖ := hd
      _ ≤ g ^ 2 := hdle
  nlinarith [norm_nonneg A]

/-- Restricting the columns of a matrix to a subset cannot increase its Euclidean
operator norm. -/
lemma norm_colsub_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (T : Finset n) :
    ‖A.submatrix _root_.id (fun j : {j // j ∈ T} => j.1)‖ ≤ ‖A‖ := by
  classical
  let P : Matrix n {j // j ∈ T} ℝ := fun i j => if i = j.1 then 1 else 0
  have hP : ‖P‖ ≤ 1 := by
    apply norm_le_of_col_orth P (by norm_num : (0 : ℝ) ≤ 1)
    · intro j k hjk
      simp [P]
      intro h
      exact hjk h.symm
    · intro j
      rw [Finset.sum_eq_single j.1]
      · simp [P]
      · intro i _ hij
        simp [P, hij]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j.1))
  have hsub : A.submatrix _root_.id (fun j : {j // j ∈ T} => j.1) = A * P := by
    ext i j
    simp [P, Matrix.mul_apply, Matrix.submatrix_apply]
  rw [hsub]
  calc
    ‖A * P‖ ≤ ‖A‖ * ‖P‖ := Matrix.l2_opNorm_mul A P
    _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left hP (norm_nonneg A)
    _ = ‖A‖ := mul_one _

end Matrix

namespace Layer

/-- A uniform bound on all admissible row/column submatrices of a layer. -/
def Bound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (g : ℝ) : Prop :=
  0 ≤ g ∧ ∀ (S : Finset (Fin m)) (T : Finset (Fin n)), Admissible A b S →
    ‖A.submatrix (fun i : {i // i ∈ S} => i.1) (fun j : {j // j ∈ T} => j.1)‖ ≤ g

lemma bound_of_all_columns {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (g : ℝ)
    (hg : 0 ≤ g)
    (h : ∀ S : Finset (Fin m), Admissible A b S →
      ‖A.submatrix (fun i : {i // i ∈ S} => i.1) _root_.id‖ ≤ g) :
    Bound A b g := by
  refine ⟨hg, ?_⟩
  intro S T hS
  let B : Matrix {i // i ∈ S} (Fin n) ℝ :=
    A.submatrix (fun i : {i // i ∈ S} => i.1) _root_.id
  have hsub := Matrix.norm_colsub_le B T
  have hB : B.submatrix _root_.id (fun j : {j // j ∈ T} => j.1) =
      A.submatrix (fun i : {i // i ∈ S} => i.1) (fun j : {j // j ∈ T} => j.1) := by
    ext i j
    rfl
  rw [hB] at hsub
  exact hsub.trans (h S hS)

lemma rowBound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (g : ℝ)
    (hg : 0 ≤ g)
    (horth : ∀ i j : Fin m, i ≠ j → ¬ OppositeRow A b i j →
      ∑ k : Fin n, A i k * A j k = 0)
    (hrow : ∀ i : Fin m, ∑ k : Fin n, (A i k) ^ 2 ≤ g ^ 2) :
    Bound A b g := by
  apply bound_of_all_columns A b g hg
  intro S hS
  let B : Matrix {i // i ∈ S} (Fin n) ℝ := A.submatrix (fun i : {i // i ∈ S} => i.1) _root_.id
  refine Matrix.norm_le_of_row_orth B hg ?_ ?_
  · intro i j hij
    have hval : i.1 ≠ j.1 := by
      intro h
      exact hij (Subtype.ext h)
    have hnop : ¬ OppositeRow A b i.1 j.1 :=
      hS i.1 i.2 j.1 j.2 hval
    simpa [B] using horth i.1 j.1 hval hnop
  · intro i
    simpa [B] using hrow i.1

lemma colBound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (g : ℝ)
    (hg : 0 ≤ g)
    (horth : ∀ S : Finset (Fin m), Admissible A b S → ∀ j k : Fin n, j ≠ k →
      ∑ i : {i // i ∈ S}, A i.1 j * A i.1 k = 0)
    (hcol : ∀ j : Fin n, ∀ S : Finset (Fin m), Admissible A b S →
      ∑ i : {i // i ∈ S}, (A i.1 j) ^ 2 ≤ g ^ 2) :
    Bound A b g := by
  apply bound_of_all_columns A b g hg
  intro S hS
  let B : Matrix {i // i ∈ S} (Fin n) ℝ := A.submatrix (fun i : {i // i ∈ S} => i.1) _root_.id
  refine Matrix.norm_le_of_col_orth B hg ?_ ?_
  · intro j k hjk
    simpa [B] using horth S hS j k hjk
  · intro j
    simpa [B] using hcol j S hS

lemma bound_rescale {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {g : ℝ}
    (h : Bound A b g) (cw db : ℝ) (hcw : 0 < cw) (hdb : 0 < db) :
    Bound (cw • A) (db • b) (cw * g) := by
  refine ⟨mul_nonneg (le_of_lt hcw) h.1, ?_⟩
  intro S T hS
  have hS' : Admissible A b S := (Layer.admissible_rescale_iff cw db hcw hdb A b S).mp hS
  have hsub : (cw • A).submatrix (fun i : {i // i ∈ S} => i.1)
      (fun j : {j // j ∈ T} => j.1) =
      cw • A.submatrix (fun i : {i // i ∈ S} => i.1)
        (fun j : {j // j ∈ T} => j.1) := by
    ext i j
    rfl
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hcw]
  exact mul_le_mul_of_nonneg_left (h.2 S T hS') (le_of_lt hcw)

lemma layerFactor_le_of_bound {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {g : ℝ}
    (h : Bound A b g) (prev : Finset (Finset (Fin n))) (hprev : prev.Nonempty) :
    layerFactor A b prev hprev ≤ g := by
  classical
  unfold layerFactor
  refine Finset.sup'_le _ _ ?_
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨⟨S, T⟩, hST, rfl⟩
  rcases Finset.mem_product.mp hST with ⟨hS, hT⟩
  have hSad : Admissible A b S := by simpa [admissibleSets] using hS
  exact h.2 S T hSad

end Layer

namespace Net

/-- Inductive certificate that every layer of a network is uniformly bounded by a given product. -/
inductive GlobalBound : {n m : ℕ} → Net n m → ℝ → Prop
  | affine {n m : ℕ} (L : Layer m n) (g : ℝ) :
      Layer.Bound L.W L.b g → GlobalBound (.affine L) g
  | relu {n m k : ℕ} (L : Layer m n) (rest : Net m k) (g₁ g₂ : ℝ) :
      Layer.Bound L.W L.b g₁ → GlobalBound rest g₂ →
      GlobalBound (.relu L rest) (g₁ * g₂)

lemma ssnppAux_le_of_globalBound : {n m : ℕ} → (net : Net n m) →
    {g : ℝ} → GlobalBound net g → (prev : Finset (Finset (Fin n))) → (hprev : prev.Nonempty) →
    ssnppAux net prev hprev ≤ g
  | _, _, .affine L, g, h, prev, hprev => by
      cases h with
      | affine _ _ hb =>
          exact Layer.layerFactor_le_of_bound hb prev hprev
  | _, _, .relu L rest, g, h, prev, hprev => by
      cases h with
      | relu _ _ g₁ g₂ hL hRest =>
          have h1 := Layer.layerFactor_le_of_bound hL prev hprev
          have h2 := ssnppAux_le_of_globalBound rest hRest
            (admissibleSets L.W L.b) (admissibleSets_nonempty L.W L.b)
          have h1nonneg : 0 ≤ layerFactor L.W L.b prev hprev :=
            Layer.layerFactor_nonneg L.W L.b prev hprev
          have h2nonneg : 0 ≤ ssnppAux rest (admissibleSets L.W L.b)
              (admissibleSets_nonempty L.W L.b) := by
            exact ssnppAux_nonneg rest _ _
          have hg1 : 0 ≤ g₁ := hL.1
          calc
            ssnppAux (.relu L rest) prev hprev =
                layerFactor L.W L.b prev hprev *
                  ssnppAux rest (admissibleSets L.W L.b)
                    (admissibleSets_nonempty L.W L.b) := rfl
            _ ≤ g₁ * g₂ := mul_le_mul h1 h2 h2nonneg hg1
            _ = g₁ * g₂ := rfl

lemma ssnpp_le_of_globalBound {d : ℕ} (net : Net d 1) {g : ℝ} (h : GlobalBound net g) :
    ssnpp net ≤ g :=
  ssnppAux_le_of_globalBound net h {Finset.univ} (singleton_univ_nonempty d)

end Net

end LipschitzNN
