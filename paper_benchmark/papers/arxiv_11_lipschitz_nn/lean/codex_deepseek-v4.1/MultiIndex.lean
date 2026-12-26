import Chain

set_option maxHeartbeats 1000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

/-- A multi-index of dimension `d`. -/
abbrev MultiIndex (d : ℕ) := Fin d → ℕ

/-- Total degree of a multi-index. -/
def multiOrder {d : ℕ} (α : MultiIndex d) : ℕ := ∑ i, α i

/-- Multi-index factorial. -/
def multiFactorial {d : ℕ} (α : MultiIndex d) : ℕ := ∏ i, Nat.factorial (α i)

/-- Monomial `x^α` on `Fin d → ℝ`. -/
noncomputable def monoPow {d : ℕ} (α : MultiIndex d) (x : Fin d → ℝ) : ℝ :=
  ∏ i, x i ^ α i

/-- Monomial `x^α` on the Euclidean cube. -/
noncomputable def monoPowE {d : ℕ} (α : MultiIndex d) (x : E d) : ℝ :=
  monoPow α (fun i => x.ofLp i)

/-- The coordinate repeated according to a multi-index.  The `i`-th entry in the
expanded monomial vector is `x_{repeatIndex α i}`. -/
noncomputable def repeatIndex {d : ℕ} (α : MultiIndex d) (i : Fin (multiOrder α)) : Fin d :=
  (finSigmaFinEquiv (m := d) (n := α)).symm i |>.1

lemma prod_repeatIndex {d : ℕ} (α : MultiIndex d) (x : Fin d → ℝ) :
    (∏ i : Fin (multiOrder α), x (repeatIndex α i)) = monoPow α x := by
  classical
  let e : (Σ j : Fin d, Fin (α j)) ≃ Fin (multiOrder α) :=
    finSigmaFinEquiv (m := d) (n := α)
  have he : ∀ p : (Σ j : Fin d, Fin (α j)), repeatIndex α (e p) = p.1 := by
    intro p
    change Sigma.fst ((finSigmaFinEquiv (m := d) (n := α)).symm
      ((finSigmaFinEquiv (m := d) (n := α)) p)) = Sigma.fst p
    exact congrArg Sigma.fst
      (Equiv.symm_apply_apply (finSigmaFinEquiv (m := d) (n := α)) p)
  calc
    (∏ i : Fin (multiOrder α), x (repeatIndex α i))
        = ∏ p : (Σ j : Fin d, Fin (α j)), x (repeatIndex α (e p)) := by
          exact (Equiv.prod_comp e (fun i : Fin (multiOrder α) => x (repeatIndex α i))).symm
    _ = ∏ p : (Σ j : Fin d, Fin (α j)), x p.1 := by
          refine Finset.prod_congr rfl ?_
          intro p _
          rw [he p]
    _ = ∏ j : Fin d, ∏ r : Fin (α j), x j := by
          rw [Fintype.prod_sigma]
    _ = monoPow α x := by
          simp [monoPow, Finset.prod_const, Fintype.card_fin]

/-- Affine layer sending `x` to the expanded monomial factor vector
`(x_{repeatIndex α 0}, ..., x_{repeatIndex α (|α|-1)}, 1, ..., 1)`. -/
noncomputable def monomialPadLayer {d P : ℕ} (α : MultiIndex d) (_hP : multiOrder α ≤ P) :
    Layer P d where
  W := Matrix.of fun i j =>
    if hi : i.val < multiOrder α then
      if j = repeatIndex α ⟨i.val, hi⟩ then 1 else 0
    else 0
  b := fun i => if i.val < multiOrder α then 0 else 1

lemma monomialPadLayer_apply {d P : ℕ} (α : MultiIndex d) (hP : multiOrder α ≤ P)
    (x : Fin d → ℝ) (i : Fin P) :
    (monomialPadLayer α hP).apply x i =
      if hi : i.val < multiOrder α then x (repeatIndex α ⟨i.val, hi⟩) else 1 := by
  classical
  rw [Layer.apply, monomialPadLayer]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply]
  by_cases hi : i.val < multiOrder α
  · simp only [hi, dite_true]
    rw [Finset.sum_eq_single (repeatIndex α ⟨i.val, hi⟩)]
    · simp
    · intro j _ hj
      have hne : j ≠ repeatIndex α ⟨i.val, hi⟩ := hj
      simp [hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  · simp only [hi, dite_false]
    simp

lemma monomialPadLayer_range {d P : ℕ} (α : MultiIndex d) (hP : multiOrder α ≤ P)
    (x : Fin d → ℝ) (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) (i : Fin P) :
    0 ≤ (monomialPadLayer α hP).apply x i ∧
      (monomialPadLayer α hP).apply x i ≤ 1 := by
  rw [monomialPadLayer_apply]
  split_ifs with hi
  · exact hx _
  · norm_num

lemma monomialPadLayer_boundOn {d P : ℕ} (α : MultiIndex d) (hP : multiOrder α ≤ P)
    (prev : Finset (Finset (Fin d))) :
    Layer.BoundOn (monomialPadLayer α hP).W (monomialPadLayer α hP).b prev
      (Real.sqrt (P : ℝ)) := by
  classical
  intro S T _ _
  unfold submatrixNorm
  let A : Matrix {i // i ∈ S} {j // j ∈ T} ℝ :=
    (monomialPadLayer α hP).W.submatrix (fun i : {i // i ∈ S} => i.1)
      (fun j : {j // j ∈ T} => j.1)
  change ‖A‖ ≤ Real.sqrt (P : ℝ)
  refine Matrix.norm_le_of_col_orth A (Real.sqrt_nonneg _) ?_ ?_
  · intro j k hjk
    apply Finset.sum_eq_zero
    intro i _
    simp only [A, Matrix.submatrix_apply, monomialPadLayer, Matrix.of_apply]
    by_cases hi : i.1.val < multiOrder α
    · by_cases hj : j.1 = repeatIndex α ⟨i.1.val, hi⟩
      · by_cases hk : k.1 = repeatIndex α ⟨i.1.val, hi⟩
        · exfalso
          exact hjk (Subtype.ext (hj.trans hk.symm))
        · simp [hi, hj, hk]
      · simp [hi, hj]
    · simp [hi]
  · intro j
    have hle : (∑ i : {i // i ∈ S}, (A i j) ^ 2) ≤
        ∑ _i : {i // i ∈ S}, (1 : ℝ) := by
      refine Finset.sum_le_sum ?_
      intro i _
      simp only [A, Matrix.submatrix_apply, monomialPadLayer, Matrix.of_apply]
      by_cases hi : i.1.val < multiOrder α
      · by_cases hj : j.1 = repeatIndex α ⟨i.1.val, hi⟩ <;> simp [hi, hj]
      · simp [hi]
    have hcard : (∑ _i : {i // i ∈ S}, (1 : ℝ)) = (S.card : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp
    have hS : S.card ≤ P := by
      have := Finset.card_le_univ S
      simpa using this
    have hSreal : (S.card : ℝ) ≤ (P : ℝ) := by exact_mod_cast hS
    calc
      (∑ i : {i // i ∈ S}, (A i j) ^ 2) ≤ (S.card : ℝ) := by
        simpa [hcard] using hle
      _ ≤ (P : ℝ) := hSreal
      _ = (Real.sqrt (P : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]

end LipschitzNN
