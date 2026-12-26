import Balanced
import Serial

set_option maxHeartbeats 2000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace Matrix

/-- The Euclidean norm of row `i` of `A` is at most `g` if all masked submatrices of
`A` have operator norm at most `g`. -/
lemma row_sq_le_of_fullBound {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {g : ℝ}
    (h : Layer.FullBound A g) (i : Fin m) :
    (∑ j : Fin n, (A i j) ^ 2) ≤ g ^ 2 := by
  classical
  let C : Matrix (Fin m) (Fin n) ℝ := Layer.colMask Finset.univ (Layer.rowMask {i} A)
  have hC : ‖C‖ ≤ g := by simpa [C] using h.2 {i} Finset.univ
  let e : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Cᴴ.mulVec e.ofLp)
  have hz : ‖z‖ ≤ g := by
    have hm := Matrix.l2_opNorm_mulVec Cᴴ e
    have hC' : ‖Cᴴ‖ ≤ g := by
      rw [Matrix.l2_opNorm_conjTranspose]
      exact hC
    calc
      ‖z‖ ≤ ‖Cᴴ‖ * ‖e‖ := hm
      _ ≤ g * 1 := by
        exact mul_le_mul hC' (le_of_eq he) (norm_nonneg e) h.1
      _ = g := mul_one g
  have hzsq : ‖z‖ ^ 2 = ∑ j : Fin n, (A i j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq z]
    refine Finset.sum_congr rfl ?_
    intro j _
    have hzj : z.ofLp j = A i j := by
      simp only [z, WithLp.ofLp_toLp, Matrix.conjTranspose_apply, star_trivial,
        Matrix.mulVec, dotProduct, Layer.colMask, Layer.rowMask, C]
      rw [Finset.sum_eq_single i]
      · simp [e, EuclideanSpace.single_apply]
      · intro r _ hri
        simp [e, EuclideanSpace.single_apply, hri]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ i))
    simp [hzj, sq_abs]
  have hz2le : ‖z‖ ^ 2 ≤ g ^ 2 := by
    nlinarith [norm_nonneg z, h.1, hz]
  rwa [← hzsq]

/-- The matrix having one nonzero column `acc` equal to row 0 of `L` has norm at most `g`. -/
lemma norm_singleColRow_le {p w : ℕ} (acc : Fin p) (L : Layer 1 w) {g : ℝ}
    (hL : Layer.FullBound L.W g) :
    ‖Matrix.of (fun (r : Fin w) (j : Fin p) => if j = acc then L.W 0 r else 0)‖ ≤ g := by
  classical
  refine Matrix.norm_le_of_col_orth _ hL.1 ?_ ?_
  · intro j k hjk
    by_cases hj : j = acc
    · have hk : k ≠ acc := by
        intro hk
        exact hjk (hj.trans hk.symm)
      change (∑ i : Fin w, (if j = acc then L.W 0 i else 0) *
        (if k = acc then L.W 0 i else 0)) = 0
      simp [hj, hk]
    · change (∑ i : Fin w, (if j = acc then L.W 0 i else 0) *
        (if k = acc then L.W 0 i else 0)) = 0
      simp [hj]
  · intro j
    by_cases hj : j = acc
    · change (∑ i : Fin w, (if j = acc then L.W 0 i else 0) ^ 2) ≤ g ^ 2
      simpa [hj] using row_sq_le_of_fullBound hL 0
    · change (∑ i : Fin w, (if j = acc then L.W 0 i else 0) ^ 2) ≤ g ^ 2
      simp [hj, sq_nonneg]

end Matrix

namespace Layer

/-- Sharp norm bound for the accumulator-merge layer.  Its rows are orthogonal, the
accumulator row carrying the scalar readout row and all other rows being coordinate rows. -/
theorem fullBound_mergeAcc_sqrt (p w : ℕ) (acc : Fin p) (L : Layer 1 w) {g : ℝ}
    (hL : Layer.FullBound L.W g) :
    Layer.FullBound (mergeAcc p w acc L).W (Real.sqrt (1 + g ^ 2)) := by
  classical
  let A : Matrix (Fin w) (Fin p) ℝ :=
    Matrix.of fun r j => if j = acc then L.W 0 r else 0
  have hA : ‖A‖ ≤ g := Matrix.norm_singleColRow_le acc L hL
  have hstack : ‖Matrix.of (fun (i : Fin (p + w)) (j : Fin p) =>
      match finSumFinEquiv.symm i with
      | Sum.inl r => if r = j then (1 : ℝ) else 0
      | Sum.inr r => A r j)‖ ≤ Real.sqrt (1 + ‖A‖ ^ 2) :=
    Matrix.norm_stack_identity_le A
  have htrans : (mergeAcc p w acc L).Wᴴ =
      Matrix.of (fun (i : Fin (p + w)) (j : Fin p) =>
        match finSumFinEquiv.symm i with
        | Sum.inl r => if r = j then (1 : ℝ) else 0
        | Sum.inr r => A r j) := by
    ext i j
    cases hi : finSumFinEquiv.symm i with
    | inl r =>
        have hi' : i = Fin.castAdd w r := by
          have h := congrArg finSumFinEquiv hi
          simpa using h
        rw [hi']
        simp [A, mergeAcc, Matrix.conjTranspose_apply, Matrix.of_apply]
    | inr r =>
        have hi' : i = Fin.natAdd p r := by
          have h := congrArg finSumFinEquiv hi
          simpa using h
        rw [hi']
        simp [A, mergeAcc, Matrix.conjTranspose_apply, Matrix.of_apply]
  have hnorm : ‖(mergeAcc p w acc L).W‖ ≤ Real.sqrt (1 + ‖A‖ ^ 2) := by
    rw [← Matrix.l2_opNorm_conjTranspose (mergeAcc p w acc L).W, htrans]
    exact hstack
  have hA2 : ‖A‖ ^ 2 ≤ g ^ 2 := by
    exact sq_le_sq' (by linarith [norm_nonneg A, hL.1]) hA
  have hroot : Real.sqrt (1 + ‖A‖ ^ 2) ≤ Real.sqrt (1 + g ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  exact Matrix.fullBound_of_norm_le (hnorm.trans hroot)

end Layer

end LipschitzNN

namespace LipschitzNN

/-- Tail coordinate subset in a concatenated vector `Fin (p + w)`. -/
noncomputable def finTailSet (p w : ℕ) (T : Finset (Fin (p + w))) : Finset (Fin w) :=
  Finset.univ.filter (fun r => Fin.natAdd p r ∈ T)

@[simp] lemma mem_finTailSet {p w : ℕ} {T : Finset (Fin (p + w))} {r : Fin w} :
    r ∈ finTailSet p w T ↔ Fin.natAdd p r ∈ T := by
  simp [finTailSet]

lemma admissible_mono_finset {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {S T : Finset (Fin m)} (h : Admissible A b S) (hsub : T ⊆ S) : Admissible A b T := by
  intro i hi j hj hij
  exact h i (hsub hi) j (hsub hj) hij

namespace Layer

lemma embedNext_admissible_tail {p w₁ w₂ : ℕ} (L : Layer w₂ w₁)
    {T : Finset (Fin (p + w₂))}
    (hT : Admissible (embedNext p w₁ w₂ L).W (embedNext p w₁ w₂ L).b T) :
    Admissible L.W L.b (finTailSet p w₂ T) := by
  classical
  intro r hr s hs hrs hop
  have hrmem : Fin.natAdd p r ∈ T := by simpa using hr
  have hsmem : Fin.natAdd p s ∈ T := by simpa using hs
  have hne : Fin.natAdd p r ≠ Fin.natAdd p s := by
    intro h
    exact hrs ((Fin.natAdd_inj p).mp h)
  have hop' : OppositeRow (embedNext p w₁ w₂ L).W (embedNext p w₁ w₂ L).b
      (Fin.natAdd p r) (Fin.natAdd p s) := by
    constructor
    · ext j
      cases hj : finSumFinEquiv.symm j with
      | inl k =>
          have hj' : j = Fin.castAdd w₁ k := by
            have h := congrArg finSumFinEquiv hj
            simpa using h
          rw [hj']
          change Layer.blockDiagFin (1 : Matrix (Fin p) (Fin p) ℝ) L.W
              (Fin.natAdd p r) (Fin.castAdd w₁ k) =
            -Layer.blockDiagFin (1 : Matrix (Fin p) (Fin p) ℝ) L.W
              (Fin.natAdd p s) (Fin.castAdd w₁ k)
          rw [blockDiagFin_apply_rl (A := (1 : Matrix (Fin p) (Fin p) ℝ)) (B := L.W)
              (i := r) (j := k),
            blockDiagFin_apply_rl (A := (1 : Matrix (Fin p) (Fin p) ℝ)) (B := L.W)
              (i := s) (j := k)]
          simp
      | inr k =>
          have hj' : j = Fin.natAdd p k := by
            have h := congrArg finSumFinEquiv hj
            simpa using h
          rw [hj']
          change Layer.blockDiagFin (1 : Matrix (Fin p) (Fin p) ℝ) L.W
              (Fin.natAdd p r) (Fin.natAdd p k) =
            -Layer.blockDiagFin (1 : Matrix (Fin p) (Fin p) ℝ) L.W
              (Fin.natAdd p s) (Fin.natAdd p k)
          rw [blockDiagFin_apply_rr (A := (1 : Matrix (Fin p) (Fin p) ℝ)) (B := L.W)
              (i := r) (j := k),
            blockDiagFin_apply_rr (A := (1 : Matrix (Fin p) (Fin p) ℝ)) (B := L.W)
              (i := s) (j := k)]
          exact congrFun hop.1 k
    · simpa [embedNext, symm_finSumFinEquiv_inr] using hop.2
  exact hT _ hrmem _ hsmem hne hop'

lemma embedFirst_admissible_tail {q d w : ℕ} (L : Layer w d)
    {T : Finset (Fin (q + d + w))}
    (hT : Admissible (embedFirst q d w L).W (embedFirst q d w L).b T) :
    Admissible L.W L.b (finTailSet (q + d) w T) := by
  classical
  intro r hr s hs hrs hop
  have hrmem : Fin.natAdd (q + d) r ∈ T := by simpa using hr
  have hsmem : Fin.natAdd (q + d) s ∈ T := by simpa using hs
  have hne : Fin.natAdd (q + d) r ≠ Fin.natAdd (q + d) s := by
    intro h
    exact hrs ((Fin.natAdd_inj (q + d)).mp h)
  have hop' : OppositeRow (embedFirst q d w L).W (embedFirst q d w L).b
      (Fin.natAdd (q + d) r) (Fin.natAdd (q + d) s) := by
    constructor
    · ext j
      simp only [embedFirst, Matrix.of_apply, symm_finSumFinEquiv_inr, Matrix.mul_apply,
        Pi.neg_apply]
      have hrow : ∀ k : Fin d, L.W r k = -(L.W s k) := fun k => congrFun hop.1 k
      simp only [hrow, neg_mul, Finset.sum_neg_distrib]
    · simpa [embedFirst, symm_finSumFinEquiv_inr] using hop.2
  exact hT _ hrmem _ hsmem hne hop'

lemma fullBound_rowMask_of_boundOn_univ {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {Q : Finset (Fin m)} {g : ℝ}
    (hQ : Admissible A b Q) (h : BoundOn A b {Finset.univ} g) :
    FullBound (rowMask Q A) g := by
  classical
  have hg0 : 0 ≤ g := by
    have h0 := h ∅ Finset.univ (empty_admissible A b) (by simp)
    exact (show 0 ≤ submatrixNorm A ∅ Finset.univ from norm_nonneg _).trans h0
  refine ⟨hg0, ?_⟩
  intro S T
  let R := S.filter (fun i => i ∈ Q)
  have hRsub : R ⊆ Q := by
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  have hR : Admissible A b R := admissible_mono_finset hQ hRsub
  have hmask : colMask T (rowMask S (rowMask Q A)) = colMask T (rowMask R A) := by
    ext i j
    simp only [Layer.colMask, Layer.rowMask, Matrix.of_apply, R, Finset.mem_filter]
    by_cases hj : j ∈ T <;> by_cases hiS : i ∈ S <;> by_cases hiQ : i ∈ Q <;>
      simp [hj, hiS, hiQ]
  rw [hmask]
  calc
    ‖Layer.colMask T (Layer.rowMask R A)‖
        ≤ ‖Layer.rowMask R A‖ := Matrix.norm_colMask_le T (Layer.rowMask R A)
    _ = submatrixNorm A R Finset.univ := by
      rw [← Matrix.norm_colMask_rowMask_eq_submatrixNorm A R Finset.univ]
      simp
    _ ≤ g := h R Finset.univ hR (by simp)

lemma boundOn_embedFirst_univ {q d w : ℕ} (L : Layer w d) {g : ℝ}
    (hL : BoundOn L.W L.b {Finset.univ} g) (hg0 : 0 ≤ g) :
    BoundOn (embedFirst q d w L).W (embedFirst q d w L).b {Finset.univ}
      (Real.sqrt (1 + g ^ 2)) := by
  classical
  intro S T hS hT
  have hTuniv : T = Finset.univ := by simpa using hT
  subst hTuniv
  let Q := finTailSet (q + d) w S
  have hQad : Admissible L.W L.b Q := embedFirst_admissible_tail L hS
  let LQ : Layer w d := ⟨rowMask Q L.W, 0⟩
  have hLQ : FullBound LQ.W g := fullBound_rowMask_of_boundOn_univ hQad hL
  have hfull := fullBound_embedFirst (q := q) (d := d) (w := w) (L := LQ) hg0 hLQ
  have hrowEq : rowMask S (embedFirst q d w L).W =
      rowMask S (embedFirst q d w LQ).W := by
    ext i j
    cases hi : finSumFinEquiv.symm i with
    | inl r =>
        have hi' : i = Fin.castAdd w r := by
          have h := congrArg finSumFinEquiv hi
          simpa using h
        rw [hi']
        simp [embedFirst, rowMask]
    | inr r =>
        have hi' : i = Fin.natAdd (q + d) r := by
          have h := congrArg finSumFinEquiv hi
          simpa using h
        rw [hi']
        have hmem : Fin.natAdd (q + d) r ∈ S ↔ r ∈ Q := by simp [Q]
        by_cases hSrow : Fin.natAdd (q + d) r ∈ S
        · have hQr : r ∈ Q := hmem.mp hSrow
          simp only [embedFirst, Matrix.of_apply, symm_finSumFinEquiv_inr, LQ,
            Layer.rowMask, if_pos hSrow]
          change (L.W * tailProj q d) r j =
            ((Layer.rowMask Q L.W) * tailProj q d) r j
          rw [← Layer.rowMask_mul Q L.W (tailProj q d)]
          simp [Layer.rowMask, hQr]
        · have hQr : r ∉ Q := fun h => hSrow (hmem.mpr h)
          simp [embedFirst, Layer.rowMask, LQ, hSrow]
  have hle : submatrixNorm (embedFirst q d w L).W S Finset.univ ≤
      Real.sqrt (1 + g ^ 2) := by
    have hsubnorm : submatrixNorm (embedFirst q d w L).W S Finset.univ =
        ‖Layer.rowMask S (embedFirst q d w L).W‖ := by
      rw [← Matrix.norm_colMask_rowMask_eq_submatrixNorm
        (embedFirst q d w L).W S Finset.univ]
      simp
    have hnm : ‖Layer.rowMask S (embedFirst q d w L).W‖ ≤
        ‖(embedFirst q d w LQ).W‖ := by
      rw [hrowEq]
      exact Matrix.norm_rowMask_le S (embedFirst q d w LQ).W
    have hfullnorm : ‖(embedFirst q d w LQ).W‖ ≤ Real.sqrt (1 + g ^ 2) := by
      simpa using hfull.2 Finset.univ Finset.univ
    exact hsubnorm.le.trans (hnm.trans hfullnorm)
  exact hle

end Layer

end LipschitzNN
