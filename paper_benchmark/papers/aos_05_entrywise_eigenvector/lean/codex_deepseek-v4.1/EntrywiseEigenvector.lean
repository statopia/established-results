import Mathlib

/-!
Formalization of Theorem 2.1 of Abbe--Fan--Wang--Zhong,
"Entrywise eigenvector analysis of random matrices with low expected rank".

The file follows the proof in Appendix B of arXiv:1709.09565v2.
-/

open scoped Matrix.Norms.L2Operator

namespace EntrywiseEigenvector

open Matrix MeasureTheory ProbabilityTheory

variable {n r : ℕ}

instance instMeasurableSpaceMatrix {m n : Type*} {α : Type*} [MeasurableSpace α] :
    MeasurableSpace (Matrix m n α) :=
  inferInstanceAs (MeasurableSpace (m → n → α))

instance instOpensMeasurableSpaceMatrix {m n : Type*} [Countable m] [Countable n]
    {α : Type*} [TopologicalSpace α] [SecondCountableTopology α]
    [MeasurableSpace α] [OpensMeasurableSpace α] :
    OpensMeasurableSpace (Matrix m n α) :=
  inferInstanceAs (OpensMeasurableSpace (m → n → α))

/-- The `j`-th index in the block `s+1, ..., s+r` (zero based: `s, ..., s+r-1`). -/
def blockIdx (s : ℕ) (hs : s + r ≤ n) (j : Fin r) : Fin n :=
  ⟨s + j.1, by omega⟩

/-- Euclidean norm of row `i` of a matrix. -/
noncomputable def rowNorm (M : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) : ℝ :=
  Real.sqrt (∑ j : Fin r, (M i j) ^ 2)

lemma rowNorm_nonneg (M : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) : 0 ≤ rowNorm M i :=
  Real.sqrt_nonneg _

lemma rowNorm_eq_euclidean (M : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) :
    rowNorm M i = ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (M i)‖ := by
  simp [rowNorm, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]

lemma rowNorm_sq (M : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) :
    (rowNorm M i) ^ 2 = ∑ j : Fin r, (M i j) ^ 2 := by
  rw [rowNorm, Real.sq_sqrt]
  exact Finset.sum_nonneg (fun j _ => sq_nonneg _)

/-- The `2 → ∞` norm of a matrix, i.e. the maximum Euclidean row norm. -/
noncomputable def norm2Inf (hn : 0 < n) (M : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => rowNorm M i)

lemma le_norm2Inf (hn : 0 < n) (M : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) :
    rowNorm M i ≤ norm2Inf hn M := by
  classical
  exact Finset.le_sup' (fun i => rowNorm M i) (Finset.mem_univ i)

lemma norm2Inf_le_iff (hn : 0 < n) (M : Matrix (Fin n) (Fin r) ℝ) {c : ℝ} :
    norm2Inf hn M ≤ c ↔ ∀ i : Fin n, rowNorm M i ≤ c := by
  classical
  constructor
  · intro h i
    exact (le_norm2Inf hn M i).trans h
  · intro h
    unfold norm2Inf
    exact Finset.sup'_le _ _ (fun i _ => h i)

lemma norm2Inf_nonneg (hn : 0 < n) (M : Matrix (Fin n) (Fin r) ℝ) : 0 ≤ norm2Inf hn M := by
  classical
  unfold norm2Inf
  obtain ⟨i, hi⟩ := (⟨⟨0, hn⟩, Finset.mem_univ (⟨0, hn⟩ : Fin n)⟩ : (Finset.univ : Finset (Fin n)).Nonempty)
  exact (rowNorm_nonneg M i).trans (Finset.le_sup' (fun i => rowNorm M i) hi)

/-- Frozen (moduli) Frobenius norm, used in Assumption A4. -/
noncomputable def frobNorm (M : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, ∑ j : Fin r, (M i j) ^ 2)

lemma frobNorm_nonneg (M : Matrix (Fin n) (Fin r) ℝ) : 0 ≤ frobNorm M :=
  Real.sqrt_nonneg _

lemma frobNorm_sq (M : Matrix (Fin n) (Fin r) ℝ) :
    (frobNorm M) ^ 2 = ∑ i : Fin n, ∑ j : Fin r, (M i j) ^ 2 := by
  rw [frobNorm, Real.sq_sqrt]
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))

lemma frobNorm_sq_eq_sum_rowNorm_sq (M : Matrix (Fin n) (Fin r) ℝ) :
    (frobNorm M) ^ 2 = ∑ i : Fin n, (rowNorm M i) ^ 2 := by
  rw [frobNorm_sq]
  simp_rw [rowNorm_sq]

lemma rowNorm_le_frobNorm (M : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) :
    rowNorm M i ≤ frobNorm M := by
  have h₁ : (rowNorm M i) ^ 2 ≤ (frobNorm M) ^ 2 := by
    rw [frobNorm_sq_eq_sum_rowNorm_sq]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (rowNorm M j)) (Finset.mem_univ i)
  nlinarith [rowNorm_nonneg M i, frobNorm_nonneg M, h₁]

lemma frobNorm_le_sqrt_n_mul_norm2Inf (hn : 0 < n)
    (M : Matrix (Fin n) (Fin r) ℝ) :
    frobNorm M ≤ Real.sqrt n * norm2Inf hn M := by
  have hsum : (frobNorm M) ^ 2 ≤ (n : ℝ) * (norm2Inf hn M) ^ 2 := by
    rw [frobNorm_sq_eq_sum_rowNorm_sq]
    calc
      ∑ i : Fin n, (rowNorm M i) ^ 2 ≤ ∑ _i : Fin n, (norm2Inf hn M) ^ 2 := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        exact pow_le_pow_left₀ (rowNorm_nonneg M i) (le_norm2Inf hn M i) 2
      _ = (Fintype.card (Fin n) : ℝ) * (norm2Inf hn M) ^ 2 := by simp
      _ = (n : ℝ) * (norm2Inf hn M) ^ 2 := by simp
  have hR : 0 ≤ Real.sqrt (n : ℝ) * norm2Inf hn M :=
    mul_nonneg (Real.sqrt_nonneg _) (norm2Inf_nonneg hn M)
  have hsq : (Real.sqrt (n : ℝ) * norm2Inf hn M) ^ 2 = (n : ℝ) * (norm2Inf hn M) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [← Real.sqrt_sq (frobNorm_nonneg M), ← Real.sqrt_sq hR, hsq]
  exact Real.sqrt_le_sqrt hsum

lemma colNorm_le_opNorm (M : Matrix (Fin n) (Fin r) ℝ) (j : Fin r) :
    Real.sqrt (∑ i : Fin n, (M i j) ^ 2) ≤ ‖M‖ := by
  let e : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single j (1 : ℝ)
  have he : ‖e‖ = 1 := by
    simp [e]
  have hvec : (EuclideanSpace.equiv (Fin n) ℝ).symm (M *ᵥ Pi.single j (1 : ℝ)) =
      (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i => M i j) := by
    congr 1
    ext i
    simp [Matrix.mulVec, Matrix.mulVec, Pi.single_apply]
  have hnorm : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (fun i => M i j)‖ =
      Real.sqrt (∑ i : Fin n, (M i j) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have h := Matrix.l2_opNorm_mulVec M e
  rw [he, mul_one] at h
  rw [← hnorm]
  have h' : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (M *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp)‖ ≤ ‖M‖ := by
    simpa [e] using h
  simpa [EuclideanSpace.ofLp_single, hvec] using h'

lemma frobNorm_le_sqrt_r_mul_opNorm (hr : 0 < r) (M : Matrix (Fin n) (Fin r) ℝ) :
    frobNorm M ≤ Real.sqrt r * ‖M‖ := by
  have hcols : (frobNorm M) ^ 2 =
      ∑ j : Fin r, (Real.sqrt (∑ i : Fin n, (M i j) ^ 2)) ^ 2 := by
    rw [frobNorm_sq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Real.sq_sqrt]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hsum : (frobNorm M) ^ 2 ≤ (r : ℝ) * ‖M‖ ^ 2 := by
    calc
      (frobNorm M) ^ 2 =
          ∑ j : Fin r, (Real.sqrt (∑ i : Fin n, (M i j) ^ 2)) ^ 2 := hcols
      _ ≤ ∑ _j : Fin r, ‖M‖ ^ 2 := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (colNorm_le_opNorm M j) 2
      _ = (r : ℝ) * ‖M‖ ^ 2 := by simp
  have hR : 0 ≤ Real.sqrt (r : ℝ) * ‖M‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg M)
  have hsq : (Real.sqrt (r : ℝ) * ‖M‖) ^ 2 = (r : ℝ) * ‖M‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
  rw [← Real.sqrt_sq (frobNorm_nonneg M), ← Real.sqrt_sq hR, hsq]
  exact Real.sqrt_le_sqrt hsum

/-! ### Eigenbasis selection -/

/-- Eigenvalues of a real symmetric matrix in decreasing order. -/
noncomputable def orderedEigenvalues (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) :
    Fin n → ℝ :=
  (Matrix.isHermitian_iff_isSymmetric.1 hM).eigenvalues (n := n)
    (by rw [finrank_euclideanSpace]; simp)

/-- An orthonormal eigenbasis of a real symmetric matrix, ordered by decreasing eigenvalue. -/
noncomputable def orderedEigenvectorBasis (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (Matrix.isHermitian_iff_isSymmetric.1 hM).eigenvectorBasis (n := n)
    (by rw [finrank_euclideanSpace]; simp)

lemma orderedEigenvalues_antitone (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) :
    Antitone (orderedEigenvalues M hM) := by
  simpa [orderedEigenvalues] using
    (Matrix.isHermitian_iff_isSymmetric.1 hM).eigenvalues_antitone
      (n := n) (by rw [finrank_euclideanSpace]; simp)

lemma orderedEigenvector_apply (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) (i : Fin n) :
    M *ᵥ (orderedEigenvectorBasis M hM i).ofLp =
      orderedEigenvalues M hM i • (orderedEigenvectorBasis M hM i).ofLp := by
  have h := (Matrix.isHermitian_iff_isSymmetric.1 hM).apply_eigenvectorBasis (n := n)
      (by rw [finrank_euclideanSpace]; simp) i
  rw [Matrix.toEuclideanLin_apply] at h
  have h' := congrArg WithLp.ofLp h
  simpa [orderedEigenvectorBasis, orderedEigenvalues] using h'

lemma orderedEigenvectorBasis_inner (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian)
    (i j : Fin n) :
    (∑ k : Fin n, (orderedEigenvectorBasis M hM i).ofLp k *
      (orderedEigenvectorBasis M hM j).ofLp k) = if i = j then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (orderedEigenvectorBasis M hM).orthonormal) i j
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  have h' : ∑ k : Fin n, (orderedEigenvectorBasis M hM j).ofLp k *
      (orderedEigenvectorBasis M hM i).ofLp k = if i = j then 1 else 0 := by
    simpa [dotProduct, RCLike.star_def, star_trivial] using h
  rw [← h']
  exact Finset.sum_congr rfl (fun k _ => by ring)

/-- The selected eigenvalues of a matrix for the block `s+1, ..., s+r`. -/
noncomputable def selectedEigenvalues (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) : Fin r → ℝ :=
  fun j => orderedEigenvalues M hM (blockIdx s hs j)

/-- The diagonal matrix of selected eigenvalues. -/
noncomputable def LambdaOf (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) : Matrix (Fin r) (Fin r) ℝ :=
  diagonal (selectedEigenvalues M hM s hs)

/-- A measurable selection of the `s+1, ..., s+r` eigenvectors of a real symmetric matrix. -/
structure EigenSelector (n r s : ℕ) (hs : s + r ≤ n) where
  toFun : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin r) ℝ
  measurable_toFun : Measurable toFun
  orthonormal : ∀ M (hM : M.IsHermitian), (toFun M)ᵀ * toFun M = 1
  eigen_eq : ∀ M (hM : M.IsHermitian),
    M * toFun M = toFun M * LambdaOf M hM s hs

/-- The selected eigenvectors of `A*`. -/
noncomputable def Ustar (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) : Matrix (Fin n) (Fin r) ℝ :=
  fun i j => (orderedEigenvectorBasis Astar hAstar (blockIdx s hs j)).ofLp i

/-- The selected eigenvalues of `A*`. -/
noncomputable def lambdaStar (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) : Fin r → ℝ :=
  selectedEigenvalues Astar hAstar s hs

/-- The diagonal matrix of selected eigenvalues of `A*`. -/
noncomputable def Λstar (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) : Matrix (Fin r) (Fin r) ℝ :=
  LambdaOf Astar hAstar s hs

lemma Ustar_apply (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (i : Fin n) (j : Fin r) :
    Ustar Astar hAstar s hs i j =
      (orderedEigenvectorBasis Astar hAstar (blockIdx s hs j)).ofLp i := rfl

lemma Ustar_transpose_mul_Ustar (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) :
    (Ustar Astar hAstar s hs)ᵀ * Ustar Astar hAstar s hs = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Ustar_apply, Matrix.one_apply]
  rw [orderedEigenvectorBasis_inner Astar hAstar (blockIdx s hs i) (blockIdx s hs j)]
  have hiff : blockIdx s hs i = blockIdx s hs j ↔ i = j := by
    constructor
    · intro h
      exact Fin.ext (by simpa [blockIdx] using congrArg Fin.val h)
    · intro h
      exact congrArg (blockIdx s hs) h
  by_cases h : i = j
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun hh => h (hiff.mp hh)), if_neg h]

lemma Λstar_eq_diagonal (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) :
    Λstar Astar hAstar s hs = diagonal (lambdaStar Astar hAstar s hs) := rfl

lemma Astar_mul_Ustar (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) :
    Astar * Ustar Astar hAstar s hs = Ustar Astar hAstar s hs * Λstar Astar hAstar s hs := by
  classical
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hcol : (∑ x : Fin n, Astar i x * Ustar Astar hAstar s hs x j) =
      lambdaStar Astar hAstar s hs j * Ustar Astar hAstar s hs i j := by
    have h := congr_fun (orderedEigenvector_apply Astar hAstar (blockIdx s hs j)) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    simpa [Ustar_apply, lambdaStar, selectedEigenvalues] using h
  have hrow : (∑ x : Fin r, Ustar Astar hAstar s hs i x *
      Λstar Astar hAstar s hs x j) =
      Ustar Astar hAstar s hs i j * lambdaStar Astar hAstar s hs j := by
    change (∑ x : Fin r, Ustar Astar hAstar s hs i x *
      diagonal (lambdaStar Astar hAstar s hs) x j) =
      Ustar Astar hAstar s hs i j * lambdaStar Astar hAstar s hs j
    rw [Finset.sum_eq_single j]
    · rw [diagonal_apply_eq]
    · intro b _ hb
      rw [diagonal_apply_ne _ hb, mul_zero]
    · intro h
      exact (h (Finset.mem_univ j)).elim
  rw [hcol, hrow]
  ring

/-! ### Eigen-gaps and the parameter `κ` -/

/-- `max_{j : Fin r} |λ*_{s+j}|`. -/
noncomputable def maxCenter (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (hr : 0 < r) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun j => |lambdaStar Astar hAstar s hs j|)

/-- `min_{j : Fin r} |λ*_{s+j}|`. -/
noncomputable def minCenter (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (hr : 0 < r) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun j => |lambdaStar Astar hAstar s hs j|)

lemma minCenter_le (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (hr : 0 < r) (j : Fin r) :
    minCenter Astar hAstar s hs hr ≤ |lambdaStar Astar hAstar s hs j| :=
  Finset.inf'_le (fun j => |lambdaStar Astar hAstar s hs j|) (Finset.mem_univ j)

lemma le_minCenter (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (hr : 0 < r) {a : ℝ}
    (ha : ∀ j : Fin r, a ≤ |lambdaStar Astar hAstar s hs j|) :
    a ≤ minCenter Astar hAstar s hs hr :=
  Finset.le_inf' (⟨⟨0, hr⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin r)).Nonempty)
    (fun j => |lambdaStar Astar hAstar s hs j|) (fun j _ => ha j)

lemma minCenter_le_maxCenter (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (hr : 0 < r) :
    minCenter Astar hAstar s hs hr ≤ maxCenter Astar hAstar s hs hr := by
  have hmin : minCenter Astar hAstar s hs hr ≤ |lambdaStar Astar hAstar s hs ⟨0, hr⟩| :=
    minCenter_le Astar hAstar s hs hr ⟨0, hr⟩
  exact hmin.trans (Finset.le_sup' (fun j => |lambdaStar Astar hAstar s hs j|)
    (Finset.mem_univ ⟨0, hr⟩))

lemma maxCenter_le (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (hr : 0 < r) (j : Fin r) :
    |lambdaStar Astar hAstar s hs j| ≤ maxCenter Astar hAstar s hs hr :=
  Finset.le_sup' (fun j => |lambdaStar Astar hAstar s hs j|) (Finset.mem_univ j)

lemma maxCenter_nonneg (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (hr : 0 < r) :
    0 ≤ maxCenter Astar hAstar s hs hr :=
  (abs_nonneg _).trans (maxCenter_le Astar hAstar s hs hr ⟨0, hr⟩)

lemma minCenter_nonneg (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (hr : 0 < r) (h : 0 ≤ minCenter Astar hAstar s hs hr) :
    0 ≤ minCenter Astar hAstar s hs hr := h

/-- The upper eigen-gap `λ*_s - λ*_{s+1}`, replaced by the central minimum at the boundary `s = 0`. -/
noncomputable def upperGap (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (hr : 0 < r) : ℝ :=
  if h : 0 < s then
    orderedEigenvalues Astar hAstar ⟨s - 1, by omega⟩ -
      orderedEigenvalues Astar hAstar ⟨s, by omega⟩
  else
    minCenter Astar hAstar s hs hr

/-- The lower eigen-gap `λ*_{s+r} - λ*_{s+r+1}`, replaced by the central minimum at the boundary. -/
noncomputable def lowerGap (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (hr : 0 < r) : ℝ :=
  if h : s + r < n then
    orderedEigenvalues Astar hAstar ⟨s + r - 1, by omega⟩ -
      orderedEigenvalues Astar hAstar ⟨s + r, by omega⟩
  else
    minCenter Astar hAstar s hs hr

/-- The eigen-gap `Δ*` of (2.1). -/
noncomputable def Δstar (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (hr : 0 < r) : ℝ :=
  min (minCenter Astar hAstar s hs hr) (min (upperGap Astar hAstar s hs hr)
    (lowerGap Astar hAstar s hs hr))

lemma Δstar_le_minCenter (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (hr : 0 < r) :
    Δstar Astar hAstar s hs hr ≤ minCenter Astar hAstar s hs hr :=
  min_le_left _ _

lemma Δstar_le_lambda_abs (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (hr : 0 < r) (j : Fin r) :
    Δstar Astar hAstar s hs hr ≤ |lambdaStar Astar hAstar s hs j| :=
  (Δstar_le_minCenter Astar hAstar s hs hr).trans
    (minCenter_le Astar hAstar s hs hr j)

lemma Δstar_le_upperGap (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (hr : 0 < r) :
    Δstar Astar hAstar s hs hr ≤ upperGap Astar hAstar s hs hr :=
  (min_le_right _ _).trans (min_le_left _ _)

lemma Δstar_le_lowerGap (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (hr : 0 < r) :
    Δstar Astar hAstar s hs hr ≤ lowerGap Astar hAstar s hs hr :=
  (min_le_right _ _).trans (min_le_right _ _)

lemma Δstar_le_upper_boundary (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (hr : 0 < r) (hs0 : 0 < s) :
    Δstar Astar hAstar s hs hr ≤
      orderedEigenvalues Astar hAstar ⟨s - 1, by omega⟩ -
        orderedEigenvalues Astar hAstar ⟨s, by omega⟩ := by
  have h := Δstar_le_upperGap Astar hAstar s hs hr
  simpa [upperGap, hs0] using h

lemma Δstar_le_lower_boundary (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (hr : 0 < r) (hlt : s + r < n) :
    Δstar Astar hAstar s hs hr ≤
      orderedEigenvalues Astar hAstar ⟨s + r - 1, by omega⟩ -
        orderedEigenvalues Astar hAstar ⟨s + r, by omega⟩ := by
  have h := Δstar_le_lowerGap Astar hAstar s hs hr
  simpa [lowerGap, hlt] using h

/-- `κ = max_i |λ*_{s+i}| / Δ*`. -/
noncomputable def kappa (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (hr : 0 < r) : ℝ :=
  maxCenter Astar hAstar s hs hr / Δstar Astar hAstar s hs hr

lemma kappa_ge_one (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (hr : 0 < r) (hΔ : 0 < Δstar Astar hAstar s hs hr) :
    1 ≤ kappa Astar hAstar s hs hr := by
  unfold kappa
  rw [one_le_div hΔ]
  exact (Δstar_le_minCenter Astar hAstar s hs hr).trans
    (minCenter_le_maxCenter Astar hAstar s hs hr)

lemma abs_lambdaStar_le_kappa_mul_Δ (Astar : Matrix (Fin n) (Fin n) ℝ)
    (hAstar : Astar.IsHermitian) (s : ℕ) (hs : s + r ≤ n) (hr : 0 < r)
    (hΔ : 0 < Δstar Astar hAstar s hs hr) (j : Fin r) :
    |lambdaStar Astar hAstar s hs j| ≤ kappa Astar hAstar s hs hr * Δstar Astar hAstar s hs hr := by
  unfold kappa
  rw [div_mul_cancel₀ _ hΔ.ne']
  exact maxCenter_le Astar hAstar s hs hr j

lemma norm_lambdaStar_eq_maxCenter (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (hr : 0 < r) :
    ‖lambdaStar Astar hAstar s hs‖ = maxCenter Astar hAstar s hs hr := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (maxCenter_nonneg Astar hAstar s hs hr)]
    intro j
    simpa [Real.norm_eq_abs] using maxCenter_le Astar hAstar s hs hr j
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (⟨⟨0, hr⟩, Finset.mem_univ _⟩ :
      (Finset.univ : Finset (Fin r)).Nonempty) (fun j => |lambdaStar Astar hAstar s hs j|)
    rw [show maxCenter Astar hAstar s hs hr = |lambdaStar Astar hAstar s hs j| from hj]
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (lambdaStar Astar hAstar s hs) j

/-! ### Leave-one-out matrices and the random quantities -/

/-- Entries in row or column `m`. -/
def rowColBlock {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (m : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = m ∨ j = m then M i j else 0

/-- The leave-one-out matrix `A^(m)` of (A.3): row and column `m` are zeroed. -/
def leaveOneOut {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (m : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = m ∨ j = m then 0 else M i j

lemma leaveOneOut_isHermitian {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (m : Fin n) : (leaveOneOut M m).IsHermitian := by
  have h := hM
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h ⊢
  have hsymm : ∀ i j, M j i = M i j := fun i j => by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun h i) j
  ext i j
  simp only [Matrix.transpose_apply, leaveOneOut]
  by_cases hi : i = m
  · subst i; simp
  by_cases hj : j = m
  · subst j; simp [hi]
  · simp [hi, hj, hsymm i j]

lemma rowColBlock_isHermitian {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (m : Fin n) : (rowColBlock M m).IsHermitian := by
  have h := hM
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h ⊢
  have hsymm : ∀ i j, M j i = M i j := fun i j => by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun h i) j
  ext i j
  simp only [Matrix.transpose_apply, rowColBlock]
  by_cases hi : i = m
  · subst i; simp [hsymm j m]
  by_cases hj : j = m
  · subst j; simp [hi, (hsymm i m).symm]
  · simp [hi, hj, hsymm i j]

lemma leaveOneOut_add_rowColBlock {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (m : Fin n) :
    leaveOneOut M m + rowColBlock M m = M := by
  ext i j
  simp only [Matrix.add_apply, leaveOneOut, rowColBlock]
  split_ifs <;> simp

lemma rowColBlock_eq_sub_leaveOneOut {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (m : Fin n) :
    rowColBlock M m = M - leaveOneOut M m := by
  ext i j
  simp only [Matrix.sub_apply, leaveOneOut, rowColBlock]
  split_ifs <;> simp

/-! ### Basic operator norm and row norm lemmas -/

lemma norm_transpose {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  have h : Mᴴ = Mᵀ := Matrix.conjTranspose_eq_transpose_of_trivial M
  rw [← h]
  exact Matrix.l2_opNorm_conjTranspose M

lemma rowNorm_mul_le {n r s : ℕ} (M : Matrix (Fin n) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin s) ℝ) (i : Fin n) :
    rowNorm (n := n) (r := s) (M * B) i ≤ rowNorm (n := n) (r := r) M i * ‖B‖ := by
  let v : EuclideanSpace ℝ (Fin r) := (EuclideanSpace.equiv (Fin r) ℝ).symm (M i)
  have hv : ‖v‖ = rowNorm M i := (rowNorm_eq_euclidean M i).symm
  have hvec : (EuclideanSpace.equiv (Fin s) ℝ).symm ((M * B) i) =
      (EuclideanSpace.equiv (Fin s) ℝ).symm ((Bᵀ) *ᵥ (M i)) := by
    apply (EuclideanSpace.equiv (Fin s) ℝ).injective
    ext j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  have h := Matrix.l2_opNorm_mulVec (Bᵀ) v
  have h₁ : ‖(EuclideanSpace.equiv (Fin s) ℝ).symm ((M * B) i)‖ ≤
      ‖Bᵀ‖ * ‖v‖ := by
    rw [hvec]
    simpa using h
  calc
    rowNorm (n := n) (r := s) (M * B) i =
        ‖(EuclideanSpace.equiv (Fin s) ℝ).symm ((M * B) i)‖ := rowNorm_eq_euclidean _ _
    _ ≤ ‖Bᵀ‖ * ‖v‖ := h₁
    _ = ‖B‖ * rowNorm (n := n) (r := r) M i := by rw [norm_transpose, hv]
    _ = rowNorm (n := n) (r := r) M i * ‖B‖ := mul_comm _ _

lemma rowNorm_le_opNorm {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) :
    rowNorm M i ≤ ‖M‖ := by
  have hcol := colNorm_le_opNorm (n := r) (r := n) Mᵀ i
  rw [norm_transpose] at hcol
  simpa [rowNorm] using hcol

lemma norm2Inf_le_opNorm (hn : 0 < n) (M : Matrix (Fin n) (Fin r) ℝ) :
    norm2Inf (r := r) hn M ≤ ‖M‖ := by
  rw [norm2Inf_le_iff]
  intro i
  exact rowNorm_le_opNorm M i

lemma norm2Inf_mul_le (hn : 0 < n) (M : Matrix (Fin n) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin s) ℝ) :
    norm2Inf (n := n) (r := s) hn (M * B) ≤
      norm2Inf (n := n) (r := r) hn M * ‖B‖ := by
  rw [norm2Inf_le_iff]
  intro i
  calc
    rowNorm (n := n) (r := s) (M * B) i ≤ rowNorm (n := n) (r := r) M i * ‖B‖ :=
      rowNorm_mul_le M B i
    _ ≤ norm2Inf (n := n) (r := r) hn M * ‖B‖ := by
      gcongr
      exact le_norm2Inf hn M i

lemma rowNorm_add_le {n r : ℕ} (M N : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) :
    rowNorm (M + N) i ≤ rowNorm M i + rowNorm N i := by
  rw [rowNorm_eq_euclidean, rowNorm_eq_euclidean, rowNorm_eq_euclidean]
  have h : (EuclideanSpace.equiv (Fin r) ℝ).symm ((M + N) i) =
      (EuclideanSpace.equiv (Fin r) ℝ).symm (M i) +
        (EuclideanSpace.equiv (Fin r) ℝ).symm (N i) := by
    apply WithLp.ofLp_injective (p := 2)
    ext j
    simp
  rw [h]
  exact norm_add_le _ _

lemma rowNorm_sub_le {n r : ℕ} (M N : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) :
    rowNorm (M - N) i ≤ rowNorm M i + rowNorm N i := by
  rw [rowNorm_eq_euclidean, rowNorm_eq_euclidean, rowNorm_eq_euclidean]
  have h : (EuclideanSpace.equiv (Fin r) ℝ).symm ((M - N) i) =
      (EuclideanSpace.equiv (Fin r) ℝ).symm (M i) -
        (EuclideanSpace.equiv (Fin r) ℝ).symm (N i) := by
    apply WithLp.ofLp_injective (p := 2)
    ext j
    simp
  rw [h]
  exact norm_sub_le _ _

lemma norm2Inf_add_le (hn : 0 < n) (M N : Matrix (Fin n) (Fin r) ℝ) :
    norm2Inf (r := r) hn (M + N) ≤ norm2Inf (r := r) hn M + norm2Inf (r := r) hn N := by
  rw [norm2Inf_le_iff]
  intro i
  exact (rowNorm_add_le M N i).trans (add_le_add (le_norm2Inf hn M i) (le_norm2Inf hn N i))

lemma norm2Inf_sub_le (hn : 0 < n) (M N : Matrix (Fin n) (Fin r) ℝ) :
    norm2Inf (r := r) hn (M - N) ≤ norm2Inf (r := r) hn M + norm2Inf (r := r) hn N := by
  rw [norm2Inf_le_iff]
  intro i
  exact (rowNorm_sub_le M N i).trans (add_le_add (le_norm2Inf hn M i) (le_norm2Inf hn N i))

lemma opNorm_one_matrix (r : ℕ) [NeZero r] : ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖ = 1 := by
  have h : (1 : Matrix (Fin r) (Fin r) ℝ) = diagonal (fun _ : Fin r => (1 : ℝ)) := by
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [h, Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    simp
  · haveI : Nonempty (Fin r) := ⟨⟨0, NeZero.pos r⟩⟩
    have := norm_le_pi_norm (fun _ : Fin r => (1 : ℝ)) ⟨0, NeZero.pos r⟩
    simpa using this

lemma opNorm_eq_one_of_orthonormal_cols {n r : ℕ} [NeZero r] {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) : ‖U‖ = 1 := by
  have hstar : Uᴴ = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  have h := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [hstar, hU] at h
  have h1 : ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖ = 1 := by
    exact opNorm_one_matrix r
  rw [h1] at h
  nlinarith [norm_nonneg U]

lemma opNorm_le_one_of_orthonormal_cols {n r : ℕ} [NeZero r] {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) : ‖U‖ ≤ 1 :=
  (opNorm_eq_one_of_orthonormal_cols hU).le

/-! ### Elementary norm and diagonal-inverse helpers -/

lemma rowNorm_zero {n r : ℕ} (i : Fin n) :
    rowNorm (n := n) (r := r) 0 i = 0 := by
  simp [rowNorm]

lemma rowNorm_neg {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) :
    rowNorm (-M) i = rowNorm M i := by
  simp [rowNorm]

lemma rowNorm_smul {n r : ℕ} (c : ℝ) (M : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) :
    rowNorm (c • M) i = |c| * rowNorm M i := by
  rw [rowNorm, rowNorm]
  have hsum : ∑ j : Fin r, (c • M) i j ^ 2 =
      |c| ^ 2 * ∑ j : Fin r, (M i j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [Matrix.smul_apply, mul_pow, sq_abs]
  rw [hsum, Real.sqrt_mul (sq_nonneg |c|), Real.sqrt_sq_eq_abs, abs_abs]

lemma rowNorm_eq_zero_iff {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) :
    rowNorm M i = 0 ↔ ∀ j : Fin r, M i j = 0 := by
  constructor
  · intro h j
    have hsq : (rowNorm M i) ^ 2 = 0 := by rw [h, zero_pow two_ne_zero]
    rw [rowNorm_sq] at hsq
    have hterm : (M i j) ^ 2 = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (M i k))).mp hsq j
        (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hterm
  · intro h
    rw [rowNorm_eq_euclidean]
    have hrow : M i = 0 := by ext j; exact h j
    simp [hrow]

lemma norm2Inf_eq_zero_iff (hn : 0 < n) (M : Matrix (Fin n) (Fin r) ℝ) :
    norm2Inf hn M = 0 ↔ M = 0 := by
  constructor
  · intro h
    ext i j
    have hrow : rowNorm M i = 0 := by
      apply le_antisymm
      · exact (le_norm2Inf hn M i).trans_eq h
      · exact rowNorm_nonneg M i
    exact (rowNorm_eq_zero_iff M i).mp hrow j
  · intro h
    subst h
    apply le_antisymm
    · rw [norm2Inf_le_iff]
      intro i
      simp [rowNorm_zero]
    · exact norm2Inf_nonneg hn _

lemma norm2Inf_neg (hn : 0 < n) (M : Matrix (Fin n) (Fin r) ℝ) :
    norm2Inf hn (-M) = norm2Inf hn M := by
  apply le_antisymm
  · rw [norm2Inf_le_iff]
    intro i
    simpa [rowNorm_neg] using le_norm2Inf hn M i
  · rw [norm2Inf_le_iff]
    intro i
    have h := le_norm2Inf hn (-M) i
    simpa [rowNorm_neg] using h

lemma norm2Inf_smul (hn : 0 < n) (c : ℝ) (M : Matrix (Fin n) (Fin r) ℝ) :
    norm2Inf hn (c • M) = |c| * norm2Inf hn M := by
  apply le_antisymm
  · rw [norm2Inf_le_iff]
    intro i
    rw [rowNorm_smul]
    exact mul_le_mul_of_nonneg_left (le_norm2Inf hn M i) (abs_nonneg c)
  · by_cases hc : |c| = 0
    · rw [hc, zero_mul]
      exact norm2Inf_nonneg hn _
    · have hcpos : 0 < |c| := lt_of_le_of_ne (abs_nonneg c) (Ne.symm hc)
      have hquot : norm2Inf hn M ≤ norm2Inf hn (c • M) / |c| := by
        rw [norm2Inf_le_iff]
        intro i
        have hrow : rowNorm M i = rowNorm (c • M) i / |c| := by
          rw [rowNorm_smul, mul_div_cancel_left₀ _ hcpos.ne']
        rw [hrow]
        exact div_le_div_of_nonneg_right (le_norm2Inf hn (c • M) i) hcpos.le
      rw [le_div_iff₀ hcpos] at hquot
      linarith

lemma frobNorm_eq_zero_iff (M : Matrix (Fin n) (Fin r) ℝ) :
    frobNorm M = 0 ↔ M = 0 := by
  constructor
  · intro h
    ext i j
    have hsq : (frobNorm M) ^ 2 = 0 := by rw [h, zero_pow two_ne_zero]
    rw [frobNorm_sq] at hsq
    have hrow : ∑ k : Fin r, (M i k) ^ 2 = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg (M i j)))).mp hsq i
        (Finset.mem_univ i)
    have hterm : (M i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (M i k))).mp hrow j
        (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hterm
  · intro h
    subst h
    simp [frobNorm]

/-- The Euclidean operator norm is bounded by the Frobenius norm. -/
lemma opNorm_le_frobNorm (M : Matrix (Fin n) (Fin r) ℝ) :
    ‖M‖ ≤ frobNorm M := by
  let T : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin r) ≪≫ₗ
      LinearMap.toContinuousLinearMap) M)
  have hT : ‖M‖ = ‖T‖ := rfl
  rw [hT]
  refine ContinuousLinearMap.opNorm_le_bound T (frobNorm_nonneg M) ?_
  intro x
  have hTapply : T x = WithLp.toLp 2 (M *ᵥ x.ofLp) := by
    simp [T, Matrix.toEuclideanLin_apply]
  rw [hTapply]
  have hnorm : ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ ^ 2 =
      ∑ i : Fin n, ((M *ᵥ x.ofLp) i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hxnorm : ‖x‖ ^ 2 = ∑ j : Fin r, (x.ofLp j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hsum : ∑ i : Fin n, ((M *ᵥ x.ofLp) i) ^ 2 ≤ (frobNorm M) ^ 2 * ‖x‖ ^ 2 := by
    rw [frobNorm_sq, hxnorm]
    calc
      ∑ i : Fin n, ((M *ᵥ x.ofLp) i) ^ 2
          ≤ ∑ i : Fin n, (∑ j : Fin r, (M i j) ^ 2) *
              (∑ j : Fin r, (x.ofLp j) ^ 2) := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
              (fun j => M i j) (fun j => x.ofLp j)
            simpa [Matrix.mulVec, dotProduct] using hcs
      _ = (∑ i : Fin n, ∑ j : Fin r, (M i j) ^ 2) *
              (∑ j : Fin r, (x.ofLp j) ^ 2) := by
            rw [Finset.sum_mul]
  have hsq : ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ ^ 2 ≤ (frobNorm M * ‖x‖) ^ 2 := by
    rw [mul_pow, hnorm]
    exact hsum
  have hleft : 0 ≤ ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ := norm_nonneg _
  have hright : 0 ≤ frobNorm M * ‖x‖ := mul_nonneg (frobNorm_nonneg M) (norm_nonneg x)
  nlinarith

lemma isUnit_diagonal_of_ne_zero {r : ℕ} {d : Fin r → ℝ} (hd : ∀ i, d i ≠ 0) :
    IsUnit (diagonal d) := by
  rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro i
  exact isUnit_iff_ne_zero.mpr (hd i)

lemma diag_inv_eq {r : ℕ} {d : Fin r → ℝ} (hd : ∀ i, d i ≠ 0) :
    (diagonal d)⁻¹ = diagonal (fun i => (d i)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.diagonal_apply_eq]
      rw [inv_mul_cancel₀ (hd i)]
      simp
    · intro b _ hb
      simp [Matrix.diagonal_apply_ne _ hb.symm]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : i = k
    · subst k
      rw [Matrix.diagonal_apply_ne _ hij]
      simp
    · rw [Matrix.diagonal_apply_ne _ hki]
      simp

lemma opNorm_diag_inv_le {r : ℕ} {d : Fin r → ℝ} (hd : ∀ i, d i ≠ 0) {c : ℝ} (hc : 0 < c)
    (h : ∀ i, c ≤ |d i|) :
    ‖(diagonal d)⁻¹‖ ≤ c⁻¹ := by
  rw [diag_inv_eq hd, Matrix.l2_opNorm_diagonal]
  rw [pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hc.le)]
  intro i
  rw [Real.norm_eq_abs, abs_inv]
  exact inv_anti₀ hc (h i)

lemma transpose_mul_eq_one_of_mul_transpose_eq_one {r : ℕ} {U : Matrix (Fin r) (Fin r) ℝ}
    (h : Uᵀ * U = 1) : U * Uᵀ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin r))).mp h

/-- Neumann-series inverse estimates for a matrix close to an orthogonal matrix. -/
lemma matrix_inv_neumann_bound {r : ℕ} [NeZero r]
    {H Q : Matrix (Fin r) (Fin r) ℝ}
    (hQleft : Qᵀ * Q = 1) (hQright : Q * Qᵀ = 1)
    (hclose : ‖H - Q‖ < 1) :
    IsUnit H ∧
    ‖H⁻¹ - Qᵀ‖ ≤ ‖H - Q‖ / (1 - ‖H - Q‖) ∧
    ‖H⁻¹‖ ≤ 1 / (1 - ‖H - Q‖) := by
  classical
  let Y : Matrix (Fin r) (Fin r) ℝ := Qᵀ * (H - Q)
  have hQtr_norm : ‖Qᵀ‖ = 1 := opNorm_eq_one_of_orthonormal_cols hQright
  have hYnorm : ‖Y‖ ≤ ‖H - Q‖ := by
    calc
      ‖Y‖ = ‖Qᵀ * (H - Q)‖ := rfl
      _ ≤ ‖Qᵀ‖ * ‖H - Q‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖H - Q‖ := by rw [hQtr_norm, one_mul]
  have hYlt : ‖Y‖ < 1 := lt_of_le_of_lt hYnorm hclose
  let t : Matrix (Fin r) (Fin r) ℝ := -Y
  have ht : ‖t‖ < 1 := by simpa [t, norm_neg] using hYlt
  have h1Yunit : IsUnit (1 + Y) := by
    simpa [t, sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one ht
  let R : Matrix (Fin r) (Fin r) ℝ := Ring.inverse (1 + Y)
  have hR : R = ∑' k : ℕ, t ^ k := by
    have h1 : (1 + Y : Matrix (Fin r) (Fin r) ℝ) = 1 - t := by simp [t]
    calc
      R = Ring.inverse (1 + Y) := rfl
      _ = Ring.inverse (1 - t) := by rw [h1]
      _ = ∑' k : ℕ, t ^ k := (geom_series_eq_inverse t ht).symm
  have hRnorm : ‖R‖ ≤ 1 / (1 - ‖Y‖) := by
    have hsum := tsum_geometric_le_of_norm_lt_one t ht
    rw [opNorm_one_matrix r] at hsum
    rw [hR]
    have hbound : ‖∑' k : ℕ, t ^ k‖ ≤ (1 - ‖Y‖)⁻¹ := by
      have htY : ‖t‖ = ‖Y‖ := norm_neg Y
      have hsum' : ‖∑' k : ℕ, t ^ k‖ ≤ (1 : ℝ) - 1 + (1 - ‖Y‖)⁻¹ := by
        simpa [htY] using hsum
      simpa using hsum'
    simpa [one_div] using hbound
  have hH_eq : H = Q * (1 + Y) := by
    rw [mul_add, mul_one]
    change H = Q + Q * (Qᵀ * (H - Q))
    rw [← mul_assoc, hQright, one_mul]
    abel
  have hRright : R * (1 + Y) = 1 := by
    simpa [R] using Ring.inverse_mul_cancel (1 + Y) h1Yunit
  have hRleft : (1 + Y) * R = 1 := by
    simpa [R] using Ring.mul_inverse_cancel (1 + Y) h1Yunit
  have hmul : H * (R * Qᵀ) = 1 := by
    rw [hH_eq]
    calc
      Q * (1 + Y) * (R * Qᵀ) = Q * ((1 + Y) * (R * Qᵀ)) := by rw [mul_assoc]
      _ = Q * (((1 + Y) * R) * Qᵀ) := by rw [mul_assoc]
      _ = Q * (1 * Qᵀ) := by rw [hRleft]
      _ = Q * Qᵀ := by rw [one_mul]
      _ = 1 := hQright
  have hcomm : (R * Qᵀ) * H = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin r))).mp hmul
  have hHunit : IsUnit H := ⟨⟨H, R * Qᵀ, hmul, hcomm⟩, rfl⟩
  have hInv : H⁻¹ = R * Qᵀ := Matrix.inv_eq_right_inv hmul
  have hRsub : R - 1 = -(R * Y) := by
    calc
      R - 1 = R * 1 - R * (1 + Y) := by rw [mul_one, hRright]
      _ = R * (1 - (1 + Y)) := by rw [mul_sub]
      _ = R * (-Y) := by
        congr 1
        abel
      _ = -(R * Y) := by rw [mul_neg]
  have hInv_sub : H⁻¹ - Qᵀ = -((R * Y) * Qᵀ) := by
    rw [hInv]
    calc
      R * Qᵀ - Qᵀ = (R - 1) * Qᵀ := by rw [sub_mul, one_mul]
      _ = (-(R * Y)) * Qᵀ := by rw [hRsub]
      _ = -((R * Y) * Qᵀ) := by rw [neg_mul]
  have hdiff_norm : ‖H⁻¹ - Qᵀ‖ ≤ ‖R‖ * ‖Y‖ := by
    rw [hInv_sub, norm_neg]
    calc
      ‖(R * Y) * Qᵀ‖ ≤ ‖R * Y‖ * ‖Qᵀ‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖R * Y‖ := by rw [hQtr_norm, mul_one]
      _ ≤ ‖R‖ * ‖Y‖ := Matrix.l2_opNorm_mul _ _
  have hxpos : 0 < 1 - ‖H - Q‖ := by linarith
  have hRnorm' : ‖R‖ ≤ 1 / (1 - ‖H - Q‖) := by
    have hden : 1 - ‖H - Q‖ ≤ 1 - ‖Y‖ := by linarith
    exact hRnorm.trans (one_div_le_one_div_of_le hxpos hden)
  have hdiff_bound : ‖H⁻¹ - Qᵀ‖ ≤ ‖H - Q‖ / (1 - ‖H - Q‖) := by
    calc
      ‖H⁻¹ - Qᵀ‖ ≤ ‖R‖ * ‖Y‖ := hdiff_norm
      _ ≤ (1 / (1 - ‖H - Q‖)) * ‖H - Q‖ := by
        exact mul_le_mul hRnorm' hYnorm (norm_nonneg _) (by positivity)
      _ = ‖H - Q‖ / (1 - ‖H - Q‖) := by rw [one_div, inv_mul_eq_div]
  have hinv_bound : ‖H⁻¹‖ ≤ 1 / (1 - ‖H - Q‖) := by
    calc
      ‖H⁻¹‖ = ‖(H⁻¹ - Qᵀ) + Qᵀ‖ := by abel_nf
      _ ≤ ‖H⁻¹ - Qᵀ‖ + ‖Qᵀ‖ := norm_add_le _ _
      _ ≤ ‖H - Q‖ / (1 - ‖H - Q‖) + 1 := by
        rw [hQtr_norm]
        gcongr
      _ = 1 / (1 - ‖H - Q‖) := by
        field_simp [hxpos.ne']
        ring
  exact ⟨hHunit, hdiff_bound, hinv_bound⟩

/-! ### SVD sign function and external spectral perturbation results -/

/-- Data in a singular value decomposition of a real square matrix. -/
structure SVDSignData (r : ℕ) (H : Matrix (Fin r) (Fin r) ℝ) where
  U : Matrix (Fin r) (Fin r) ℝ
  V : Matrix (Fin r) (Fin r) ℝ
  D : Fin r → ℝ
  hU : Uᵀ * U = 1
  hV : Vᵀ * V = 1
  hD : ∀ i, 0 ≤ D i
  hdecomp : H = U * diagonal D * Vᵀ

/-- Existence of a real SVD (Stewart and Sun, 1990, Chapter I). -/
axiom svd_exists {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ) :
    Nonempty (SVDSignData r H)

noncomputable def svdSignData {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ) : SVDSignData r H :=
  Classical.choice (svd_exists H)

/-- The orthogonal matrix `sgn(H) = Ū V̄ᵀ` from an SVD `H = Ū Σ̄ V̄ᵀ`. -/
noncomputable def matrixSign {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  (svdSignData H).U * (svdSignData H).Vᵀ

lemma matrixSign_transpose_mul_self {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ) :
    (matrixSign H)ᵀ * matrixSign H = 1 := by
  classical
  let d := svdSignData H
  have hV' : d.V * d.Vᵀ = 1 := transpose_mul_eq_one_of_mul_transpose_eq_one d.hV
  have htrans : (matrixSign H)ᵀ = d.V * d.Uᵀ := by
    simp [matrixSign, d, Matrix.transpose_mul]
  rw [htrans]
  calc
    d.V * d.Uᵀ * (d.U * d.Vᵀ) = d.V * (d.Uᵀ * d.U) * d.Vᵀ := by simp [Matrix.mul_assoc]
    _ = d.V * 1 * d.Vᵀ := by rw [d.hU]
    _ = d.V * d.Vᵀ := by rw [mul_one]
    _ = 1 := hV'

lemma matrixSign_mul_transpose_self {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ) :
    matrixSign H * (matrixSign H)ᵀ = 1 := by
  classical
  let d := svdSignData H
  have hU' : d.U * d.Uᵀ = 1 := transpose_mul_eq_one_of_mul_transpose_eq_one d.hU
  have htrans : (matrixSign H)ᵀ = d.V * d.Uᵀ := by
    simp [matrixSign, d, Matrix.transpose_mul]
  rw [htrans]
  calc
    d.U * d.Vᵀ * (d.V * d.Uᵀ) = d.U * (d.Vᵀ * d.V) * d.Uᵀ := by simp [Matrix.mul_assoc]
    _ = d.U * 1 * d.Uᵀ := by rw [d.hV]
    _ = d.U * d.Uᵀ := by rw [mul_one]
    _ = 1 := hU'

lemma matrixSign_opNorm {r : ℕ} [NeZero r] (H : Matrix (Fin r) (Fin r) ℝ) :
    ‖matrixSign H‖ = 1 :=
  opNorm_eq_one_of_orthonormal_cols (matrixSign_transpose_mul_self H)

/-- Weyl's inequality (Stewart and Sun, 1990, Chapter IV, Corollary 4.9). -/
axiom weyl_eigenvalue_abs_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin n) :
    |orderedEigenvalues A hA i - orderedEigenvalues B hB i| ≤ ‖A - B‖

/-- Davis--Kahan sin Θ bound combined with Weyl's inequality, with the eigen-gap of the
reference matrix `Astar` (Davis and Kahan, 1970; Stewart and Sun, 1990). -/
axiom davisKahan_projection_bound
    {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r)
    (A Astar : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (U Ustar : Matrix (Fin n) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) (hUstar : Ustarᵀ * Ustar = 1)
    (hAeig : A * U = U * diagonal (fun j => orderedEigenvalues A hA (blockIdx s hs j)))
    (hAstareig : Astar * Ustar =
      Ustar * diagonal (fun j => orderedEigenvalues Astar hAstar (blockIdx s hs j)))
    (hΔ : 0 < Δstar Astar hAstar s hs hr)
    (hsmall : ‖A - Astar‖ < Δstar Astar hAstar s hs hr) :
    ‖U * Uᵀ - Ustar * Ustarᵀ‖ ≤
      ‖(A - Astar) * Ustar‖ / (Δstar Astar hAstar s hs hr - ‖A - Astar‖)

/-- Davis--Kahan projection perturbation with the eigen-gap of the reference matrix `A`
(Davis and Kahan, 1970; Stewart and Sun, 1990). -/
axiom davisKahan_reference_gap_bound
    {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r)
    (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (U V : Matrix (Fin n) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hAeig : A * U = U * diagonal (fun j => orderedEigenvalues A hA (blockIdx s hs j)))
    (hBeig : B * V = V * diagonal (fun j => orderedEigenvalues B hB (blockIdx s hs j)))
    {δ : ℝ} (hδ : 0 < δ)
    (hupper : 0 < s →
      δ ≤ orderedEigenvalues A hA ⟨s - 1, by omega⟩ - orderedEigenvalues A hA ⟨s, by omega⟩)
    (hlower : ∀ hlt : s + r < n,
      δ ≤ orderedEigenvalues A hA ⟨s + r - 1, by omega⟩ -
        orderedEigenvalues A hA ⟨s + r, hlt⟩) :
    ‖U * Uᵀ - V * Vᵀ‖ ≤ 2 * ‖(B - A) * U‖ / δ

/-- Singular values of `Uᵀ Ustar` versus canonical angles and principal projection difference
(Stewart and Sun, 1990, Chapter I, Corollary 5.4 and Theorem 5.5). -/
axiom sqrt_norm_sign_sub_le_projection_diff
    {n r : ℕ} (U Ustar : Matrix (Fin n) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) (hUstar : Ustarᵀ * Ustar = 1) :
    Real.sqrt ‖Uᵀ * Ustar - matrixSign (Uᵀ * Ustar)‖ ≤
      ‖U * Uᵀ - Ustar * Ustarᵀ‖

/-! ### Bounds for `U*` and `Λ*` -/

lemma Ustar_frobNorm_sq (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) :
    (frobNorm (Ustar Astar hAstar s hs)) ^ 2 = (r : ℝ) := by
  classical
  rw [frobNorm_sq]
  rw [Finset.sum_comm]
  have hcol : ∀ j : Fin r, ∑ i : Fin n, (Ustar Astar hAstar s hs i j) ^ 2 = 1 := by
    intro j
    have h := congr_fun (congr_fun (Ustar_transpose_mul_Ustar Astar hAstar s hs) j) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, sq] using h
  simp_rw [hcol]
  simp

lemma Ustar_norm2Inf_ge_sqrt_div (hn : 0 < n) (hr : 0 < r)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) :
    Real.sqrt ((r : ℝ) / (n : ℝ)) ≤ norm2Inf hn (Ustar Astar hAstar s hs) := by
  let U := Ustar Astar hAstar s hs
  have hsum : ∑ i : Fin n, (rowNorm U i) ^ 2 = (r : ℝ) := by
    rw [← frobNorm_sq_eq_sum_rowNorm_sq, Ustar_frobNorm_sq]
  have hle : ∑ i : Fin n, (rowNorm U i) ^ 2 ≤
      ∑ _i : Fin n, (norm2Inf hn U) ^ 2 := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    exact pow_le_pow_left₀ (rowNorm_nonneg U i) (le_norm2Inf hn U i) 2
  have hbound : (r : ℝ) ≤ (n : ℝ) * (norm2Inf hn U) ^ 2 := by
    calc
      (r : ℝ) = ∑ i : Fin n, (rowNorm U i) ^ 2 := hsum.symm
      _ ≤ ∑ _i : Fin n, (norm2Inf hn U) ^ 2 := hle
      _ = (n : ℝ) * (norm2Inf hn U) ^ 2 := by simp
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiv : (r : ℝ) / (n : ℝ) ≤ (norm2Inf hn U) ^ 2 := by
    rw [div_le_iff₀ hnpos]
    rw [mul_comm]
    exact hbound
  calc
    Real.sqrt ((r : ℝ) / (n : ℝ)) ≤ Real.sqrt ((norm2Inf hn U) ^ 2) :=
      Real.sqrt_le_sqrt hdiv
    _ = norm2Inf hn U := Real.sqrt_sq (norm2Inf_nonneg hn U)

lemma Ustar_norm2Inf_pos (hn : 0 < n) (hr : 0 < r)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) :
    0 < norm2Inf hn (Ustar Astar hAstar s hs) := by
  have h := Ustar_norm2Inf_ge_sqrt_div hn hr Astar hAstar s hs
  have hpos : 0 < Real.sqrt ((r : ℝ) / (n : ℝ)) := by
    apply Real.sqrt_pos.mpr
    exact div_pos (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr hn)
  linarith

lemma maxCenter_eq_kappa_mul_Δstar (Astar : Matrix (Fin n) (Fin n) ℝ)
    (hAstar : Astar.IsHermitian) (s : ℕ) (hs : s + r ≤ n) (hr : 0 < r)
    (hΔ : 0 < Δstar Astar hAstar s hs hr) :
    maxCenter Astar hAstar s hs hr = kappa Astar hAstar s hs hr * Δstar Astar hAstar s hs hr := by
  unfold kappa
  rw [div_mul_cancel₀ _ hΔ.ne']

lemma opNorm_Λstar_eq_maxCenter (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (hr : 0 < r) :
    ‖Λstar Astar hAstar s hs‖ = maxCenter Astar hAstar s hs hr := by
  rw [Λstar_eq_diagonal, Matrix.l2_opNorm_diagonal]
  exact norm_lambdaStar_eq_maxCenter Astar hAstar s hs hr

lemma Δstar_le_opNorm_Λstar (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (hr : 0 < r) :
    Δstar Astar hAstar s hs hr ≤ ‖Λstar Astar hAstar s hs‖ := by
  rw [opNorm_Λstar_eq_maxCenter Astar hAstar s hs hr]
  exact (Δstar_le_minCenter Astar hAstar s hs hr).trans
    (minCenter_le_maxCenter Astar hAstar s hs hr)

lemma lambdaStar_ne_zero (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (hr : 0 < r)
    (hΔ : 0 < Δstar Astar hAstar s hs hr) (j : Fin r) :
    lambdaStar Astar hAstar s hs j ≠ 0 := by
  have hpos : 0 < |lambdaStar Astar hAstar s hs j| :=
    lt_of_lt_of_le hΔ (Δstar_le_lambda_abs Astar hAstar s hs hr j)
  exact abs_pos.mp hpos

lemma opNorm_Λstar_inv_le (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (hr : 0 < r)
    (hΔ : 0 < Δstar Astar hAstar s hs hr) :
    ‖(Λstar Astar hAstar s hs)⁻¹‖ ≤ (Δstar Astar hAstar s hs hr)⁻¹ := by
  rw [Λstar_eq_diagonal]
  exact opNorm_diag_inv_le (lambdaStar_ne_zero Astar hAstar s hs hr hΔ) hΔ
    (fun j => Δstar_le_lambda_abs Astar hAstar s hs hr j)

lemma lambdaStar_sub_le_opNorm (Astar Bstar : Matrix (Fin n) (Fin n) ℝ)
    (hAstar : Astar.IsHermitian) (hBstar : Bstar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (j : Fin r) :
    |lambdaStar Bstar hBstar s hs j - lambdaStar Astar hAstar s hs j| ≤
      ‖Bstar - Astar‖ := by
  simpa [lambdaStar, selectedEigenvalues] using
    weyl_eigenvalue_abs_le Bstar Astar hBstar hAstar (blockIdx s hs j)

lemma opNorm_LambdaOf_sub_le (Bstar Astar : Matrix (Fin n) (Fin n) ℝ)
    (hBstar : Bstar.IsHermitian) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) :
    ‖LambdaOf Bstar hBstar s hs - Λstar Astar hAstar s hs‖ ≤ ‖Bstar - Astar‖ := by
  have hdiag : diagonal (selectedEigenvalues Bstar hBstar s hs) -
      diagonal (lambdaStar Astar hAstar s hs) =
      diagonal (fun j => selectedEigenvalues Bstar hBstar s hs j -
        lambdaStar Astar hAstar s hs j) := by
    ext i j
    by_cases hij : i = j
    · subst i
      simp [Matrix.diagonal]
    · simp [Matrix.diagonal, hij]
  rw [LambdaOf, Λstar_eq_diagonal, hdiag]
  rw [Matrix.l2_opNorm_diagonal]
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  rw [Real.norm_eq_abs]
  exact lambdaStar_sub_le_opNorm Astar Bstar hAstar hBstar s hs j

lemma selectedEigenvalues_lower_of_weyl (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (hr : 0 < r) (j : Fin r) :
    Δstar Astar hAstar s hs hr - ‖A - Astar‖ ≤
      |orderedEigenvalues A hA (blockIdx s hs j)| := by
  have hΔ := Δstar_le_lambda_abs Astar hAstar s hs hr j
  have hw := weyl_eigenvalue_abs_le A Astar hA hAstar (blockIdx s hs j)
  have htri : |orderedEigenvalues Astar hAstar (blockIdx s hs j)| ≤
      |orderedEigenvalues A hA (blockIdx s hs j)| +
        |orderedEigenvalues A hA (blockIdx s hs j) -
          orderedEigenvalues Astar hAstar (blockIdx s hs j)| := by
    have h := abs_add_le (orderedEigenvalues A hA (blockIdx s hs j))
      (orderedEigenvalues Astar hAstar (blockIdx s hs j) -
        orderedEigenvalues A hA (blockIdx s hs j))
    have hsum : orderedEigenvalues A hA (blockIdx s hs j) +
        (orderedEigenvalues Astar hAstar (blockIdx s hs j) -
          orderedEigenvalues A hA (blockIdx s hs j)) =
        orderedEigenvalues Astar hAstar (blockIdx s hs j) := by ring
    rw [hsum, abs_sub_comm] at h
    exact h
  have hΔ' : Δstar Astar hAstar s hs hr ≤
      |orderedEigenvalues Astar hAstar (blockIdx s hs j)| := by
    simpa [lambdaStar, selectedEigenvalues] using hΔ
  linarith

lemma LambdaOf_isUnit_of_weyl (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (hr : 0 < r)
    (hΔ : 0 < Δstar Astar hAstar s hs hr) (hsmall : ‖A - Astar‖ < Δstar Astar hAstar s hs hr) :
    IsUnit (LambdaOf A hA s hs) := by
  rw [LambdaOf]
  apply isUnit_diagonal_of_ne_zero
  intro j
  have hlow := selectedEigenvalues_lower_of_weyl A Astar hA hAstar s hs hr j
  have hpos : 0 < |orderedEigenvalues A hA (blockIdx s hs j)| := by linarith
  exact abs_pos.mp hpos

lemma opNorm_LambdaOf_inv_le (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (hr : 0 < r)
    (hΔ : 0 < Δstar Astar hAstar s hs hr) (hsmall : ‖A - Astar‖ < Δstar Astar hAstar s hs hr) :
    ‖(LambdaOf A hA s hs)⁻¹‖ ≤ (Δstar Astar hAstar s hs hr - ‖A - Astar‖)⁻¹ := by
  rw [LambdaOf]
  have hd : ∀ j : Fin r, orderedEigenvalues A hA (blockIdx s hs j) ≠ 0 := by
    intro j
    have hlow := selectedEigenvalues_lower_of_weyl A Astar hA hAstar s hs hr j
    have hpos : 0 < |orderedEigenvalues A hA (blockIdx s hs j)| := by linarith
    exact abs_pos.mp hpos
  exact opNorm_diag_inv_le hd (by linarith)
    (fun j => selectedEigenvalues_lower_of_weyl A Astar hA hAstar s hs hr j)

lemma LambdaOf_mul_inv (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (hunit : IsUnit (LambdaOf A hA s hs)) :
    LambdaOf A hA s hs * (LambdaOf A hA s hs)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)

lemma inv_mul_LambdaOf (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (hunit : IsUnit (LambdaOf A hA s hs)) :
    (LambdaOf A hA s hs)⁻¹ * LambdaOf A hA s hs = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)

/-! ### Selector algebra and Lemma 2 -/

noncomputable def Hmat {n r : ℕ} (U Ustar : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Uᵀ * Ustar

noncomputable def Vmat {n r : ℕ} (Um Ustar : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin n) (Fin r) ℝ :=
  Um * Hmat Um Ustar - Ustar

lemma selector_orthonormal (sel : EigenSelector n r s hs) (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsHermitian) :
    (sel.toFun M)ᵀ * sel.toFun M = 1 :=
  sel.orthonormal M hM

lemma selector_eigen_eq (sel : EigenSelector n r s hs) (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsHermitian) :
    M * sel.toFun M = sel.toFun M * LambdaOf M hM s hs :=
  sel.eigen_eq M hM

lemma selector_opNorm_eq_one (hr : 0 < r) (sel : EigenSelector n r s hs)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) :
    ‖sel.toFun M‖ = 1 := by
  haveI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  exact opNorm_eq_one_of_orthonormal_cols (selector_orthonormal sel M hM)

lemma selector_transpose_mul_eq (sel : EigenSelector n r s hs)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) :
    (sel.toFun M)ᵀ * M = LambdaOf M hM s hs * (sel.toFun M)ᵀ := by
  have hMtrans : Mᵀ = M := by
    have h := hM
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have hΛtrans : (LambdaOf M hM s hs)ᵀ = LambdaOf M hM s hs := by
    simp [LambdaOf, Matrix.diagonal_transpose]
  have h := congrArg Matrix.transpose (sel.eigen_eq M hM)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hMtrans, hΛtrans] at h
  exact h

lemma Hmat_opNorm_le_one (hr : 0 < r) {U Ustar : Matrix (Fin n) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hUstar : Ustarᵀ * Ustar = 1) :
    ‖Hmat U Ustar‖ ≤ 1 := by
  haveI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  have hUnorm : ‖Uᵀ‖ = 1 := by
    rw [norm_transpose]
    exact opNorm_eq_one_of_orthonormal_cols hU
  have hUsnorm : ‖Ustar‖ = 1 := opNorm_eq_one_of_orthonormal_cols hUstar
  calc
    ‖Hmat U Ustar‖ = ‖Uᵀ * Ustar‖ := rfl
    _ ≤ ‖Uᵀ‖ * ‖Ustar‖ := Matrix.l2_opNorm_mul _ _
    _ = 1 := by rw [hUnorm, hUsnorm, mul_one]

lemma rowNorm_mul_orthogonal {n r : ℕ} [NeZero r] (U : Matrix (Fin n) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin r) ℝ) (hQleft : Qᵀ * Q = 1) (hQright : Q * Qᵀ = 1)
    (i : Fin n) :
    rowNorm (U * Q) i = rowNorm U i := by
  let v : EuclideanSpace ℝ (Fin r) := (EuclideanSpace.equiv (Fin r) ℝ).symm (U i)
  have hv : ‖v‖ = rowNorm U i := (rowNorm_eq_euclidean U i).symm
  have hvec : (EuclideanSpace.equiv (Fin r) ℝ).symm ((U * Q) i) =
      (EuclideanSpace.equiv (Fin r) ℝ).symm (Qᵀ *ᵥ (U i)) := by
    apply (EuclideanSpace.equiv (Fin r) ℝ).injective
    ext j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  have hQnorm : ‖Q‖ = 1 := opNorm_eq_one_of_orthonormal_cols hQleft
  have hQtrnorm : ‖Qᵀ‖ = 1 := opNorm_eq_one_of_orthonormal_cols hQright
  have hle : rowNorm (U * Q) i ≤ rowNorm U i := by
    rw [rowNorm_eq_euclidean (U * Q) i, hvec, ← hv]
    have h := Matrix.l2_opNorm_mulVec Qᵀ v
    rw [hQtrnorm, one_mul] at h
    simpa [v] using h
  have hge : rowNorm U i ≤ rowNorm (U * Q) i := by
    have h := Matrix.l2_opNorm_mulVec Q
      ((EuclideanSpace.equiv (Fin r) ℝ).symm (Qᵀ *ᵥ (U i)))
    rw [hQnorm, one_mul] at h
    have h' : ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (U i)‖ ≤
        ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (Qᵀ *ᵥ (U i))‖ := by
      simpa [Matrix.mulVec_mulVec, hQright] using h
    rw [rowNorm_eq_euclidean U i, rowNorm_eq_euclidean (U * Q) i, hvec]
    exact h'
  exact le_antisymm hle hge

lemma norm2Inf_mul_orthogonal (hn : 0 < n) {r : ℕ} [NeZero r]
    (U : Matrix (Fin n) (Fin r) ℝ) (Q : Matrix (Fin r) (Fin r) ℝ)
    (hQleft : Qᵀ * Q = 1) (hQright : Q * Qᵀ = 1) :
    norm2Inf hn (U * Q) = norm2Inf hn U := by
  apply le_antisymm
  · rw [norm2Inf_le_iff]
    intro i
    rw [rowNorm_mul_orthogonal U Q hQleft hQright i]
    exact le_norm2Inf hn U i
  · rw [norm2Inf_le_iff]
    intro i
    rw [← rowNorm_mul_orthogonal U Q hQleft hQright i]
    exact le_norm2Inf hn (U * Q) i

lemma U_mul_Hmat (U Ustar : Matrix (Fin n) (Fin r) ℝ) :
    U * Hmat U Ustar = (U * Uᵀ) * Ustar := by
  simp [Hmat, Matrix.mul_assoc]

lemma projector_sub_mul_eq_H_sub (U Ustar : Matrix (Fin n) (Fin r) ℝ)
    (hUstar : Ustarᵀ * Ustar = 1) :
    U * Hmat U Ustar - Ustar = (U * Uᵀ - Ustar * Ustarᵀ) * Ustar := by
  rw [U_mul_Hmat, Matrix.sub_mul]
  simp only [Matrix.mul_assoc, hUstar, Matrix.mul_one]

lemma projector_sub_mul_eq_Vmat (Um Ustar : Matrix (Fin n) (Fin r) ℝ)
    (hUstar : Ustarᵀ * Ustar = 1) :
    Vmat Um Ustar = (Um * Umᵀ - Ustar * Ustarᵀ) * Ustar := by
  rw [Vmat, Hmat, Matrix.sub_mul]
  simp only [Matrix.mul_assoc, hUstar, Matrix.mul_one]

lemma Hmat_sub_Hmat_eq (U Um Ustar : Matrix (Fin n) (Fin r) ℝ) :
    U * Hmat U Ustar - Um * Hmat Um Ustar =
      (U * Uᵀ - Um * Umᵀ) * Ustar := by
  rw [Hmat, Hmat, Matrix.sub_mul]
  simp only [Matrix.mul_assoc]

/-- Lemma 2, first norm: `‖H‖₂ ≤ 1`. -/
lemma lemma2_H_norm_le_one (hr : 0 < r) {U Ustar : Matrix (Fin n) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hUstar : Ustarᵀ * Ustar = 1) :
    ‖Hmat U Ustar‖ ≤ 1 :=
  Hmat_opNorm_le_one hr hU hUstar

/-- Lemma 2, square-root sign bound from canonical angles and Davis--Kahan. -/
lemma lemma2_sqrt_sign_bound
    {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r)
    (A Astar : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs)
    {γbar : ℝ} (hΔ : 0 < Δstar Astar hAstar s hs hr)
    (hγbar : γbar = ‖A - Astar‖ / Δstar Astar hAstar s hs hr)
    (hγbar_lt : γbar < 1) :
    Real.sqrt ‖Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
        matrixSign (Hmat (selA.toFun A) (Ustar Astar hAstar s hs))‖ ≤ γbar / (1 - γbar) := by
  haveI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  let U := selA.toFun A
  let Us := Ustar Astar hAstar s hs
  let H := Hmat U Us
  have hU : Uᵀ * U = 1 := selector_orthonormal selA A hA
  have hUs : Usᵀ * Us = 1 := Ustar_transpose_mul_Ustar Astar hAstar s hs
  have hUeig : A * U = U * diagonal (fun j => orderedEigenvalues A hA (blockIdx s hs j)) := by
    simpa [U, LambdaOf, selectedEigenvalues] using selector_eigen_eq selA A hA
  have hUseig : Astar * Us =
      Us * diagonal (fun j => orderedEigenvalues Astar hAstar (blockIdx s hs j)) := by
    simpa [Us, Ustar, LambdaOf, selectedEigenvalues, lambdaStar] using
      Astar_mul_Ustar Astar hAstar s hs
  have hEsmall : ‖A - Astar‖ < Δstar Astar hAstar s hs hr := by
    have hΔpos : 0 < Δstar Astar hAstar s hs hr := hΔ
    have hnormnonneg : 0 ≤ ‖A - Astar‖ := norm_nonneg _
    rw [hγbar] at hγbar_lt
    rw [div_lt_one hΔpos] at hγbar_lt
    exact hγbar_lt
  have hproj := sqrt_norm_sign_sub_le_projection_diff U Us hU hUs
  have hdk := davisKahan_projection_bound hs hr A Astar hA hAstar U Us hU hUs hUeig hUseig hΔ hEsmall
  have hUs_norm : ‖Us‖ = 1 := opNorm_eq_one_of_orthonormal_cols hUs
  have hEU_le : ‖(A - Astar) * Us‖ ≤ ‖A - Astar‖ := by
    calc
      ‖(A - Astar) * Us‖ ≤ ‖A - Astar‖ * ‖Us‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖A - Astar‖ := by rw [hUs_norm, mul_one]
  have hdenom_pos : 0 < Δstar Astar hAstar s hs hr - ‖A - Astar‖ := by
    have : ‖A - Astar‖ < Δstar Astar hAstar s hs hr := hEsmall
    linarith
  have hPdiff : ‖U * Uᵀ - Us * Usᵀ‖ ≤
      ‖A - Astar‖ / (Δstar Astar hAstar s hs hr - ‖A - Astar‖) := by
    calc
      ‖U * Uᵀ - Us * Usᵀ‖ ≤
          ‖(A - Astar) * Us‖ / (Δstar Astar hAstar s hs hr - ‖A - Astar‖) := hdk
      _ ≤ ‖A - Astar‖ / (Δstar Astar hAstar s hs hr - ‖A - Astar‖) := by
        gcongr
  have hratio : ‖A - Astar‖ / (Δstar Astar hAstar s hs hr - ‖A - Astar‖) =
      γbar / (1 - γbar) := by
    rw [hγbar]
    field_simp [hΔ.ne', (show 1 - ‖A - Astar‖ / Δstar Astar hAstar s hs hr ≠ 0 by
      intro hzero
      have : ‖A - Astar‖ / Δstar Astar hAstar s hs hr < 1 := by rw [← hγbar]; exact hγbar_lt
      linarith)]
  calc
    Real.sqrt ‖H - matrixSign H‖ = Real.sqrt ‖Uᵀ * Us - matrixSign (Uᵀ * Us)‖ := rfl
    _ ≤ ‖U * Uᵀ - Us * Usᵀ‖ := hproj
    _ ≤ ‖A - Astar‖ / (Δstar Astar hAstar s hs hr - ‖A - Astar‖) := hPdiff
    _ = γbar / (1 - γbar) := hratio

/-- Lemma 2, squared sign bound. -/
lemma lemma2_sign_sub_le (hr : 0 < r) {U Ustar : Matrix (Fin n) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hUstar : Ustarᵀ * Ustar = 1)
    {γbar : ℝ} (hγbar_nonneg : 0 ≤ γbar) (hγbar_lt : γbar < 1)
    (hsqrt : Real.sqrt ‖Hmat U Ustar - matrixSign (Hmat U Ustar)‖ ≤ γbar / (1 - γbar)) :
    ‖Hmat U Ustar - matrixSign (Hmat U Ustar)‖ ≤ (γbar / (1 - γbar)) ^ 2 := by
  have hrhs_nonneg : 0 ≤ γbar / (1 - γbar) :=
    div_nonneg hγbar_nonneg (by linarith)
  exact (Real.sqrt_le_iff.mp hsqrt).2

lemma lemma2_sign_sub_le_one (hr : 0 < r) {U Ustar : Matrix (Fin n) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hUstar : Ustarᵀ * Ustar = 1)
    {γbar : ℝ} (hγbar_nonneg : 0 ≤ γbar) (hγbar_half : γbar ≤ 1 / 2)
    (hsqrt : Real.sqrt ‖Hmat U Ustar - matrixSign (Hmat U Ustar)‖ ≤ γbar / (1 - γbar)) :
    ‖Hmat U Ustar - matrixSign (Hmat U Ustar)‖ ≤ 1 := by
  have hlt : γbar < 1 := by linarith
  have hsq := lemma2_sign_sub_le hr hU hUstar hγbar_nonneg hlt hsqrt
  have hfrac_nonneg : 0 ≤ γbar / (1 - γbar) := div_nonneg hγbar_nonneg (by linarith)
  have hfrac_le_one : γbar / (1 - γbar) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hsq_le : (γbar / (1 - γbar)) ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ hfrac_nonneg hfrac_le_one 2
    simpa using this
  exact hsq.trans hsq_le

/-- Lemma 2, inverse and inverse-perturbation bounds when `γ̄ < 1/2`. -/
lemma lemma2_H_inv_bounds (hr : 0 < r) {U Ustar : Matrix (Fin n) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hUstar : Ustarᵀ * Ustar = 1)
    {γbar : ℝ} (hγbar_nonneg : 0 ≤ γbar) (hγbar_half : γbar < 1 / 2)
    (hsqrt : Real.sqrt ‖Hmat U Ustar - matrixSign (Hmat U Ustar)‖ ≤ γbar / (1 - γbar)) :
    IsUnit (Hmat U Ustar) ∧
    ‖(Hmat U Ustar)⁻¹ - (matrixSign (Hmat U Ustar))ᵀ‖ ≤ γbar ^ 2 / (1 - 2 * γbar) ∧
    ‖(Hmat U Ustar)⁻¹‖ ≤ (1 - γbar) ^ 2 / (1 - 2 * γbar) := by
  haveI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  let H := Hmat U Ustar
  let Q := matrixSign H
  have hQleft : Qᵀ * Q = 1 := matrixSign_transpose_mul_self H
  have hQright : Q * Qᵀ = 1 := matrixSign_mul_transpose_self H
  have hsub : ‖H - Q‖ ≤ (γbar / (1 - γbar)) ^ 2 :=
    lemma2_sign_sub_le hr hU hUstar hγbar_nonneg (by linarith) hsqrt
  have hfrac_nonneg : 0 ≤ γbar / (1 - γbar) := div_nonneg hγbar_nonneg (by linarith)
  have hfrac_lt_one : γbar / (1 - γbar) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hx_lt_one : ‖H - Q‖ < 1 := by
    have hsq_lt : (γbar / (1 - γbar)) ^ 2 < 1 := by
      have := pow_lt_pow_left₀ hfrac_lt_one hfrac_nonneg (by norm_num : (2 : ℕ) ≠ 0)
      simpa using this
    exact lt_of_le_of_lt hsub hsq_lt
  have hneumann := matrix_inv_neumann_bound hQleft hQright hx_lt_one
  have hx_nonneg : 0 ≤ ‖H - Q‖ := norm_nonneg _
  have hx1 : 1 - ‖H - Q‖ > 0 := by linarith
  have hg2_nonneg : 0 ≤ (γbar / (1 - γbar)) ^ 2 := sq_nonneg _
  have hg2_lt_one : (γbar / (1 - γbar)) ^ 2 < 1 := by
    exact pow_lt_one₀ hfrac_nonneg hfrac_lt_one (by norm_num)
  have hqx_bound : ‖H - Q‖ / (1 - ‖H - Q‖) ≤ γbar ^ 2 / (1 - 2 * γbar) := by
    have h1 : ‖H - Q‖ / (1 - ‖H - Q‖) ≤
        (γbar / (1 - γbar)) ^ 2 / (1 - (γbar / (1 - γbar)) ^ 2) := by
      rw [div_le_div_iff₀ hx1 (by linarith)]
      have hden : 0 < 1 - (γbar / (1 - γbar)) ^ 2 := by linarith
      have hpos1 : 0 ≤ 1 - ‖H - Q‖ := hx1.le
      have hpos2 : 0 ≤ 1 - (γbar / (1 - γbar)) ^ 2 := hden.le
      nlinarith [hsub, hx_nonneg, hg2_nonneg, hx1, hden]
    have halg : (γbar / (1 - γbar)) ^ 2 / (1 - (γbar / (1 - γbar)) ^ 2) =
        γbar ^ 2 / (1 - 2 * γbar) := by
      have h1g : 1 - γbar ≠ 0 := by linarith
      have h12g : 1 - 2 * γbar ≠ 0 := by linarith
      field_simp [h1g, h12g]
      ring
    rw [halg] at h1
    exact h1
  have hinv1 : 1 / (1 - ‖H - Q‖) ≤ (1 - γbar) ^ 2 / (1 - 2 * γbar) := by
    have h1 : 1 / (1 - ‖H - Q‖) ≤ 1 / (1 - (γbar / (1 - γbar)) ^ 2) := by
      refine one_div_le_one_div_of_le (by linarith) ?_
      have : ‖H - Q‖ ≤ (γbar / (1 - γbar)) ^ 2 := hsub
      linarith
    have halg : 1 / (1 - (γbar / (1 - γbar)) ^ 2) =
        (1 - γbar) ^ 2 / (1 - 2 * γbar) := by
      have h1g : 1 - γbar ≠ 0 := by linarith
      have h12g : 1 - 2 * γbar ≠ 0 := by linarith
      field_simp [h1g, h12g]
      ring
    rw [halg] at h1
    exact h1
  refine ⟨hneumann.1, ?_, ?_⟩
  · exact hneumann.2.1.trans hqx_bound
  · exact hneumann.2.2.trans hinv1


/-! ### More row-norm helpers and completion of Lemma 2 -/

lemma rowNorm_le_sub_add {n r : ℕ} (M N : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) :
    rowNorm M i ≤ rowNorm (M - N) i + rowNorm N i := by
  have h := rowNorm_add_le (M - N) N i
  simpa [sub_add_cancel] using h

lemma norm2Inf_le_sub_add (hn : 0 < n) (M N : Matrix (Fin n) (Fin r) ℝ) :
    norm2Inf hn M ≤ norm2Inf hn (M - N) + norm2Inf hn N := by
  have h := norm2Inf_add_le hn (M - N) N
  simpa [sub_add_cancel] using h

lemma rowNorm_rowColBlock_mul_eq {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin r) ℝ) (m : Fin n) :
    rowNorm (rowColBlock M m * W) m = rowNorm (M * W) m := by
  rw [rowNorm, rowNorm]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [rowColBlock, if_true, true_or]

/-- Lemma 2: `‖Λ H - H Λ‖₂ ≤ 2 ‖A - A*‖₂`. -/
lemma opNorm_LambdaOf_mul_Hmat_sub_Hmat_mul_LambdaOf
    {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r)
    (A Astar : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs) :
    ‖LambdaOf A hA s hs * Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
        Hmat (selA.toFun A) (Ustar Astar hAstar s hs) * LambdaOf A hA s hs‖ ≤
      2 * ‖A - Astar‖ := by
  haveI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  let U := selA.toFun A
  let Us := Ustar Astar hAstar s hs
  let Λ := LambdaOf A hA s hs
  let Λs := Λstar Astar hAstar s hs
  let H := Hmat U Us
  have hU : Uᵀ * U = 1 := selector_orthonormal selA A hA
  have hUs : Usᵀ * Us = 1 := Ustar_transpose_mul_Ustar Astar hAstar s hs
  have hUtr : Uᵀ * A = Λ * Uᵀ := selector_transpose_mul_eq selA A hA
  have hAsUs : Astar * Us = Us * Λs := Astar_mul_Ustar Astar hAstar s hs
  have hEU : Uᵀ * (A - Astar) * Us = Λ * H - H * Λs := by
    calc
      Uᵀ * (A - Astar) * Us = Uᵀ * (A * Us) - Uᵀ * (Astar * Us) := by
        simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = (Uᵀ * A) * Us - Uᵀ * (Astar * Us) := by simp [Matrix.mul_assoc]
      _ = (Λ * Uᵀ) * Us - Uᵀ * (Us * Λs) := by rw [hUtr, hAsUs]
      _ = Λ * H - H * Λs := by simp [H, Hmat, Matrix.mul_assoc]
  have hdecomp : Λ * H - H * Λ = Uᵀ * (A - Astar) * Us + H * (Λs - Λ) := by
    rw [hEU, Matrix.mul_sub]
    abel
  have hUtr_norm : ‖Uᵀ‖ = 1 := by
    rw [norm_transpose]
    exact opNorm_eq_one_of_orthonormal_cols hU
  have hUs_norm : ‖Us‖ = 1 := opNorm_eq_one_of_orthonormal_cols hUs
  have hEU_norm : ‖Uᵀ * (A - Astar) * Us‖ ≤ ‖A - Astar‖ := by
    calc
      ‖Uᵀ * (A - Astar) * Us‖ ≤ ‖Uᵀ * (A - Astar)‖ * ‖Us‖ :=
        Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Uᵀ‖ * ‖A - Astar‖) * ‖Us‖ := by
        gcongr
        exact Matrix.l2_opNorm_mul _ _
      _ = ‖A - Astar‖ := by rw [hUtr_norm, hUs_norm, one_mul, mul_one]
  have hH_norm : ‖H‖ ≤ 1 := Hmat_opNorm_le_one hr hU hUs
  have hΛdiff : ‖Λs - Λ‖ ≤ ‖A - Astar‖ := by
    have h := opNorm_LambdaOf_sub_le A Astar hA hAstar s hs
    have hneg : Λs - Λ = -(Λ - Λs) := by abel
    rw [hneg, norm_neg]
    exact h
  have hHdiff : ‖H * (Λs - Λ)‖ ≤ ‖A - Astar‖ := by
    calc
      ‖H * (Λs - Λ)‖ ≤ ‖H‖ * ‖Λs - Λ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * ‖A - Astar‖ := by gcongr
      _ = ‖A - Astar‖ := one_mul _
  calc
    ‖Λ * H - H * Λ‖ = ‖Uᵀ * (A - Astar) * Us + H * (Λs - Λ)‖ := by rw [hdecomp]
    _ ≤ ‖Uᵀ * (A - Astar) * Us‖ + ‖H * (Λs - Λ)‖ := norm_add_le _ _
    _ ≤ ‖A - Astar‖ + ‖A - Astar‖ := add_le_add hEU_norm hHdiff
    _ = 2 * ‖A - Astar‖ := by ring

/-- Lemma 2, equation (B.2): row-wise `U (H Λ - Λ H)` bound. -/
lemma lemma2_row_bound
    {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r)
    (A Astar : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs)
    {γbar : ℝ} (hγbar_nonneg : 0 ≤ γbar) (hγbar_lt_half : γbar < 1 / 2)
    (hE_eq : ‖A - Astar‖ = γbar * Δstar Astar hAstar s hs hr)
    (hsqrt : Real.sqrt ‖Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
        matrixSign (Hmat (selA.toFun A) (Ustar Astar hAstar s hs))‖ ≤ γbar / (1 - γbar))
    (m : Fin n) :
    rowNorm (selA.toFun A * (Hmat (selA.toFun A) (Ustar Astar hAstar s hs) *
          LambdaOf A hA s hs -
          LambdaOf A hA s hs * Hmat (selA.toFun A) (Ustar Astar hAstar s hs))) m ≤
      (2 * (1 - γbar) ^ 2 / (1 - 2 * γbar)) * ‖A - Astar‖ *
        rowNorm (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs)) m := by
  haveI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  let U := selA.toFun A
  let Us := Ustar Astar hAstar s hs
  let Λ := LambdaOf A hA s hs
  let H := Hmat U Us
  have hU : Uᵀ * U = 1 := selector_orthonormal selA A hA
  have hUs : Usᵀ * Us = 1 := Ustar_transpose_mul_Ustar Astar hAstar s hs
  have hinv := lemma2_H_inv_bounds hr hU hUs hγbar_nonneg hγbar_lt_half hsqrt
  have hHunit : IsUnit H := hinv.1
  have hHinv : ‖H⁻¹‖ ≤ (1 - γbar) ^ 2 / (1 - 2 * γbar) := hinv.2.2
  have hHright : H * H⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hHunit)
  let X : Matrix (Fin r) (Fin r) ℝ := H * Λ - Λ * H
  have hXnorm : ‖X‖ ≤ 2 * ‖A - Astar‖ := by
    have h := opNorm_LambdaOf_mul_Hmat_sub_Hmat_mul_LambdaOf hs hr A Astar hA hAstar selA
    have hneg : X = -(Λ * H - H * Λ) := by simp only [X]; abel
    rw [hneg, norm_neg]
    exact h
  have hUX : U * X = (U * H) * (H⁻¹ * X) := by
    calc
      U * X = U * (1 * X) := by rw [Matrix.one_mul]
      _ = U * ((H * H⁻¹) * X) := by rw [hHright]
      _ = U * (H * (H⁻¹ * X)) := by rw [Matrix.mul_assoc]
      _ = (U * H) * (H⁻¹ * X) := by rw [Matrix.mul_assoc]
  calc
    rowNorm (U * X) m = rowNorm ((U * H) * (H⁻¹ * X)) m := by rw [hUX]
    _ ≤ rowNorm (U * H) m * ‖H⁻¹ * X‖ := rowNorm_mul_le (U * H) (H⁻¹ * X) m
    _ ≤ rowNorm (U * H) m * (‖H⁻¹‖ * ‖X‖) := by
      exact mul_le_mul_of_nonneg_left
        (Matrix.l2_opNorm_mul H⁻¹ X) (rowNorm_nonneg (U * H) m)
    _ ≤ rowNorm (U * H) m * ((1 - γbar) ^ 2 / (1 - 2 * γbar) * (2 * ‖A - Astar‖)) := by
      refine mul_le_mul_of_nonneg_left ?_ (rowNorm_nonneg (U * H) m)
      have hHinv_nonneg : 0 ≤ ‖H⁻¹‖ := norm_nonneg _
      have hX_nonneg : 0 ≤ ‖X‖ := norm_nonneg _
      have h1 : ‖H⁻¹‖ * ‖X‖ ≤ ((1 - γbar) ^ 2 / (1 - 2 * γbar)) * ‖X‖ :=
        mul_le_mul_of_nonneg_right hHinv hX_nonneg
      have h2 : ((1 - γbar) ^ 2 / (1 - 2 * γbar)) * ‖X‖ ≤
          ((1 - γbar) ^ 2 / (1 - 2 * γbar)) * (2 * ‖A - Astar‖) :=
        mul_le_mul_of_nonneg_left hXnorm (div_nonneg (sq_nonneg _) (by linarith))
      exact h1.trans h2
    _ = (2 * (1 - γbar) ^ 2 / (1 - 2 * γbar)) * ‖A - Astar‖ * rowNorm (U * H) m := by
      ring

/-- Inverse bound for `Λ` under `‖A - A*‖ ≤ γ̄ Δ*`. -/
lemma opNorm_LambdaOf_inv_le_of_gamma_bar
    {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r)
    (A Astar : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    {γbar : ℝ} (hγbar_lt_one : γbar < 1)
    (hE_le : ‖A - Astar‖ ≤ γbar * Δstar Astar hAstar s hs hr)
    (hΔ : 0 < Δstar Astar hAstar s hs hr) :
    ‖(LambdaOf A hA s hs)⁻¹‖ ≤ ((1 - γbar) * Δstar Astar hAstar s hs hr)⁻¹ := by
  rw [LambdaOf]
  have hlow : ∀ j : Fin r, (1 - γbar) * Δstar Astar hAstar s hs hr ≤
      |orderedEigenvalues A hA (blockIdx s hs j)| := by
    intro j
    have h := selectedEigenvalues_lower_of_weyl A Astar hA hAstar s hs hr j
    have h' : Δstar Astar hAstar s hs hr - ‖A - Astar‖ ≤
        |orderedEigenvalues A hA (blockIdx s hs j)| := h
    have hlin : Δstar Astar hAstar s hs hr - γbar * Δstar Astar hAstar s hs hr =
        (1 - γbar) * Δstar Astar hAstar s hs hr := by ring
    linarith
  have hd : ∀ j : Fin r, orderedEigenvalues A hA (blockIdx s hs j) ≠ 0 := by
    intro j
    have hpos : 0 < (1 - γbar) * Δstar Astar hAstar s hs hr :=
      mul_pos (by linarith) hΔ
    exact abs_pos.mp (lt_of_lt_of_le hpos (hlow j))
  exact opNorm_diag_inv_le hd (mul_pos (by linarith) hΔ) hlow

/-- Inverse difference `‖Λ⁻¹ - (Λ*)⁻¹‖₂ ≤ 2 γ̄ / Δ*` (used in (B.8)). -/
lemma opNorm_LambdaOf_inv_sub_LambdaStar_inv_le
    {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r)
    (A Astar : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    {γbar : ℝ} (hγbar_nonneg : 0 ≤ γbar) (hγbar_lt_half : γbar < 1 / 2)
    (hE_le : ‖A - Astar‖ ≤ γbar * Δstar Astar hAstar s hs hr)
    (hΔ : 0 < Δstar Astar hAstar s hs hr) :
    ‖(LambdaOf A hA s hs)⁻¹ - (Λstar Astar hAstar s hs)⁻¹‖ ≤
      2 * γbar / Δstar Astar hAstar s hs hr := by
  let Δ := Δstar Astar hAstar s hs hr
  have hlow : ∀ j : Fin r, (1 - γbar) * Δ ≤ |selectedEigenvalues A hA s hs j| := by
    intro j
    have h := selectedEigenvalues_lower_of_weyl A Astar hA hAstar s hs hr j
    have h' : Δ - ‖A - Astar‖ ≤ |selectedEigenvalues A hA s hs j| := by
      simpa [selectedEigenvalues] using h
    have hlin : Δ - γbar * Δ = (1 - γbar) * Δ := by ring
    linarith
  have hnonzero : ∀ j : Fin r, selectedEigenvalues A hA s hs j ≠ 0 := by
    intro j
    have hpos : 0 < (1 - γbar) * Δ := mul_pos (by linarith) hΔ
    exact abs_pos.mp (lt_of_lt_of_le hpos (hlow j))
  have hΛstar_nz : ∀ j : Fin r, lambdaStar Astar hAstar s hs j ≠ 0 :=
    lambdaStar_ne_zero Astar hAstar s hs hr hΔ
  have hΛinv : (LambdaOf A hA s hs)⁻¹ =
      diagonal (fun j => (selectedEigenvalues A hA s hs j)⁻¹) := by
    simpa [LambdaOf] using diag_inv_eq hnonzero
  have hΛsinv : (Λstar Astar hAstar s hs)⁻¹ =
      diagonal (fun j => (lambdaStar Astar hAstar s hs j)⁻¹) := by
    simpa [Λstar_eq_diagonal] using diag_inv_eq hΛstar_nz
  have hdiff : (LambdaOf A hA s hs)⁻¹ - (Λstar Astar hAstar s hs)⁻¹ =
      diagonal (fun j => (selectedEigenvalues A hA s hs j)⁻¹ -
        (lambdaStar Astar hAstar s hs j)⁻¹) := by
    rw [hΛinv, hΛsinv]
    ext i j
    by_cases hij : i = j
    · subst i; simp [Matrix.diagonal]
    · simp [Matrix.diagonal, hij]
  rw [hdiff, Matrix.l2_opNorm_diagonal]
  have hnonneg : 0 ≤ 2 * γbar / Δstar Astar hAstar s hs hr :=
    div_nonneg (mul_nonneg (by norm_num) hγbar_nonneg) hΔ.le
  rw [pi_norm_le_iff_of_nonneg hnonneg]
  intro j
  rw [Real.norm_eq_abs]
  have hane : selectedEigenvalues A hA s hs j ≠ 0 := hnonzero j
  have hsne : lambdaStar Astar hAstar s hs j ≠ 0 := hΛstar_nz j
  have hdiff_formula :
      (selectedEigenvalues A hA s hs j)⁻¹ - (lambdaStar Astar hAstar s hs j)⁻¹ =
      (lambdaStar Astar hAstar s hs j - selectedEigenvalues A hA s hs j) /
        (selectedEigenvalues A hA s hs j * lambdaStar Astar hAstar s hs j) := by
    field_simp
  rw [hdiff_formula, abs_div, abs_mul]
  have hnum : |lambdaStar Astar hAstar s hs j - selectedEigenvalues A hA s hs j| ≤
      ‖A - Astar‖ := by
    have h := weyl_eigenvalue_abs_le A Astar hA hAstar (blockIdx s hs j)
    rw [abs_sub_comm]
    simpa [lambdaStar, selectedEigenvalues] using h
  have h2 : Δ ≤ |lambdaStar Astar hAstar s hs j| := by
    simpa [lambdaStar, selectedEigenvalues, Δ] using
      Δstar_le_lambda_abs Astar hAstar s hs hr j
  have hden_lower : (1 - γbar) * Δ * Δ ≤
      |selectedEigenvalues A hA s hs j| * |lambdaStar Astar hAstar s hs j| := by
    have h1 : (1 - γbar) * Δ ≤ |selectedEigenvalues A hA s hs j| := hlow j
    exact mul_le_mul h1 h2 hΔ.le (abs_nonneg _)
  have hden_pos : 0 < |selectedEigenvalues A hA s hs j| * |lambdaStar Astar hAstar s hs j| :=
    lt_of_lt_of_le (mul_pos (mul_pos (by linarith) hΔ) hΔ) hden_lower
  have hq1 : |lambdaStar Astar hAstar s hs j - selectedEigenvalues A hA s hs j| /
      (|selectedEigenvalues A hA s hs j| * |lambdaStar Astar hAstar s hs j|) ≤
      ‖A - Astar‖ / (|selectedEigenvalues A hA s hs j| * |lambdaStar Astar hAstar s hs j|) := by
    exact div_le_div_of_nonneg_right hnum hden_pos.le
  have hden_pos2 : 0 < (1 - γbar) * Δ * Δ := mul_pos (mul_pos (by linarith) hΔ) hΔ
  have hq2 : ‖A - Astar‖ / (|selectedEigenvalues A hA s hs j| * |lambdaStar Astar hAstar s hs j|) ≤
      ‖A - Astar‖ / ((1 - γbar) * Δ * Δ) := by
    exact div_le_div_of_nonneg_left (norm_nonneg _) hden_pos2 hden_lower
  have hq3 : ‖A - Astar‖ / ((1 - γbar) * Δ * Δ) ≤
      γbar * Δ / ((1 - γbar) * Δ * Δ) := by
    exact div_le_div_of_nonneg_right hE_le hden_pos2.le
  have hq4 : γbar * Δ / ((1 - γbar) * Δ * Δ) = γbar / ((1 - γbar) * Δ) := by
    field_simp [hΔ.ne', (by linarith : 1 - γbar ≠ 0)]
  have h1g : 1 / (1 - γbar) ≤ 2 := by
    have hpos : 0 < 1 - γbar := by linarith
    rw [div_le_iff₀ hpos]
    linarith
  have hq5 : γbar / ((1 - γbar) * Δ) ≤ 2 * γbar / Δ := by
    have heq : γbar / ((1 - γbar) * Δ) = (γbar / Δ) * (1 / (1 - γbar)) := by
      field_simp [hΔ.ne', (by linarith : 1 - γbar ≠ 0)]
    rw [heq]
    calc
      γbar / Δ * (1 / (1 - γbar)) ≤ γbar / Δ * 2 :=
        mul_le_mul_of_nonneg_left h1g (div_nonneg hγbar_nonneg hΔ.le)
      _ = 2 * γbar / Δ := by ring
  calc
    |lambdaStar Astar hAstar s hs j - selectedEigenvalues A hA s hs j| /
        (|selectedEigenvalues A hA s hs j| * |lambdaStar Astar hAstar s hs j|) ≤
        ‖A - Astar‖ / (|selectedEigenvalues A hA s hs j| * |lambdaStar Astar hAstar s hs j|) := hq1
    _ ≤ ‖A - Astar‖ / ((1 - γbar) * Δ * Δ) := hq2
    _ ≤ γbar * Δ / ((1 - γbar) * Δ * Δ) := hq3
    _ = γbar / ((1 - γbar) * Δ) := hq4
    _ ≤ 2 * γbar / Δ := hq5

/-! ### Deterministic Lemma 1 of the paper -/

lemma lemma1_coeff_B4 {γbar Δ E : ℝ} (hΔ : 0 < Δ) (hγbar_nonneg : 0 ≤ γbar)
    (hγbar_lt_half : γbar < 1 / 2) (hE : E = γbar * Δ) :
    (2 * (1 - γbar) ^ 2 / (1 - 2 * γbar)) * E * (1 / ((1 - γbar) * Δ)) ≤
      2 * γbar / (1 - 2 * γbar) := by
  have h1 : 0 < 1 - γbar := by linarith
  have h12 : 0 < 1 - 2 * γbar := by linarith
  have hEq : (2 * (1 - γbar) ^ 2 / (1 - 2 * γbar)) * E *
      (1 / ((1 - γbar) * Δ)) = 2 * γbar * (1 - γbar) / (1 - 2 * γbar) := by
    rw [hE]
    field_simp [hΔ.ne', h1.ne', h12.ne']
  rw [hEq]
  have hnum : 2 * γbar * (1 - γbar) ≤ 2 * γbar := by nlinarith
  exact div_le_div_of_nonneg_right hnum h12.le

lemma lemma1_coeff_B6 {γbar Δ : ℝ} (hΔ : 0 < Δ) (hγbar_nonneg : 0 ≤ γbar)
    (hγbar_lt_quarter : γbar < 1 / 4) :
    (1 / ((1 - γbar) * Δ)) / (1 - 2 * γbar / (1 - 2 * γbar)) =
      (1 - 2 * γbar) / ((1 - γbar) * (1 - 4 * γbar) * Δ) := by
  have h1 : 0 < 1 - γbar := by linarith
  have h12 : 0 < 1 - 2 * γbar := by linarith
  have h14 : 0 < 1 - 4 * γbar := by linarith
  have hsimp : 1 - 2 * γbar / (1 - 2 * γbar) = (1 - 4 * γbar) / (1 - 2 * γbar) := by
    field_simp [h12.ne']
    ring
  rw [hsimp]
  field_simp [hΔ.ne', h1.ne', h12.ne', h14.ne']

lemma lemma1_coeff_B6_le_two {γbar Δ : ℝ} (hΔ : 0 < Δ) (hγbar_nonneg : 0 ≤ γbar)
    (hγbar_le : γbar ≤ 1 / 10) :
    (1 - 2 * γbar) / ((1 - γbar) * (1 - 4 * γbar) * Δ) ≤ 2 / Δ := by
  have h1 : 0 < 1 - γbar := by linarith
  have h14 : 0 < 1 - 4 * γbar := by linarith
  have hden : 0 < (1 - γbar) * (1 - 4 * γbar) * Δ := by positivity
  rw [div_le_div_iff₀ hden hΔ]
  have hdenhalf : (1 / 2 : ℝ) ≤ (1 - γbar) * (1 - 4 * γbar) := by nlinarith
  nlinarith

lemma lemma1_coeff_B7a_le {γbar Δ : ℝ} (hΔ : 0 < Δ) (hγbar_nonneg : 0 ≤ γbar)
    (hγbar_le : γbar ≤ 1 / 10) :
    2 * γbar / ((1 - γbar) * (1 - 4 * γbar) * Δ) ≤ 4 * γbar / Δ := by
  have h1 : 0 < 1 - γbar := by linarith
  have h14 : 0 < 1 - 4 * γbar := by linarith
  have hden : 0 < (1 - γbar) * (1 - 4 * γbar) * Δ := by positivity
  rw [div_le_div_iff₀ hden hΔ]
  have hdenhalf : (1 / 2 : ℝ) ≤ (1 - γbar) * (1 - 4 * γbar) := by nlinarith
  nlinarith [mul_nonneg hγbar_nonneg hΔ.le]

/-- Lemma 1, equation (B.3). -/
lemma lemma1_identity
    {n r s : ℕ} (hs : s + r ≤ n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs) :
    selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs) * LambdaOf A hA s hs -
        A * Ustar Astar hAstar s hs =
      selA.toFun A * (Hmat (selA.toFun A) (Ustar Astar hAstar s hs) * LambdaOf A hA s hs -
        LambdaOf A hA s hs * Hmat (selA.toFun A) (Ustar Astar hAstar s hs)) +
      A * (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
        Ustar Astar hAstar s hs) := by
  let U := selA.toFun A
  let Us := Ustar Astar hAstar s hs
  let H := Hmat U Us
  let Λ := LambdaOf A hA s hs
  have hAU : A * U = U * Λ := selector_eigen_eq selA A hA
  have hAUH : A * (U * H) = U * (Λ * H) := by
    rw [← Matrix.mul_assoc, hAU, Matrix.mul_assoc]
  calc
    U * H * Λ - A * Us = U * (H * Λ) - A * Us := by rw [← Matrix.mul_assoc]
    _ = (U * (H * Λ) - U * (Λ * H)) + (A * (U * H) - A * Us) := by
      rw [hAUH]
      abel
    _ = U * (H * Λ - Λ * H) + A * (U * H - Us) := by
      rw [Matrix.mul_sub, Matrix.mul_sub]

/-- Lemma 1, equation (B.3) after right multiplication by `Λ⁻¹`. -/
lemma lemma1_diff_eq
    {n r s : ℕ} (hs : s + r ≤ n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs)
    (hΛright : LambdaOf A hA s hs * (LambdaOf A hA s hs)⁻¹ = 1) :
    selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
        A * Ustar Astar hAstar s hs * (LambdaOf A hA s hs)⁻¹ =
      selA.toFun A * (Hmat (selA.toFun A) (Ustar Astar hAstar s hs) * LambdaOf A hA s hs -
        LambdaOf A hA s hs * Hmat (selA.toFun A) (Ustar Astar hAstar s hs)) *
        (LambdaOf A hA s hs)⁻¹ +
      A * (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
        Ustar Astar hAstar s hs) * (LambdaOf A hA s hs)⁻¹ := by
  let U := selA.toFun A
  let Us := Ustar Astar hAstar s hs
  let H := Hmat U Us
  let Λ := LambdaOf A hA s hs
  have h := lemma1_identity hs A Astar hA hAstar selA
  have hleft : (U * H * Λ - A * Us) * Λ⁻¹ = U * H - A * Us * Λ⁻¹ := by
    rw [Matrix.sub_mul]
    have h1 : (U * H * Λ) * Λ⁻¹ = U * H := by
      rw [Matrix.mul_assoc (U * H) Λ Λ⁻¹, hΛright, Matrix.mul_one]
    rw [h1]
  calc
    U * H - A * Us * Λ⁻¹ = (U * H * Λ - A * Us) * Λ⁻¹ := hleft.symm
    _ = (U * (H * Λ - Λ * H) + A * (U * H - Us)) * Λ⁻¹ := by rw [h]
    _ = U * (H * Λ - Λ * H) * Λ⁻¹ + A * (U * H - Us) * Λ⁻¹ := by
      rw [Matrix.add_mul]

/-- Lemma 1, equation (B.4): upper bound after multiplication by `Λ⁻¹`. -/
lemma lemma1_B4_upper
    {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r)
    (A Astar : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs)
    {γbar : ℝ} (hγbar_nonneg : 0 ≤ γbar) (hγbar_lt_half : γbar < 1 / 2)
    (hE_eq : ‖A - Astar‖ = γbar * Δstar Astar hAstar s hs hr)
    (hsqrt : Real.sqrt ‖Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
        matrixSign (Hmat (selA.toFun A) (Ustar Astar hAstar s hs))‖ ≤ γbar / (1 - γbar))
    (hΔ : 0 < Δstar Astar hAstar s hs hr) (m : Fin n) :
    rowNorm (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
        A * Ustar Astar hAstar s hs * (LambdaOf A hA s hs)⁻¹) m ≤
      (2 * γbar / (1 - 2 * γbar)) *
          rowNorm (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs)) m +
        (1 / ((1 - γbar) * Δstar Astar hAstar s hs hr)) *
          rowNorm (A * (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
            Ustar Astar hAstar s hs)) m := by
  haveI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  let U := selA.toFun A
  let Us := Ustar Astar hAstar s hs
  let Λ := LambdaOf A hA s hs
  let H := Hmat U Us
  let Δ := Δstar Astar hAstar s hs hr
  change rowNorm (U * H - A * Us * Λ⁻¹) m ≤
    (2 * γbar / (1 - 2 * γbar)) * rowNorm (U * H) m +
      (1 / ((1 - γbar) * Δ)) * rowNorm (A * (U * H - Us)) m
  have hsmall : ‖A - Astar‖ < Δ := by
    rw [hE_eq]
    nlinarith
  have hΛunit : IsUnit Λ :=
    LambdaOf_isUnit_of_weyl A Astar hA hAstar s hs hr hΔ hsmall
  have hΛright : Λ * Λ⁻¹ = 1 := LambdaOf_mul_inv A hA s hs hΛunit
  have hΛinv : ‖Λ⁻¹‖ ≤ 1 / ((1 - γbar) * Δ) := by
    have h := opNorm_LambdaOf_inv_le_of_gamma_bar hs hr A Astar hA hAstar
      (by linarith : γbar < 1) hE_eq.le hΔ
    simpa [Λ, Δ, one_div] using h
  have hdiff : U * H - A * Us * Λ⁻¹ =
      U * (H * Λ - Λ * H) * Λ⁻¹ + A * (U * H - Us) * Λ⁻¹ := by
    simpa [U, Us, H, Λ] using lemma1_diff_eq hs A Astar hA hAstar selA hΛright
  have hlem2 : rowNorm (U * (H * Λ - Λ * H)) m ≤
      (2 * (1 - γbar) ^ 2 / (1 - 2 * γbar)) * ‖A - Astar‖ * rowNorm (U * H) m := by
    have h := lemma2_row_bound hs hr A Astar hA hAstar selA hγbar_nonneg hγbar_lt_half
      hE_eq hsqrt m
    simpa [U, Us, H, Λ] using h
  have hcoef := lemma1_coeff_B4 (γbar := γbar) (Δ := Δ) (E := ‖A - Astar‖)
    hΔ hγbar_nonneg hγbar_lt_half hE_eq
  have hterm1 : rowNorm (U * (H * Λ - Λ * H) * Λ⁻¹) m ≤
      (2 * γbar / (1 - 2 * γbar)) * rowNorm (U * H) m := by
    calc
      rowNorm (U * (H * Λ - Λ * H) * Λ⁻¹) m ≤
          rowNorm (U * (H * Λ - Λ * H)) m * ‖Λ⁻¹‖ :=
        rowNorm_mul_le (U * (H * Λ - Λ * H)) Λ⁻¹ m
      _ ≤ ((2 * (1 - γbar) ^ 2 / (1 - 2 * γbar)) * ‖A - Astar‖ *
            rowNorm (U * H) m) * ‖Λ⁻¹‖ :=
        mul_le_mul_of_nonneg_right hlem2 (norm_nonneg _)
      _ ≤ ((2 * (1 - γbar) ^ 2 / (1 - 2 * γbar)) * ‖A - Astar‖ *
            rowNorm (U * H) m) * (1 / ((1 - γbar) * Δ)) := by
        have h12 : 0 < 1 - 2 * γbar := by linarith
        have hfac : 0 ≤ (2 * (1 - γbar) ^ 2 / (1 - 2 * γbar)) * ‖A - Astar‖ *
            rowNorm (U * H) m :=
          mul_nonneg (mul_nonneg
            (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) h12.le)
            (norm_nonneg _)) (rowNorm_nonneg _ _)
        exact mul_le_mul_of_nonneg_left hΛinv hfac
      _ = ((2 * (1 - γbar) ^ 2 / (1 - 2 * γbar)) * ‖A - Astar‖ *
            (1 / ((1 - γbar) * Δ))) * rowNorm (U * H) m := by ring
      _ ≤ (2 * γbar / (1 - 2 * γbar)) * rowNorm (U * H) m :=
        mul_le_mul_of_nonneg_right hcoef (rowNorm_nonneg _ _)
  have hterm2 : rowNorm (A * (U * H - Us) * Λ⁻¹) m ≤
      (1 / ((1 - γbar) * Δ)) * rowNorm (A * (U * H - Us)) m := by
    calc
      rowNorm (A * (U * H - Us) * Λ⁻¹) m ≤
          rowNorm (A * (U * H - Us)) m * ‖Λ⁻¹‖ :=
        rowNorm_mul_le (A * (U * H - Us)) Λ⁻¹ m
      _ ≤ rowNorm (A * (U * H - Us)) m * (1 / ((1 - γbar) * Δ)) := by
        exact mul_le_mul_of_nonneg_left hΛinv (rowNorm_nonneg _ _)
      _ = (1 / ((1 - γbar) * Δ)) * rowNorm (A * (U * H - Us)) m := by ring
  calc
    rowNorm (U * H - A * Us * Λ⁻¹) m =
        rowNorm (U * (H * Λ - Λ * H) * Λ⁻¹ + A * (U * H - Us) * Λ⁻¹) m := by rw [hdiff]
    _ ≤ rowNorm (U * (H * Λ - Λ * H) * Λ⁻¹) m +
        rowNorm (A * (U * H - Us) * Λ⁻¹) m := rowNorm_add_le _ _ m
    _ ≤ (2 * γbar / (1 - 2 * γbar)) * rowNorm (U * H) m +
        (1 / ((1 - γbar) * Δ)) * rowNorm (A * (U * H - Us)) m :=
      add_le_add hterm1 hterm2

/-- Lemma 1, equation (B.5): lower bound for the same expression. -/
lemma lemma1_B5_lower
    {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r)
    (A Astar : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs)
    {γbar : ℝ} (hγbar_lt_one : γbar < 1)
    (hE_le : ‖A - Astar‖ ≤ γbar * Δstar Astar hAstar s hs hr)
    (hΔ : 0 < Δstar Astar hAstar s hs hr) (m : Fin n) :
    rowNorm (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs)) m ≤
      rowNorm (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
        A * Ustar Astar hAstar s hs * (LambdaOf A hA s hs)⁻¹) m +
      (1 / ((1 - γbar) * Δstar Astar hAstar s hs hr)) *
        rowNorm (A * Ustar Astar hAstar s hs) m := by
  haveI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  let U := selA.toFun A
  let Us := Ustar Astar hAstar s hs
  let Λ := LambdaOf A hA s hs
  let H := Hmat U Us
  let Δ := Δstar Astar hAstar s hs hr
  change rowNorm (U * H) m ≤ rowNorm (U * H - A * Us * Λ⁻¹) m +
    (1 / ((1 - γbar) * Δ)) * rowNorm (A * Us) m
  have hΛinv : ‖Λ⁻¹‖ ≤ 1 / ((1 - γbar) * Δ) := by
    have h := opNorm_LambdaOf_inv_le_of_gamma_bar hs hr A Astar hA hAstar
      hγbar_lt_one hE_le hΔ
    simpa [Λ, Δ, one_div] using h
  have hsub : rowNorm (U * H) m ≤ rowNorm (U * H - A * Us * Λ⁻¹) m +
      rowNorm (A * Us * Λ⁻¹) m := rowNorm_le_sub_add (U * H) (A * Us * Λ⁻¹) m
  have hmul : rowNorm (A * Us * Λ⁻¹) m ≤ rowNorm (A * Us) m * ‖Λ⁻¹‖ :=
    rowNorm_mul_le (A * Us) Λ⁻¹ m
  have hmul2 : rowNorm (A * Us) m * ‖Λ⁻¹‖ ≤
      rowNorm (A * Us) m * (1 / ((1 - γbar) * Δ)) := by
    exact mul_le_mul_of_nonneg_left hΛinv (rowNorm_nonneg _ _)
  have hfin : rowNorm (A * Us * Λ⁻¹) m ≤
      (1 / ((1 - γbar) * Δ)) * rowNorm (A * Us) m := by
    calc
      rowNorm (A * Us * Λ⁻¹) m ≤ rowNorm (A * Us) m * ‖Λ⁻¹‖ := hmul
      _ ≤ rowNorm (A * Us) m * (1 / ((1 - γbar) * Δ)) := hmul2
      _ = (1 / ((1 - γbar) * Δ)) * rowNorm (A * Us) m := by ring
  exact hsub.trans (add_le_add (le_refl _) hfin)

/-- Lemma 1, equation (B.6). -/
lemma lemma1_B6
    {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r)
    (A Astar : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs)
    {γbar : ℝ} (hγbar_nonneg : 0 ≤ γbar) (hγbar_lt_quarter : γbar < 1 / 4)
    (hE_eq : ‖A - Astar‖ = γbar * Δstar Astar hAstar s hs hr)
    (hsqrt : Real.sqrt ‖Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
        matrixSign (Hmat (selA.toFun A) (Ustar Astar hAstar s hs))‖ ≤ γbar / (1 - γbar))
    (hΔ : 0 < Δstar Astar hAstar s hs hr) (m : Fin n) :
    rowNorm (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs)) m ≤
      ((1 - 2 * γbar) /
          ((1 - γbar) * (1 - 4 * γbar) * Δstar Astar hAstar s hs hr)) *
        (rowNorm (A * Ustar Astar hAstar s hs) m +
          rowNorm (A * (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
            Ustar Astar hAstar s hs)) m) := by
  let U := selA.toFun A
  let Us := Ustar Astar hAstar s hs
  let H := Hmat U Us
  let Δ := Δstar Astar hAstar s hs hr
  let x := rowNorm (U * H) m
  let a := rowNorm (A * Us) m
  let b := rowNorm (A * (U * H - Us)) m
  let d := rowNorm (U * H - A * Us * (LambdaOf A hA s hs)⁻¹) m
  let c1 := 2 * γbar / (1 - 2 * γbar)
  let c2 := 1 / ((1 - γbar) * Δ)
  let k := (1 - 2 * γbar) / ((1 - γbar) * (1 - 4 * γbar) * Δ)
  change x ≤ k * (a + b)
  have hlt_half : γbar < 1 / 2 := by linarith
  have hup : d ≤ c1 * x + c2 * b := by
    simpa [U, Us, H, Δ, x, a, b, d, c1, c2] using
      lemma1_B4_upper hs hr A Astar hA hAstar selA hγbar_nonneg hlt_half hE_eq hsqrt hΔ m
  have hlo : x ≤ d + c2 * a := by
    simpa [U, Us, H, Δ, x, a, b, d, c1, c2] using
      lemma1_B5_lower hs hr A Astar hA hAstar selA (γbar := γbar)
        (by linarith : γbar < 1) hE_eq.le hΔ m
  have hkey : (1 - c1) * x ≤ c2 * (a + b) := by nlinarith [hup, hlo]
  have h12 : 0 < 1 - 2 * γbar := by linarith
  have h14 : 0 < 1 - 4 * γbar := by linarith
  have hkpos : 0 < 1 - c1 := by
    have hsimp : 1 - c1 = (1 - 4 * γbar) / (1 - 2 * γbar) := by
      simp only [c1]
      field_simp [h12.ne']
      ring
    rw [hsimp]
    positivity
  have hx_le : x ≤ c2 * (a + b) / (1 - c1) := by
    rw [le_div_iff₀ hkpos]
    simpa [mul_comm] using hkey
  have hcoef : c2 / (1 - c1) = k := by
    simpa [c2, c1, k, Δ] using lemma1_coeff_B6 (γbar := γbar) (Δ := Δ) hΔ hγbar_nonneg hγbar_lt_quarter
  calc
    x ≤ c2 * (a + b) / (1 - c1) := hx_le
    _ = (c2 / (1 - c1)) * (a + b) := by ring
    _ = k * (a + b) := by rw [hcoef]

/-- Lemma 1, first displayed inequality (A.8), derived from (B.6). -/
lemma lemma1_first
    {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r)
    (A Astar : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs)
    {γbar : ℝ} (hγbar_nonneg : 0 ≤ γbar) (hγbar_le : γbar ≤ 1 / 10)
    (hE_eq : ‖A - Astar‖ = γbar * Δstar Astar hAstar s hs hr)
    (hsqrt : Real.sqrt ‖Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
        matrixSign (Hmat (selA.toFun A) (Ustar Astar hAstar s hs))‖ ≤ γbar / (1 - γbar))
    (hΔ : 0 < Δstar Astar hAstar s hs hr) (m : Fin n) :
    rowNorm (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs)) m ≤
      (2 / Δstar Astar hAstar s hs hr) *
        (rowNorm (A * Ustar Astar hAstar s hs) m +
          rowNorm (A * (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
            Ustar Astar hAstar s hs)) m) := by
  let a := rowNorm (A * Ustar Astar hAstar s hs) m
  let b := rowNorm (A * (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
    Ustar Astar hAstar s hs)) m
  have h6 := lemma1_B6 hs hr A Astar hA hAstar selA hγbar_nonneg (by linarith) hE_eq hsqrt hΔ m
  have hcoef := lemma1_coeff_B6_le_two (γbar := γbar)
    (Δ := Δstar Astar hAstar s hs hr) hΔ hγbar_nonneg hγbar_le
  calc
    rowNorm (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs)) m
        ≤ ((1 - 2 * γbar) /
            ((1 - γbar) * (1 - 4 * γbar) * Δstar Astar hAstar s hs hr)) * (a + b) := h6
    _ ≤ (2 / Δstar Astar hAstar s hs hr) * (a + b) :=
      mul_le_mul_of_nonneg_right hcoef (add_nonneg (rowNorm_nonneg _ _) (rowNorm_nonneg _ _))

/-- Lemma 1, equation (B.7): improved upper bound from (B.4) and (B.6). -/
lemma lemma1_B7
    {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r)
    (A Astar : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs)
    {γbar : ℝ} (hγbar_nonneg : 0 ≤ γbar) (hγbar_le : γbar ≤ 1 / 10)
    (hE_eq : ‖A - Astar‖ = γbar * Δstar Astar hAstar s hs hr)
    (hsqrt : Real.sqrt ‖Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
        matrixSign (Hmat (selA.toFun A) (Ustar Astar hAstar s hs))‖ ≤ γbar / (1 - γbar))
    (hΔ : 0 < Δstar Astar hAstar s hs hr) (m : Fin n) :
    rowNorm (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
        A * Ustar Astar hAstar s hs * (LambdaOf A hA s hs)⁻¹) m ≤
      (4 * γbar / Δstar Astar hAstar s hs hr) *
          rowNorm (A * Ustar Astar hAstar s hs) m +
        (2 / Δstar Astar hAstar s hs hr) *
          rowNorm (A * (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
            Ustar Astar hAstar s hs)) m := by
  let U := selA.toFun A
  let Us := Ustar Astar hAstar s hs
  let H := Hmat U Us
  let Δ := Δstar Astar hAstar s hs hr
  let x := rowNorm (U * H) m
  let a := rowNorm (A * Us) m
  let b := rowNorm (A * (U * H - Us)) m
  let d := rowNorm (U * H - A * Us * (LambdaOf A hA s hs)⁻¹) m
  let c1 := 2 * γbar / (1 - 2 * γbar)
  let c2 := 1 / ((1 - γbar) * Δ)
  let k := (1 - 2 * γbar) / ((1 - γbar) * (1 - 4 * γbar) * Δ)
  change d ≤ (4 * γbar / Δ) * a + (2 / Δ) * b
  have hlt_half : γbar < 1 / 2 := by linarith
  have hup : d ≤ c1 * x + c2 * b := by
    simpa [U, Us, H, Δ, x, a, b, d, c1, c2] using
      lemma1_B4_upper hs hr A Astar hA hAstar selA hγbar_nonneg hlt_half hE_eq hsqrt hΔ m
  have hB6 : x ≤ k * (a + b) := by
    simpa [U, Us, H, Δ, x, a, b, k] using
      lemma1_B6 hs hr A Astar hA hAstar selA hγbar_nonneg (by linarith) hE_eq hsqrt hΔ m
  have h1g : 0 < 1 - γbar := by linarith
  have h12 : 0 < 1 - 2 * γbar := by linarith
  have h14 : 0 < 1 - 4 * γbar := by linarith
  have hc1_nonneg : 0 ≤ c1 := div_nonneg (mul_nonneg (by norm_num) hγbar_nonneg) h12.le
  have hc2_nonneg : 0 ≤ c2 := div_nonneg zero_le_one (mul_pos h1g hΔ).le
  have hk_nonneg : 0 ≤ k :=
    div_nonneg (by linarith) (by positivity)
  have hc1k : c1 * k = 2 * γbar / ((1 - γbar) * (1 - 4 * γbar) * Δ) := by
    simp only [c1, k]
    field_simp [hΔ.ne', h1g.ne', h12.ne', h14.ne']
  have hc2_eq : c2 = (1 - 4 * γbar) / ((1 - γbar) * (1 - 4 * γbar) * Δ) := by
    simp only [c2]
    field_simp [show Δ ≠ 0 by simpa [Δ] using hΔ.ne',
      show 1 - γbar ≠ 0 by linarith,
      show 1 - γbar * 4 ≠ 0 by linarith]
  have hsumcoef : c1 * k + c2 = k := by
    simp only [k]
    rw [hc1k, hc2_eq, ← add_div]
    congr 1
    ring
  have hx1 : c1 * x ≤ c1 * (k * (a + b)) := mul_le_mul_of_nonneg_left hB6 hc1_nonneg
  have hd_le : d ≤ (c1 * k) * a + k * b := by
    calc
      d ≤ c1 * (k * (a + b)) + c2 * b := by linarith [hup, hx1]
      _ = (c1 * k) * a + (c1 * k + c2) * b := by ring
      _ = (c1 * k) * a + k * b := by rw [hsumcoef]
  have hka : (c1 * k) * a ≤ (4 * γbar / Δ) * a := by
    rw [hc1k]
    have hcoef := lemma1_coeff_B7a_le (γbar := γbar) (Δ := Δ) hΔ hγbar_nonneg hγbar_le
    exact mul_le_mul_of_nonneg_right hcoef (rowNorm_nonneg (A * Us) m)
  have hkb : k * b ≤ (2 / Δ) * b := by
    have hcoef := lemma1_coeff_B6_le_two (γbar := γbar) (Δ := Δ) hΔ hγbar_nonneg hγbar_le
    exact mul_le_mul_of_nonneg_right (by simpa [k, Δ] using hcoef)
      (rowNorm_nonneg (A * (U * H - Us)) m)
  calc
    d ≤ (c1 * k) * a + k * b := hd_le
    _ ≤ (4 * γbar / Δ) * a + (2 / Δ) * b := add_le_add hka hkb

/-- Lemma 1, equation (B.8): comparison with `(Λ*)⁻¹`. -/
lemma lemma1_B8
    {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r)
    (A Astar : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs)
    {γbar : ℝ} (hγbar_nonneg : 0 ≤ γbar) (hγbar_le : γbar ≤ 1 / 10)
    (hE_le : ‖A - Astar‖ ≤ γbar * Δstar Astar hAstar s hs hr)
    (hΔ : 0 < Δstar Astar hAstar s hs hr) (m : Fin n) :
    rowNorm (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
        A * Ustar Astar hAstar s hs * (Λstar Astar hAstar s hs)⁻¹) m ≤
      rowNorm (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
        A * Ustar Astar hAstar s hs * (LambdaOf A hA s hs)⁻¹) m +
      (2 * γbar / Δstar Astar hAstar s hs hr) *
        rowNorm (A * Ustar Astar hAstar s hs) m := by
  haveI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  let U := selA.toFun A
  let Us := Ustar Astar hAstar s hs
  let Λ := LambdaOf A hA s hs
  let Λs := Λstar Astar hAstar s hs
  let H := Hmat U Us
  let Δ := Δstar Astar hAstar s hs hr
  change rowNorm (U * H - A * Us * Λs⁻¹) m ≤
    rowNorm (U * H - A * Us * Λ⁻¹) m + (2 * γbar / Δ) * rowNorm (A * Us) m
  have hdecomp : U * H - A * Us * Λs⁻¹ =
      (U * H - A * Us * Λ⁻¹) + A * Us * (Λ⁻¹ - Λs⁻¹) := by
    rw [Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    abel
  have hinvdiff : ‖Λ⁻¹ - Λs⁻¹‖ ≤ 2 * γbar / Δ := by
    have h := opNorm_LambdaOf_inv_sub_LambdaStar_inv_le hs hr A Astar hA hAstar
      hγbar_nonneg (by linarith : γbar < 1 / 2) hE_le hΔ
    simpa [Λ, Λs, Δ] using h
  have hmul : rowNorm (A * Us * (Λ⁻¹ - Λs⁻¹)) m ≤
      rowNorm (A * Us) m * ‖Λ⁻¹ - Λs⁻¹‖ :=
    rowNorm_mul_le (A * Us) (Λ⁻¹ - Λs⁻¹) m
  have hmul2 : rowNorm (A * Us) m * ‖Λ⁻¹ - Λs⁻¹‖ ≤
      rowNorm (A * Us) m * (2 * γbar / Δ) :=
    mul_le_mul_of_nonneg_left hinvdiff (rowNorm_nonneg _ _)
  calc
    rowNorm (U * H - A * Us * Λs⁻¹) m =
        rowNorm ((U * H - A * Us * Λ⁻¹) + A * Us * (Λ⁻¹ - Λs⁻¹)) m := by rw [hdecomp]
    _ ≤ rowNorm (U * H - A * Us * Λ⁻¹) m +
        rowNorm (A * Us * (Λ⁻¹ - Λs⁻¹)) m := rowNorm_add_le _ _ m
    _ ≤ rowNorm (U * H - A * Us * Λ⁻¹) m +
        rowNorm (A * Us) m * (2 * γbar / Δ) :=
      add_le_add_right (hmul.trans hmul2) _
    _ = rowNorm (U * H - A * Us * Λ⁻¹) m +
        (2 * γbar / Δ) * rowNorm (A * Us) m := by ring

/-- Lemma 1, second displayed inequality (A.9). -/
lemma lemma1_second
    {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r)
    (A Astar : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs)
    {γbar : ℝ} (hγbar_nonneg : 0 ≤ γbar) (hγbar_le : γbar ≤ 1 / 10)
    (hE_eq : ‖A - Astar‖ = γbar * Δstar Astar hAstar s hs hr)
    (hsqrt : Real.sqrt ‖Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
        matrixSign (Hmat (selA.toFun A) (Ustar Astar hAstar s hs))‖ ≤ γbar / (1 - γbar))
    (hΔ : 0 < Δstar Astar hAstar s hs hr) (m : Fin n) :
    rowNorm (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
        A * Ustar Astar hAstar s hs * (Λstar Astar hAstar s hs)⁻¹) m ≤
      (6 * γbar / Δstar Astar hAstar s hs hr) *
          rowNorm (A * Ustar Astar hAstar s hs) m +
        (2 / Δstar Astar hAstar s hs hr) *
          rowNorm (A * (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
            Ustar Astar hAstar s hs)) m := by
  have h7 := lemma1_B7 hs hr A Astar hA hAstar selA hγbar_nonneg hγbar_le hE_eq hsqrt hΔ m
  have h8 := lemma1_B8 hs hr A Astar hA hAstar selA hγbar_nonneg hγbar_le hE_eq.le hΔ m
  have htri := h8.trans (add_le_add h7 (le_refl _))
  calc
    rowNorm (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
        A * Ustar Astar hAstar s hs * (Λstar Astar hAstar s hs)⁻¹) m
        ≤ (4 * γbar / Δstar Astar hAstar s hs hr) *
            rowNorm (A * Ustar Astar hAstar s hs) m +
          (2 / Δstar Astar hAstar s hs hr) *
            rowNorm (A * (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
              Ustar Astar hAstar s hs)) m +
          (2 * γbar / Δstar Astar hAstar s hs hr) *
            rowNorm (A * Ustar Astar hAstar s hs) m := htri
    _ = (6 * γbar / Δstar Astar hAstar s hs hr) *
            rowNorm (A * Ustar Astar hAstar s hs) m +
          (2 / Δstar Astar hAstar s hs hr) *
            rowNorm (A * (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
              Ustar Astar hAstar s hs)) m := by ring

/-! ### Leave-one-out operator-norm estimates -/

lemma opNorm_le_of_mulVec {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : EuclideanSpace ℝ (Fin r),
      ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (M *ᵥ x.ofLp)‖ ≤ C * ‖x‖) :
    ‖M‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC ?_
  intro x
  simpa [Matrix.toEuclideanLin_apply] using h x

lemma rowColBlock_mulVec_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (m : Fin n)
    (x : Fin n → ℝ) (i : Fin n) :
    (rowColBlock M m *ᵥ x) i =
      if i = m then ∑ j : Fin n, M m j * x j else M i m * x m := by
  by_cases hi : i = m
  · subst i
    simp [Matrix.mulVec, dotProduct, rowColBlock]
  · rw [if_neg hi]
    simp [Matrix.mulVec, dotProduct, rowColBlock, hi]

lemma opNorm_rowColBlock_le_two_norm2Inf {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) (m : Fin n) :
    ‖rowColBlock M m‖ ≤ 2 * norm2Inf hn M := by
  have hsymm : ∀ i j, M i j = M j i := by
    have h := hM
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    intro i j
    simpa [Matrix.transpose_apply] using (congr_fun (congr_fun h i) j).symm
  have hC : 0 ≤ 2 * norm2Inf hn M := mul_nonneg (by norm_num) (norm2Inf_nonneg hn M)
  refine opNorm_le_of_mulVec _ hC ?_
  intro x
  let y : Fin n → ℝ := rowColBlock M m *ᵥ x.ofLp
  have hysq : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm y‖ ^ 2 = ∑ i : Fin n, (y i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hxsq : ‖x‖ ^ 2 = ∑ j : Fin n, (x.ofLp j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hrow_le : rowNorm M m ≤ norm2Inf hn M := le_norm2Inf hn M m
  have hrow_le_sq : (rowNorm M m) ^ 2 ≤ (norm2Inf hn M) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hrow_le 2
  have hcauchy : (∑ j : Fin n, M m j * x.ofLp j) ^ 2 ≤
      (rowNorm M m) ^ 2 * ‖x‖ ^ 2 := by
    calc
      (∑ j : Fin n, M m j * x.ofLp j) ^ 2 ≤
          (∑ j : Fin n, (M m j) ^ 2) * ∑ j : Fin n, (x.ofLp j) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M m j) (fun j => x.ofLp j)
      _ = (rowNorm M m) ^ 2 * ‖x‖ ^ 2 := by rw [← rowNorm_sq, hxsq]
  have hxmem : (x.ofLp m) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hxsq]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (x.ofLp j)) (Finset.mem_univ m)
  have hcol : ∑ i ∈ Finset.univ.erase m, (M i m * x.ofLp m) ^ 2 ≤
      (norm2Inf hn M) ^ 2 * (x.ofLp m) ^ 2 := by
    calc
      ∑ i ∈ Finset.univ.erase m, (M i m * x.ofLp m) ^ 2 =
          (∑ i ∈ Finset.univ.erase m, (M i m) ^ 2) * (x.ofLp m) ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      _ ≤ (∑ i : Fin n, (M i m) ^ 2) * (x.ofLp m) ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun i _ _ => sq_nonneg _))
          (sq_nonneg _)
      _ = (∑ i : Fin n, (M m i) ^ 2) * (x.ofLp m) ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hsymm i m]
      _ = (rowNorm M m) ^ 2 * (x.ofLp m) ^ 2 := by rw [rowNorm_sq]
      _ ≤ (norm2Inf hn M) ^ 2 * (x.ofLp m) ^ 2 := by gcongr
  have hsplit : ∑ i : Fin n, (y i) ^ 2 =
      (y m) ^ 2 + ∑ i ∈ Finset.univ.erase m, (y i) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
  have hy_m : y m = ∑ j : Fin n, M m j * x.ofLp j := by
    simp [y, rowColBlock_mulVec_apply]
  have hy_off : ∑ i ∈ Finset.univ.erase m, (y i) ^ 2 =
      ∑ i ∈ Finset.univ.erase m, (M i m * x.ofLp m) ^ 2 := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hne : i ≠ m := Finset.ne_of_mem_erase hi
    simp [y, rowColBlock_mulVec_apply, hne]
  have hsum_bound : ∑ i : Fin n, (y i) ^ 2 ≤
      (2 * norm2Inf hn M * ‖x‖) ^ 2 := by
    rw [hsplit, hy_m, hy_off]
    calc
      (∑ j : Fin n, M m j * x.ofLp j) ^ 2 +
          ∑ i ∈ Finset.univ.erase m, (M i m * x.ofLp m) ^ 2
          ≤ (norm2Inf hn M) ^ 2 * ‖x‖ ^ 2 + (norm2Inf hn M) ^ 2 * (x.ofLp m) ^ 2 := by
        exact add_le_add (hcauchy.trans (by gcongr))
          (hcol.trans (by gcongr))
      _ ≤ (norm2Inf hn M) ^ 2 * ‖x‖ ^ 2 + (norm2Inf hn M) ^ 2 * ‖x‖ ^ 2 := by
        gcongr
      _ ≤ (2 * norm2Inf hn M * ‖x‖) ^ 2 := by
        have hN := norm2Inf_nonneg hn M
        nlinarith [sq_nonneg (norm2Inf hn M * ‖x‖)]
  have hR : 0 ≤ 2 * norm2Inf hn M * ‖x‖ :=
    mul_nonneg hC (norm_nonneg x)
  have hsqle : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm y‖ ^ 2 ≤
      (2 * norm2Inf hn M * ‖x‖) ^ 2 := by
    rw [hysq]
    exact hsum_bound
  have hsqrt : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm y‖ ≤ 2 * norm2Inf hn M * ‖x‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hR]
    exact Real.sqrt_le_sqrt hsqle
  simpa [y] using hsqrt

lemma norm2Inf_A_le_two_gamma {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r) (hn : 0 < n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    {γ : ℝ} (hγ_nonneg : 0 ≤ γ)
    (hA1 : norm2Inf hn Astar ≤ γ * Δstar Astar hAstar s hs hr)
    (hE : ‖A - Astar‖ ≤ γ * Δstar Astar hAstar s hs hr) :
    norm2Inf hn A ≤ 2 * γ * Δstar Astar hAstar s hs hr := by
  let Δ := Δstar Astar hAstar s hs hr
  have hsplit : A = (A - Astar) + Astar := by abel
  calc
    norm2Inf hn A = norm2Inf hn ((A - Astar) + Astar) := by
      exact congrArg (norm2Inf hn) hsplit
    _ ≤ norm2Inf hn (A - Astar) + norm2Inf hn Astar := norm2Inf_add_le hn _ _
    _ ≤ ‖A - Astar‖ + γ * Δ :=
      add_le_add (norm2Inf_le_opNorm hn _) hA1
    _ ≤ γ * Δ + γ * Δ := add_le_add hE (le_refl _)
    _ = 2 * γ * Δ := by ring

lemma opNorm_A_sub_leaveOneOut_le {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (m : Fin n) :
    ‖A - leaveOneOut A m‖ ≤ 2 * norm2Inf hn A := by
  rw [← rowColBlock_eq_sub_leaveOneOut A m]
  exact opNorm_rowColBlock_le_two_norm2Inf hn A hA m

lemma opNorm_leaveOneOut_sub_Astar_le {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r) (hn : 0 < n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    {γ : ℝ} (hγ_nonneg : 0 ≤ γ)
    (hA1 : norm2Inf hn Astar ≤ γ * Δstar Astar hAstar s hs hr)
    (hE : ‖A - Astar‖ ≤ γ * Δstar Astar hAstar s hs hr) (m : Fin n) :
    ‖leaveOneOut A m - Astar‖ ≤ 5 * γ * Δstar Astar hAstar s hs hr := by
  let Δ := Δstar Astar hAstar s hs hr
  have hdecomp : leaveOneOut A m - Astar = (A - Astar) - (A - leaveOneOut A m) := by abel
  have hA_norm := norm2Inf_A_le_two_gamma hs hr hn A Astar hAstar hγ_nonneg hA1 hE
  calc
    ‖leaveOneOut A m - Astar‖ = ‖(A - Astar) - (A - leaveOneOut A m)‖ := by rw [hdecomp]
    _ ≤ ‖A - Astar‖ + ‖A - leaveOneOut A m‖ := norm_sub_le _ _
    _ ≤ γ * Δ + 2 * norm2Inf hn A :=
      add_le_add hE (opNorm_A_sub_leaveOneOut_le hn A hA m)
    _ ≤ γ * Δ + 2 * (2 * γ * Δ) := by
      gcongr
    _ = 5 * γ * Δ := by ring

lemma weyl_gap_A_upper {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r)
    (A Astar : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    {γ : ℝ} (hE : ‖A - Astar‖ ≤ γ * Δstar Astar hAstar s hs hr)
    (hs0 : 0 < s) :
    (1 - 2 * γ) * Δstar Astar hAstar s hs hr ≤
      orderedEigenvalues A hA ⟨s - 1, by omega⟩ - orderedEigenvalues A hA ⟨s, by omega⟩ := by
  let Δ := Δstar Astar hAstar s hs hr
  have hg := Δstar_le_upper_boundary Astar hAstar s hs hr hs0
  have hg' : Δ ≤ orderedEigenvalues Astar hAstar ⟨s - 1, by omega⟩ -
      orderedEigenvalues Astar hAstar ⟨s, by omega⟩ := by
    simpa [Δ] using hg
  have hw1 := weyl_eigenvalue_abs_le A Astar hA hAstar ⟨s - 1, by omega⟩
  have hw2 := weyl_eigenvalue_abs_le A Astar hA hAstar ⟨s, by omega⟩
  have h1 : orderedEigenvalues Astar hAstar ⟨s - 1, by omega⟩ - ‖A - Astar‖ ≤
      orderedEigenvalues A hA ⟨s - 1, by omega⟩ := by
    have := (abs_le.mp hw1).1
    linarith
  have h2 : orderedEigenvalues A hA ⟨s, by omega⟩ ≤
      orderedEigenvalues Astar hAstar ⟨s, by omega⟩ + ‖A - Astar‖ := by
    have := (abs_le.mp hw2).2
    linarith
  have hdiff : Δ - 2 * ‖A - Astar‖ ≤
      orderedEigenvalues A hA ⟨s - 1, by omega⟩ - orderedEigenvalues A hA ⟨s, by omega⟩ := by
    linarith
  have hdiff' : Δ - 2 * (γ * Δ) ≤
      orderedEigenvalues A hA ⟨s - 1, by omega⟩ - orderedEigenvalues A hA ⟨s, by omega⟩ := by
    linarith
  have hring : (1 - 2 * γ) * Δ = Δ - 2 * (γ * Δ) := by ring
  rw [hring]
  exact hdiff'

lemma weyl_gap_A_lower {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r)
    (A Astar : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    {γ : ℝ} (hE : ‖A - Astar‖ ≤ γ * Δstar Astar hAstar s hs hr)
    (hlt : s + r < n) :
    (1 - 2 * γ) * Δstar Astar hAstar s hs hr ≤
      orderedEigenvalues A hA ⟨s + r - 1, by omega⟩ -
        orderedEigenvalues A hA ⟨s + r, hlt⟩ := by
  let Δ := Δstar Astar hAstar s hs hr
  have hg := Δstar_le_lower_boundary Astar hAstar s hs hr hlt
  have hg' : Δ ≤ orderedEigenvalues Astar hAstar ⟨s + r - 1, by omega⟩ -
      orderedEigenvalues Astar hAstar ⟨s + r, hlt⟩ := by
    simpa [Δ] using hg
  have hw1 := weyl_eigenvalue_abs_le A Astar hA hAstar ⟨s + r - 1, by omega⟩
  have hw2 := weyl_eigenvalue_abs_le A Astar hA hAstar ⟨s + r, hlt⟩
  have h1 : orderedEigenvalues Astar hAstar ⟨s + r - 1, by omega⟩ - ‖A - Astar‖ ≤
      orderedEigenvalues A hA ⟨s + r - 1, by omega⟩ := by
    have := (abs_le.mp hw1).1
    linarith
  have h2 : orderedEigenvalues A hA ⟨s + r, hlt⟩ ≤
      orderedEigenvalues Astar hAstar ⟨s + r, hlt⟩ + ‖A - Astar‖ := by
    have := (abs_le.mp hw2).2
    linarith
  have hdiff : Δ - 2 * ‖A - Astar‖ ≤
      orderedEigenvalues A hA ⟨s + r - 1, by omega⟩ -
        orderedEigenvalues A hA ⟨s + r, hlt⟩ := by
    linarith
  have hdiff' : Δ - 2 * (γ * Δ) ≤
      orderedEigenvalues A hA ⟨s + r - 1, by omega⟩ -
        orderedEigenvalues A hA ⟨s + r, hlt⟩ := by
    linarith
  have hring : (1 - 2 * γ) * Δ = Δ - 2 * (γ * Δ) := by ring
  rw [hring]
  exact hdiff'

lemma lemma2_H_inv_norm_le_inv_one_sub_two {n r : ℕ} (hr : 0 < r)
    {U Ustar : Matrix (Fin n) (Fin r) ℝ} (hU : Uᵀ * U = 1) (hUstar : Ustarᵀ * Ustar = 1)
    {γbar : ℝ} (hγbar_nonneg : 0 ≤ γbar) (hγbar_lt_half : γbar < 1 / 2)
    (hsqrt : Real.sqrt ‖Hmat U Ustar - matrixSign (Hmat U Ustar)‖ ≤ γbar / (1 - γbar)) :
    ‖(Hmat U Ustar)⁻¹‖ ≤ 1 / (1 - 2 * γbar) := by
  have hinv := (lemma2_H_inv_bounds hr hU hUstar hγbar_nonneg hγbar_lt_half hsqrt).2.2
  have h12 : 0 < 1 - 2 * γbar := by linarith
  have hsq : (1 - γbar) ^ 2 ≤ 1 := by nlinarith
  calc
    ‖(Hmat U Ustar)⁻¹‖ ≤ (1 - γbar) ^ 2 / (1 - 2 * γbar) := hinv
    _ ≤ 1 / (1 - 2 * γbar) := div_le_div_of_nonneg_right hsq h12.le

lemma lemma3_row_coeff_le {γ : ℝ} (hγ_nonneg : 0 ≤ γ) (hγ_le : γ ≤ 1 / 32) :
    1 + γ + 2 * γ / (1 - 2 * γ) ≤ 11 / 10 := by
  have hpos : 0 < 1 - 2 * γ := by linarith
  have h2 : 2 * γ / (1 - 2 * γ) ≤ 1 / 10 - γ := by
    rw [div_le_iff₀ hpos]
    nlinarith
  linarith

lemma rowNorm_rowColBlock_mul_eq_of_ne {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) {m i : Fin n} (hi : i ≠ m) :
    rowNorm (rowColBlock M m * X) i = |M i m| * rowNorm X m := by
  rw [rowNorm, rowNorm]
  have hsum : ∑ j : Fin r, (rowColBlock M m * X) i j ^ 2 =
      (M i m) ^ 2 * ∑ j : Fin r, (X m j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.mul_apply]
    have hentry : ∑ k : Fin n, rowColBlock M m i k * X k j = M i m * X m j := by
      rw [Finset.sum_eq_single m]
      · simp [rowColBlock, hi]
      · intro k _ hk
        have hnot : ¬ (i = m ∨ k = m) := by simp [hi, hk]
        simp [rowColBlock, hnot]
      · intro h
        exact (h (Finset.mem_univ m)).elim
    rw [hentry, mul_pow]
  rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

lemma rowNorm_A_mul_UH_le
    {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r)
    (A Astar : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs)
    {γ : ℝ} (hγ_nonneg : 0 ≤ γ) (hγ_le : γ ≤ 1 / 32)
    (hE : ‖A - Astar‖ ≤ γ * Δstar Astar hAstar s hs hr)
    (hsqrt : Real.sqrt ‖Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
        matrixSign (Hmat (selA.toFun A) (Ustar Astar hAstar s hs))‖ ≤ γ / (1 - γ))
    (m : Fin n) :
    rowNorm (A * (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs))) m ≤
      (11 / 10) * rowNorm (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs)) m *
        ‖Λstar Astar hAstar s hs‖ := by
  haveI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  let U := selA.toFun A
  let Us := Ustar Astar hAstar s hs
  let H := Hmat U Us
  let Λ := LambdaOf A hA s hs
  let Λs := Λstar Astar hAstar s hs
  let Δ := Δstar Astar hAstar s hs hr
  let K := ‖Λs‖
  change rowNorm (A * (U * H)) m ≤ (11 / 10) * rowNorm (U * H) m * K
  have hU : Uᵀ * U = 1 := selector_orthonormal selA A hA
  have hUs : Usᵀ * Us = 1 := Ustar_transpose_mul_Ustar Astar hAstar s hs
  have hlt_half : γ < 1 / 2 := by linarith
  have hHbounds := lemma2_H_inv_bounds hr hU hUs hγ_nonneg hlt_half hsqrt
  have hHunit : IsUnit H := hHbounds.1
  have hHright : H * H⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hHunit)
  have hHinv : ‖H⁻¹‖ ≤ 1 / (1 - 2 * γ) :=
    lemma2_H_inv_norm_le_inv_one_sub_two hr hU hUs hγ_nonneg hlt_half hsqrt
  have hAU : A * U = U * Λ := selector_eigen_eq selA A hA
  have hAUH : A * (U * H) = U * Λ * H := by
    calc
      A * (U * H) = (A * U) * H := by rw [Matrix.mul_assoc]
      _ = (U * Λ) * H := by rw [hAU]
      _ = U * Λ * H := rfl
  have hΛdiff : ‖Λ - Λs‖ ≤ ‖A - Astar‖ := by
    have h := opNorm_LambdaOf_sub_le A Astar hA hAstar s hs
    simpa [Λ, Λs, Λstar] using h
  have hΔ_le_K : Δ ≤ K := by
    have h := Δstar_le_opNorm_Λstar Astar hAstar s hs hr
    simpa [Δ, K, Λs, Λstar] using h
  have hE_le_K : ‖A - Astar‖ ≤ γ * K :=
    hE.trans (mul_le_mul_of_nonneg_left hΔ_le_K hγ_nonneg)
  have hΛ_norm : ‖Λ‖ ≤ (1 + γ) * K := by
    have h := norm_add_le (Λ - Λs) Λs
    have h' : ‖Λ‖ ≤ ‖Λ - Λs‖ + ‖Λs‖ := by simpa [sub_add_cancel] using h
    have h'' : ‖Λ‖ ≤ (1 + γ) * K := by nlinarith
    exact h''
  have hEH : ‖Λ * H - H * Λ‖ ≤ 2 * ‖A - Astar‖ := by
    have h := opNorm_LambdaOf_mul_Hmat_sub_Hmat_mul_LambdaOf hs hr A Astar hA hAstar selA
    simpa [Λ, H, U, Us] using h
  have hEH_K : ‖Λ * H - H * Λ‖ ≤ 2 * γ * K := by
    have h2 : 2 * ‖A - Astar‖ ≤ 2 * (γ * K) := by gcongr
    linarith
  have hUHright : (U * H) * H⁻¹ = U := by
    rw [Matrix.mul_assoc, hHright, Matrix.mul_one]
  have hYeq : U * (Λ * H - H * Λ) = (U * H) * (H⁻¹ * (Λ * H - H * Λ)) := by
    calc
      U * (Λ * H - H * Λ) = ((U * H) * H⁻¹) * (Λ * H - H * Λ) := by rw [hUHright]
      _ = (U * H) * (H⁻¹ * (Λ * H - H * Λ)) := by rw [Matrix.mul_assoc]
  have hYnorm : rowNorm (U * (Λ * H - H * Λ)) m ≤
      rowNorm (U * H) m * (‖H⁻¹‖ * ‖Λ * H - H * Λ‖) := by
    calc
      rowNorm (U * (Λ * H - H * Λ)) m =
          rowNorm ((U * H) * (H⁻¹ * (Λ * H - H * Λ))) m := by rw [hYeq]
      _ ≤ rowNorm (U * H) m * ‖H⁻¹ * (Λ * H - H * Λ)‖ :=
        rowNorm_mul_le (U * H) (H⁻¹ * (Λ * H - H * Λ)) m
      _ ≤ rowNorm (U * H) m * (‖H⁻¹‖ * ‖Λ * H - H * Λ‖) :=
        mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (rowNorm_nonneg _ _)
  have hXnorm : rowNorm (U * (H * Λ)) m ≤ rowNorm (U * H) m * ‖Λ‖ := by
    have hassoc : U * (H * Λ) = (U * H) * Λ := by rw [Matrix.mul_assoc]
    rw [hassoc]
    exact rowNorm_mul_le (U * H) Λ m
  have hdecomp : U * (Λ * H) = U * (H * Λ) + U * (Λ * H - H * Λ) := by
    rw [Matrix.mul_sub]
    abel
  have hrow_sum : rowNorm (U * (Λ * H)) m ≤
      rowNorm (U * H) m * (‖Λ‖ + ‖H⁻¹‖ * ‖Λ * H - H * Λ‖) := by
    calc
      rowNorm (U * (Λ * H)) m =
          rowNorm (U * (H * Λ) + U * (Λ * H - H * Λ)) m := by rw [hdecomp]
      _ ≤ rowNorm (U * (H * Λ)) m + rowNorm (U * (Λ * H - H * Λ)) m := rowNorm_add_le _ _ m
      _ ≤ rowNorm (U * H) m * ‖Λ‖ +
          rowNorm (U * H) m * (‖H⁻¹‖ * ‖Λ * H - H * Λ‖) := add_le_add hXnorm hYnorm
      _ = rowNorm (U * H) m * (‖Λ‖ + ‖H⁻¹‖ * ‖Λ * H - H * Λ‖) := by ring
  have h12 : 0 < 1 - 2 * γ := by linarith
  have hprod_le : ‖H⁻¹‖ * ‖Λ * H - H * Λ‖ ≤ (2 * γ / (1 - 2 * γ)) * K := by
    have hHinv_nonneg : 0 ≤ ‖H⁻¹‖ := norm_nonneg _
    have hEH_K_nonneg : 0 ≤ ‖Λ * H - H * Λ‖ := norm_nonneg _
    have h1 : ‖H⁻¹‖ * ‖Λ * H - H * Λ‖ ≤
        (1 / (1 - 2 * γ)) * ‖Λ * H - H * Λ‖ :=
      mul_le_mul_of_nonneg_right hHinv hEH_K_nonneg
    have h2 : (1 / (1 - 2 * γ)) * ‖Λ * H - H * Λ‖ ≤
        (1 / (1 - 2 * γ)) * (2 * γ * K) :=
      mul_le_mul_of_nonneg_left hEH_K (div_nonneg zero_le_one h12.le)
    have h3 : (1 / (1 - 2 * γ)) * (2 * γ * K) = (2 * γ / (1 - 2 * γ)) * K := by ring
    exact (h1.trans h2).trans_eq h3
  have hcoeff : ‖Λ‖ + ‖H⁻¹‖ * ‖Λ * H - H * Λ‖ ≤ (11 / 10) * K := by
    have hcoeff1 := lemma3_row_coeff_le hγ_nonneg hγ_le
    have hsum : ‖Λ‖ + ‖H⁻¹‖ * ‖Λ * H - H * Λ‖ ≤
        (1 + γ) * K + (2 * γ / (1 - 2 * γ)) * K := add_le_add hΛ_norm hprod_le
    have hsum2 : (1 + γ) * K + (2 * γ / (1 - 2 * γ)) * K =
        (1 + γ + 2 * γ / (1 - 2 * γ)) * K := by ring
    have hsum3 : (1 + γ + 2 * γ / (1 - 2 * γ)) * K ≤ (11 / 10) * K :=
      mul_le_mul_of_nonneg_right hcoeff1 (norm_nonneg _)
    linarith
  calc
    rowNorm (A * (U * H)) m = rowNorm (U * Λ * H) m := by rw [hAUH]
    _ = rowNorm (U * (Λ * H)) m := by rw [Matrix.mul_assoc]
    _ ≤ rowNorm (U * H) m * (‖Λ‖ + ‖H⁻¹‖ * ‖Λ * H - H * Λ‖) := hrow_sum
    _ ≤ rowNorm (U * H) m * ((11 / 10) * K) :=
      mul_le_mul_of_nonneg_left hcoeff (rowNorm_nonneg _ _)
    _ = (11 / 10) * rowNorm (U * H) m * K := by ring

lemma lemma3_frob_sq_coeff {γ : ℝ} (hγ_nonneg : 0 ≤ γ) (hγ_le : γ ≤ 1 / 32) :
    (11 / 10 : ℝ) ^ 2 + (2 * γ) ^ 2 ≤ (6 / 5 : ℝ) ^ 2 := by
  nlinarith

lemma frobNorm_rowColBlock_mul_UH_le
    {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r) (hn : 0 < n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs)
    {γ : ℝ} (hγ_nonneg : 0 ≤ γ) (hγ_le : γ ≤ 1 / 32)
    (hA1 : norm2Inf hn Astar ≤ γ * Δstar Astar hAstar s hs hr)
    (hE : ‖A - Astar‖ ≤ γ * Δstar Astar hAstar s hs hr)
    (hsqrt : Real.sqrt ‖Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
        matrixSign (Hmat (selA.toFun A) (Ustar Astar hAstar s hs))‖ ≤ γ / (1 - γ))
    (m : Fin n) :
    frobNorm (rowColBlock A m *
        (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs))) ≤
      (6 / 5) * rowNorm (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs)) m *
        ‖Λstar Astar hAstar s hs‖ := by
  let U := selA.toFun A
  let Us := Ustar Astar hAstar s hs
  let X := U * Hmat U Us
  let B := rowColBlock A m * X
  let x := rowNorm X m
  let K := ‖Λstar Astar hAstar s hs‖
  let N := norm2Inf hn A
  have hrow_m : rowNorm B m ≤ (11 / 10) * x * K := by
    have h1 : rowNorm B m = rowNorm (A * X) m := by
      simpa [B, X] using rowNorm_rowColBlock_mul_eq A X m
    rw [h1]
    have h2 := rowNorm_A_mul_UH_le hs hr A Astar hA hAstar selA hγ_nonneg hγ_le hE hsqrt m
    simpa [X, U, Us, x, K] using h2
  have hrow_off : ∀ i : Fin n, i ≠ m → rowNorm B i = |A i m| * x := by
    intro i hi
    simpa [B, X, x] using rowNorm_rowColBlock_mul_eq_of_ne A X hi
  have hsymm : ∀ i j, A i j = A j i := by
    have h := hA
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    intro i j
    simpa [Matrix.transpose_apply] using (congr_fun (congr_fun h i) j).symm
  have hsum_col : ∑ i ∈ Finset.univ.erase m, (A i m) ^ 2 ≤ N ^ 2 := by
    have h1 : ∑ i ∈ Finset.univ.erase m, (A i m) ^ 2 ≤ ∑ i : Fin n, (A i m) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun i _ _ => sq_nonneg _)
    have h2 : ∑ i : Fin n, (A i m) ^ 2 = ∑ i : Fin n, (A m i) ^ 2 := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hsymm i m]
    have h3 : ∑ i : Fin n, (A m i) ^ 2 = (rowNorm A m) ^ 2 := by rw [rowNorm_sq]
    have h4 : (rowNorm A m) ^ 2 ≤ N ^ 2 :=
      pow_le_pow_left₀ (rowNorm_nonneg A m) (le_norm2Inf hn A m) 2
    linarith
  have hΔ_le_K : Δstar Astar hAstar s hs hr ≤ K := by
    have h := Δstar_le_opNorm_Λstar Astar hAstar s hs hr
    simpa [K] using h
  have hN_le : N ≤ 2 * γ * K := by
    have hA_norm := norm2Inf_A_le_two_gamma hs hr hn A Astar hAstar hγ_nonneg hA1 hE
    have h2γ : 0 ≤ 2 * γ := by positivity
    have hK : (2 * γ) * Δstar Astar hAstar s hs hr ≤ (2 * γ) * K :=
      mul_le_mul_of_nonneg_left hΔ_le_K h2γ
    have hA_norm' : N ≤ (2 * γ) * Δstar Astar hAstar s hs hr := by simpa [N] using hA_norm
    exact hA_norm'.trans hK
  have hsum_off : ∑ i ∈ Finset.univ.erase m, (rowNorm B i) ^ 2 ≤ (2 * γ * K) ^ 2 * x ^ 2 := by
    calc
      ∑ i ∈ Finset.univ.erase m, (rowNorm B i) ^ 2 =
          ∑ i ∈ Finset.univ.erase m, ((A i m) ^ 2 * x ^ 2) := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [hrow_off i (Finset.ne_of_mem_erase hi), mul_pow, sq_abs]
      _ = (∑ i ∈ Finset.univ.erase m, (A i m) ^ 2) * x ^ 2 := by rw [Finset.sum_mul]
      _ ≤ N ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_right hsum_col (sq_nonneg x)
      _ ≤ (2 * γ * K) ^ 2 * x ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm2Inf_nonneg hn A) hN_le 2) (sq_nonneg x)
  have hsplit : ∑ i : Fin n, (rowNorm B i) ^ 2 =
      (rowNorm B m) ^ 2 + ∑ i ∈ Finset.univ.erase m, (rowNorm B i) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
  have hfrob_sq_le : (frobNorm B) ^ 2 ≤ ((6 / 5) * x * K) ^ 2 := by
    rw [frobNorm_sq_eq_sum_rowNorm_sq]
    rw [hsplit]
    have hm_sq : (rowNorm B m) ^ 2 ≤ ((11 / 10) * x * K) ^ 2 :=
      pow_le_pow_left₀ (rowNorm_nonneg B m) hrow_m 2
    calc
      (rowNorm B m) ^ 2 + ∑ i ∈ Finset.univ.erase m, (rowNorm B i) ^ 2
          ≤ ((11 / 10) * x * K) ^ 2 + (2 * γ * K) ^ 2 * x ^ 2 :=
        add_le_add hm_sq hsum_off
      _ = x ^ 2 * K ^ 2 * ((11 / 10 : ℝ) ^ 2 + (2 * γ) ^ 2) := by ring
      _ ≤ x ^ 2 * K ^ 2 * (6 / 5 : ℝ) ^ 2 := by
        exact mul_le_mul_of_nonneg_left (lemma3_frob_sq_coeff hγ_nonneg hγ_le)
          (mul_nonneg (sq_nonneg x) (sq_nonneg K))
      _ = ((6 / 5) * x * K) ^ 2 := by ring
  have hR : 0 ≤ (6 / 5) * x * K :=
    mul_nonneg (mul_nonneg (by norm_num) (rowNorm_nonneg X m)) (norm_nonneg _)
  rw [← Real.sqrt_sq (frobNorm_nonneg B), ← Real.sqrt_sq hR]
  exact Real.sqrt_le_sqrt hfrob_sq_le

/-! ### Completion of Lemma 3 and consequences -/

lemma abs_orderedEigenvalue_le_opNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsHermitian) (i : Fin n) :
    |orderedEigenvalues M hM i| ≤ ‖M‖ := by
  let v := (orderedEigenvectorBasis M hM i).ofLp
  have hvnorm : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ = 1 := by
    have hinner := orderedEigenvectorBasis_inner M hM i i
    simp only [if_pos rfl] at hinner
    have hsq : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hinner' : ∑ x : Fin n,
          ((orderedEigenvectorBasis M hM) i).ofLp x ^ 2 = 1 := by
        simpa [sq] using hinner
      simpa [v, Real.norm_eq_abs, sq_abs] using hinner'
    have hnn : 0 ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ := norm_nonneg _
    nlinarith
  have heig := orderedEigenvector_apply M hM i
  have hmul : M *ᵥ v = orderedEigenvalues M hM i • v := heig
  have hvec : (EuclideanSpace.equiv (Fin n) ℝ).symm (M *ᵥ v) =
      orderedEigenvalues M hM i • (EuclideanSpace.equiv (Fin n) ℝ).symm v := by
    apply (EuclideanSpace.equiv (Fin n) ℝ).injective
    ext k
    simp [hmul]
  let v' : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm v
  have hlin := Matrix.l2_opNorm_mulVec M v'
  have hlin' : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (M *ᵥ v)‖ ≤
      ‖M‖ * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ := by
    simpa [v'] using hlin
  have hsmul : ‖orderedEigenvalues M hM i • (EuclideanSpace.equiv (Fin n) ℝ).symm v‖ =
      |orderedEigenvalues M hM i| := by
    rw [norm_smul, hvnorm, mul_one, Real.norm_eq_abs]
  calc
    |orderedEigenvalues M hM i| = ‖orderedEigenvalues M hM i • (EuclideanSpace.equiv (Fin n) ℝ).symm v‖ := hsmul.symm
    _ = ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (M *ᵥ v)‖ := by rw [hvec]
    _ ≤ ‖M‖ * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ := hlin'
    _ = ‖M‖ := by rw [hvnorm, mul_one]

lemma lambdaStar_abs_le_sqrt_n_mul_norm2Inf {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) (j : Fin r) :
    |lambdaStar Astar hAstar s hs j| ≤
      Real.sqrt n * norm2Inf hn Astar := by
  have h1 : |lambdaStar Astar hAstar s hs j| ≤ ‖Astar‖ := by
    simpa [lambdaStar, selectedEigenvalues] using
      abs_orderedEigenvalue_le_opNorm Astar hAstar (blockIdx s hs j)
  have h2 : ‖Astar‖ ≤ frobNorm Astar := opNorm_le_frobNorm Astar
  have h3 : frobNorm Astar ≤ Real.sqrt n * norm2Inf hn Astar :=
    frobNorm_le_sqrt_n_mul_norm2Inf hn Astar
  exact (h1.trans h2).trans h3

lemma gamma_pos_of_A1 {n r s : ℕ} (hn : 0 < n) (hr : 0 < r)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian) (hs : s + r ≤ n)
    {γ : ℝ}
    (hΔ : 0 < Δstar Astar hAstar s hs hr)
    (hA1 : norm2Inf hn Astar ≤ γ * Δstar Astar hAstar s hs hr) : 0 < γ := by
  let j : Fin r := ⟨0, hr⟩
  have hΔ_le : Δstar Astar hAstar s hs hr ≤ |lambdaStar Astar hAstar s hs j| :=
    Δstar_le_lambda_abs Astar hAstar s hs hr j
  have hlam := lambdaStar_abs_le_sqrt_n_mul_norm2Inf hn hr Astar hAstar s hs j
  have hnorm : norm2Inf hn Astar ≤ γ * Δstar Astar hAstar s hs hr := hA1
  have hbound : Δstar Astar hAstar s hs hr ≤
      Real.sqrt n * (γ * Δstar Astar hAstar s hs hr) := by
    calc
      Δstar Astar hAstar s hs hr ≤ Real.sqrt n * norm2Inf hn Astar := hΔ_le.trans hlam
      _ ≤ Real.sqrt n * (γ * Δstar Astar hAstar s hs hr) := by
        gcongr
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have h1 : 1 ≤ Real.sqrt n * γ := by
    by_contra hnot
    have hlt : Real.sqrt n * γ < 1 := lt_of_not_ge hnot
    have hmul : (Real.sqrt n * γ) * Δstar Astar hAstar s hs hr <
        1 * Δstar Astar hAstar s hs hr :=
      mul_lt_mul_of_pos_right hlt hΔ
    have hbound' : Δstar Astar hAstar s hs hr ≤
        (Real.sqrt n * γ) * Δstar Astar hAstar s hs hr := by
      simpa [mul_assoc] using hbound
    linarith
  nlinarith

lemma lemma2_sqrt_sign_bound_of_le
    {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r)
    (A Astar : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs)
    {γ : ℝ} (hγ_nonneg : 0 ≤ γ) (hγ_lt : γ < 1)
    (hΔ : 0 < Δstar Astar hAstar s hs hr)
    (hE : ‖A - Astar‖ ≤ γ * Δstar Astar hAstar s hs hr) :
    Real.sqrt ‖Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
        matrixSign (Hmat (selA.toFun A) (Ustar Astar hAstar s hs))‖ ≤ γ / (1 - γ) := by
  let Δ := Δstar Astar hAstar s hs hr
  let γbar := ‖A - Astar‖ / Δ
  have hγbar_nonneg : 0 ≤ γbar := div_nonneg (norm_nonneg _) hΔ.le
  have hγbar_le : γbar ≤ γ := by
    unfold γbar
    rw [div_le_iff₀ hΔ]
    simpa [mul_comm] using hE
  have hγbar_lt : γbar < 1 := lt_of_le_of_lt hγbar_le hγ_lt
  have h1 := lemma2_sqrt_sign_bound hs hr A Astar hA hAstar selA (γbar := γbar)
    hΔ rfl hγbar_lt
  have hfrac : γbar / (1 - γbar) ≤ γ / (1 - γ) := by
    have hd1 : 0 < 1 - γbar := by linarith
    have hd2 : 0 < 1 - γ := by linarith
    rw [div_le_div_iff₀ hd1 hd2]
    nlinarith
  exact h1.trans hfrac

lemma opNorm_Λstar_div_Δ_eq_kappa
    {n r s : ℕ} (hr : 0 < r) (Astar : Matrix (Fin n) (Fin n) ℝ)
    (hAstar : Astar.IsHermitian) (hs : s + r ≤ n) :
    ‖Λstar Astar hAstar s hs‖ / Δstar Astar hAstar s hs hr =
      kappa Astar hAstar s hs hr := by
  rw [opNorm_Λstar_eq_maxCenter]
  rfl

lemma lemma3_proj_diff_le
    {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r) (hn : 0 < n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs)
    {γ : ℝ} (hγ_nonneg : 0 ≤ γ) (hγ_le : γ ≤ 1 / 32)
    (hΔ : 0 < Δstar Astar hAstar s hs hr)
    (hA1 : norm2Inf hn Astar ≤ γ * Δstar Astar hAstar s hs hr)
    (hE : ‖A - Astar‖ ≤ γ * Δstar Astar hAstar s hs hr)
    (hsqrt : Real.sqrt ‖Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
        matrixSign (Hmat (selA.toFun A) (Ustar Astar hAstar s hs))‖ ≤ γ / (1 - γ))
    (m : Fin n) :
    ‖selA.toFun A * (selA.toFun A)ᵀ -
        selA.toFun (leaveOneOut A m) * (selA.toFun (leaveOneOut A m))ᵀ‖ ≤
      3 * kappa Astar hAstar s hs hr *
        rowNorm (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs)) m := by
  haveI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  let U := selA.toFun A
  let Us := Ustar Astar hAstar s hs
  let Am := leaveOneOut A m
  let Um := selA.toFun Am
  let H := Hmat U Us
  let Δ := Δstar Astar hAstar s hs hr
  let K := ‖Λstar Astar hAstar s hs‖
  let x := rowNorm (U * H) m
  have hx_nonneg : 0 ≤ x := rowNorm_nonneg (U * H) m
  have hΔpos : 0 < Δ := hΔ
  have hAmherm : Am.IsHermitian := leaveOneOut_isHermitian hA m
  have hU : Uᵀ * U = 1 := selector_orthonormal selA A hA
  have hUm : Umᵀ * Um = 1 := selector_orthonormal selA Am hAmherm
  have hUeig : A * U = U * diagonal (fun j => orderedEigenvalues A hA (blockIdx s hs j)) := by
    simpa [U, LambdaOf, selectedEigenvalues] using selector_eigen_eq selA A hA
  have hUmeig : Am * Um = Um * diagonal (fun j => orderedEigenvalues Am hAmherm (blockIdx s hs j)) := by
    simpa [Um, LambdaOf, selectedEigenvalues] using selector_eigen_eq selA Am hAmherm
  have hδpos : 0 < (1 - 2 * γ) * Δ := mul_pos (by linarith) hΔpos
  have hδupper : 0 < s → (1 - 2 * γ) * Δ ≤
      orderedEigenvalues A hA ⟨s - 1, by omega⟩ - orderedEigenvalues A hA ⟨s, by omega⟩ := by
    intro hs0
    exact weyl_gap_A_upper hs hr A Astar hA hAstar hE hs0
  have hδlower : ∀ hlt : s + r < n,
      (1 - 2 * γ) * Δ ≤ orderedEigenvalues A hA ⟨s + r - 1, by omega⟩ -
        orderedEigenvalues A hA ⟨s + r, hlt⟩ := by
    intro hlt
    exact weyl_gap_A_lower hs hr A Astar hA hAstar hE hlt
  have hdk := davisKahan_reference_gap_bound (n := n) (r := r) (s := s)
    hs hr A Am hA hAmherm U Um hU hUm hUeig hUmeig
    hδpos hδupper hδlower
  have hUsub : U = U * H * H⁻¹ := by
    have hUunit := (lemma2_H_inv_bounds hr hU (Ustar_transpose_mul_Ustar Astar hAstar s hs)
      hγ_nonneg (by linarith) hsqrt).1
    have hright : H * H⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUunit)
    rw [Matrix.mul_assoc, hright, Matrix.mul_one]
  have hrowCol : Am - A = -rowColBlock A m := by
    ext i j
    by_cases hij : i = m ∨ j = m
    · simp [Am, leaveOneOut, rowColBlock, hij]
    · simp [Am, leaveOneOut, rowColBlock, hij]
  have hdiffMul : (Am - A) * U = -(rowColBlock A m * (U * H)) * H⁻¹ := by
    rw [hrowCol, Matrix.neg_mul]
    have hUunit := (lemma2_H_inv_bounds hr hU (Ustar_transpose_mul_Ustar Astar hAstar s hs)
      hγ_nonneg (by linarith) hsqrt).1
    have hright : H * H⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUunit)
    have hUback : U * (H * H⁻¹) = U := by rw [hright, Matrix.mul_one]
    calc
      -(rowColBlock A m * U) = -(rowColBlock A m * (U * (H * H⁻¹))) := by rw [hUback]
      _ = -(rowColBlock A m * ((U * H) * H⁻¹)) := by rw [← Matrix.mul_assoc U H H⁻¹]
      _ = -((rowColBlock A m * (U * H)) * H⁻¹) := by
        rw [← Matrix.mul_assoc (rowColBlock A m) (U * H) H⁻¹]
      _ = -(rowColBlock A m * (U * H)) * H⁻¹ := by rw [← Matrix.neg_mul]
  have hHinv := lemma2_H_inv_norm_le_inv_one_sub_two hr hU
    (Ustar_transpose_mul_Ustar Astar hAstar s hs) hγ_nonneg (by linarith) hsqrt
  have hfrob := frobNorm_rowColBlock_mul_UH_le hs hr hn A Astar hA hAstar selA
    hγ_nonneg hγ_le hA1 hE hsqrt m
  have hopB : ‖rowColBlock A m * (U * H)‖ ≤ (6 / 5) * x * K :=
    (opNorm_le_frobNorm _).trans hfrob
  have hEU_le : ‖(Am - A) * U‖ ≤ (6 / 5) * x * K * (1 / (1 - 2 * γ)) := by
    rw [hdiffMul, Matrix.neg_mul, norm_neg]
    calc
      ‖rowColBlock A m * (U * H) * H⁻¹‖ ≤
          ‖rowColBlock A m * (U * H)‖ * ‖H⁻¹‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ((6 / 5) * x * K) * (1 / (1 - 2 * γ)) := by
        have hR0 : 0 ≤ (6 / 5) * x * K :=
          mul_nonneg (mul_nonneg (by norm_num) hx_nonneg) (norm_nonneg _)
        exact mul_le_mul hopB hHinv (norm_nonneg _) hR0
  have hKΔ : K / Δ = kappa Astar hAstar s hs hr := by
    simpa [K, Δ] using opNorm_Λstar_div_Δ_eq_kappa (n := n) (r := r) (s := s) hr Astar hAstar hs
  have hdk' : ‖U * Uᵀ - Um * Umᵀ‖ ≤
      2 * ‖(Am - A) * U‖ / ((1 - 2 * γ) * Δ) := hdk
  have hcoef : (2 / (1 - 2 * γ) ^ 2) * (6 / 5) ≤ 3 := by
    have h1 : 2 / (1 - 2 * γ) ^ 2 ≤ 23 / 10 := by
      have hsq : (15 / 16 : ℝ) ≤ 1 - 2 * γ := by linarith
      have hsq2 : (225 / 256 : ℝ) ≤ (1 - 2 * γ) ^ 2 := by nlinarith
      have hpos2 : 0 < (1 - 2 * γ) ^ 2 := by positivity
      rw [div_le_iff₀ hpos2]
      nlinarith
    have h2 : (2 / (1 - 2 * γ) ^ 2) * (6 / 5) ≤ (23 / 10) * (6 / 5) :=
      mul_le_mul_of_nonneg_right h1 (by norm_num)
    norm_num at h2
    linarith
  have hnonneg_den : 0 < (1 - 2 * γ) * Δ := hδpos
  have hbound : ‖U * Uᵀ - Um * Umᵀ‖ ≤ 3 * (K / Δ) * x := by
    calc
      ‖U * Uᵀ - Um * Umᵀ‖ ≤ 2 * ‖(Am - A) * U‖ / ((1 - 2 * γ) * Δ) := hdk'
      _ ≤ (2 * ((6 / 5) * x * K * (1 / (1 - 2 * γ)))) / ((1 - 2 * γ) * Δ) := by
        gcongr
      _ = ((2 / (1 - 2 * γ) ^ 2) * (6 / 5)) * (K / Δ) * x := by
        field_simp [hnonneg_den.ne', (by linarith : 1 - 2 * γ ≠ 0)]
      _ ≤ 3 * (K / Δ) * x := by
        have htx : 0 ≤ (K / Δ) * x :=
          mul_nonneg (div_nonneg (norm_nonneg _) hΔpos.le) hx_nonneg
        calc
          ((2 / (1 - 2 * γ) ^ 2) * (6 / 5)) * (K / Δ) * x =
              ((2 / (1 - 2 * γ) ^ 2) * (6 / 5)) * ((K / Δ) * x) := by ring
          _ ≤ 3 * ((K / Δ) * x) := mul_le_mul_of_nonneg_right hcoef htx
          _ = 3 * (K / Δ) * x := by ring
  simpa [U, Um, Am, H, K, x, Δ, hKΔ] using hbound

lemma lemma3_row_leaveOneOut_diff_le
    {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r) (hn : 0 < n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs)
    {γ : ℝ} (hγ_nonneg : 0 ≤ γ) (hγ_le : γ ≤ 1 / 32)
    (hΔ : 0 < Δstar Astar hAstar s hs hr)
    (hA1 : norm2Inf hn Astar ≤ γ * Δstar Astar hAstar s hs hr)
    (hE : ‖A - Astar‖ ≤ γ * Δstar Astar hAstar s hs hr)
    (hsqrt : Real.sqrt ‖Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
        matrixSign (Hmat (selA.toFun A) (Ustar Astar hAstar s hs))‖ ≤ γ / (1 - γ))
    (m : Fin n) :
    rowNorm (A * (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
        selA.toFun (leaveOneOut A m) *
          Hmat (selA.toFun (leaveOneOut A m)) (Ustar Astar hAstar s hs))) m ≤
      3 * kappa Astar hAstar s hs hr * norm2Inf hn A *
        rowNorm (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs)) m := by
  haveI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  let U := selA.toFun A
  let Us := Ustar Astar hAstar s hs
  let Um := selA.toFun (leaveOneOut A m)
  let H := Hmat U Us
  let Hm := Hmat Um Us
  let K := kappa Astar hAstar s hs hr
  let x := rowNorm (U * H) m
  have hK_nonneg : 0 ≤ K := by
    unfold K kappa
    exact div_nonneg (maxCenter_nonneg _ _ _ _ _) hΔ.le
  have hUsop : ‖Us‖ = 1 := by
    have hUs : Usᵀ * Us = 1 := Ustar_transpose_mul_Ustar Astar hAstar s hs
    exact opNorm_eq_one_of_orthonormal_cols hUs
  have hproj := lemma3_proj_diff_le hs hr hn A Astar hA hAstar selA hγ_nonneg hγ_le
    hΔ hA1 hE hsqrt m
  have hsub : U * H - Um * Hm = (U * Uᵀ - Um * Umᵀ) * Us := by
    simpa [H, Hm, Hmat] using Hmat_sub_Hmat_eq U Um Us
  have hrow1 : rowNorm (A * ((U * Uᵀ - Um * Umᵀ) * Us)) m ≤
      rowNorm A m * (‖U * Uᵀ - Um * Umᵀ‖ * ‖Us‖) := by
    calc
      rowNorm (A * ((U * Uᵀ - Um * Umᵀ) * Us)) m ≤
          rowNorm A m * ‖(U * Uᵀ - Um * Umᵀ) * Us‖ := rowNorm_mul_le A _ m
      _ ≤ rowNorm A m * (‖U * Uᵀ - Um * Umᵀ‖ * ‖Us‖) := by
        have hmul : ‖(U * Uᵀ - Um * Umᵀ) * Us‖ ≤
            ‖U * Uᵀ - Um * Umᵀ‖ * ‖Us‖ := Matrix.l2_opNorm_mul _ _
        exact mul_le_mul_of_nonneg_left hmul (rowNorm_nonneg A m)
  have hnormA : rowNorm A m ≤ norm2Inf hn A := le_norm2Inf hn A m
  have hproj_nh : ‖U * Uᵀ - Um * Umᵀ‖ ≤ 3 * K * x := by
    simpa [K, x, U, Um, H] using hproj
  calc
    rowNorm (A * (U * H - Um * Hm)) m =
        rowNorm (A * ((U * Uᵀ - Um * Umᵀ) * Us)) m := by rw [hsub]
    _ ≤ rowNorm A m * (‖U * Uᵀ - Um * Umᵀ‖ * ‖Us‖) := hrow1
    _ ≤ norm2Inf hn A * ((3 * K * x) * 1) := by
      have hprod : ‖U * Uᵀ - Um * Umᵀ‖ * ‖Us‖ ≤ (3 * K * x) * 1 := by
        rw [hUsop, mul_one, mul_one]
        exact hproj_nh
      exact mul_le_mul hnormA hprod
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm2Inf_nonneg hn A)
    _ = 3 * K * norm2Inf hn A * x := by ring

lemma lemma3_row_le_four
    {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r) (hn : 0 < n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs)
    {γ : ℝ} (hγ_nonneg : 0 ≤ γ) (hγ_le : γ ≤ 1 / 32)
    (hκγ : 32 * kappa Astar hAstar s hs hr * γ ≤ 1)
    (hΔ : 0 < Δstar Astar hAstar s hs hr)
    (hA1 : norm2Inf hn Astar ≤ γ * Δstar Astar hAstar s hs hr)
    (hE : ‖A - Astar‖ ≤ γ * Δstar Astar hAstar s hs hr)
    (hsqrt : Real.sqrt ‖Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
        matrixSign (Hmat (selA.toFun A) (Ustar Astar hAstar s hs))‖ ≤ γ / (1 - γ))
    (m : Fin n) :
    rowNorm (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs)) m ≤
      (4 / Δstar Astar hAstar s hs hr) *
        (rowNorm (A * Ustar Astar hAstar s hs) m +
          rowNorm (A * (selA.toFun (leaveOneOut A m) *
              Hmat (selA.toFun (leaveOneOut A m)) (Ustar Astar hAstar s hs) -
            Ustar Astar hAstar s hs)) m) := by
  let U := selA.toFun A
  let Us := Ustar Astar hAstar s hs
  let Um := selA.toFun (leaveOneOut A m)
  let H := Hmat U Us
  let Hm := Hmat Um Us
  let Δ := Δstar Astar hAstar s hs hr
  let K := kappa Astar hAstar s hs hr
  let a := rowNorm (A * Us) m
  let c := rowNorm (A * (U * H - Um * Hm)) m
  let d := rowNorm (A * (Um * Hm - Us)) m
  have ha : 0 ≤ a := rowNorm_nonneg _ _
  have hc : 0 ≤ c := rowNorm_nonneg _ _
  have hd : 0 ≤ d := rowNorm_nonneg _ _
  have hx : 0 ≤ rowNorm (U * H) m := rowNorm_nonneg _ _
  have hΔpos : 0 < Δ := hΔ
  let γbar := ‖A - Astar‖ / Δ
  have hγbar_nonneg : 0 ≤ γbar := div_nonneg (norm_nonneg _) hΔ.le
  have hγbar_le_gamma : γbar ≤ γ := by
    unfold γbar
    rw [div_le_iff₀ hΔ]
    simpa [mul_comm] using hE
  have hγbar_le : γbar ≤ 1 / 10 := by linarith
  have hγbar_lt_one : γbar < 1 := by linarith
  have hE_eq : ‖A - Astar‖ = γbar * Δ := by
    unfold γbar
    field_simp [hΔ.ne']
  have hγbar_eq : γbar = ‖A - Astar‖ / Δstar Astar hAstar s hs hr := rfl
  have hsqrt_bar := lemma2_sqrt_sign_bound hs hr A Astar hA hAstar selA
    (γbar := γbar) hΔ hγbar_eq hγbar_lt_one
  have hfirst := lemma1_first hs hr A Astar hA hAstar selA hγbar_nonneg hγbar_le
    hE_eq hsqrt_bar hΔ m
  have hsplit : U * H - Us = (U * H - Um * Hm) + (Um * Hm - Us) := by abel
  have hb_le : rowNorm (A * (U * H - Us)) m ≤ c + d := by
    have h := rowNorm_add_le (A * (U * H - Um * Hm)) (A * (Um * Hm - Us)) m
    have hmul : A * (U * H - Us) =
        A * (U * H - Um * Hm) + A * (Um * Hm - Us) := by rw [hsplit, Matrix.mul_add]
    rw [hmul]
    simpa [c, d] using h
  have hfirst' : rowNorm (U * H) m ≤ (2 / Δ) * (a + c + d) := by
    calc
      rowNorm (U * H) m ≤ (2 / Δ) * (a + rowNorm (A * (U * H - Us)) m) := by
        simpa [U, Us, H, Δ, a] using hfirst
      _ ≤ (2 / Δ) * (a + (c + d)) := by
        gcongr
      _ = (2 / Δ) * (a + c + d) := by ring
  have hc_le : c ≤ 3 * K * norm2Inf hn A * rowNorm (U * H) m := by
    simpa [c, K, U, Us, H, Um, Hm] using
      lemma3_row_leaveOneOut_diff_le hs hr hn A Astar hA hAstar selA hγ_nonneg hγ_le
        hΔ hA1 hE hsqrt m
  have hAnorm : norm2Inf hn A ≤ 2 * γ * Δ := by
    simpa [Δ] using norm2Inf_A_le_two_gamma hs hr hn A Astar hAstar hγ_nonneg hA1 hE
  have hK_nonneg : 0 ≤ K := by
    unfold K kappa
    exact div_nonneg (maxCenter_nonneg _ _ _ _ _) hΔ.le
  have hc_bound : c ≤ (3 / 16) * Δ * rowNorm (U * H) m := by
    have hcoef : 3 * K * (2 * γ) ≤ 3 / 16 := by
      have h := hκγ
      nlinarith [hK_nonneg]
    calc
      c ≤ 3 * K * norm2Inf hn A * rowNorm (U * H) m := hc_le
      _ ≤ 3 * K * (2 * γ * Δ) * rowNorm (U * H) m := by gcongr
      _ = (3 * K * (2 * γ)) * Δ * rowNorm (U * H) m := by ring
      _ ≤ (3 / 16) * Δ * rowNorm (U * H) m := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoef hΔ.le) hx
  have hx_le : rowNorm (U * H) m ≤
      (2 / Δ) * (a + d) + (3 / 8) * rowNorm (U * H) m := by
    have h2 : (2 / Δ) * c ≤ (3 / 8) * rowNorm (U * H) m := by
      calc
        (2 / Δ) * c ≤ (2 / Δ) * ((3 / 16) * Δ * rowNorm (U * H) m) := by
          gcongr
        _ = (3 / 8) * rowNorm (U * H) m := by
          field_simp [hΔ.ne']
          ring
    calc
      rowNorm (U * H) m ≤ (2 / Δ) * (a + c + d) := hfirst'
      _ = (2 / Δ) * (a + d) + (2 / Δ) * c := by ring
      _ ≤ (2 / Δ) * (a + d) + (3 / 8) * rowNorm (U * H) m :=
        add_le_add (le_refl _) h2
  have hmul_in : Δ * rowNorm (U * H) m ≤ 2 * (a + d) + (3 / 8) * Δ * rowNorm (U * H) m := by
    have := mul_le_mul_of_nonneg_left hx_le hΔ.le
    calc
      Δ * rowNorm (U * H) m ≤
          Δ * ((2 / Δ) * (a + d) + (3 / 8) * rowNorm (U * H) m) := this
      _ = 2 * (a + d) + (3 / 8) * Δ * rowNorm (U * H) m := by
        field_simp [hΔ.ne']
  have hfinal_mul : Δ * rowNorm (U * H) m ≤ 4 * (a + d) := by nlinarith
  have hfinal_div : rowNorm (U * H) m ≤ (4 / Δ) * (a + d) := by
    have hrhs : (4 / Δ) * (a + d) = 4 * (a + d) / Δ := by ring
    rw [hrhs]
    exact (le_div_iff₀ hΔpos).mpr (by simpa [mul_comm] using hfinal_mul)
  simpa [U, Us, Um, H, Hm, a, d] using hfinal_div

lemma lemma3_V_spectral_le
    {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r) (hn : 0 < n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs)
    {γ : ℝ} (hγ_nonneg : 0 ≤ γ) (hγ_le : γ ≤ 1 / 32)
    (hΔ : 0 < Δstar Astar hAstar s hs hr)
    (hA1 : norm2Inf hn Astar ≤ γ * Δstar Astar hAstar s hs hr)
    (hE : ‖A - Astar‖ ≤ γ * Δstar Astar hAstar s hs hr)
    (m : Fin n) :
    ‖selA.toFun (leaveOneOut A m) *
          Hmat (selA.toFun (leaveOneOut A m)) (Ustar Astar hAstar s hs) -
        Ustar Astar hAstar s hs‖ ≤ 6 * γ := by
  haveI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  let Am := leaveOneOut A m
  let Um := selA.toFun Am
  let Us := Ustar Astar hAstar s hs
  let Δ := Δstar Astar hAstar s hs hr
  have hAmherm : Am.IsHermitian := leaveOneOut_isHermitian hA m
  have hUm : Umᵀ * Um = 1 := selector_orthonormal selA Am hAmherm
  have hUs : Usᵀ * Us = 1 := Ustar_transpose_mul_Ustar Astar hAstar s hs
  have hUmeig : Am * Um = Um * diagonal (fun j => orderedEigenvalues Am hAmherm (blockIdx s hs j)) := by
    simpa [Am, Um, LambdaOf, selectedEigenvalues] using selector_eigen_eq selA Am hAmherm
  have hUseig : Astar * Us =
      Us * diagonal (fun j => orderedEigenvalues Astar hAstar (blockIdx s hs j)) := by
    simpa [Us, Ustar, LambdaOf, selectedEigenvalues, lambdaStar] using
      Astar_mul_Ustar Astar hAstar s hs
  have hAmAst : ‖Am - Astar‖ ≤ 5 * γ * Δ := by
    simpa [Am, Δ] using
      opNorm_leaveOneOut_sub_Astar_le hs hr hn A Astar hA hAstar hγ_nonneg hA1 hE m
  have hsmall : ‖Am - Astar‖ < Δ := by
    have h5 : 5 * γ < 1 := by linarith
    have := mul_lt_mul_of_pos_right h5 hΔ
    nlinarith
  have hdk := davisKahan_projection_bound (n := n) (r := r) (s := s)
    hs hr Am Astar hAmherm hAstar Um Us hUm hUs hUmeig hUseig hΔ hsmall
  have hdiff := projector_sub_mul_eq_Vmat Um Us hUs
  have hVnorm : ‖Um * Hmat Um Us - Us‖ ≤ ‖Um * Umᵀ - Us * Usᵀ‖ := by
    change ‖Vmat Um Us‖ ≤ ‖Um * Umᵀ - Us * Usᵀ‖
    rw [hdiff]
    have hUsop : ‖Us‖ = 1 := opNorm_eq_one_of_orthonormal_cols hUs
    calc
      ‖(Um * Umᵀ - Us * Usᵀ) * Us‖ ≤ ‖Um * Umᵀ - Us * Usᵀ‖ * ‖Us‖ :=
        Matrix.l2_opNorm_mul _ _
      _ = ‖Um * Umᵀ - Us * Usᵀ‖ := by rw [hUsop, mul_one]
  have hnum : ‖(Am - Astar) * Us‖ ≤ 5 * γ * Δ := by
    have hUsop : ‖Us‖ = 1 := opNorm_eq_one_of_orthonormal_cols hUs
    calc
      ‖(Am - Astar) * Us‖ ≤ ‖Am - Astar‖ * ‖Us‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖Am - Astar‖ := by rw [hUsop, mul_one]
      _ ≤ 5 * γ * Δ := hAmAst
  have hden_pos : 0 < Δ - ‖Am - Astar‖ := by linarith
  have hden_lower : (1 - 5 * γ) * Δ ≤ Δ - ‖Am - Astar‖ := by
    have := hAmAst
    nlinarith
  have hden_lower_pos : 0 < (1 - 5 * γ) * Δ := mul_pos (by linarith) hΔ
  have hratio1 : ‖(Am - Astar) * Us‖ / (Δ - ‖Am - Astar‖) ≤
      (5 * γ * Δ) / ((1 - 5 * γ) * Δ) := by
    have h1 : ‖(Am - Astar) * Us‖ / (Δ - ‖Am - Astar‖) ≤
        (5 * γ * Δ) / (Δ - ‖Am - Astar‖) :=
      div_le_div_of_nonneg_right hnum hden_pos.le
    have h2 : (5 * γ * Δ) / (Δ - ‖Am - Astar‖) ≤
        (5 * γ * Δ) / ((1 - 5 * γ) * Δ) :=
      div_le_div_of_nonneg_left
        (mul_nonneg (mul_nonneg (by norm_num) hγ_nonneg) hΔ.le)
        hden_lower_pos hden_lower
    exact h1.trans h2
  have hratio2 : (5 * γ * Δ) / ((1 - 5 * γ) * Δ) = 5 * γ / (1 - 5 * γ) := by
    rw [show 5 * γ * Δ = (5 * γ) * Δ by ring]
    exact mul_div_mul_right (5 * γ) (1 - 5 * γ) hΔ.ne'
  have hratio3 : 5 * γ / (1 - 5 * γ) ≤ 6 * γ := by
    have hpos : 0 < 1 - 5 * γ := by linarith
    rw [div_le_iff₀ hpos]
    nlinarith [hγ_nonneg]
  calc
    ‖Um * Hmat Um Us - Us‖ ≤ ‖Um * Umᵀ - Us * Usᵀ‖ := hVnorm
    _ ≤ ‖(Am - Astar) * Us‖ / (Δ - ‖Am - Astar‖) := hdk
    _ ≤ (5 * γ * Δ) / ((1 - 5 * γ) * Δ) := hratio1
    _ = 5 * γ / (1 - 5 * γ) := hratio2
    _ ≤ 6 * γ := hratio3

lemma lemma3_V_norm2Inf_le
    {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r) (hn : 0 < n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs)
    {γ : ℝ} (hγ_nonneg : 0 ≤ γ) (hγ_le : γ ≤ 1 / 32)
    (hΔ : 0 < Δstar Astar hAstar s hs hr)
    (hκ : 1 ≤ kappa Astar hAstar s hs hr)
    (hA1 : norm2Inf hn Astar ≤ γ * Δstar Astar hAstar s hs hr)
    (hE : ‖A - Astar‖ ≤ γ * Δstar Astar hAstar s hs hr)
    (hsqrt : Real.sqrt ‖Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
        matrixSign (Hmat (selA.toFun A) (Ustar Astar hAstar s hs))‖ ≤ γ / (1 - γ))
    (m : Fin n) :
    let U := selA.toFun A
    let Us := Ustar Astar hAstar s hs
    norm2Inf hn (selA.toFun (leaveOneOut A m) *
        Hmat (selA.toFun (leaveOneOut A m)) Us - Us) ≤
      4 * kappa Astar hAstar s hs hr * norm2Inf hn (U * Hmat U Us) +
        norm2Inf hn Us := by
  intro U Us
  haveI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  have hUsop : ‖Us‖ = 1 := by
    have hUs : Usᵀ * Us = 1 := Ustar_transpose_mul_Ustar Astar hAstar s hs
    exact opNorm_eq_one_of_orthonormal_cols hUs
  have hrow : ∀ i : Fin n,
      rowNorm (selA.toFun (leaveOneOut A m) *
          Hmat (selA.toFun (leaveOneOut A m)) Us - Us) i ≤
        4 * kappa Astar hAstar s hs hr * norm2Inf hn (U * Hmat U Us) +
          norm2Inf hn Us := by
    intro i
    let Um := selA.toFun (leaveOneOut A m)
    let H := Hmat U Us
    let Hm := Hmat Um Us
    let K := kappa Astar hAstar s hs hr
    have hproj := lemma3_proj_diff_le hs hr hn A Astar hA hAstar selA hγ_nonneg hγ_le
      hΔ hA1 hE hsqrt m
    have hUUm : ‖Um * Umᵀ - U * Uᵀ‖ ≤ 3 * K * rowNorm (U * H) m := by
      have hneg : Um * Umᵀ - U * Uᵀ = -(U * Uᵀ - Um * Umᵀ) := by abel
      rw [hneg, norm_neg]
      simpa [K, H, U, Um] using hproj
    have hfirst : rowNorm ((Um * Umᵀ - U * Uᵀ) * Us) i ≤
        3 * K * norm2Inf hn (U * H) := by
      calc
        rowNorm ((Um * Umᵀ - U * Uᵀ) * Us) i ≤
            rowNorm (Um * Umᵀ - U * Uᵀ) i * ‖Us‖ :=
          rowNorm_mul_le (Um * Umᵀ - U * Uᵀ) Us i
        _ = rowNorm (Um * Umᵀ - U * Uᵀ) i := by rw [hUsop, mul_one]
        _ ≤ ‖Um * Umᵀ - U * Uᵀ‖ * 1 := by
          have hrle := rowNorm_le_opNorm (Um * Umᵀ - U * Uᵀ) i
          simpa using hrle
        _ ≤ (3 * K * rowNorm (U * H) m) * 1 := by gcongr
        _ ≤ (3 * K * norm2Inf hn (U * H)) * 1 := by
          gcongr
          exact le_norm2Inf hn (U * H) m
        _ = 3 * K * norm2Inf hn (U * H) := by ring
    have hsplit : Um * Hm - Us = (Um * Umᵀ - U * Uᵀ) * Us + (U * H - Us) := by
      have hUm := projector_sub_mul_eq_Vmat Um Us (Ustar_transpose_mul_Ustar Astar hAstar s hs)
      have hU := projector_sub_mul_eq_H_sub U Us (Ustar_transpose_mul_Ustar Astar hAstar s hs)
      simp only [Vmat, Hmat] at hUm
      calc
        Um * Hmat Um Us - Us = (Um * Umᵀ - Us * Usᵀ) * Us := hUm
        _ = ((Um * Umᵀ - U * Uᵀ) * Us) + ((U * Uᵀ - Us * Usᵀ) * Us) := by
          calc
            (Um * Umᵀ - Us * Usᵀ) * Us =
                (Um * Umᵀ) * Us - (Us * Usᵀ) * Us := by rw [Matrix.sub_mul]
            _ = ((Um * Umᵀ) * Us - (U * Uᵀ) * Us) +
                ((U * Uᵀ) * Us - (Us * Usᵀ) * Us) := by abel
            _ = (Um * Umᵀ - U * Uᵀ) * Us + (U * Uᵀ - Us * Usᵀ) * Us := by
              rw [Matrix.sub_mul, Matrix.sub_mul]
        _ = (Um * Umᵀ - U * Uᵀ) * Us + (U * H - Us) := by
          rw [hU]
    have hsecond : rowNorm (U * H - Us) i ≤
        norm2Inf hn (U * H) + norm2Inf hn Us := by
      have h := rowNorm_add_le (U * H) (-Us) i
      have hsub : U * H - Us = U * H + (-Us) := by abel
      rw [hsub]
      calc
        rowNorm (U * H + -Us) i ≤ rowNorm (U * H) i + rowNorm (-Us) i := h
        _ = rowNorm (U * H) i + rowNorm Us i := by
          congr 1
          exact rowNorm_neg Us i
        _ ≤ norm2Inf hn (U * H) + norm2Inf hn Us :=
          add_le_add (le_norm2Inf hn _ i) (le_norm2Inf hn _ i)
    have htotal := rowNorm_add_le ((Um * Umᵀ - U * Uᵀ) * Us) (U * H - Us) i
    have hrow' : rowNorm (Um * Hm - Us) i ≤
        (3 * K * norm2Inf hn (U * H)) +
          (norm2Inf hn (U * H) + norm2Inf hn Us) := by
      rw [hsplit]
      exact (htotal.trans (add_le_add hfirst hsecond))
    calc
      rowNorm (Um * Hm - Us) i ≤
          3 * K * norm2Inf hn (U * H) + norm2Inf hn (U * H) + norm2Inf hn Us := by
        linarith
      _ = (3 * K + 1) * norm2Inf hn (U * H) + norm2Inf hn Us := by ring
      _ ≤ 4 * K * norm2Inf hn (U * H) + norm2Inf hn Us := by
        have hcoef : 3 * K + 1 ≤ 4 * K := by nlinarith
        exact add_le_add
          (mul_le_mul_of_nonneg_right hcoef (norm2Inf_nonneg hn (U * H))) (le_refl _)
  rw [norm2Inf_le_iff]
  exact hrow

lemma lemma2_U_sign_sub_UH_norm2Inf
    {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r) (hn : 0 < n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs)
    {γ : ℝ} (hγ_nonneg : 0 ≤ γ) (hγ_le : γ ≤ 1 / 32)
    (hsqrt : Real.sqrt ‖Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
        matrixSign (Hmat (selA.toFun A) (Ustar Astar hAstar s hs))‖ ≤ γ / (1 - γ)) :
    norm2Inf hn (selA.toFun A * matrixSign (Hmat (selA.toFun A) (Ustar Astar hAstar s hs)) -
        selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs)) ≤
      (γ ^ 2 / ((1 - 2 * γ) * (1 - γ) ^ 2)) *
        norm2Inf hn (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs)) := by
  haveI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  let U := selA.toFun A
  let Us := Ustar Astar hAstar s hs
  let H := Hmat U Us
  let Q := matrixSign H
  have hU : Uᵀ * U = 1 := selector_orthonormal selA A hA
  have hUs : Usᵀ * Us = 1 := Ustar_transpose_mul_Ustar Astar hAstar s hs
  have hHunit := (lemma2_H_inv_bounds hr hU hUs hγ_nonneg (by linarith) hsqrt).1
  have hHright : H * H⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hHunit)
  have hHinv := lemma2_H_inv_norm_le_inv_one_sub_two hr hU hUs hγ_nonneg (by linarith) hsqrt
  have hsub := lemma2_sign_sub_le hr hU hUs hγ_nonneg (by linarith) hsqrt
  have hQleft : Qᵀ * Q = 1 := matrixSign_transpose_mul_self H
  have hQright : Q * Qᵀ = 1 := matrixSign_mul_transpose_self H
  have hU_eq : U = (U * H) * H⁻¹ := by rw [Matrix.mul_assoc, hHright, Matrix.mul_one]
  have hdecomp : U * Q - U * H = (U * H) * (H⁻¹ * (Q - H)) := by
    calc
      U * Q - U * H = U * (Q - H) := by rw [Matrix.mul_sub]
      _ = ((U * H) * H⁻¹) * (Q - H) := by
        conv_lhs => rw [hU_eq]
      _ = (U * H) * (H⁻¹ * (Q - H)) := by rw [Matrix.mul_assoc]
  have hrow : ∀ m : Fin n,
      rowNorm (U * Q - U * H) m ≤
        (γ ^ 2 / ((1 - 2 * γ) * (1 - γ) ^ 2)) * rowNorm (U * H) m := by
    intro m
    have hrowmul := rowNorm_mul_le (U * H) (H⁻¹ * (Q - H)) m
    have hQH : Q - H = -(H - Q) := by abel
    have hQHnorm : ‖Q - H‖ ≤ (γ / (1 - γ)) ^ 2 := by
      rw [hQH, norm_neg]
      exact hsub
    have hprod : ‖H⁻¹ * (Q - H)‖ ≤
        (1 / (1 - 2 * γ)) * (γ / (1 - γ)) ^ 2 := by
      calc
        ‖H⁻¹ * (Q - H)‖ ≤ ‖H⁻¹‖ * ‖Q - H‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (1 / (1 - 2 * γ)) * (γ / (1 - γ)) ^ 2 := by
          exact mul_le_mul hHinv hQHnorm (norm_nonneg _)
            (div_nonneg zero_le_one (by linarith))
    have hcoef : (1 / (1 - 2 * γ)) * (γ / (1 - γ)) ^ 2 =
        γ ^ 2 / ((1 - 2 * γ) * (1 - γ) ^ 2) := by
      have h12 : 1 - 2 * γ ≠ 0 := by linarith
      have h1g : 1 - γ ≠ 0 := by linarith
      field_simp [h12, h1g]
    calc
      rowNorm (U * Q - U * H) m = rowNorm ((U * H) * (H⁻¹ * (Q - H))) m := by rw [hdecomp]
      _ ≤ rowNorm (U * H) m * ‖H⁻¹ * (Q - H)‖ := hrowmul
      _ ≤ rowNorm (U * H) m * ((1 / (1 - 2 * γ)) * (γ / (1 - γ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hprod (rowNorm_nonneg _ _)
      _ = (γ ^ 2 / ((1 - 2 * γ) * (1 - γ) ^ 2)) * rowNorm (U * H) m := by
        rw [hcoef]
        ring
  have hcoef_nonneg : 0 ≤ γ ^ 2 / ((1 - 2 * γ) * (1 - γ) ^ 2) := by
    apply div_nonneg (sq_nonneg _)
    exact mul_nonneg (by linarith) (sq_nonneg _)
  refine (norm2Inf_le_iff hn _).mpr ?_
  intro m
  change rowNorm (U * Q - U * H) m ≤
    (γ ^ 2 / ((1 - 2 * γ) * (1 - γ) ^ 2)) * norm2Inf hn (U * H)
  calc
    rowNorm (U * Q - U * H) m ≤
        (γ ^ 2 / ((1 - 2 * γ) * (1 - γ) ^ 2)) * rowNorm (U * H) m := hrow m
    _ ≤ (γ ^ 2 / ((1 - 2 * γ) * (1 - γ) ^ 2)) * norm2Inf hn (U * H) :=
      mul_le_mul_of_nonneg_left (le_norm2Inf hn (U * H) m) hcoef_nonneg

lemma lemma2_U_sign_norm2Inf_eq
    {n r : ℕ} (hn : 0 < n) [NeZero r] (U : Matrix (Fin n) (Fin r) ℝ)
    (H : Matrix (Fin r) (Fin r) ℝ) :
    norm2Inf hn (U * matrixSign H) = norm2Inf hn U :=
  norm2Inf_mul_orthogonal hn U (matrixSign H)
    (matrixSign_transpose_mul_self H) (matrixSign_mul_transpose_self H)


/-- The state space of symmetric random matrices. -/
abbrev HermitianMatrix (n : ℕ) :=
  {M : Matrix (Fin n) (Fin n) ℝ // M.IsHermitian}

/-- Extend a function defined on `[0, ∞)` by zero on the negative half-line. -/
noncomputable def phiPlus (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Set.Ici (0 : ℝ)).piecewise φ (fun _ => 0) x

lemma phiPlus_eq_of_nonneg (φ : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) : phiPlus φ x = φ x := by
  simp [phiPlus, hx]

lemma measurable_phiPlus {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Ici (0 : ℝ))) :
    Measurable (phiPlus φ) :=
  hφ.measurable_piecewise continuousOn_const measurableSet_Ici

/-- The right-hand side of the row concentration bound in Assumption A4. -/
noncomputable def rowConcentrationRHS
    {n r s : ℕ} (hn : 0 < n) (Astar : Matrix (Fin n) (Fin n) ℝ)
    (hAstar : Astar.IsHermitian) (hs : s + r ≤ n) (hr : 0 < r)
    (φ : ℝ → ℝ) (W : Matrix (Fin n) (Fin r) ℝ) : ℝ := by
  classical
  exact if W = 0 then 0 else
    Δstar Astar hAstar s hs hr * norm2Inf hn W *
      phiPlus φ (frobNorm W / (Real.sqrt (n : ℝ) * norm2Inf hn W))

/-- Assumptions A1--A4 of the paper, together with the basic probability model. -/
structure Assumptions (n r s : ℕ) (hs : s + r ≤ n) (hr : 0 < r) (hn : 0 < n)
    (μ : Measure (HermitianMatrix n)) [IsProbabilityMeasure μ]
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs) (γ δ0 δ1 : ℝ) (φ : ℝ → ℝ) where
  hAstar_mean : (∫ ω : HermitianMatrix n,
      (ω.1 : Matrix (Fin n) (Fin n) ℝ) ∂μ) = Astar
  hΔ : 0 < Δstar Astar hAstar s hs hr
  A1 : norm2Inf hn Astar ≤ γ * Δstar Astar hAstar s hs hr
  A2 : ∀ m : Fin n,
    IndepFun (fun ω : HermitianMatrix n => rowColBlock ω.1 m)
      (fun ω : HermitianMatrix n => leaveOneOut ω.1 m) μ
  A3_coeff : 32 * kappa Astar hAstar s hs hr * max γ (φ γ) ≤ 1
  A3_prob : 1 - δ0 ≤ μ.real {ω : HermitianMatrix n |
    ‖ω.1 - Astar‖ ≤ γ * Δstar Astar hAstar s hs hr}
  δ0_pos : 0 < δ0
  δ0_lt_one : δ0 < 1
  δ1_pos : 0 < δ1
  δ1_lt_one : δ1 < 1
  φ_cont : ContinuousOn φ (Set.Ici (0 : ℝ))
  φ_zero : φ 0 = 0
  φ_mono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → φ x ≤ φ y
  φ_div_antitone : ∀ {x y : ℝ}, 0 < x → x ≤ y → φ y / y ≤ φ x / x
  A4 : ∀ (m : Fin n) (W : Matrix (Fin n) (Fin r) ℝ),
    1 - δ1 / (n : ℝ) ≤ μ.real {ω : HermitianMatrix n |
      rowNorm ((ω.1 - Astar) * W) m ≤
        rowConcentrationRHS hn Astar hAstar hs hr φ W}


/-! ### Measurability and elementary probability helpers -/

/-- Euclidean norm of the row vector `x W`. -/
noncomputable def rowVecMulNorm {n r : ℕ} (x : Fin n → ℝ)
    (W : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin r, (∑ k : Fin n, x k * W k j) ^ 2)

lemma rowNorm_mul_eq_rowVecMulNorm {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin r) ℝ) (m : Fin n) :
    rowNorm (M * W) m = rowVecMulNorm (fun k => M m k) W := by
  simp [rowNorm, rowVecMulNorm, Matrix.mul_apply]

lemma continuous_rowNorm {n r : ℕ} (i : Fin n) :
    Continuous (fun M : Matrix (Fin n) (Fin r) ℝ => rowNorm M i) := by
  unfold rowNorm
  apply Real.continuous_sqrt.comp
  apply continuous_finset_sum
  intro j _
  exact (((continuous_apply j).comp (continuous_apply i)).pow 2)

lemma continuous_frobNorm {n r : ℕ} :
    Continuous (fun M : Matrix (Fin n) (Fin r) ℝ => frobNorm M) := by
  unfold frobNorm
  apply Real.continuous_sqrt.comp
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  exact (((continuous_apply j).comp (continuous_apply i)).pow 2)

lemma continuous_rowVecMulNorm {n r : ℕ} :
    Continuous (fun p : (Fin n → ℝ) × Matrix (Fin n) (Fin r) ℝ =>
      rowVecMulNorm p.1 p.2) := by
  unfold rowVecMulNorm
  apply Real.continuous_sqrt.comp
  apply continuous_finset_sum
  intro j _
  apply Continuous.pow
  apply continuous_finset_sum
  intro k _
  have hx : Continuous (fun p : (Fin n → ℝ) × Matrix (Fin n) (Fin r) ℝ => p.1 k) :=
    (continuous_apply k).comp continuous_fst
  have hW : Continuous (fun p : (Fin n → ℝ) × Matrix (Fin n) (Fin r) ℝ => p.2 k j) :=
    (continuous_apply_apply k j).comp continuous_snd
  exact hx.mul hW

lemma measurable_rowNorm {n r : ℕ} (i : Fin n) :
    Measurable (fun M : Matrix (Fin n) (Fin r) ℝ => rowNorm M i) :=
  (continuous_rowNorm i).measurable

lemma measurable_frobNorm {n r : ℕ} :
    Measurable (fun M : Matrix (Fin n) (Fin r) ℝ => frobNorm M) :=
  continuous_frobNorm.measurable

lemma measurable_norm2Inf {n r : ℕ} (hn : 0 < n) :
    Measurable (fun M : Matrix (Fin n) (Fin r) ℝ => norm2Inf hn M) := by
  classical
  let H : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have h := Finset.measurable_sup' (s := Finset.univ)
    (f := fun (i : Fin n) (M : Matrix (Fin n) (Fin r) ℝ) => rowNorm M i)
    H (fun i _ => measurable_rowNorm (r := r) i)
  have hfun :
      (Finset.univ.sup' H (fun (i : Fin n) (M : Matrix (Fin n) (Fin r) ℝ) => rowNorm M i)) =
        (fun M : Matrix (Fin n) (Fin r) ℝ =>
          Finset.univ.sup' H (fun i : Fin n => rowNorm M i)) := by
    funext M
    exact Finset.sup'_apply H (fun (i : Fin n) (M : Matrix (Fin n) (Fin r) ℝ) => rowNorm M i) M
  change Measurable (fun M : Matrix (Fin n) (Fin r) ℝ =>
    Finset.univ.sup' H (fun i : Fin n => rowNorm M i))
  rw [← hfun]
  exact h

lemma measurable_rowConcentrationRHS
    {n r s : ℕ} (hn : 0 < n) (Astar : Matrix (Fin n) (Fin n) ℝ)
    (hAstar : Astar.IsHermitian) (hs : s + r ≤ n) (hr : 0 < r)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Ici (0 : ℝ))) :
    Measurable (rowConcentrationRHS hn Astar hAstar hs hr φ) := by
  classical
  unfold rowConcentrationRHS
  refine Measurable.ite (measurableSet_singleton (0 : Matrix (Fin n) (Fin r) ℝ))
    measurable_const ?_
  have hratio : Measurable (fun W : Matrix (Fin n) (Fin r) ℝ =>
      frobNorm W / (Real.sqrt (n : ℝ) * norm2Inf hn W)) := by
    exact measurable_frobNorm.div (measurable_const.mul (measurable_norm2Inf hn))
  have hphi : Measurable (fun W : Matrix (Fin n) (Fin r) ℝ =>
      phiPlus φ (frobNorm W / (Real.sqrt (n : ℝ) * norm2Inf hn W))) :=
    (measurable_phiPlus hφ).comp hratio
  exact (measurable_const.mul (measurable_norm2Inf hn)).mul hphi

lemma measurable_matrix_transpose {α : Type*} [MeasurableSpace α] {m n : ℕ}
    {A : α → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A) :
    Measurable (fun a => (A a)ᵀ) := by
  rw [measurable_pi_iff]
  intro i
  rw [measurable_pi_iff]
  intro j
  simpa [Matrix.transpose_apply] using
    (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hA)

lemma measurable_matrix_mul {α : Type*} [MeasurableSpace α] {m k p : ℕ}
    {A : α → Matrix (Fin m) (Fin k) ℝ} {B : α → Matrix (Fin k) (Fin p) ℝ}
    (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun a => A a * B a) := by
  rw [measurable_pi_iff]
  intro i
  rw [measurable_pi_iff]
  intro j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ (fun l _ =>
    ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp hA)).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply l).comp hB)))

lemma measurable_matrix_sub {α : Type*} [MeasurableSpace α] {m n : ℕ}
    {A B : α → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun a => A a - B a) := by
  rw [measurable_pi_iff]
  intro i
  rw [measurable_pi_iff]
  intro j
  simpa [Matrix.sub_apply] using
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)).sub
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hB))

lemma measurable_leaveOneOut {n : ℕ} (m : Fin n) :
    Measurable (fun M : Matrix (Fin n) (Fin n) ℝ => leaveOneOut M m) := by
  classical
  rw [measurable_pi_iff]
  intro i
  rw [measurable_pi_iff]
  intro j
  by_cases h : i = m ∨ j = m
  · have hconst : (fun M : Matrix (Fin n) (Fin n) ℝ => leaveOneOut M m i j) = fun _ => 0 := by
      ext M
      simp [leaveOneOut, h]
    rw [hconst]
    exact measurable_const
  · have hproj : (fun M : Matrix (Fin n) (Fin n) ℝ => leaveOneOut M m i j) = fun M => M i j := by
      ext M
      simp [leaveOneOut, h]
    rw [hproj]
    exact (measurable_pi_apply j).comp (measurable_pi_apply i)

lemma measurable_Vmat_comp {n r s : ℕ} (hs : s + r ≤ n) (selA : EigenSelector n r s hs)
    (UstarM : Matrix (Fin n) (Fin r) ℝ) :
    Measurable (fun N : Matrix (Fin n) (Fin n) ℝ => Vmat (selA.toFun N) UstarM) := by
  have hsel : Measurable (fun N : Matrix (Fin n) (Fin n) ℝ => selA.toFun N) :=
    selA.measurable_toFun
  have hH : Measurable (fun N : Matrix (Fin n) (Fin n) ℝ =>
      Hmat (selA.toFun N) UstarM) := by
    unfold Hmat
    exact measurable_matrix_mul (measurable_matrix_transpose hsel) measurable_const
  unfold Vmat
  exact measurable_matrix_sub (measurable_matrix_mul hsel hH) measurable_const

lemma measurable_Vmat_leaveOneOut {n r s : ℕ} (hs : s + r ≤ n) (hn : 0 < n)
    (selA : EigenSelector n r s hs) (Astar : Matrix (Fin n) (Fin n) ℝ)
    (hAstar : Astar.IsHermitian) (m : Fin n) :
    Measurable (fun ω : HermitianMatrix n =>
      Vmat (selA.toFun (leaveOneOut ω.1 m)) (Ustar Astar hAstar s hs)) := by
  have hL : Measurable (fun ω : HermitianMatrix n => leaveOneOut ω.1 m) :=
    (measurable_leaveOneOut m).comp measurable_subtype_coe
  have hsel : Measurable (fun ω : HermitianMatrix n =>
      selA.toFun (leaveOneOut ω.1 m)) :=
    selA.measurable_toFun.comp hL
  have hH : Measurable (fun ω : HermitianMatrix n =>
      Hmat (selA.toFun (leaveOneOut ω.1 m)) (Ustar Astar hAstar s hs)) := by
    unfold Hmat
    exact measurable_matrix_mul (measurable_matrix_transpose hsel) measurable_const
  unfold Vmat
  exact measurable_matrix_sub (measurable_matrix_mul hsel hH) measurable_const

lemma measurable_noiseRow {n : ℕ} (Astar : Matrix (Fin n) (Fin n) ℝ) (m : Fin n) :
    Measurable (fun ω : HermitianMatrix n => fun k : Fin n => ω.1 m k - Astar m k) := by
  rw [measurable_pi_iff]
  intro k
  have hk : Measurable (fun ω : HermitianMatrix n => ω.1 m k) :=
    (measurable_pi_apply k).comp
      ((measurable_pi_apply m).comp measurable_subtype_coe)
  exact hk.sub measurable_const

lemma measurable_rowNorm_mul {n r : ℕ} (hn : 0 < n)
    {X : HermitianMatrix n → Matrix (Fin n) (Fin r) ℝ} (hX : Measurable X)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (m : Fin n) :
    Measurable (fun ω : HermitianMatrix n =>
      rowNorm ((ω.1 - Astar) * X ω) m) := by
  have hA : Measurable (fun ω : HermitianMatrix n => ω.1 - Astar) :=
    measurable_matrix_sub measurable_subtype_coe measurable_const
  have hmul : Measurable (fun ω : HermitianMatrix n => (ω.1 - Astar) * X ω) :=
    measurable_matrix_mul hA hX
  exact (measurable_rowNorm m).comp hmul

lemma measureReal_iInter_ge_of_compl {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (ε : ι → ℝ) (hε_nonneg : ∀ i, 0 ≤ ε i)
    (h : ∀ i, 1 - ε i ≤ μ.real (E i)) :
    1 - ∑ i, ε i ≤ μ.real (⋂ i, E i) := by
  let U : Set Ω := ⋃ i, (E i)ᶜ
  have hInter : MeasurableSet (⋂ i, E i) := MeasurableSet.iInter (fun i => hE i)
  have hU : MeasurableSet U := MeasurableSet.iUnion (fun i => (hE i).compl)
  have hcompl : μ.real (⋂ i, E i) = 1 - μ.real U := by
    have hUeq : U = (⋂ i, E i)ᶜ := by
      ext x
      simp [U, Set.compl_iInter]
    rw [hUeq, measureReal_compl hInter, MeasureTheory.probReal_univ]
    ring
  have hUnion : μ.real U ≤ ∑ i, μ.real (E i)ᶜ :=
    measureReal_iUnion_fintype_le (fun i => (E i)ᶜ)
  have hSum : ∑ i, μ.real (E i)ᶜ ≤ ∑ i, ε i := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [measureReal_compl (hE i), MeasureTheory.probReal_univ]
    linarith [h i]
  linarith

lemma measureReal_compl_le_of_ge {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Set Ω} (hE : MeasurableSet E) {ε : ℝ}
    (h : 1 - ε ≤ μ.real E) : μ.real Eᶜ ≤ ε := by
  rw [measureReal_compl hE, MeasureTheory.probReal_univ]
  linarith

/-- Independence plus A4 for deterministic `W` transfers the row-concentration bound to a random
matrix `Y` that is independent of the row noise `X`. -/
lemma indepFun_event_prob_ge {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y)
    (hXY : IndepFun X Y μ) {S : Set (α × β)} (hS : MeasurableSet S) {ε : ℝ}
    (hε1 : ε ≤ 1)
    (hinner : ∀ y : β, 1 - ε ≤ (μ.map X).real ((fun x => (x, y)) ⁻¹' S)) :
    1 - ε ≤ μ.real {ω | (X ω, Y ω) ∈ S} := by
  let ν := μ.map X
  let ρ := μ.map Y
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hX.aemeasurable
  haveI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hY.aemeasurable
  have hpair : Measurable (fun ω => (X ω, Y ω)) := hX.prodMk hY
  have hprod : μ.map (fun ω => (X ω, Y ω)) = ν.prod ρ :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hXY
  have hENN : ENNReal.ofReal (1 - ε) ≤ (ν.prod ρ) S := by
    rw [Measure.prod_apply_symm hS]
    calc
      ENNReal.ofReal (1 - ε) = ∫⁻ _y, ENNReal.ofReal (1 - ε) ∂ρ := by
        rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ y, ν ((fun x => (x, y)) ⁻¹' S) ∂ρ := by
        apply lintegral_mono
        intro y
        have hy : 1 - ε ≤ ν.real ((fun x => (x, y)) ⁻¹' S) := hinner y
        have hy' : 1 - ε ≤ (ν ((fun x => (x, y)) ⁻¹' S)).toReal := by
          simpa [Measure.real_def] using hy
        exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν _)).mpr hy'
  have hmap : μ {ω | (X ω, Y ω) ∈ S} = (ν.prod ρ) S := by
    rw [← hprod]
    exact (Measure.map_apply hpair hS).symm
  have hreal : μ.real {ω | (X ω, Y ω) ∈ S} = (ν.prod ρ).real S := by
    simp only [measureReal_def, hmap]
  rw [hreal]
  have htop : (ν.prod ρ) S ≠ ⊤ := measure_ne_top _ _
  have hle := ENNReal.toReal_mono htop hENN
  have hnonneg : 0 ≤ 1 - ε := by linarith
  simpa [measureReal_def, ENNReal.toReal_ofReal hnonneg] using hle


lemma norm2Inf_zero {n r : ℕ} (hn : 0 < n) :
    norm2Inf hn (0 : Matrix (Fin n) (Fin r) ℝ) = 0 := by
  apply le_antisymm
  · refine (norm2Inf_le_iff hn (0 : Matrix (Fin n) (Fin r) ℝ)).mpr ?_
    intro i
    simp [rowNorm]
  · exact norm2Inf_nonneg hn 0

lemma Ustar_ne_zero {n r s : ℕ} (hr : 0 < r)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (hs : s + r ≤ n) :
    Ustar Astar hAstar s hs ≠ 0 := by
  intro h
  have h1 := Ustar_transpose_mul_Ustar Astar hAstar s hs
  rw [h] at h1
  have hdiag := congr_fun (congr_fun h1 ⟨0, hr⟩) ⟨0, hr⟩
  have h01 : (0 : ℝ) = 1 := by simpa using hdiag
  norm_num at h01

lemma Ustar_ratio_nonneg {n r s : ℕ} (hn : 0 < n)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (hs : s + r ≤ n) :
    0 ≤ frobNorm (Ustar Astar hAstar s hs) /
      (Real.sqrt (n : ℝ) * norm2Inf hn (Ustar Astar hAstar s hs)) :=
  div_nonneg (frobNorm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm2Inf_nonneg hn _))

lemma Ustar_ratio_le_one {n r s : ℕ} (hn : 0 < n) (hr : 0 < r)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (hs : s + r ≤ n) :
    frobNorm (Ustar Astar hAstar s hs) /
      (Real.sqrt (n : ℝ) * norm2Inf hn (Ustar Astar hAstar s hs)) ≤ 1 := by
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hnorm_pos : 0 < norm2Inf hn (Ustar Astar hAstar s hs) :=
    Ustar_norm2Inf_pos hn hr Astar hAstar s hs
  have hden_pos : 0 < Real.sqrt (n : ℝ) * norm2Inf hn (Ustar Astar hAstar s hs) :=
    mul_pos hsqrt_pos hnorm_pos
  rw [div_le_iff₀ hden_pos]
  simpa using frobNorm_le_sqrt_n_mul_norm2Inf hn (Ustar Astar hAstar s hs)

lemma rowConcentrationRHS_Ustar_eq {n r s : ℕ} (hn : 0 < n) (hr : 0 < r)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (hs : s + r ≤ n) (φ : ℝ → ℝ) :
    rowConcentrationRHS hn Astar hAstar hs hr φ (Ustar Astar hAstar s hs) =
      Δstar Astar hAstar s hs hr * norm2Inf hn (Ustar Astar hAstar s hs) *
        phiPlus φ (frobNorm (Ustar Astar hAstar s hs) /
          (Real.sqrt (n : ℝ) * norm2Inf hn (Ustar Astar hAstar s hs))) := by
  classical
  unfold rowConcentrationRHS
  have hne : Ustar Astar hAstar s hs ≠ 0 := Ustar_ne_zero hr Astar hAstar hs
  simp [hne]

lemma rowConcentrationRHS_Ustar_le {n r s : ℕ} (hn : 0 < n) (hr : 0 < r)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (hs : s + r ≤ n) {φ : ℝ → ℝ} (hΔ : 0 < Δstar Astar hAstar s hs hr)
    (hφ_mono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → φ x ≤ φ y) :
    rowConcentrationRHS hn Astar hAstar hs hr φ (Ustar Astar hAstar s hs) ≤
      Δstar Astar hAstar s hs hr * φ 1 * norm2Inf hn (Ustar Astar hAstar s hs) := by
  rw [rowConcentrationRHS_Ustar_eq hn hr Astar hAstar hs φ]
  have hratio_nonneg : 0 ≤ frobNorm (Ustar Astar hAstar s hs) /
      (Real.sqrt (n : ℝ) * norm2Inf hn (Ustar Astar hAstar s hs)) :=
    Ustar_ratio_nonneg hn Astar hAstar hs
  have hratio_le : frobNorm (Ustar Astar hAstar s hs) /
      (Real.sqrt (n : ℝ) * norm2Inf hn (Ustar Astar hAstar s hs)) ≤ 1 :=
    Ustar_ratio_le_one hn hr Astar hAstar hs
  have hphi_le : phiPlus φ (frobNorm (Ustar Astar hAstar s hs) /
      (Real.sqrt (n : ℝ) * norm2Inf hn (Ustar Astar hAstar s hs))) ≤ φ 1 := by
    rw [phiPlus_eq_of_nonneg φ hratio_nonneg]
    exact hφ_mono hratio_nonneg hratio_le
  calc
    Δstar Astar hAstar s hs hr * norm2Inf hn (Ustar Astar hAstar s hs) *
        phiPlus φ (frobNorm (Ustar Astar hAstar s hs) /
          (Real.sqrt (n : ℝ) * norm2Inf hn (Ustar Astar hAstar s hs)))
        ≤ Δstar Astar hAstar s hs hr * norm2Inf hn (Ustar Astar hAstar s hs) * φ 1 :=
          mul_le_mul_of_nonneg_left hphi_le
            (mul_nonneg hΔ.le (norm2Inf_nonneg hn _))
    _ = Δstar Astar hAstar s hs hr * φ 1 * norm2Inf hn (Ustar Astar hAstar s hs) := by ring

noncomputable def lemma4RowEvent {n r s : ℕ} (hn : 0 < n) (hr : 0 < r)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (hs : s + r ≤ n) (φ : ℝ → ℝ) (m : Fin n) : Set (HermitianMatrix n) :=
  {ω | rowNorm ((ω.1 - Astar) * Ustar Astar hAstar s hs) m ≤
    Δstar Astar hAstar s hs hr * φ 1 * norm2Inf hn (Ustar Astar hAstar s hs)}

noncomputable def lemma4Event {n r s : ℕ} (hn : 0 < n) (hr : 0 < r)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (hs : s + r ≤ n) (φ : ℝ → ℝ) : Set (HermitianMatrix n) :=
  {ω | norm2Inf hn ((ω.1 - Astar) * Ustar Astar hAstar s hs) ≤
    Δstar Astar hAstar s hs hr * φ 1 * norm2Inf hn (Ustar Astar hAstar s hs)}

lemma lemma4Event_eq_iInter {n r s : ℕ} (hn : 0 < n) (hr : 0 < r)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (hs : s + r ≤ n) (φ : ℝ → ℝ) :
    lemma4Event hn hr Astar hAstar hs φ =
      ⋂ m : Fin n, lemma4RowEvent hn hr Astar hAstar hs φ m := by
  ext ω
  simp only [lemma4Event, lemma4RowEvent, Set.mem_setOf_eq, Set.mem_iInter]
  exact norm2Inf_le_iff hn _

lemma measurableSet_lemma4RowEvent {n r s : ℕ} (hn : 0 < n) (hr : 0 < r)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (hs : s + r ≤ n) (φ : ℝ → ℝ) (m : Fin n) :
    MeasurableSet (lemma4RowEvent hn hr Astar hAstar hs φ m) := by
  unfold lemma4RowEvent
  apply measurableSet_le
  · exact measurable_rowNorm_mul hn (X := fun _ : HermitianMatrix n => Ustar Astar hAstar s hs)
      measurable_const Astar m
  · exact measurable_const

lemma lemma4_prob {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r) (hn : 0 < n)
    {μ : Measure (HermitianMatrix n)} [IsProbabilityMeasure μ]
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs) (γ δ0 δ1 : ℝ) (φ : ℝ → ℝ)
    (A : Assumptions n r s hs hr hn μ Astar hAstar selA γ δ0 δ1 φ) :
    1 - δ1 ≤ μ.real (lemma4Event hn hr Astar hAstar hs φ) := by
  have hε_nonneg : ∀ _m : Fin n, 0 ≤ δ1 / (n : ℝ) := fun _ =>
    div_nonneg A.δ1_pos.le (Nat.cast_nonneg n)
  have hR : ∀ m : Fin n, 1 - δ1 / (n : ℝ) ≤
      μ.real (lemma4RowEvent hn hr Astar hAstar hs φ m) := by
    intro m
    have hA4 := A.A4 m (Ustar Astar hAstar s hs)
    have hsub : {ω : HermitianMatrix n |
        rowNorm ((ω.1 - Astar) * Ustar Astar hAstar s hs) m ≤
          rowConcentrationRHS hn Astar hAstar hs hr φ (Ustar Astar hAstar s hs)} ⊆
        lemma4RowEvent hn hr Astar hAstar hs φ m := by
      intro ω hω
      exact hω.trans (rowConcentrationRHS_Ustar_le hn hr Astar hAstar hs A.hΔ A.φ_mono)
    exact hA4.trans (measureReal_mono hsub)
  have hInter := measureReal_iInter_ge_of_compl
    (E := fun m : Fin n => lemma4RowEvent hn hr Astar hAstar hs φ m)
    (hE := fun m => measurableSet_lemma4RowEvent hn hr Astar hAstar hs φ m)
    (ε := fun _m : Fin n => δ1 / (n : ℝ)) (hε_nonneg := hε_nonneg) (h := hR)
  have hsum : ∑ _m : Fin n, δ1 / (n : ℝ) = δ1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)]
  rw [hsum] at hInter
  rwa [lemma4Event_eq_iInter]

lemma lemma4_B18 {n r s : ℕ} (hn : 0 < n) (hr : 0 < r)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (hs : s + r ≤ n) (φ : ℝ → ℝ) {ω : HermitianMatrix n}
    (hω : ω ∈ lemma4Event hn hr Astar hAstar hs φ) :
    norm2Inf hn ((ω.1 - Astar) * Ustar Astar hAstar s hs) ≤
      Δstar Astar hAstar s hs hr * φ 1 * norm2Inf hn (Ustar Astar hAstar s hs) :=
  hω

lemma lemma4_B19 {n r s : ℕ} (hn : 0 < n) (hr : 0 < r)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (hs : s + r ≤ n) (φ : ℝ → ℝ) {ω : HermitianMatrix n}
    (hω : ω ∈ lemma4Event hn hr Astar hAstar hs φ) :
    norm2Inf hn (ω.1 * Ustar Astar hAstar s hs) ≤
      (‖Λstar Astar hAstar s hs‖ + Δstar Astar hAstar s hs hr * φ 1) *
        norm2Inf hn (Ustar Astar hAstar s hs) := by
  have hAstU : Astar * Ustar Astar hAstar s hs = Ustar Astar hAstar s hs *
      Λstar Astar hAstar s hs := Astar_mul_Ustar Astar hAstar s hs
  have hsplit : ω.1 * Ustar Astar hAstar s hs =
      Astar * Ustar Astar hAstar s hs + (ω.1 - Astar) * Ustar Astar hAstar s hs := by
    rw [Matrix.sub_mul]
    abel
  calc
    norm2Inf hn (ω.1 * Ustar Astar hAstar s hs) =
        norm2Inf hn (Astar * Ustar Astar hAstar s hs +
          (ω.1 - Astar) * Ustar Astar hAstar s hs) := by rw [hsplit]
    _ ≤ norm2Inf hn (Astar * Ustar Astar hAstar s hs) +
        norm2Inf hn ((ω.1 - Astar) * Ustar Astar hAstar s hs) :=
      norm2Inf_add_le hn _ _
    _ ≤ norm2Inf hn (Ustar Astar hAstar s hs * Λstar Astar hAstar s hs) +
        Δstar Astar hAstar s hs hr * φ 1 * norm2Inf hn (Ustar Astar hAstar s hs) := by
      rw [← hAstU]
      exact add_le_add (le_refl _) hω
    _ ≤ norm2Inf hn (Ustar Astar hAstar s hs) * ‖Λstar Astar hAstar s hs‖ +
        Δstar Astar hAstar s hs hr * φ 1 * norm2Inf hn (Ustar Astar hAstar s hs) := by
      exact add_le_add (norm2Inf_mul_le hn _ _) (le_refl _)
    _ = (‖Λstar Astar hAstar s hs‖ + Δstar Astar hAstar s hs hr * φ 1) *
        norm2Inf hn (Ustar Astar hAstar s hs) := by ring


lemma gamma_nonneg_of_assumptions {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r)
    (hn : 0 < n) {μ : Measure (HermitianMatrix n)} [IsProbabilityMeasure μ]
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs) (γ δ0 δ1 : ℝ) (φ : ℝ → ℝ)
    (A : Assumptions n r s hs hr hn μ Astar hAstar selA γ δ0 δ1 φ) :
    0 ≤ γ := by
  by_contra h
  have hγneg : γ < 0 := lt_of_not_ge h
  have hmul : γ * Δstar Astar hAstar s hs hr < 0 :=
    mul_neg_of_neg_of_pos hγneg A.hΔ
  have hnonneg := norm2Inf_nonneg hn Astar
  nlinarith [A.A1, hmul, hnonneg]

lemma gamma_le_one_div_32_of_assumptions {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r)
    (hn : 0 < n) {μ : Measure (HermitianMatrix n)} [IsProbabilityMeasure μ]
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs) (γ δ0 δ1 : ℝ) (φ : ℝ → ℝ)
    (A : Assumptions n r s hs hr hn μ Astar hAstar selA γ δ0 δ1 φ) :
    γ ≤ 1 / 32 := by
  have hγ0 := gamma_nonneg_of_assumptions hs hr hn Astar hAstar selA γ δ0 δ1 φ A
  have hk := kappa_ge_one Astar hAstar s hs hr A.hΔ
  have hmax_ge : γ ≤ max γ (φ γ) := le_max_left _ _
  have hmax_nonneg : 0 ≤ max γ (φ γ) := hγ0.trans hmax_ge
  have hmul : max γ (φ γ) ≤ kappa Astar hAstar s hs hr * max γ (φ γ) := by
    simpa using mul_le_mul_of_nonneg_right hk hmax_nonneg
  have h32 : 32 * max γ (φ γ) ≤ 1 := by
    have : 32 * max γ (φ γ) ≤ 32 * kappa Astar hAstar s hs hr * max γ (φ γ) := by
      nlinarith [hmul]
    exact this.trans A.A3_coeff
  have : 32 * γ ≤ 1 := by nlinarith [hmax_ge, h32]
  linarith

lemma phi_gamma_nonneg_of_assumptions {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r)
    (hn : 0 < n) {μ : Measure (HermitianMatrix n)} [IsProbabilityMeasure μ]
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs) (γ δ0 δ1 : ℝ) (φ : ℝ → ℝ)
    (A : Assumptions n r s hs hr hn μ Astar hAstar selA γ δ0 δ1 φ) :
    0 ≤ φ γ := by
  have hγ0 := gamma_nonneg_of_assumptions hs hr hn Astar hAstar selA γ δ0 δ1 φ A
  have h := A.φ_mono (x := 0) (y := γ) (le_refl 0) hγ0
  simpa [A.φ_zero] using h

/-- Deterministic step (B.23): the A4 bound is controlled by the threshold at `γ`. -/
lemma rowConcentrationRHS_le_gamma {n r s : ℕ} (hn : 0 < n) (hr : 0 < r)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (hs : s + r ≤ n) (hΔ : 0 < Δstar Astar hAstar s hs hr) {φ : ℝ → ℝ}
    (hφ_zero : φ 0 = 0)
    (hφ_mono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → φ x ≤ φ y)
    (hφ_div_antitone : ∀ {x y : ℝ}, 0 < x → x ≤ y → φ y / y ≤ φ x / x)
    {γ : ℝ} (hγ_nonneg : 0 ≤ γ) (hγ_pos : 0 < γ) (W : Matrix (Fin n) (Fin r) ℝ) :
    rowConcentrationRHS hn Astar hAstar hs hr φ W ≤
      Δstar Astar hAstar s hs hr * φ γ * max (norm2Inf hn W)
        (frobNorm W / (Real.sqrt (n : ℝ) * γ)) := by
  classical
  have hφγ_nonneg : 0 ≤ φ γ := by
    have h := hφ_mono (x := 0) (y := γ) (le_refl 0) hγ_nonneg
    simpa [hφ_zero] using h
  by_cases hW : W = 0
  · subst W
    simp [rowConcentrationRHS, norm2Inf_zero hn, frobNorm, hφ_zero]
  · let u := norm2Inf hn W
    let F := frobNorm W
    let a := F / (Real.sqrt (n : ℝ) * u)
    have hu_nonneg : 0 ≤ u := norm2Inf_nonneg hn W
    have hu_pos : 0 < u := by
      rcases lt_or_eq_of_le hu_nonneg with h | h
      · exact h
      · have hW0 : W = 0 := (norm2Inf_eq_zero_iff hn W).mp h.symm
        exact False.elim (hW hW0)
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have ha_nonneg : 0 ≤ a :=
      div_nonneg (frobNorm_nonneg W) (mul_nonneg hsqrt_pos.le hu_pos.le)
    have hRHS_eq : rowConcentrationRHS hn Astar hAstar hs hr φ W =
        Δstar Astar hAstar s hs hr * u * phiPlus φ a := by
      unfold rowConcentrationRHS
      simp [hW, u, a, F]
    rw [hRHS_eq]
    have hmain : u * phiPlus φ a ≤
        φ γ * max u (F / (Real.sqrt (n : ℝ) * γ)) := by
      by_cases haγ : a ≤ γ
      · have hφa_le : phiPlus φ a ≤ φ γ := by
          rw [phiPlus_eq_of_nonneg φ ha_nonneg]
          exact hφ_mono ha_nonneg haγ
        have h1 : u * phiPlus φ a ≤ u * φ γ :=
          mul_le_mul_of_nonneg_left hφa_le hu_nonneg
        have h2 : u * φ γ ≤ max u (F / (Real.sqrt (n : ℝ) * γ)) * φ γ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hφγ_nonneg
        simpa [mul_comm] using h1.trans h2
      · have hγa : γ < a := lt_of_not_ge haγ
        have ha_pos : 0 < a := lt_trans hγ_pos hγa
        have hdiv := hφ_div_antitone hγ_pos hγa.le
        have hφa_le : φ a ≤ φ γ * (a / γ) := by
          have hmul := mul_le_mul_of_nonneg_right hdiv ha_pos.le
          have hleft : (φ a / a) * a = φ a := by field_simp [ha_pos.ne']
          have hright : (φ γ / γ) * a = φ γ * (a / γ) := by ring
          rw [hleft, hright] at hmul
          exact hmul
        have hphiPlus : phiPlus φ a = φ a := phiPlus_eq_of_nonneg φ ha_nonneg
        have hu_a : u * a = F / Real.sqrt (n : ℝ) := by
          have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := hsqrt_pos.ne'
          dsimp [a]
          field_simp [hu_pos.ne', hsqrt_ne]
        have h1 : u * phiPlus φ a ≤ u * (φ γ * (a / γ)) := by
          rw [hphiPlus]
          exact mul_le_mul_of_nonneg_left hφa_le hu_nonneg
        have h2 : u * (φ γ * (a / γ)) = φ γ * (u * a / γ) := by
          field_simp [hγ_pos.ne']
        have h3 : φ γ * (u * a / γ) = φ γ * (F / (Real.sqrt (n : ℝ) * γ)) := by
          rw [hu_a]
          field_simp [hγ_pos.ne']
        have h4 : φ γ * (F / (Real.sqrt (n : ℝ) * γ)) ≤
            φ γ * max u (F / (Real.sqrt (n : ℝ) * γ)) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hφγ_nonneg
        rw [h2, h3] at h1
        exact h1.trans h4
    calc
      Δstar Astar hAstar s hs hr * u * phiPlus φ a =
          Δstar Astar hAstar s hs hr * (u * phiPlus φ a) := by ring
      _ ≤ Δstar Astar hAstar s hs hr *
          (φ γ * max u (F / (Real.sqrt (n : ℝ) * γ))) :=
        mul_le_mul_of_nonneg_left hmain hΔ.le
      _ = Δstar Astar hAstar s hs hr * φ γ *
          max u (F / (Real.sqrt (n : ℝ) * γ)) := by ring

noncomputable def Vof {n r s : ℕ} (hs : s + r ≤ n)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs) (m : Fin n) (ω : HermitianMatrix n) :
    Matrix (Fin n) (Fin r) ℝ :=
  Vmat (selA.toFun (leaveOneOut ω.1 m)) (Ustar Astar hAstar s hs)

noncomputable def noiseRow {n : ℕ} (Astar : Matrix (Fin n) (Fin n) ℝ) (m : Fin n)
    (ω : HermitianMatrix n) : Fin n → ℝ :=
  fun k => ω.1 m k - Astar m k

lemma indep_noiseRow_Vof {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r) (hn : 0 < n)
    {μ : Measure (HermitianMatrix n)} [IsProbabilityMeasure μ]
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs) (γ δ0 δ1 : ℝ) (φ : ℝ → ℝ)
    (A : Assumptions n r s hs hr hn μ Astar hAstar selA γ δ0 δ1 φ) (m : Fin n) :
    IndepFun (noiseRow Astar m) (Vof hs Astar hAstar selA m) μ := by
  let φrow : Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ :=
    fun B k => B m k - Astar m k
  let ψV : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin r) ℝ :=
    fun N => Vmat (selA.toFun N) (Ustar Astar hAstar s hs)
  have hφrow : Measurable φrow := by
    rw [measurable_pi_iff]
    intro k
    exact ((measurable_pi_apply k).comp (measurable_pi_apply m)).sub measurable_const
  have hψV : Measurable ψV := measurable_Vmat_comp hs selA (Ustar Astar hAstar s hs)
  have hcomp := (A.A2 m).comp hφrow hψV
  have hleft : (φrow ∘ fun ω : HermitianMatrix n => rowColBlock ω.1 m) = noiseRow Astar m := by
    funext ω k
    simp [φrow, noiseRow, rowColBlock]
  have hright : (ψV ∘ fun ω : HermitianMatrix n => leaveOneOut ω.1 m) =
      Vof hs Astar hAstar selA m := by
    rfl
  rwa [hleft, hright] at hcomp

noncomputable def lemma5RowEvent {n r s : ℕ} (hs : s + r ≤ n) (hn : 0 < n) (hr : 0 < r)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs) (φ : ℝ → ℝ) (γ : ℝ) (m : Fin n) :
    Set (HermitianMatrix n) :=
  {ω | rowNorm ((ω.1 - Astar) * Vof hs Astar hAstar selA m ω) m ≤
    Δstar Astar hAstar s hs hr * φ γ *
      max (norm2Inf hn (Vof hs Astar hAstar selA m ω))
        (frobNorm (Vof hs Astar hAstar selA m ω) / (Real.sqrt (n : ℝ) * γ))}

noncomputable def lemma5Event {n r s : ℕ} (hs : s + r ≤ n) (hn : 0 < n) (hr : 0 < r)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs) (φ : ℝ → ℝ) (γ : ℝ) : Set (HermitianMatrix n) :=
  if γ = 0 then Set.univ else ⋂ m : Fin n, lemma5RowEvent hs hn hr Astar hAstar selA φ γ m

lemma measurableSet_lemma5RowEvent {n r s : ℕ} (hs : s + r ≤ n) (hn : 0 < n) (hr : 0 < r)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs) (φ : ℝ → ℝ) (γ : ℝ) (m : Fin n) :
    MeasurableSet (lemma5RowEvent hs hn hr Astar hAstar selA φ γ m) := by
  unfold lemma5RowEvent
  have hV : Measurable (fun ω : HermitianMatrix n => Vof hs Astar hAstar selA m ω) := by
    simpa [Vof] using measurable_Vmat_leaveOneOut hs hn selA Astar hAstar m
  have hL : Measurable (fun ω : HermitianMatrix n =>
      rowNorm ((ω.1 - Astar) * Vof hs Astar hAstar selA m ω) m) :=
    measurable_rowNorm_mul hn hV Astar m
  have hN : Measurable (fun ω : HermitianMatrix n =>
      norm2Inf hn (Vof hs Astar hAstar selA m ω)) :=
    (measurable_norm2Inf hn).comp hV
  have hF : Measurable (fun ω : HermitianMatrix n =>
      frobNorm (Vof hs Astar hAstar selA m ω)) :=
    measurable_frobNorm.comp hV
  have hratio : Measurable (fun ω : HermitianMatrix n =>
      frobNorm (Vof hs Astar hAstar selA m ω) / (Real.sqrt (n : ℝ) * γ)) :=
    hF.div measurable_const
  have hmax : Measurable (fun ω : HermitianMatrix n =>
      max (norm2Inf hn (Vof hs Astar hAstar selA m ω))
        (frobNorm (Vof hs Astar hAstar selA m ω) / (Real.sqrt (n : ℝ) * γ))) :=
    hN.max hratio
  apply measurableSet_le
  · exact hL
  · exact measurable_const.mul hmax

lemma lemma5_prob {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r) (hn : 0 < n)
    {μ : Measure (HermitianMatrix n)} [IsProbabilityMeasure μ]
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs) (γ δ0 δ1 : ℝ) (φ : ℝ → ℝ)
    (A : Assumptions n r s hs hr hn μ Astar hAstar selA γ δ0 δ1 φ) :
    1 - δ1 ≤ μ.real (lemma5Event hs hn hr Astar hAstar selA φ γ) := by
  by_cases hγ0 : γ = 0
  · have hE : lemma5Event hs hn hr Astar hAstar selA φ γ = Set.univ := by
      simp [lemma5Event, hγ0]
    rw [hE, MeasureTheory.probReal_univ]
    linarith [A.δ1_pos]
  · have hγ_nonneg := gamma_nonneg_of_assumptions hs hr hn Astar hAstar selA γ δ0 δ1 φ A
    have hγ_pos : 0 < γ := lt_of_le_of_ne hγ_nonneg (Ne.symm hγ0)
    have hε_nonneg : ∀ _m : Fin n, 0 ≤ δ1 / (n : ℝ) := fun _ =>
      div_nonneg A.δ1_pos.le (Nat.cast_nonneg n)
    have hε1 : δ1 / (n : ℝ) ≤ 1 := by
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hn
      have hdiv_le : δ1 / (n : ℝ) ≤ δ1 := by
        rw [div_le_iff₀ hnpos]
        nlinarith [A.δ1_pos.le]
      linarith [A.δ1_lt_one]
    let S : Set ((Fin n → ℝ) × Matrix (Fin n) (Fin r) ℝ) :=
      {p | rowVecMulNorm p.1 p.2 ≤
        rowConcentrationRHS hn Astar hAstar hs hr φ p.2}
    have hS : MeasurableSet S := by
      unfold S
      apply measurableSet_le
      · exact continuous_rowVecMulNorm.measurable
      · exact (measurable_rowConcentrationRHS hn Astar hAstar hs hr A.φ_cont).comp measurable_snd
    have hrow : ∀ m : Fin n, 1 - δ1 / (n : ℝ) ≤
        μ.real (lemma5RowEvent hs hn hr Astar hAstar selA φ γ m) := by
      intro m
      let X : HermitianMatrix n → Fin n → ℝ := noiseRow Astar m
      let Y : HermitianMatrix n → Matrix (Fin n) (Fin r) ℝ := Vof hs Astar hAstar selA m
      have hX : Measurable X := measurable_noiseRow Astar m
      have hY : Measurable Y := by
        simpa [Y, Vof] using measurable_Vmat_leaveOneOut hs hn selA Astar hAstar m
      have hXY : IndepFun X Y μ := by
        simpa [X, Y] using indep_noiseRow_Vof hs hr hn Astar hAstar selA γ δ0 δ1 φ A m
      have hinner : ∀ W : Matrix (Fin n) (Fin r) ℝ,
          1 - δ1 / (n : ℝ) ≤ (μ.map X).real ((fun x : Fin n → ℝ => (x, W)) ⁻¹' S) := by
        intro W
        have hpre : MeasurableSet ((fun x : Fin n → ℝ => (x, W)) ⁻¹' S) :=
          hS.preimage (measurable_id.prodMk measurable_const)
        have hmap_apply : (μ.map X) ((fun x : Fin n → ℝ => (x, W)) ⁻¹' S) =
            μ (X ⁻¹' ((fun x : Fin n → ℝ => (x, W)) ⁻¹' S)) :=
          Measure.map_apply hX hpre
        have hsets : X ⁻¹' ((fun x : Fin n → ℝ => (x, W)) ⁻¹' S) =
            {ω : HermitianMatrix n | rowNorm ((ω.1 - Astar) * W) m ≤
              rowConcentrationRHS hn Astar hAstar hs hr φ W} := by
          ext ω
          dsimp [X, S]
          rw [rowNorm_mul_eq_rowVecMulNorm]
          dsimp [noiseRow, Matrix.sub_apply]
          rfl
        rw [measureReal_def, hmap_apply, hsets]
        simpa [measureReal_def] using A.A4 m W
      have htransfer := indepFun_event_prob_ge (X := X) (Y := Y) hX hY hXY hS hε1 hinner
      have hevent : {ω : HermitianMatrix n | (X ω, Y ω) ∈ S} =
          {ω : HermitianMatrix n |
            rowNorm ((ω.1 - Astar) * Vof hs Astar hAstar selA m ω) m ≤
              rowConcentrationRHS hn Astar hAstar hs hr φ
                (Vof hs Astar hAstar selA m ω)} := by
        ext ω
        dsimp [X, Y, S]
        rw [rowNorm_mul_eq_rowVecMulNorm]
        dsimp [noiseRow, Matrix.sub_apply]
        rfl
      rw [hevent] at htransfer
      have hsub : {ω : HermitianMatrix n |
          rowNorm ((ω.1 - Astar) * Vof hs Astar hAstar selA m ω) m ≤
            rowConcentrationRHS hn Astar hAstar hs hr φ
              (Vof hs Astar hAstar selA m ω)} ⊆
          lemma5RowEvent hs hn hr Astar hAstar selA φ γ m := by
        intro ω hω
        exact hω.trans (rowConcentrationRHS_le_gamma hn hr Astar hAstar hs A.hΔ A.φ_zero
          A.φ_mono A.φ_div_antitone hγ_nonneg hγ_pos
          (Vof hs Astar hAstar selA m ω))
      exact htransfer.trans (measureReal_mono hsub)
    have hInter := measureReal_iInter_ge_of_compl
      (E := fun m : Fin n => lemma5RowEvent hs hn hr Astar hAstar selA φ γ m)
      (hE := fun m => measurableSet_lemma5RowEvent hs hn hr Astar hAstar selA φ γ m)
      (ε := fun _m : Fin n => δ1 / (n : ℝ)) (hε_nonneg := hε_nonneg) (h := hrow)
    have hsum : ∑ _m : Fin n, δ1 / (n : ℝ) = δ1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)]
    rw [hsum] at hInter
    have hE : lemma5Event hs hn hr Astar hAstar selA φ γ =
        ⋂ m : Fin n, lemma5RowEvent hs hn hr Astar hAstar selA φ γ m := by
      simp [lemma5Event, hγ0]
    rwa [hE]


/-! ### Lemma 5: deterministic discharge of (B.22), (B.24), and (B.21) -/

lemma lemma5_B22_row {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r) (hn : 0 < n)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs) {γ : ℝ} (hγ_nonneg : 0 ≤ γ)
    (hγ_le : γ ≤ 1 / 32) (hΔ : 0 < Δstar Astar hAstar s hs hr)
    (hA1 : norm2Inf hn Astar ≤ γ * Δstar Astar hAstar s hs hr)
    (ω : HermitianMatrix n)
    (hE : ‖ω.1 - Astar‖ ≤ γ * Δstar Astar hAstar s hs hr) (m : Fin n) :
    rowNorm (Astar * Vof hs Astar hAstar selA m ω) m ≤
      6 * γ * norm2Inf hn Astar := by
  let V := Vof hs Astar hAstar selA m ω
  have hV : ‖V‖ ≤ 6 * γ := by
    simpa [V, Vof, Vmat] using
      lemma3_V_spectral_le hs hr hn ω.1 Astar ω.2 hAstar selA hγ_nonneg hγ_le
        hΔ hA1 hE m
  calc
    rowNorm (Astar * V) m ≤ rowNorm Astar m * ‖V‖ := rowNorm_mul_le Astar V m
    _ ≤ norm2Inf hn Astar * (6 * γ) :=
      mul_le_mul (le_norm2Inf hn Astar m) hV (norm_nonneg V) (norm2Inf_nonneg hn Astar)
    _ = 6 * γ * norm2Inf hn Astar := by ring

lemma lemma5_B24_row {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r) (hn : 0 < n)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs) {γ : ℝ} (hγ_nonneg : 0 ≤ γ) (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ 1 / 32) (hΔ : 0 < Δstar Astar hAstar s hs hr)
    (hA1 : norm2Inf hn Astar ≤ γ * Δstar Astar hAstar s hs hr)
    {φ : ℝ → ℝ} (hφγ_nonneg : 0 ≤ φ γ)
    (ω : HermitianMatrix n)
    (hE : ‖ω.1 - Astar‖ ≤ γ * Δstar Astar hAstar s hs hr) (m : Fin n)
    (hrow : ω ∈ lemma5RowEvent hs hn hr Astar hAstar selA φ γ m) :
    rowNorm ((ω.1 - Astar) * Vof hs Astar hAstar selA m ω) m ≤
      Δstar Astar hAstar s hs hr * φ γ *
        (4 * kappa Astar hAstar s hs hr *
            norm2Inf hn (selA.toFun ω.1 * Hmat (selA.toFun ω.1) (Ustar Astar hAstar s hs)) +
          6 * norm2Inf hn (Ustar Astar hAstar s hs)) := by
  let U := selA.toFun ω.1
  let Us := Ustar Astar hAstar s hs
  let V := Vof hs Astar hAstar selA m ω
  let Δ := Δstar Astar hAstar s hs hr
  let K := kappa Astar hAstar s hs hr
  let X := norm2Inf hn (U * Hmat U Us)
  let Y := norm2Inf hn Us
  have hK_nonneg : 0 ≤ K := by
    unfold K kappa
    exact div_nonneg (maxCenter_nonneg _ _ _ _ _) hΔ.le
  have hX_nonneg : 0 ≤ X := norm2Inf_nonneg hn _
  have hY_nonneg : 0 ≤ Y := norm2Inf_nonneg hn _
  have hK_ge_one : 1 ≤ K := by
    simpa [K] using kappa_ge_one Astar hAstar s hs hr hΔ
  have hV_spec : ‖V‖ ≤ 6 * γ := by
    simpa [V, Vof, Vmat] using
      lemma3_V_spectral_le hs hr hn ω.1 Astar ω.2 hAstar selA hγ_nonneg hγ_le
        hΔ hA1 hE m
  have hsqrtn_pos : 0 < Real.sqrt (n : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hfrob_le : frobNorm V ≤ Real.sqrt (r : ℝ) * (6 * γ) := by
    calc
      frobNorm V ≤ Real.sqrt (r : ℝ) * ‖V‖ := frobNorm_le_sqrt_r_mul_opNorm hr V
      _ ≤ Real.sqrt (r : ℝ) * (6 * γ) :=
        mul_le_mul_of_nonneg_left hV_spec (Real.sqrt_nonneg _)
  have hratio : frobNorm V / (Real.sqrt (n : ℝ) * γ) ≤ 6 * Y := by
    have h1 : frobNorm V / (Real.sqrt (n : ℝ) * γ) ≤
        (Real.sqrt (r : ℝ) * (6 * γ)) / (Real.sqrt (n : ℝ) * γ) :=
      div_le_div_of_nonneg_right hfrob_le (mul_nonneg (Real.sqrt_nonneg _) hγ_pos.le)
    have h2 : (Real.sqrt (r : ℝ) * (6 * γ)) / (Real.sqrt (n : ℝ) * γ) =
        6 * (Real.sqrt (r : ℝ) / Real.sqrt (n : ℝ)) := by
      field_simp [hγ_pos.ne', hsqrtn_pos.ne']
    have h3 : Real.sqrt (r : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt ((r : ℝ) / (n : ℝ)) :=
      (Real.sqrt_div (Nat.cast_nonneg r) (n : ℝ)).symm
    have h4 : Real.sqrt ((r : ℝ) / (n : ℝ)) ≤ Y := by
      simpa [Y, Us] using Ustar_norm2Inf_ge_sqrt_div hn hr Astar hAstar s hs
    calc
      frobNorm V / (Real.sqrt (n : ℝ) * γ) ≤
          (Real.sqrt (r : ℝ) * (6 * γ)) / (Real.sqrt (n : ℝ) * γ) := h1
      _ = 6 * (Real.sqrt (r : ℝ) / Real.sqrt (n : ℝ)) := h2
      _ = 6 * Real.sqrt ((r : ℝ) / (n : ℝ)) := by rw [h3]
      _ ≤ 6 * Y := mul_le_mul_of_nonneg_left h4 (by norm_num)
  have hV_norm2Inf : norm2Inf hn V ≤ 4 * K * X + Y := by
    simpa [V, Vof, Vmat, U, Us, K, X, Y] using
      lemma3_V_norm2Inf_le hs hr hn ω.1 Astar ω.2 hAstar selA hγ_nonneg hγ_le
        hΔ hK_ge_one hA1 hE
        (lemma2_sqrt_sign_bound_of_le hs hr ω.1 Astar ω.2 hAstar selA hγ_nonneg
          (by linarith) hΔ hE) m
  have hmax_le : max (norm2Inf hn V) (frobNorm V / (Real.sqrt (n : ℝ) * γ)) ≤
      4 * K * X + 6 * Y := by
    apply max_le
    · have : 4 * K * X + Y ≤ 4 * K * X + 6 * Y := by nlinarith
      exact hV_norm2Inf.trans this
    · have hKX_nonneg : 0 ≤ 4 * K * X :=
        mul_nonneg (mul_nonneg (by norm_num) hK_nonneg) hX_nonneg
      have : 6 * Y ≤ 4 * K * X + 6 * Y := by linarith
      exact hratio.trans this
  have hrow' : rowNorm ((ω.1 - Astar) * V) m ≤
      Δ * φ γ * max (norm2Inf hn V) (frobNorm V / (Real.sqrt (n : ℝ) * γ)) := by
    simpa [V, Δ] using hrow
  calc
    rowNorm ((ω.1 - Astar) * V) m ≤
        Δ * φ γ * max (norm2Inf hn V) (frobNorm V / (Real.sqrt (n : ℝ) * γ)) := hrow'
    _ ≤ Δ * φ γ * (4 * K * X + 6 * Y) :=
      mul_le_mul_of_nonneg_left hmax_le (mul_nonneg hΔ.le hφγ_nonneg)

lemma lemma5_B21_row {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r) (hn : 0 < n)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs) {γ : ℝ} (hγ_nonneg : 0 ≤ γ) (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ 1 / 32) (hΔ : 0 < Δstar Astar hAstar s hs hr)
    (hA1 : norm2Inf hn Astar ≤ γ * Δstar Astar hAstar s hs hr)
    {φ : ℝ → ℝ} (hφγ_nonneg : 0 ≤ φ γ)
    (ω : HermitianMatrix n)
    (hE : ‖ω.1 - Astar‖ ≤ γ * Δstar Astar hAstar s hs hr) (m : Fin n)
    (hrow : ω ∈ lemma5RowEvent hs hn hr Astar hAstar selA φ γ m) :
    rowNorm (ω.1 * Vof hs Astar hAstar selA m ω) m ≤
      6 * γ * norm2Inf hn Astar +
        Δstar Astar hAstar s hs hr * φ γ *
          (4 * kappa Astar hAstar s hs hr *
              norm2Inf hn (selA.toFun ω.1 * Hmat (selA.toFun ω.1) (Ustar Astar hAstar s hs)) +
            6 * norm2Inf hn (Ustar Astar hAstar s hs)) := by
  let V := Vof hs Astar hAstar selA m ω
  have hsplit : ω.1 * V = Astar * V + (ω.1 - Astar) * V := by
    have hAeq : Astar + (ω.1 - Astar) = ω.1 := by abel
    calc
      ω.1 * V = (Astar + (ω.1 - Astar)) * V := by rw [hAeq]
      _ = Astar * V + (ω.1 - Astar) * V := by rw [Matrix.add_mul]
  have h1 := lemma5_B22_row hs hr hn Astar hAstar selA hγ_nonneg hγ_le hΔ hA1 ω hE m
  have h2 := lemma5_B24_row hs hr hn Astar hAstar selA hγ_nonneg hγ_pos hγ_le
    hΔ hA1 hφγ_nonneg ω hE m hrow
  calc
    rowNorm (ω.1 * V) m = rowNorm (Astar * V + (ω.1 - Astar) * V) m := by rw [hsplit]
    _ ≤ rowNorm (Astar * V) m + rowNorm ((ω.1 - Astar) * V) m :=
      rowNorm_add_le _ _ m
    _ ≤ 6 * γ * norm2Inf hn Astar +
        Δstar Astar hAstar s hs hr * φ γ *
          (4 * kappa Astar hAstar s hs hr *
              norm2Inf hn (selA.toFun ω.1 * Hmat (selA.toFun ω.1) (Ustar Astar hAstar s hs)) +
            6 * norm2Inf hn (Ustar Astar hAstar s hs)) := add_le_add h1 h2

lemma lemma3_B28_row {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r) (hn : 0 < n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs) {γ : ℝ} (hγ_nonneg : 0 ≤ γ) (hγ_le : γ ≤ 1 / 32)
    (hΔ : 0 < Δstar Astar hAstar s hs hr)
    (hE : ‖A - Astar‖ ≤ γ * Δstar Astar hAstar s hs hr) (m : Fin n) :
    rowNorm (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
        A * Ustar Astar hAstar s hs * (Λstar Astar hAstar s hs)⁻¹) m ≤
      (6 * γ / Δstar Astar hAstar s hs hr) *
          rowNorm (A * Ustar Astar hAstar s hs) m +
        (2 / Δstar Astar hAstar s hs hr) *
          rowNorm (A * (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
            Ustar Astar hAstar s hs)) m := by
  let Δ := Δstar Astar hAstar s hs hr
  let γbar := ‖A - Astar‖ / Δ
  have hγbar_nonneg : 0 ≤ γbar := div_nonneg (norm_nonneg _) hΔ.le
  have hγbar_le_γ : γbar ≤ γ := by
    unfold γbar
    rw [div_le_iff₀ hΔ]
    simpa [mul_comm] using hE
  have hγbar_le : γbar ≤ 1 / 10 := by linarith
  have hγbar_lt : γbar < 1 := by linarith
  have hE_eq : ‖A - Astar‖ = γbar * Δ := by
    have hΔne : Δ ≠ 0 := by simpa [Δ] using hΔ.ne'
    unfold γbar
    rw [div_mul_cancel₀ _ hΔne]
  have hγbar_eq : γbar = ‖A - Astar‖ / Δstar Astar hAstar s hs hr := rfl
  have hsqrt_bar := lemma2_sqrt_sign_bound hs hr A Astar hA hAstar selA
    (γbar := γbar) hΔ hγbar_eq hγbar_lt
  have hsecond := lemma1_second hs hr A Astar hA hAstar selA hγbar_nonneg hγbar_le
    hE_eq hsqrt_bar hΔ m
  have ha_nonneg : 0 ≤ rowNorm (A * Ustar Astar hAstar s hs) m := rowNorm_nonneg _ _
  have hcoef : 6 * γbar / Δstar Astar hAstar s hs hr ≤
      6 * γ / Δstar Astar hAstar s hs hr := by
    exact div_le_div_of_nonneg_right (by linarith) hΔ.le
  calc
    rowNorm (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
        A * Ustar Astar hAstar s hs * (Λstar Astar hAstar s hs)⁻¹) m
        ≤ (6 * γbar / Δstar Astar hAstar s hs hr) *
            rowNorm (A * Ustar Astar hAstar s hs) m +
          (2 / Δstar Astar hAstar s hs hr) *
            rowNorm (A * (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
              Ustar Astar hAstar s hs)) m := hsecond
    _ ≤ (6 * γ / Δstar Astar hAstar s hs hr) *
            rowNorm (A * Ustar Astar hAstar s hs) m +
          (2 / Δstar Astar hAstar s hs hr) *
            rowNorm (A * (selA.toFun A * Hmat (selA.toFun A) (Ustar Astar hAstar s hs) -
              Ustar Astar hAstar s hs)) m := by
      exact add_le_add (mul_le_mul_of_nonneg_right hcoef ha_nonneg) (le_refl _)

lemma mem_lemma5RowEvent_of_mem_lemma5Event {n r s : ℕ} (hs : s + r ≤ n) (hn : 0 < n)
    (hr : 0 < r) (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs) {φ : ℝ → ℝ} {γ : ℝ} (hγ0 : γ ≠ 0)
    {ω : HermitianMatrix n}
    (hω : ω ∈ lemma5Event hs hn hr Astar hAstar selA φ γ) (m : Fin n) :
    ω ∈ lemma5RowEvent hs hn hr Astar hAstar selA φ γ m := by
  have hset : lemma5Event hs hn hr Astar hAstar selA φ γ =
      ⋂ m : Fin n, lemma5RowEvent hs hn hr Astar hAstar selA φ γ m := by
    simp [lemma5Event, hγ0]
  rw [hset] at hω
  exact Set.mem_iInter.mp hω m

lemma measurableSet_lemma4Event {n r s : ℕ} (hn : 0 < n) (hr : 0 < r)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (hs : s + r ≤ n) (φ : ℝ → ℝ) :
    MeasurableSet (lemma4Event hn hr Astar hAstar hs φ) := by
  rw [lemma4Event_eq_iInter]
  exact MeasurableSet.iInter (fun m => measurableSet_lemma4RowEvent hn hr Astar hAstar hs φ m)

lemma measurableSet_lemma5Event {n r s : ℕ} (hs : s + r ≤ n) (hn : 0 < n) (hr : 0 < r)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs) (φ : ℝ → ℝ) (γ : ℝ) :
    MeasurableSet (lemma5Event hs hn hr Astar hAstar selA φ γ) := by
  by_cases hγ0 : γ = 0
  · simp [lemma5Event, hγ0]
  · have hset : lemma5Event hs hn hr Astar hAstar selA φ γ =
        ⋂ m : Fin n, lemma5RowEvent hs hn hr Astar hAstar selA φ γ m := by
      simp [lemma5Event, hγ0]
    rw [hset]
    exact MeasurableSet.iInter
      (fun m => measurableSet_lemma5RowEvent hs hn hr Astar hAstar selA φ γ m)

noncomputable def theoremEvent {n r s : ℕ} (hs : s + r ≤ n) (hn : 0 < n) (hr : 0 < r)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs) (γ : ℝ) (φ : ℝ → ℝ) : Set (HermitianMatrix n) :=
  ({ω | ‖ω.1 - Astar‖ ≤ γ * Δstar Astar hAstar s hs hr} ∩
      lemma4Event hn hr Astar hAstar hs φ) ∩
    lemma5Event hs hn hr Astar hAstar selA φ γ

lemma measurableSet_theoremEvent {n r s : ℕ} (hs : s + r ≤ n) (hn : 0 < n) (hr : 0 < r)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs) (γ : ℝ) (φ : ℝ → ℝ) :
    MeasurableSet (theoremEvent hs hn hr Astar hAstar selA γ φ) := by
  unfold theoremEvent
  have hE0 : MeasurableSet {ω : HermitianMatrix n |
      ‖ω.1 - Astar‖ ≤ γ * Δstar Astar hAstar s hs hr} := by
    apply measurableSet_le
    · have hcont : Continuous (fun ω : HermitianMatrix n => ω.1 - Astar) :=
        continuous_subtype_val.sub continuous_const
      exact (continuous_norm.comp hcont).measurable
    · exact measurable_const
  exact (hE0.inter (measurableSet_lemma4Event hn hr Astar hAstar hs φ)).inter
    (measurableSet_lemma5Event hs hn hr Astar hAstar selA φ γ)

lemma measureReal_inter_three_ge {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E0 E1 E2 : Set Ω}
    (hE0 : MeasurableSet E0) (hE1 : MeasurableSet E1) (hE2 : MeasurableSet E2)
    {ε0 ε1 ε2 : ℝ} (h0 : 1 - ε0 ≤ μ.real E0) (h1 : 1 - ε1 ≤ μ.real E1)
    (h2 : 1 - ε2 ≤ μ.real E2) :
    1 - ε0 - ε1 - ε2 ≤ μ.real (E0 ∩ E1 ∩ E2) := by
  have hI : MeasurableSet (E0 ∩ E1 ∩ E2) := (hE0.inter hE1).inter hE2
  have hc0 : μ.real E0ᶜ ≤ ε0 := measureReal_compl_le_of_ge hE0 h0
  have hc1 : μ.real E1ᶜ ≤ ε1 := measureReal_compl_le_of_ge hE1 h1
  have hc2 : μ.real E2ᶜ ≤ ε2 := measureReal_compl_le_of_ge hE2 h2
  have hcomp : (E0 ∩ E1 ∩ E2)ᶜ = E0ᶜ ∪ E1ᶜ ∪ E2ᶜ := by
    ext x
    simp [Set.compl_inter]
  have hunion : μ.real (E0ᶜ ∪ E1ᶜ ∪ E2ᶜ) ≤
      (μ.real E0ᶜ + μ.real E1ᶜ) + μ.real E2ᶜ := by
    calc
      μ.real (E0ᶜ ∪ E1ᶜ ∪ E2ᶜ) ≤ μ.real (E0ᶜ ∪ E1ᶜ) + μ.real E2ᶜ :=
        measureReal_union_le _ _
      _ ≤ (μ.real E0ᶜ + μ.real E1ᶜ) + μ.real E2ᶜ :=
        add_le_add (measureReal_union_le _ _) (le_refl _)
  have hcompl_le : μ.real (E0 ∩ E1 ∩ E2)ᶜ ≤ ε0 + ε1 + ε2 := by
    calc
      μ.real (E0 ∩ E1 ∩ E2)ᶜ = μ.real (E0ᶜ ∪ E1ᶜ ∪ E2ᶜ) := by rw [hcomp]
      _ ≤ (μ.real E0ᶜ + μ.real E1ᶜ) + μ.real E2ᶜ := hunion
      _ ≤ (ε0 + ε1) + ε2 := by linarith
      _ = ε0 + ε1 + ε2 := by ring
  have hcompl_eq : μ.real (E0 ∩ E1 ∩ E2) = 1 - μ.real (E0 ∩ E1 ∩ E2)ᶜ := by
    rw [measureReal_compl hI, MeasureTheory.probReal_univ]
    ring
  linarith

lemma theoremEvent_prob {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r) (hn : 0 < n)
    {μ : Measure (HermitianMatrix n)} [IsProbabilityMeasure μ]
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs) (γ δ0 δ1 : ℝ) (φ : ℝ → ℝ)
    (A : Assumptions n r s hs hr hn μ Astar hAstar selA γ δ0 δ1 φ) :
    1 - δ0 - 2 * δ1 ≤ μ.real (theoremEvent hs hn hr Astar hAstar selA γ φ) := by
  let E0 : Set (HermitianMatrix n) :=
    {ω | ‖ω.1 - Astar‖ ≤ γ * Δstar Astar hAstar s hs hr}
  let E4 := lemma4Event hn hr Astar hAstar hs φ
  let E1 := lemma5Event hs hn hr Astar hAstar selA φ γ
  have hE0 : MeasurableSet E0 := by
    apply measurableSet_le
    · have hcont : Continuous (fun ω : HermitianMatrix n => ω.1 - Astar) :=
        continuous_subtype_val.sub continuous_const
      exact (continuous_norm.comp hcont).measurable
    · exact measurable_const
  have hE4 : MeasurableSet E4 := measurableSet_lemma4Event hn hr Astar hAstar hs φ
  have hE1 : MeasurableSet E1 :=
    measurableSet_lemma5Event hs hn hr Astar hAstar selA φ γ
  have h0 : 1 - δ0 ≤ μ.real E0 := A.A3_prob
  have h4 : 1 - δ1 ≤ μ.real E4 :=
    lemma4_prob hs hr hn Astar hAstar selA γ δ0 δ1 φ A
  have h1 : 1 - δ1 ≤ μ.real E1 :=
    lemma5_prob hs hr hn Astar hAstar selA γ δ0 δ1 φ A
  have h3 := measureReal_inter_three_ge hE0 hE4 hE1 h0 h4 h1
  have hset : E0 ∩ E4 ∩ E1 = theoremEvent hs hn hr Astar hAstar selA γ φ := by
    ext ω
    simp [E0, E4, E1, theoremEvent]
  rw [hset] at h3
  linarith

lemma opNorm_Λstar_eq_kappa_mul_Δstar {n r s : ℕ} (hr : 0 < r)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (hs : s + r ≤ n) (hΔ : 0 < Δstar Astar hAstar s hs hr) :
    ‖Λstar Astar hAstar s hs‖ = kappa Astar hAstar s hs hr * Δstar Astar hAstar s hs hr := by
  rw [opNorm_Λstar_eq_maxCenter]
  exact maxCenter_eq_kappa_mul_Δstar Astar hAstar s hs hr hΔ

lemma sign_coeff_le_gamma {γ : ℝ} (hγ_nonneg : 0 ≤ γ) (hγ_le : γ ≤ 1 / 32) :
    γ ^ 2 / ((1 - 2 * γ) * (1 - γ) ^ 2) ≤ γ := by
  have hden_pos : 0 < (1 - 2 * γ) * (1 - γ) ^ 2 := by
    have h1 : 0 < 1 - 2 * γ := by linarith
    have h2 : 0 < 1 - γ := by linarith
    exact mul_pos h1 (sq_pos_of_pos h2)
  have hden_ge : (1 / 8 : ℝ) ≤ (1 - 2 * γ) * (1 - γ) ^ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ 1 - 2 * γ := by linarith
    have h2 : (1 / 2 : ℝ) ≤ 1 - γ := by linarith
    have h2sq : (1 / 4 : ℝ) ≤ (1 - γ) ^ 2 := by nlinarith
    have hprod : (1 / 2) * (1 / 4) ≤ (1 - 2 * γ) * (1 - γ) ^ 2 :=
      mul_le_mul h1 h2sq (by norm_num) (by linarith)
    norm_num at hprod
    exact hprod
  rw [div_le_iff₀ hden_pos]
  have hmul := mul_le_mul_of_nonneg_left hden_ge hγ_nonneg
  nlinarith [hmul, hγ_le]

lemma sign_coeff_le_one {γ : ℝ} (hγ_nonneg : 0 ≤ γ) (hγ_le : γ ≤ 1 / 32) :
    γ ^ 2 / ((1 - 2 * γ) * (1 - γ) ^ 2) ≤ 1 :=
  (sign_coeff_le_gamma hγ_nonneg hγ_le).trans (by linarith)

lemma norm2Inf_AUsLambdaInv_sub_Us_le {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r)
    (hn : 0 < n) (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    {φ : ℝ → ℝ} (hφ1_nonneg : 0 ≤ φ 1)
    (hΔ : 0 < Δstar Astar hAstar s hs hr) {ω : HermitianMatrix n}
    (hE4 : ω ∈ lemma4Event hn hr Astar hAstar hs φ) :
    norm2Inf hn (ω.1 * Ustar Astar hAstar s hs * (Λstar Astar hAstar s hs)⁻¹ -
        Ustar Astar hAstar s hs) ≤
      φ 1 * norm2Inf hn (Ustar Astar hAstar s hs) := by
  let Us := Ustar Astar hAstar s hs
  let Λ := Λstar Astar hAstar s hs
  let Y := norm2Inf hn Us
  have hY_nonneg : 0 ≤ Y := norm2Inf_nonneg hn Us
  have hΛunit : IsUnit Λ := by
    change IsUnit (Λstar Astar hAstar s hs)
    rw [Λstar_eq_diagonal]
    exact isUnit_diagonal_of_ne_zero (lambdaStar_ne_zero Astar hAstar s hs hr hΔ)
  have hΛΛinv : Λ * Λ⁻¹ = 1 := by
    change Λstar Astar hAstar s hs * (Λstar Astar hAstar s hs)⁻¹ = 1
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hΛunit)
  have hAstUinv : Astar * Us * Λ⁻¹ = Us := by
    calc
      Astar * Us * Λ⁻¹ = (Us * Λ) * Λ⁻¹ := by
        rw [show Astar * Us = Us * Λ from Astar_mul_Ustar Astar hAstar s hs]
      _ = Us * (Λ * Λ⁻¹) := by rw [Matrix.mul_assoc]
      _ = Us := by rw [hΛΛinv]; simp
  have hsub : ω.1 * Us * Λ⁻¹ - Us = (ω.1 - Astar) * Us * Λ⁻¹ := by
    rw [Matrix.sub_mul, Matrix.sub_mul, hAstUinv]
  have hB18 := lemma4_B18 hn hr Astar hAstar hs φ hE4
  have hinv_le : ‖Λ⁻¹‖ ≤ (Δstar Astar hAstar s hs hr)⁻¹ :=
    opNorm_Λstar_inv_le Astar hAstar s hs hr hΔ
  have hrhs_nonneg : 0 ≤ Δstar Astar hAstar s hs hr * φ 1 * Y :=
    mul_nonneg (mul_nonneg hΔ.le hφ1_nonneg) hY_nonneg
  calc
    norm2Inf hn (ω.1 * Us * Λ⁻¹ - Us) = norm2Inf hn ((ω.1 - Astar) * Us * Λ⁻¹) := by rw [hsub]
    _ ≤ norm2Inf hn ((ω.1 - Astar) * Us) * ‖Λ⁻¹‖ := norm2Inf_mul_le hn _ _
    _ ≤ (Δstar Astar hAstar s hs hr * φ 1 * Y) * (Δstar Astar hAstar s hs hr)⁻¹ :=
      mul_le_mul hB18 hinv_le (norm_nonneg _) hrhs_nonneg
    _ = φ 1 * Y := by field_simp [hΔ.ne']

lemma theoremEvent_B25 {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r) (hn : 0 < n)
    {μ : Measure (HermitianMatrix n)} [IsProbabilityMeasure μ]
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs) (γ δ0 δ1 : ℝ) (φ : ℝ → ℝ)
    (A : Assumptions n r s hs hr hn μ Astar hAstar selA γ δ0 δ1 φ)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 32)
    {ω : HermitianMatrix n}
    (hω : ω ∈ theoremEvent hs hn hr Astar hAstar selA γ φ) :
    norm2Inf hn (selA.toFun ω.1 * Hmat (selA.toFun ω.1) (Ustar Astar hAstar s hs)) ≤
      56 * (kappa Astar hAstar s hs hr + φ 1) *
          norm2Inf hn (Ustar Astar hAstar s hs) +
        56 * γ * norm2Inf hn Astar / Δstar Astar hAstar s hs hr := by
  let U := selA.toFun ω.1
  let Us := Ustar Astar hAstar s hs
  let H := Hmat U Us
  let UH := U * H
  let Δ := Δstar Astar hAstar s hs hr
  let K := kappa Astar hAstar s hs hr
  let X := norm2Inf hn UH
  let Y := norm2Inf hn Us
  let Z := norm2Inf hn Astar
  let R := γ * Z / Δ
  let S := (K + φ 1) * Y
  have hω' := hω
  simp only [theoremEvent, Set.mem_inter_iff, Set.mem_setOf_eq] at hω'
  obtain ⟨⟨hE0, hE4⟩, hE1⟩ := hω'
  have hγ_nonneg : 0 ≤ γ := le_of_lt hγ_pos
  have hγ0 : γ ≠ 0 := ne_of_gt hγ_pos
  have hγ_le_one : γ ≤ 1 := by linarith
  have hΔne : Δ ≠ 0 := by simpa [Δ] using A.hΔ.ne'
  have hΔpos : 0 < Δ := by simpa [Δ] using A.hΔ
  have hK_ge_one : 1 ≤ K := by
    simpa [K] using kappa_ge_one Astar hAstar s hs hr A.hΔ
  have hK_nonneg : 0 ≤ K := le_trans zero_le_one hK_ge_one
  have hX_nonneg : 0 ≤ X := norm2Inf_nonneg hn UH
  have hY_nonneg : 0 ≤ Y := norm2Inf_nonneg hn Us
  have hZ_nonneg : 0 ≤ Z := norm2Inf_nonneg hn Astar
  have hφγ_nonneg : 0 ≤ φ γ := by
    have h := A.φ_mono (x := 0) (y := γ) (le_refl 0) hγ_nonneg
    simpa [A.φ_zero] using h
  have hφ1_nonneg : 0 ≤ φ 1 := by
    have h := A.φ_mono (x := 0) (y := 1) (le_refl 0) (by norm_num)
    simpa [A.φ_zero] using h
  have hS_nonneg : 0 ≤ S :=
    mul_nonneg (add_nonneg hK_nonneg hφ1_nonneg) hY_nonneg
  have hR_nonneg : 0 ≤ R := div_nonneg (mul_nonneg hγ_nonneg hZ_nonneg) hΔpos.le
  have hφγ_le_φ1 : φ γ ≤ φ 1 := A.φ_mono hγ_nonneg hγ_le_one
  have hκγγ : 32 * K * γ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (le_max_left γ (φ γ))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) hK_nonneg)
    simpa [K] using h.trans A.A3_coeff
  have hκφγ : 32 * K * (φ γ) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (le_max_right γ (φ γ))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) hK_nonneg)
    simpa [K] using h.trans A.A3_coeff
  have h16 : 16 * K * (φ γ) ≤ 1 / 2 := by nlinarith
  have hsqrt : Real.sqrt ‖Hmat U Us - matrixSign (Hmat U Us)‖ ≤ γ / (1 - γ) := by
    simpa [U, Us] using
      lemma2_sqrt_sign_bound_of_le hs hr ω.1 Astar ω.2 hAstar selA hγ_nonneg
        (by linarith) A.hΔ hE0
  have hW_bound : norm2Inf hn (ω.1 * Us) ≤ Δ * S := by
    have hB19 := lemma4_B19 hn hr Astar hAstar hs φ hE4
    have hΛnorm : ‖Λstar Astar hAstar s hs‖ = K * Δ := by
      have := opNorm_Λstar_eq_kappa_mul_Δstar hr Astar hAstar hs A.hΔ
      simpa [K, Δ] using this
    rw [hΛnorm] at hB19
    calc
      norm2Inf hn (ω.1 * Us) ≤ (K * Δ + Δ * φ 1) * Y := by simpa [Y] using hB19
      _ = Δ * S := by dsimp [S]; ring
  have hrow_bound : ∀ m : Fin n,
      rowNorm UH m ≤ 4 * S + 24 * R + 16 * K * (φ γ) * X + 24 * (φ γ) * Y := by
    intro m
    have hB27raw := lemma3_row_le_four hs hr hn ω.1 Astar ω.2 hAstar selA
      hγ_nonneg hγ_le hκγγ A.hΔ A.A1 hE0 hsqrt m
    have hB27 : rowNorm UH m ≤
        (4 / Δ) * (rowNorm (ω.1 * Us) m + rowNorm (ω.1 * Vof hs Astar hAstar selA m ω) m) := by
      simpa [U, Us, H, UH, Δ, Vof, Vmat] using hB27raw
    have hB21 := lemma5_B21_row hs hr hn Astar hAstar selA hγ_nonneg hγ_pos hγ_le
      A.hΔ A.A1 hφγ_nonneg ω hE0 m
      (mem_lemma5RowEvent_of_mem_lemma5Event hs hn hr Astar hAstar selA hγ0 hE1 m)
    have hB21' : rowNorm (ω.1 * Vof hs Astar hAstar selA m ω) m ≤
        6 * γ * Z + Δ * φ γ * (4 * K * X + 6 * Y) := by
      simpa [U, Us, H, UH, Δ, K, X, Y, Z] using hB21
    calc
      rowNorm UH m ≤
          (4 / Δ) * (rowNorm (ω.1 * Us) m +
            rowNorm (ω.1 * Vof hs Astar hAstar selA m ω) m) := hB27
      _ ≤ (4 / Δ) * (norm2Inf hn (ω.1 * Us) +
            (6 * γ * Z + Δ * φ γ * (4 * K * X + 6 * Y))) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add (le_norm2Inf hn (ω.1 * Us) m) hB21')
          (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hΔpos.le)
      _ ≤ (4 / Δ) * (Δ * S + (6 * γ * Z + Δ * φ γ * (4 * K * X + 6 * Y))) := by
        gcongr
      _ = 4 * S + 24 * R + 16 * K * (φ γ) * X + 24 * (φ γ) * Y := by
        dsimp [R]
        field_simp [hΔne]
        ring
  have hX_le : X ≤ 4 * S + 24 * R + 16 * K * (φ γ) * X + 24 * (φ γ) * Y := by
    have := (norm2Inf_le_iff hn UH).mpr hrow_bound
    simpa [X, UH] using this
  have hcoef_half : (1 / 2 : ℝ) ≤ 1 - 16 * K * (φ γ) := by linarith
  have hhalf : (1 / 2) * X ≤ 4 * S + 24 * R + 24 * (φ γ) * Y := by
    calc
      (1 / 2) * X ≤ (1 - 16 * K * (φ γ)) * X :=
        mul_le_mul_of_nonneg_right hcoef_half hX_nonneg
      _ = X - 16 * K * (φ γ) * X := by ring
      _ ≤ 4 * S + 24 * R + 24 * (φ γ) * Y := by linarith
  have hX_le2 : X ≤ 8 * S + 48 * R + 48 * (φ γ) * Y := by linarith
  have hφY : 48 * (φ γ) * Y ≤ 48 * (φ 1) * Y := by
    have h := mul_le_mul_of_nonneg_right hφγ_le_φ1 hY_nonneg
    have h' := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 48)
    simpa [mul_assoc] using h'
  have hS_expand : 8 * S + 48 * (φ 1) * Y ≤ 56 * S := by
    have hKY : 0 ≤ K * Y := mul_nonneg hK_nonneg hY_nonneg
    dsimp [S]
    nlinarith [hKY]
  have hR_scale : 48 * R ≤ 56 * R := by nlinarith [hR_nonneg]
  calc
    X ≤ 8 * S + 48 * R + 48 * (φ γ) * Y := hX_le2
    _ ≤ 8 * S + 48 * (φ 1) * Y + 48 * R := by linarith
    _ ≤ 56 * S + 48 * R := by linarith
    _ ≤ 56 * S + 56 * R := by linarith
    _ = 56 * (K + φ 1) * Y + 56 * γ * Z / Δ := by
      dsimp [S, R]
      ring

lemma theoremEvent_B26 {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r) (hn : 0 < n)
    {μ : Measure (HermitianMatrix n)} [IsProbabilityMeasure μ]
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs) (γ δ0 δ1 : ℝ) (φ : ℝ → ℝ)
    (A : Assumptions n r s hs hr hn μ Astar hAstar selA γ δ0 δ1 φ)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 32)
    {ω : HermitianMatrix n}
    (hω : ω ∈ theoremEvent hs hn hr Astar hAstar selA γ φ)
    (hX_bound : norm2Inf hn (selA.toFun ω.1 * Hmat (selA.toFun ω.1) (Ustar Astar hAstar s hs)) ≤
      56 * (kappa Astar hAstar s hs hr + φ 1) *
          norm2Inf hn (Ustar Astar hAstar s hs) +
        56 * γ * norm2Inf hn Astar / Δstar Astar hAstar s hs hr) :
    norm2Inf hn (selA.toFun ω.1 * Hmat (selA.toFun ω.1) (Ustar Astar hAstar s hs) -
        ω.1 * Ustar Astar hAstar s hs * (Λstar Astar hAstar s hs)⁻¹) ≤
      2000 * (kappa Astar hAstar s hs hr *
          (kappa Astar hAstar s hs hr + φ 1) * (γ + φ γ) *
            norm2Inf hn (Ustar Astar hAstar s hs) +
        γ * norm2Inf hn Astar / Δstar Astar hAstar s hs hr) := by
  let U := selA.toFun ω.1
  let Us := Ustar Astar hAstar s hs
  let H := Hmat U Us
  let UH := U * H
  let Δ := Δstar Astar hAstar s hs hr
  let K := kappa Astar hAstar s hs hr
  let X := norm2Inf hn UH
  let Y := norm2Inf hn Us
  let Z := norm2Inf hn Astar
  let R := γ * Z / Δ
  let S := (K + φ 1) * Y
  let T := K * (K + φ 1) * (γ + φ γ) * Y
  have hω' := hω
  simp only [theoremEvent, Set.mem_inter_iff, Set.mem_setOf_eq] at hω'
  obtain ⟨⟨hE0, hE4⟩, hE1⟩ := hω'
  have hγ_nonneg : 0 ≤ γ := le_of_lt hγ_pos
  have hγ0 : γ ≠ 0 := ne_of_gt hγ_pos
  have hγ_le_one : γ ≤ 1 := by linarith
  have hΔne : Δ ≠ 0 := by simpa [Δ] using A.hΔ.ne'
  have hΔpos : 0 < Δ := by simpa [Δ] using A.hΔ
  have hK_ge_one : 1 ≤ K := by
    simpa [K] using kappa_ge_one Astar hAstar s hs hr A.hΔ
  have hK_nonneg : 0 ≤ K := le_trans zero_le_one hK_ge_one
  have hX_nonneg : 0 ≤ X := norm2Inf_nonneg hn UH
  have hY_nonneg : 0 ≤ Y := norm2Inf_nonneg hn Us
  have hZ_nonneg : 0 ≤ Z := norm2Inf_nonneg hn Astar
  have hφγ_nonneg : 0 ≤ φ γ := by
    have h := A.φ_mono (x := 0) (y := γ) (le_refl 0) hγ_nonneg
    simpa [A.φ_zero] using h
  have hφ1_nonneg : 0 ≤ φ 1 := by
    have h := A.φ_mono (x := 0) (y := 1) (le_refl 0) (by norm_num)
    simpa [A.φ_zero] using h
  have hS_nonneg : 0 ≤ S := mul_nonneg (add_nonneg hK_nonneg hφ1_nonneg) hY_nonneg
  have hR_nonneg : 0 ≤ R := div_nonneg (mul_nonneg hγ_nonneg hZ_nonneg) hΔpos.le
  have hT_nonneg : 0 ≤ T := by
    dsimp [T]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg hK_nonneg (add_nonneg hK_nonneg hφ1_nonneg))
        (add_nonneg hγ_nonneg hφγ_nonneg)) hY_nonneg
  have hKγ_le_one : K * γ ≤ 1 := by
    have hmax := mul_le_mul_of_nonneg_left (le_max_left γ (φ γ)) hK_nonneg
    have hA3 := A.A3_coeff
    dsimp [K] at hmax ⊢
    nlinarith [hmax, hA3]
  have hKφ_le_one : K * (φ γ) ≤ 1 := by
    have hmax := mul_le_mul_of_nonneg_left (le_max_right γ (φ γ)) hK_nonneg
    have hA3 := A.A3_coeff
    dsimp [K] at hmax ⊢
    nlinarith [hmax, hA3]
  have hsqrt : Real.sqrt ‖Hmat U Us - matrixSign (Hmat U Us)‖ ≤ γ / (1 - γ) := by
    simpa [U, Us] using
      lemma2_sqrt_sign_bound_of_le hs hr ω.1 Astar ω.2 hAstar selA hγ_nonneg
        (by linarith) A.hΔ hE0
  have hW_bound : norm2Inf hn (ω.1 * Us) ≤ Δ * S := by
    have hB19 := lemma4_B19 hn hr Astar hAstar hs φ hE4
    have hΛnorm : ‖Λstar Astar hAstar s hs‖ = K * Δ := by
      have := opNorm_Λstar_eq_kappa_mul_Δstar hr Astar hAstar hs A.hΔ
      simpa [K, Δ] using this
    rw [hΛnorm] at hB19
    calc
      norm2Inf hn (ω.1 * Us) ≤ (K * Δ + Δ * φ 1) * Y := by simpa [Y] using hB19
      _ = Δ * S := by dsimp [S]; ring
  have hX_bound' : X ≤ 56 * S + 56 * R := by
    have h0 : X ≤ 56 * (K + φ 1) * Y + 56 * γ * Z / Δ := by
      exact hX_bound
    have heq : 56 * (K + φ 1) * Y + 56 * γ * Z / Δ = 56 * S + 56 * R := by
      dsimp [S, R]
      ring
    rw [heq] at h0
    exact h0
  have hAnorm : norm2Inf hn ω.1 ≤ 2 * γ * Δ := by
    simpa [Δ] using norm2Inf_A_le_two_gamma hs hr hn ω.1 Astar hAstar hγ_nonneg A.A1 hE0
  have hrowD : ∀ m : Fin n,
      rowNorm (UH - ω.1 * Us * (Λstar Astar hAstar s hs)⁻¹) m ≤
        6 * γ * S + 12 * K * γ * X + 12 * R + 8 * K * (φ γ) * X + 12 * (φ γ) * Y := by
    intro m
    let Um := selA.toFun (leaveOneOut ω.1 m)
    let Hm := Hmat Um Us
    have hB28 := lemma3_B28_row hs hr hn ω.1 Astar ω.2 hAstar selA
      hγ_nonneg hγ_le A.hΔ hE0 m
    have hB28' : rowNorm (UH - ω.1 * Us * (Λstar Astar hAstar s hs)⁻¹) m ≤
        (6 * γ / Δ) * rowNorm (ω.1 * Us) m +
          (2 / Δ) * rowNorm (ω.1 * (UH - Us)) m := by
      simpa [U, H, UH, Us, Δ] using hB28
    have hsplitU : UH - Us = (UH - Um * Hm) + (Um * Hm - Us) := by
      dsimp [UH]
      abel
    have hsplitA : ω.1 * (UH - Us) =
        ω.1 * (UH - Um * Hm) + ω.1 * (Um * Hm - Us) := by
      rw [hsplitU, Matrix.mul_add]
    have hrow_split : rowNorm (ω.1 * (UH - Us)) m ≤
        rowNorm (ω.1 * (UH - Um * Hm)) m + rowNorm (ω.1 * (Um * Hm - Us)) m := by
      rw [hsplitA]
      exact rowNorm_add_le _ _ m
    have hB31 := lemma3_row_leaveOneOut_diff_le hs hr hn ω.1 Astar ω.2 hAstar selA
      hγ_nonneg hγ_le A.hΔ A.A1 hE0 hsqrt m
    have hc_raw : rowNorm (ω.1 * (UH - Um * Hm)) m ≤
        3 * K * norm2Inf hn ω.1 * rowNorm UH m := by
      simpa [U, H, UH, Um, Hm, K] using hB31
    have hrowUH : rowNorm UH m ≤ X := le_norm2Inf hn UH m
    have hc_bound : rowNorm (ω.1 * (UH - Um * Hm)) m ≤ 6 * K * γ * Δ * X := by
      have hK3_nonneg : 0 ≤ 3 * K := mul_nonneg (by norm_num) hK_nonneg
      have hprod : norm2Inf hn ω.1 * rowNorm UH m ≤ (2 * γ * Δ) * X :=
        mul_le_mul hAnorm hrowUH (rowNorm_nonneg _ _)
          (mul_nonneg (mul_nonneg (by norm_num) hγ_nonneg) hΔpos.le)
      calc
        rowNorm (ω.1 * (UH - Um * Hm)) m ≤
            3 * K * norm2Inf hn ω.1 * rowNorm UH m := hc_raw
        _ ≤ 3 * K * ((2 * γ * Δ) * X) :=
          by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hprod hK3_nonneg
        _ = 6 * K * γ * Δ * X := by ring
    have hB21 := lemma5_B21_row hs hr hn Astar hAstar selA hγ_nonneg hγ_pos hγ_le
      A.hΔ A.A1 hφγ_nonneg ω hE0 m
      (mem_lemma5RowEvent_of_mem_lemma5Event hs hn hr Astar hAstar selA hγ0 hE1 m)
    have hB21' : rowNorm (ω.1 * (Um * Hm - Us)) m ≤
        6 * γ * Z + Δ * φ γ * (4 * K * X + 6 * Y) := by
      have hVeq : Um * Hm - Us = Vof hs Astar hAstar selA m ω := by
        simp [Vof, Vmat, Um, Hm, Us]
      rw [hVeq]
      simpa [U, Us, H, UH, Δ, K, X, Y, Z] using hB21
    have hterm1 : (6 * γ / Δ) * rowNorm (ω.1 * Us) m ≤ 6 * γ * S := by
      have hcoef_nonneg : 0 ≤ 6 * γ / Δ :=
        div_nonneg (mul_nonneg (by norm_num) hγ_nonneg) hΔpos.le
      calc
        (6 * γ / Δ) * rowNorm (ω.1 * Us) m ≤
            (6 * γ / Δ) * norm2Inf hn (ω.1 * Us) :=
          mul_le_mul_of_nonneg_left (le_norm2Inf hn (ω.1 * Us) m) hcoef_nonneg
        _ ≤ (6 * γ / Δ) * (Δ * S) :=
          mul_le_mul_of_nonneg_left hW_bound hcoef_nonneg
        _ = 6 * γ * S := by field_simp [hΔne]
    have hterm2 : (2 / Δ) * rowNorm (ω.1 * (UH - Um * Hm)) m ≤ 12 * K * γ * X := by
      have hcoef_nonneg : 0 ≤ 2 / Δ :=
        div_nonneg (by norm_num) hΔpos.le
      calc
        (2 / Δ) * rowNorm (ω.1 * (UH - Um * Hm)) m ≤
            (2 / Δ) * (6 * K * γ * Δ * X) :=
          mul_le_mul_of_nonneg_left hc_bound hcoef_nonneg
        _ = 12 * K * γ * X := by field_simp [hΔne]; ring
    have hterm3 : (2 / Δ) * rowNorm (ω.1 * (Um * Hm - Us)) m ≤
        12 * R + 8 * K * (φ γ) * X + 12 * (φ γ) * Y := by
      have hcoef_nonneg : 0 ≤ 2 / Δ :=
        div_nonneg (by norm_num) hΔpos.le
      calc
        (2 / Δ) * rowNorm (ω.1 * (Um * Hm - Us)) m ≤
            (2 / Δ) * (6 * γ * Z + Δ * φ γ * (4 * K * X + 6 * Y)) :=
          mul_le_mul_of_nonneg_left hB21' hcoef_nonneg
        _ = 12 * R + 8 * K * (φ γ) * X + 12 * (φ γ) * Y := by
          dsimp [R]
          field_simp [hΔne]
          ring
    have hsum_rows : rowNorm (ω.1 * (UH - Us)) m ≤
        rowNorm (ω.1 * (UH - Um * Hm)) m + rowNorm (ω.1 * (Um * Hm - Us)) m := hrow_split
    have h2split : (2 / Δ) * rowNorm (ω.1 * (UH - Us)) m ≤
        (2 / Δ) * rowNorm (ω.1 * (UH - Um * Hm)) m +
          (2 / Δ) * rowNorm (ω.1 * (Um * Hm - Us)) m := by
      have h := mul_le_mul_of_nonneg_left hsum_rows
        (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hΔpos.le)
      simpa [mul_add] using h
    calc
      rowNorm (UH - ω.1 * Us * (Λstar Astar hAstar s hs)⁻¹) m ≤
          (6 * γ / Δ) * rowNorm (ω.1 * Us) m +
            (2 / Δ) * rowNorm (ω.1 * (UH - Us)) m := hB28'
      _ ≤ (6 * γ / Δ) * rowNorm (ω.1 * Us) m +
            ((2 / Δ) * rowNorm (ω.1 * (UH - Um * Hm)) m +
              (2 / Δ) * rowNorm (ω.1 * (Um * Hm - Us)) m) := by
        exact add_le_add (le_refl _) h2split
      _ ≤ 6 * γ * S + (12 * K * γ * X +
            (12 * R + 8 * K * (φ γ) * X + 12 * (φ γ) * Y)) :=
        add_le_add hterm1 (add_le_add hterm2 hterm3)
      _ = 6 * γ * S + 12 * K * γ * X + 12 * R +
            8 * K * (φ γ) * X + 12 * (φ γ) * Y := by ring
  have hD_raw : norm2Inf hn (UH - ω.1 * Us * (Λstar Astar hAstar s hs)⁻¹) ≤
      6 * γ * S + 12 * K * γ * X + 12 * R + 8 * K * (φ γ) * X + 12 * (φ γ) * Y := by
    have := (norm2Inf_le_iff hn (UH - ω.1 * Us * (Λstar Astar hAstar s hs)⁻¹)).mpr hrowD
    simpa using this
  have h12X : 12 * K * γ * X ≤ 12 * K * γ * (56 * S + 56 * R) :=
    mul_le_mul_of_nonneg_left hX_bound'
      (mul_nonneg (mul_nonneg (by norm_num) hK_nonneg) hγ_nonneg)
  have h8X : 8 * K * (φ γ) * X ≤ 8 * K * (φ γ) * (56 * S + 56 * R) :=
    mul_le_mul_of_nonneg_left hX_bound'
      (mul_nonneg (mul_nonneg (by norm_num) hK_nonneg) hφγ_nonneg)
  have hD2 : norm2Inf hn (UH - ω.1 * Us * (Λstar Astar hAstar s hs)⁻¹) ≤
      6 * γ * S + 12 * K * γ * (56 * S + 56 * R) + 12 * R +
        8 * K * (φ γ) * (56 * S + 56 * R) + 12 * (φ γ) * Y := by linarith
  have hK1 : 1 ≤ K + φ 1 := by linarith
  have hY_le_S : Y ≤ S := by
    have h := mul_le_mul_of_nonneg_right hK1 hY_nonneg
    simpa [S, one_mul] using h
  have hφY : 12 * (φ γ) * Y ≤ 12 * (φ γ) * S :=
    mul_le_mul_of_nonneg_left hY_le_S (mul_nonneg (by norm_num) hφγ_nonneg)
  have hD3 : norm2Inf hn (UH - ω.1 * Us * (Λstar Astar hAstar s hs)⁻¹) ≤
      6 * γ * S + 12 * K * γ * (56 * S + 56 * R) + 12 * R +
        8 * K * (φ γ) * (56 * S + 56 * R) + 12 * (φ γ) * S := by linarith
  have hD_expanded : norm2Inf hn (UH - ω.1 * Us * (Λstar Astar hAstar s hs)⁻¹) ≤
      (6 * γ * S + 672 * K * γ * S + 448 * K * (φ γ) * S + 12 * (φ γ) * S) +
        (12 * R + 672 * K * γ * R + 448 * K * (φ γ) * R) := by
    have heq : 6 * γ * S + 12 * K * γ * (56 * S + 56 * R) + 12 * R +
        8 * K * (φ γ) * (56 * S + 56 * R) + 12 * (φ γ) * S =
        (6 * γ * S + 672 * K * γ * S + 448 * K * (φ γ) * S + 12 * (φ γ) * S) +
          (12 * R + 672 * K * γ * R + 448 * K * (φ γ) * R) := by ring
    linarith
  have hγS_le : γ * S ≤ K * γ * S := by
    have h := mul_le_mul_of_nonneg_right hK_ge_one hγ_nonneg
    have h' : 1 * γ ≤ K * γ := by simpa using h
    have h'' := mul_le_mul_of_nonneg_right h' hS_nonneg
    simpa using h''
  have hφS_le : (φ γ) * S ≤ K * (φ γ) * S := by
    have h := mul_le_mul_of_nonneg_right hK_ge_one hφγ_nonneg
    have h' : 1 * (φ γ) ≤ K * (φ γ) := by simpa using h
    have h'' := mul_le_mul_of_nonneg_right h' hS_nonneg
    simpa using h''
  have hS_part : 6 * γ * S + 672 * K * γ * S + 448 * K * (φ γ) * S +
      12 * (φ γ) * S ≤ 678 * T := by
    have h6 := mul_le_mul_of_nonneg_left hγS_le (by norm_num : (0 : ℝ) ≤ 6)
    have h12 := mul_le_mul_of_nonneg_left hφS_le (by norm_num : (0 : ℝ) ≤ 12)
    have hT_eq : T = K * γ * S + K * (φ γ) * S := by
      dsimp [T, S]
      ring
    rw [hT_eq]
    have hprod_nonneg : 0 ≤ K * (φ γ) * S :=
      mul_nonneg (mul_nonneg hK_nonneg hφγ_nonneg) hS_nonneg
    linarith [h6, h12, hprod_nonneg]
  have hKγR : K * γ * R ≤ R := by
    have h := mul_le_mul_of_nonneg_right hKγ_le_one hR_nonneg
    simpa using h
  have hKφR : K * (φ γ) * R ≤ R := by
    have h := mul_le_mul_of_nonneg_right hKφ_le_one hR_nonneg
    simpa using h
  have hR_part : 12 * R + 672 * K * γ * R + 448 * K * (φ γ) * R ≤ 1132 * R := by
    have h1 : 672 * K * γ * R ≤ 672 * R := by
      have h := mul_le_mul_of_nonneg_left hKγR (by norm_num : (0 : ℝ) ≤ 672)
      simpa [mul_assoc] using h
    have h2 : 448 * K * (φ γ) * R ≤ 448 * R := by
      have h := mul_le_mul_of_nonneg_left hKφR (by norm_num : (0 : ℝ) ≤ 448)
      simpa [mul_assoc] using h
    linarith
  have hD5 : norm2Inf hn (UH - ω.1 * Us * (Λstar Astar hAstar s hs)⁻¹) ≤
      678 * T + 1132 * R := by linarith
  have hfinal : 678 * T + 1132 * R ≤ 2000 * (T + R) := by linarith [hT_nonneg, hR_nonneg]
  calc
    norm2Inf hn (UH - ω.1 * Us * (Λstar Astar hAstar s hs)⁻¹) ≤ 678 * T + 1132 * R := hD5
    _ ≤ 2000 * (T + R) := hfinal
    _ = 2000 * (K * (K + φ 1) * (γ + φ γ) * Y + γ * Z / Δ) := by
      dsimp [T, R]


/-- Theorem 2.1 of Abbe--Fan--Wang--Zhong: entrywise perturbation of a general eigenspace.
The three displayed inequalities of the paper are formalized with explicit absolute constants
`112` and `3000`; the third inequality is reproduced without any hidden constant. -/
theorem theorem_2_1 {n r s : ℕ} (hs : s + r ≤ n) (hr : 0 < r) (hn : 0 < n)
    {μ : Measure (HermitianMatrix n)} [IsProbabilityMeasure μ]
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (selA : EigenSelector n r s hs) (γ δ0 δ1 : ℝ) (φ : ℝ → ℝ)
    (A : Assumptions n r s hs hr hn μ Astar hAstar selA γ δ0 δ1 φ) :
    1 - δ0 - 2 * δ1 ≤
      μ.real {ω : HermitianMatrix n |
        (norm2Inf hn (selA.toFun ω.1) ≤
            112 * (kappa Astar hAstar s hs hr + φ 1) *
                norm2Inf hn (Ustar Astar hAstar s hs) +
              112 * γ * norm2Inf hn Astar / Δstar Astar hAstar s hs hr) ∧
        (norm2Inf hn (selA.toFun ω.1 *
                matrixSign (Hmat (selA.toFun ω.1) (Ustar Astar hAstar s hs)) -
              ω.1 * Ustar Astar hAstar s hs * (Λstar Astar hAstar s hs)⁻¹) ≤
            3000 * (kappa Astar hAstar s hs hr *
                (kappa Astar hAstar s hs hr + φ 1) * (γ + φ γ) *
                  norm2Inf hn (Ustar Astar hAstar s hs) +
              γ * norm2Inf hn Astar / Δstar Astar hAstar s hs hr)) ∧
        (norm2Inf hn (selA.toFun ω.1 *
                matrixSign (Hmat (selA.toFun ω.1) (Ustar Astar hAstar s hs)) -
              Ustar Astar hAstar s hs) ≤
            norm2Inf hn (selA.toFun ω.1 *
                matrixSign (Hmat (selA.toFun ω.1) (Ustar Astar hAstar s hs)) -
              ω.1 * Ustar Astar hAstar s hs * (Λstar Astar hAstar s hs)⁻¹) +
            φ 1 * norm2Inf hn (Ustar Astar hAstar s hs))} := by
  haveI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  have hγ_pos : 0 < γ := gamma_pos_of_A1 hn hr Astar hAstar hs A.hΔ A.A1
  have hγ_nonneg : 0 ≤ γ := le_of_lt hγ_pos
  have hγ_le : γ ≤ 1 / 32 :=
    gamma_le_one_div_32_of_assumptions hs hr hn Astar hAstar selA γ δ0 δ1 φ A
  have hγ_le_one : γ ≤ 1 := by linarith
  have hφγ_nonneg : 0 ≤ φ γ := by
    have h := A.φ_mono (x := 0) (y := γ) (le_refl 0) hγ_nonneg
    simpa [A.φ_zero] using h
  have hφ1_nonneg : 0 ≤ φ 1 := by
    have h := A.φ_mono (x := 0) (y := 1) (le_refl 0) (by norm_num)
    simpa [A.φ_zero] using h
  have hprob := theoremEvent_prob hs hr hn Astar hAstar selA γ δ0 δ1 φ A
  have hsub : theoremEvent hs hn hr Astar hAstar selA γ φ ⊆
      {ω : HermitianMatrix n |
        (norm2Inf hn (selA.toFun ω.1) ≤
            112 * (kappa Astar hAstar s hs hr + φ 1) *
                norm2Inf hn (Ustar Astar hAstar s hs) +
              112 * γ * norm2Inf hn Astar / Δstar Astar hAstar s hs hr) ∧
        (norm2Inf hn (selA.toFun ω.1 *
                matrixSign (Hmat (selA.toFun ω.1) (Ustar Astar hAstar s hs)) -
              ω.1 * Ustar Astar hAstar s hs * (Λstar Astar hAstar s hs)⁻¹) ≤
            3000 * (kappa Astar hAstar s hs hr *
                (kappa Astar hAstar s hs hr + φ 1) * (γ + φ γ) *
                  norm2Inf hn (Ustar Astar hAstar s hs) +
              γ * norm2Inf hn Astar / Δstar Astar hAstar s hs hr)) ∧
        (norm2Inf hn (selA.toFun ω.1 *
                matrixSign (Hmat (selA.toFun ω.1) (Ustar Astar hAstar s hs)) -
              Ustar Astar hAstar s hs) ≤
            norm2Inf hn (selA.toFun ω.1 *
                matrixSign (Hmat (selA.toFun ω.1) (Ustar Astar hAstar s hs)) -
              ω.1 * Ustar Astar hAstar s hs * (Λstar Astar hAstar s hs)⁻¹) +
            φ 1 * norm2Inf hn (Ustar Astar hAstar s hs))} := by
    intro ω hω
    have hω' := hω
    simp only [theoremEvent, Set.mem_inter_iff, Set.mem_setOf_eq] at hω'
    obtain ⟨⟨hE0, hE4⟩, hE1⟩ := hω'
    let U := selA.toFun ω.1
    let Us := Ustar Astar hAstar s hs
    let H := Hmat U Us
    let UH := U * H
    let Q := matrixSign H
    let Λ := Λstar Astar hAstar s hs
    let Δ := Δstar Astar hAstar s hs hr
    let K := kappa Astar hAstar s hs hr
    let X := norm2Inf hn UH
    let Y := norm2Inf hn Us
    let Z := norm2Inf hn Astar
    let R := γ * Z / Δ
    let S := (K + φ 1) * Y
    let T0 := K * (K + φ 1) * (γ + φ γ) * Y
    have hΔne : Δ ≠ 0 := by simpa [Δ] using A.hΔ.ne'
    have hK_ge_one : 1 ≤ K := by
      simpa [K] using kappa_ge_one Astar hAstar s hs hr A.hΔ
    have hK_nonneg : 0 ≤ K := le_trans zero_le_one hK_ge_one
    have hX_nonneg : 0 ≤ X := norm2Inf_nonneg hn UH
    have hY_nonneg : 0 ≤ Y := norm2Inf_nonneg hn Us
    have hZ_nonneg : 0 ≤ Z := norm2Inf_nonneg hn Astar
    have hS_nonneg : 0 ≤ S := mul_nonneg (add_nonneg hK_nonneg hφ1_nonneg) hY_nonneg
    have hR_nonneg : 0 ≤ R := div_nonneg (mul_nonneg hγ_nonneg hZ_nonneg) A.hΔ.le
    have hT0_nonneg : 0 ≤ T0 :=
      mul_nonneg
        (mul_nonneg (mul_nonneg hK_nonneg (add_nonneg hK_nonneg hφ1_nonneg))
          (add_nonneg hγ_nonneg hφγ_nonneg)) hY_nonneg
    have hB25 := theoremEvent_B25 hs hr hn Astar hAstar selA γ δ0 δ1 φ A hγ_pos hγ_le hω
    have hB26 := theoremEvent_B26 hs hr hn Astar hAstar selA γ δ0 δ1 φ A hγ_pos hγ_le hω hB25
    have hX_bound' : X ≤ 56 * S + 56 * R := by
      have h0 : X ≤ 56 * (K + φ 1) * Y + 56 * γ * Z / Δ := hB25
      have heq : 56 * (K + φ 1) * Y + 56 * γ * Z / Δ = 56 * S + 56 * R := by
        dsimp [S, R]
        ring
      rw [heq] at h0
      exact h0
    have hsqrt : Real.sqrt ‖Hmat U Us - matrixSign (Hmat U Us)‖ ≤ γ / (1 - γ) := by
      simpa [U, Us] using
        lemma2_sqrt_sign_bound_of_le hs hr ω.1 Astar ω.2 hAstar selA hγ_nonneg
          (by linarith) A.hΔ hE0
    have hsign_raw := lemma2_U_sign_sub_UH_norm2Inf hs hr hn ω.1 Astar ω.2 hAstar selA
      hγ_nonneg hγ_le hsqrt
    have hsign_scaled : norm2Inf hn (U * Q - UH) ≤
        (γ ^ 2 / ((1 - 2 * γ) * (1 - γ) ^ 2)) * X := by
      simpa [U, Us, H, UH, Q, X] using hsign_raw
    have hsign_gamma : norm2Inf hn (U * Q - UH) ≤ γ * X :=
      hsign_scaled.trans (mul_le_mul_of_nonneg_right (sign_coeff_le_gamma hγ_nonneg hγ_le) hX_nonneg)
    have hsign_one : norm2Inf hn (U * Q - UH) ≤ X := by
      calc
        norm2Inf hn (U * Q - UH) ≤ (γ ^ 2 / ((1 - 2 * γ) * (1 - γ) ^ 2)) * X := hsign_scaled
        _ ≤ 1 * X :=
          mul_le_mul_of_nonneg_right (sign_coeff_le_one hγ_nonneg hγ_le) hX_nonneg
        _ = X := one_mul X
    have hUQeq : norm2Inf hn (U * Q) = norm2Inf hn U := by
      simpa [U, Q] using lemma2_U_sign_norm2Inf_eq hn U H
    have hU_bound : norm2Inf hn U ≤ 112 * S + 112 * R := by
      have hmat : U * Q = (U * Q - UH) + UH := by
        dsimp [UH]
        abel
      calc
        norm2Inf hn U = norm2Inf hn (U * Q) := hUQeq.symm
        _ = norm2Inf hn ((U * Q - UH) + UH) := congrArg (norm2Inf hn) hmat
        _ ≤ norm2Inf hn (U * Q - UH) + X := norm2Inf_add_le hn _ _
        _ ≤ X + X := add_le_add hsign_one (le_refl X)
        _ = 2 * X := by ring
        _ ≤ 2 * (56 * S + 56 * R) :=
          mul_le_mul_of_nonneg_left hX_bound' (by norm_num)
        _ = 112 * S + 112 * R := by ring
    have hU_final : norm2Inf hn U ≤
        112 * (K + φ 1) * Y + 112 * γ * Z / Δ := by
      calc
        norm2Inf hn U ≤ 112 * S + 112 * R := hU_bound
        _ = 112 * (K + φ 1) * Y + 112 * γ * Z / Δ := by
          dsimp [S, R]
          ring
    have hγR_le_R : γ * R ≤ R := by
      have h := mul_le_mul_of_nonneg_right hγ_le_one hR_nonneg
      simpa using h
    have hγS_le_T0 : γ * S ≤ T0 := by
      have hsum : γ ≤ γ + φ γ := by linarith
      have h1 : γ * S ≤ (γ + φ γ) * S :=
        mul_le_mul_of_nonneg_right hsum hS_nonneg
      have hKsum_nonneg : 0 ≤ γ + φ γ := add_nonneg hγ_nonneg hφγ_nonneg
      have hKmul : 1 * (γ + φ γ) ≤ K * (γ + φ γ) := by
        simpa using mul_le_mul_of_nonneg_right hK_ge_one hKsum_nonneg
      have h2 : (γ + φ γ) * S ≤ K * (γ + φ γ) * S := by
        have h := mul_le_mul_of_nonneg_right hKmul hS_nonneg
        simpa [mul_assoc] using h
      have hT0_eq : T0 = K * (γ + φ γ) * S := by
        dsimp [T0, S]
        ring
      rw [hT0_eq]
      exact h1.trans h2
    have hgammaX : γ * X ≤ 56 * T0 + 56 * R := by
      have hraw : γ * X ≤ γ * (56 * S + 56 * R) :=
        mul_le_mul_of_nonneg_left hX_bound' hγ_nonneg
      have h1 : 56 * (γ * S) ≤ 56 * T0 :=
        mul_le_mul_of_nonneg_left hγS_le_T0 (by norm_num)
      have h2 : 56 * (γ * R) ≤ 56 * R :=
        mul_le_mul_of_nonneg_left hγR_le_R (by norm_num)
      calc
        γ * X ≤ γ * (56 * S + 56 * R) := hraw
        _ = 56 * (γ * S) + 56 * (γ * R) := by ring
        _ ≤ 56 * T0 + 56 * R := add_le_add h1 h2
    have hD_bound : norm2Inf hn (UH - ω.1 * Us * Λ⁻¹) ≤ 2000 * (T0 + R) := by
      exact hB26
    have hsecond_raw : norm2Inf hn (U * Q - ω.1 * Us * Λ⁻¹) ≤ 3000 * (T0 + R) := by
      have hsplit : U * Q - ω.1 * Us * Λ⁻¹ =
          (U * Q - UH) + (UH - ω.1 * Us * Λ⁻¹) := by
        dsimp [UH]
        abel
      calc
        norm2Inf hn (U * Q - ω.1 * Us * Λ⁻¹) =
            norm2Inf hn ((U * Q - UH) + (UH - ω.1 * Us * Λ⁻¹)) := by rw [hsplit]
        _ ≤ norm2Inf hn (U * Q - UH) + norm2Inf hn (UH - ω.1 * Us * Λ⁻¹) :=
          norm2Inf_add_le hn _ _
        _ ≤ γ * X + 2000 * (T0 + R) := add_le_add hsign_gamma hD_bound
        _ ≤ 56 * T0 + 56 * R + 2000 * (T0 + R) := add_le_add hgammaX (le_refl _)
        _ ≤ 3000 * (T0 + R) := by linarith [hT0_nonneg, hR_nonneg]
    have hsecond_final : norm2Inf hn (U * Q - ω.1 * Us * Λ⁻¹) ≤
        3000 * (K * (K + φ 1) * (γ + φ γ) * Y + γ * Z / Δ) := by
      calc
        norm2Inf hn (U * Q - ω.1 * Us * Λ⁻¹) ≤ 3000 * (T0 + R) := hsecond_raw
        _ = 3000 * (K * (K + φ 1) * (γ + φ γ) * Y + γ * Z / Δ) := by
          dsimp [T0, R]
    have hAUsInv : norm2Inf hn (ω.1 * Us * Λ⁻¹ - Us) ≤ φ 1 * Y := by
      simpa [Us, Λ, Y] using
        norm2Inf_AUsLambdaInv_sub_Us_le hs hr hn Astar hAstar hφ1_nonneg A.hΔ hE4
    have hthird : norm2Inf hn (U * Q - Us) ≤
        norm2Inf hn (U * Q - ω.1 * Us * Λ⁻¹) + φ 1 * Y := by
      have hsplit : U * Q - Us = (U * Q - ω.1 * Us * Λ⁻¹) + (ω.1 * Us * Λ⁻¹ - Us) := by
        abel
      calc
        norm2Inf hn (U * Q - Us) =
            norm2Inf hn ((U * Q - ω.1 * Us * Λ⁻¹) + (ω.1 * Us * Λ⁻¹ - Us)) := by
          rw [hsplit]
        _ ≤ norm2Inf hn (U * Q - ω.1 * Us * Λ⁻¹) +
              norm2Inf hn (ω.1 * Us * Λ⁻¹ - Us) := norm2Inf_add_le hn _ _
        _ ≤ norm2Inf hn (U * Q - ω.1 * Us * Λ⁻¹) + φ 1 * Y :=
          add_le_add (le_refl _) hAUsInv
    refine ⟨?_, ?_, ?_⟩
    · simpa [U, Us, K, Y, Z, Δ] using hU_final
    · simpa [U, Us, H, UH, Q, Λ, K, Y, Z, Δ] using hsecond_final
    · simpa [U, Us, H, Q, Λ, Y] using hthird
  exact hprob.trans (measureReal_mono hsub)


end EntrywiseEigenvector

#print axioms EntrywiseEigenvector.theorem_2_1
