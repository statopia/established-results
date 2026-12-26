import Mathlib
open scoped Matrix.Norms.L2Operator
open Matrix

variable {n r s : ℕ}

noncomputable def orderedEigenvalues (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) : Fin n → ℝ :=
  (Matrix.isHermitian_iff_isSymmetric.1 hM).eigenvalues (n := n)
    (by rw [finrank_euclideanSpace]; simp)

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

-- Check orthonormality sum
lemma orderedEigenvectorBasis_sum (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian)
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

lemma orderedEigenvectorBasis_apply_orthonormal (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian)
    (i j : Fin n) :
    (orderedEigenvectorBasis M hM i).ofLp i = 1 ∨ True := by simp

-- Check Ustar def and orthonormal
noncomputable def UstarTest (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) : Matrix (Fin n) (Fin r) ℝ :=
  fun i j => (orderedEigenvectorBasis M hM ⟨s + j.1, by omega⟩).ofLp i

lemma Ustar_orth (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) :
    (UstarTest M hM s hs)ᵀ * UstarTest M hM s hs = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, UstarTest, Matrix.one_apply]
  have h := orderedEigenvectorBasis_sum M hM ⟨s + i.1, by omega⟩ ⟨s + j.1, by omega⟩
  have hiff : (⟨s + i.1, by omega⟩ : Fin n) = ⟨s + j.1, by omega⟩ ↔ i = j := by
    constructor
    · intro h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro h; subst h; rfl
  rw [h]
  by_cases hij : i = j
  · simp [hij]
  · have : (⟨s + i.1, by omega⟩ : Fin n) ≠ ⟨s + j.1, by omega⟩ := fun hh => hij (hiff.mp hh)
    simp [hij, this]

noncomputable def ΛstarTest (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) : Matrix (Fin r) (Fin r) ℝ :=
  diagonal (fun j => orderedEigenvalues M hM ⟨s + j.1, by omega⟩)

lemma Ustar_eigen (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian)
    (s : ℕ) (hs : s + r ≤ n) :
    M * UstarTest M hM s hs = UstarTest M hM s hs * ΛstarTest M hM s hs := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hcol : (∑ x : Fin n, M i x * UstarTest M hM s hs x j) =
      orderedEigenvalues M hM ⟨s + j.1, by omega⟩ * UstarTest M hM s hs i j := by
    have h := congr_fun (orderedEigenvector_apply M hM ⟨s + j.1, by omega⟩) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    simpa [UstarTest, orderedEigenvectorBasis] using h
  have hrow : (∑ x : Fin r, UstarTest M hM s hs i x * ΛstarTest M hM s hs x j) =
      UstarTest M hM s hs i j * orderedEigenvalues M hM ⟨s + j.1, by omega⟩ := by
    rw [Finset.sum_eq_single j]
    · simp [ΛstarTest]
    · intro b _ hb; simp [ΛstarTest, hb]
    · intro h; exact (h (Finset.mem_univ j)).elim
  rw [hcol, hrow]
  ring
