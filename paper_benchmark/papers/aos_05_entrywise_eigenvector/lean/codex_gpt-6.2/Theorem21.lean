import Mathlib

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator NNReal

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

noncomputable section
namespace EntrywiseEigenvector

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

section Norms
variable {i j k : Type*} [Fintype i] [Fintype j] [Fintype k] [DecidableEq i] [DecidableEq j] [DecidableEq k]

def vecNorm (x : i → ℝ) : ℝ := ‖WithLp.toLp 2 x‖

def rowNorm (M : Matrix i j ℝ) (a : i) : ℝ := vecNorm (M a)

def twoInf [Nonempty i] (M : Matrix i j ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (rowNorm M)

def frob (M : Matrix i j ℝ) : ℝ :=
  Real.sqrt (∑ a, rowNorm M a ^ 2)

lemma row_nonneg (M : Matrix i j ℝ) (a : i) : 0 ≤ rowNorm M a :=
  norm_nonneg _

lemma row_sq (M : Matrix i j ℝ) (a : i) :
    rowNorm M a ^ 2 = ∑ b, M a b ^ 2 := by
  simp [rowNorm, vecNorm, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

lemma frob_sq (M : Matrix i j ℝ) : frob M ^ 2 = ∑ a, rowNorm M a ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma frob_nonneg (M : Matrix i j ℝ) : 0 ≤ frob M := Real.sqrt_nonneg _

lemma frob_transpose (M : Matrix i j ℝ) : frob Mᵀ = frob M := by
  simp only [frob, row_sq, transpose_apply]
  rw [Finset.sum_comm]

lemma row_le_twoInf [Nonempty i] (M : Matrix i j ℝ) (a : i) :
    rowNorm M a ≤ twoInf M := Finset.le_sup' (f := rowNorm M) (Finset.mem_univ a)

lemma twoInf_le [Nonempty i] {M : Matrix i j ℝ} {x : ℝ}
    (h : ∀ a, rowNorm M a ≤ x) : twoInf M ≤ x :=
  Finset.sup'_le _ _ fun a _ => h a

lemma twoInf_nonneg [Nonempty i] (M : Matrix i j ℝ) : 0 ≤ twoInf M :=
  (row_nonneg M (Classical.choice inferInstance)).trans (row_le_twoInf M _)

lemma row_add (M N : Matrix i j ℝ) (a : i) :
    rowNorm (M + N) a ≤ rowNorm M a + rowNorm N a := by
  exact norm_add_le (WithLp.toLp 2 (M a)) (WithLp.toLp 2 (N a))

lemma row_sub (M N : Matrix i j ℝ) (a : i) :
    rowNorm (M - N) a ≤ rowNorm M a + rowNorm N a := by
  exact norm_sub_le (WithLp.toLp 2 (M a)) (WithLp.toLp 2 (N a))

lemma row_neg (M : Matrix i j ℝ) (a : i) : rowNorm (-M) a = rowNorm M a :=
  norm_neg (WithLp.toLp 2 (M a))

lemma twoInf_add [Nonempty i] (M N : Matrix i j ℝ) :
    twoInf (M + N) ≤ twoInf M + twoInf N :=
  twoInf_le fun a => (row_add M N a).trans (add_le_add (row_le_twoInf M a) (row_le_twoInf N a))

lemma op_transpose (M : Matrix i j ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  classical
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.l2_opNorm_conjTranspose M

lemma row_mul (M : Matrix i j ℝ) (N : Matrix j k ℝ) (a : i) :
    rowNorm (M * N) a ≤ rowNorm M a * ‖N‖ := by
  classical
  have h := Nᵀ.l2_opNorm_mulVec (WithLp.toLp 2 (M a))
  rw [op_transpose, mul_comm ‖N‖] at h
  exact h.trans_eq' (congrArg vecNorm (by
    funext b
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _))

lemma twoInf_mul [Nonempty i] (M : Matrix i j ℝ) (N : Matrix j k ℝ) :
    twoInf (M * N) ≤ twoInf M * ‖N‖ :=
  twoInf_le fun a => (row_mul M N a).trans
    (mul_le_mul_of_nonneg_right (row_le_twoInf M a) (norm_nonneg _))

lemma op_mul (M : Matrix i j ℝ) (N : Matrix j k ℝ) : ‖M * N‖ ≤ ‖M‖ * ‖N‖ := by
  classical exact Matrix.l2_opNorm_mul M N

lemma row_le_op (M : Matrix i j ℝ) (a : i) : rowNorm M a ≤ ‖M‖ := by
  classical
  have h := Mᵀ.l2_opNorm_mulVec (EuclideanSpace.single a 1)
  rw [op_transpose, EuclideanSpace.norm_single, norm_one, mul_one] at h
  have he : Mᵀ *ᵥ (EuclideanSpace.single a (1 : ℝ)).ofLp = M a := by
    funext b
    change (Mᵀ *ᵥ Pi.single a (1 : ℝ)) b = M a b
    simp
  simpa [he, rowNorm, vecNorm] using h

lemma twoInf_le_op [Nonempty i] (M : Matrix i j ℝ) : twoInf M ≤ ‖M‖ :=
  twoInf_le (row_le_op M)

lemma op_le_frob (M : Matrix i j ℝ) : ‖M‖ ≤ frob M := by
  classical
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (frob_nonneg M)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (frob_nonneg M) (norm_nonneg x))).mp
  rw [mul_pow, frob_sq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  change ‖∑ b, M a b * WithLp.ofLp x b‖ ^ 2 ≤ _
  calc
    _ ≤ (∑ b, |M a b| * |WithLp.ofLp x b|) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) _ _
      simpa only [Real.norm_eq_abs, abs_mul] using
        (norm_sum_le Finset.univ (fun b => M a b * WithLp.ofLp x b))
    _ ≤ _ := by
      rw [row_sq, EuclideanSpace.norm_sq_eq x]
      simpa [sq_abs, Real.norm_eq_abs] using
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun b => |M a b|) (fun b => |WithLp.ofLp x b|))

lemma frob_le_rows [Nonempty i] (M : Matrix i j ℝ) :
    frob M ≤ Real.sqrt (Fintype.card i) * twoInf M := by
  apply (sq_le_sq₀ (frob_nonneg _) (by positivity [twoInf_nonneg M])).mp
  rw [frob_sq, mul_pow, Real.sq_sqrt (by positivity)]
  simpa using (Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset i)) =>
    (sq_le_sq₀ (row_nonneg M a) (twoInf_nonneg M)).mpr (row_le_twoInf M a))

lemma frob_le_cols (M : Matrix i j ℝ) :
    frob M ≤ Real.sqrt (Fintype.card j) * ‖M‖ := by
  rw [← frob_transpose M, ← op_transpose M]
  apply (sq_le_sq₀ (frob_nonneg _) (by positivity)).mp
  rw [frob_sq, mul_pow, Real.sq_sqrt (by positivity)]
  simpa using (Finset.sum_le_sum fun b (_ : b ∈ (Finset.univ : Finset j)) =>
    (sq_le_sq₀ (row_nonneg Mᵀ b) (norm_nonneg Mᵀ)).mpr (row_le_op Mᵀ b))

lemma continuous_row (a : i) : Continuous (fun M : Matrix i j ℝ => rowNorm M a) := by
  unfold rowNorm vecNorm
  exact ((PiLp.continuous_toLp 2 (fun _ : j => ℝ)).comp
    (continuous_apply a : Continuous fun M : Matrix i j ℝ => M a)).norm

lemma continuous_twoInf [Nonempty i] :
    Continuous (twoInf : Matrix i j ℝ → ℝ) := by
  classical
  exact Continuous.finset_sup'_apply _ fun a _ => continuous_row a

lemma continuous_frob : Continuous (frob : Matrix i j ℝ → ℝ) :=
  Real.continuous_sqrt.comp (continuous_finset_sum _ fun a _ => (continuous_row a).pow 2)

lemma op_orthonormal [Nonempty j] (U : Matrix i j ℝ)
    (h : Uᵀ * U = 1) : ‖U‖ = 1 := by
  have hh := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, h, norm_one] at hh
  nlinarith [norm_nonneg U]

lemma row_orthogonal [Nonempty j] (M : Matrix i j ℝ) (Q : Matrix j j ℝ)
    (h : Qᵀ * Q = 1) (a : i) : rowNorm (M * Q) a = rowNorm M a := by
  have hu := op_orthonormal Q h
  have hq : Q * Qᵀ = 1 := mul_eq_one_comm.mp h
  have hb := row_mul (M * Q) Qᵀ a
  rw [Matrix.mul_assoc, hq, Matrix.mul_one, op_transpose, hu, mul_one] at hb
  exact le_antisymm (by simpa [hu] using row_mul M Q a) hb

end Norms

section Spectrum

variable {n r : ℕ} [NeZero n] [NeZero r]

/-- An ordered orthonormal eigenbasis, with arbitrary choices within repeated eigenspaces. -/
structure Eigenbasis {n : ℕ} (M : Mat n n) where
  values : Fin n → ℝ
  vectors : Mat n n
  decreasing : Antitone values
  orthonormal : vectorsᵀ * vectors = 1
  eigen : M * vectors = vectors * diagonal values

structure Window (n r : ℕ) where
  start : ℕ
  fits : start + r ≤ n

def Window.index (w : Window n r) (j : Fin r) : Fin n :=
  ⟨w.start + j, by have := j.isLt; have := w.fits; omega⟩

lemma Window.index_injective (w : Window n r) : Function.Injective w.index := by
  intro a b h
  have h' := congrArg Fin.val h
  change w.start + (a : ℕ) = w.start + (b : ℕ) at h'
  exact Fin.ext (by omega)

def block {M : Mat n n} (w : Window n r) (b : Eigenbasis M) : Mat n r :=
  b.vectors.submatrix id w.index

def evals {M : Mat n n} (w : Window n r) (b : Eigenbasis M) : Fin r → ℝ :=
  b.values ∘ w.index

def proj {M : Mat n n} (w : Window n r) (b : Eigenbasis M) : Mat n n :=
  block w b * (block w b)ᵀ

lemma orthonormal_submatrix {a b : ℕ} {U : Mat n a} (h : Uᵀ * U = 1)
    {f : Fin b → Fin a} (hf : Function.Injective f) :
    (U.submatrix id f)ᵀ * U.submatrix id f = 1 := by
  ext i j
  have h' := congrFun (congrFun h (f i)) (f j)
  simpa [Matrix.mul_apply, Matrix.one_apply, hf.eq_iff] using h'

lemma block_orthonormal {M : Mat n n} (w : Window n r) (b : Eigenbasis M) :
    (block w b)ᵀ * block w b = 1 :=
  orthonormal_submatrix b.orthonormal w.index_injective

lemma block_norm {M : Mat n n} (w : Window n r) (b : Eigenbasis M) :
    ‖block w b‖ = 1 := op_orthonormal _ (block_orthonormal w b)

lemma block_eigen {M : Mat n n} (w : Window n r) (b : Eigenbasis M) :
    M * block w b = block w b * diagonal (evals w b) := by
  ext i j
  rw [Matrix.mul_diagonal]
  have he := congrFun (congrFun b.eigen i) (w.index j)
  rw [Matrix.mul_diagonal] at he
  exact he

def eigenbasis {M : Mat n n} (h : M.IsHermitian) : Eigenbasis M := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let f : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n).symm).trans e
  refine ⟨fun j => h.eigenvalues (f j),
    (↑h.eigenvectorUnitary : Mat n n).submatrix id f, ?_, ?_, ?_⟩
  · intro i j hij
    apply h.eigenvalues₀_antitone
    simpa [f, e]
  · apply orthonormal_submatrix _ f.injective
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_star_mul_self h.eigenvectorUnitary
  · ext i j
    have he := congrFun (h.mulVec_eigenvectorBasis (f j)) i
    rw [Matrix.mul_diagonal]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.IsHermitian.eigenvectorUnitary_apply,
      mul_comm] using he

/-- The minimum over all cross-window distances and distances to zero.
Ordering reduces the cross-window minimum to the two adjacent gaps in (2.1).
The conditional omits an endpoint when there is no eigenvalue on that side. -/
def gap {M : Mat n n} (w : Window n r) (b : Eigenbasis M) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun p : Fin r × Fin n =>
    if (p.2 : ℕ) < w.start then
      min |evals w b p.1| (b.values p.2 - evals w b p.1)
    else if w.start + r ≤ (p.2 : ℕ) then
      min |evals w b p.1| (evals w b p.1 - b.values p.2)
    else |evals w b p.1|)

lemma gap_abs {M : Mat n n} (w : Window n r) (b : Eigenbasis M) (j : Fin r) :
    gap w b ≤ |evals w b j| := by
  have h := Finset.inf'_le (f := fun p : Fin r × Fin n =>
    if (p.2 : ℕ) < w.start then min |evals w b p.1| (b.values p.2 - evals w b p.1)
    else if w.start+r ≤ (p.2 : ℕ) then min |evals w b p.1| (evals w b p.1 - b.values p.2)
    else |evals w b p.1|) (Finset.mem_univ (j, w.index j))
  exact h.trans (by split_ifs <;> simp)

lemma gap_upper {M : Mat n n} (w : Window n r) (b : Eigenbasis M)
    (j : Fin r) (i : Fin n) (hi : (i : ℕ) < w.start) :
    gap w b ≤ b.values i - evals w b j := by
  unfold gap
  refine (Finset.inf'_le _ (Finset.mem_univ (j,i))).trans ?_
  simp [hi]

lemma gap_lower {M : Mat n n} (w : Window n r) (b : Eigenbasis M)
    (j : Fin r) (i : Fin n) (hi : w.start + r ≤ (i : ℕ)) :
    gap w b ≤ evals w b j - b.values i := by
  have hn : ¬ (i : ℕ) < w.start := by omega
  unfold gap
  refine (Finset.inf'_le _ (Finset.mem_univ (j,i))).trans ?_
  simp [hi, hn]

/-- Characterization of (2.1) by the distances to zero and the two adjacent
eigenvalue differences. An absent boundary contributes no constraint. -/
lemma le_gap_iff_adjacent {M : Mat n n} (w : Window n r) (b : Eigenbasis M) (c : ℝ) :
    c ≤ gap w b ↔
      (∀ j : Fin r, c ≤ |evals w b j|) ∧
      (∀ i j : Fin n, (i : ℕ) + 1 = w.start → (j : ℕ) = w.start →
        c ≤ b.values i - b.values j) ∧
      (∀ i j : Fin n, (i : ℕ) + 1 = w.start+r → (j : ℕ) = w.start+r →
        c ≤ b.values i - b.values j) := by
  have hr := Nat.pos_of_ne_zero (NeZero.ne r)
  let first : Fin r := ⟨0,hr⟩
  let last : Fin r := ⟨r-1, by omega⟩
  constructor
  · intro h
    refine ⟨fun j => h.trans (gap_abs w b j), ?_, ?_⟩
    · intro i j hi hj
      have he : w.index first = j := Fin.ext (by simpa [Window.index, first] using hj.symm)
      have hh := gap_upper w b first i (by omega)
      exact h.trans (by simpa [evals,he] using hh)
    · intro i j hi hj
      have he : w.index last = i := Fin.ext (by
        change w.start+(r-1) = (i : ℕ); omega)
      have hh := gap_lower w b last j (by omega)
      exact h.trans (by simpa [evals,he] using hh)
  · rintro ⟨hn, htop, hbottom⟩
    unfold gap
    apply Finset.le_inf'
    intro ⟨j,i⟩ _
    split_ifs with hi hlo
    · change (i : ℕ) < w.start at hi
      apply le_min (hn j)
      let i' : Fin n := ⟨w.start-1, by have := i.isLt; have := w.fits; omega⟩
      have hb := htop i' (w.index first) (by change w.start-1+1=w.start; omega)
        (by simp [Window.index,first])
      have h₁ : b.values i' ≤ b.values i := b.decreasing (show i ≤ i' by
        change (i:ℕ) ≤ w.start-1; omega)
      have h₂ : evals w b j ≤ b.values (w.index first) :=
        b.decreasing (show w.index first ≤ w.index j by
          change w.start + 0 ≤ w.start + (j:ℕ); omega)
      linarith
    · change w.start+r ≤ (i : ℕ) at hlo
      apply le_min (hn j)
      let j' : Fin n := ⟨w.start+r, by have := i.isLt; omega⟩
      have hb := hbottom (w.index last) j' (by
        change w.start+(r-1)+1=w.start+r; omega) rfl
      have h₁ : b.values i ≤ b.values j' := b.decreasing (show j' ≤ i from hlo)
      have h₂ : b.values (w.index last) ≤ evals w b j :=
        b.decreasing (show w.index j ≤ w.index last by
          change w.start+(j:ℕ) ≤ w.start+(r-1); have := j.isLt; omega)
      linarith
    · exact hn j

/-- Stewart and Sun (1990), Matrix Perturbation Theory, Ch. IV, Cor. 4.9. -/
axiom weyl {M N : Mat n n} (hM : M.IsHermitian) (hN : N.IsHermitian)
    (b : Eigenbasis M) (c : Eigenbasis N) (j : Fin n) :
    |b.values j - c.values j| ≤ ‖M - N‖

/-- Davis and Kahan (1970), The Rotation of Eigenvectors by a Perturbation III,
the residual sin-Theta theorem for a target interval and its separated complement,
in the spectral norm. The projector distance equals the largest sine for equal ranks
(Stewart and Sun, Ch. I, Thm. 5.5). -/
axiom davisKahan {M N : Mat n n} (hM : M.IsHermitian) (hN : N.IsHermitian)
    (w : Window n r) (b : Eigenbasis M) (c : Eigenbasis N) (d : ℝ) (hd : 0 < d)
    (upper : ∀ (i : Fin n) (j : Fin r), (i : ℕ) < w.start →
      d ≤ c.values i - evals w b j)
    (lower : ∀ (i : Fin n) (j : Fin r), w.start + r ≤ (i : ℕ) →
      d ≤ evals w b j - c.values i) :
    ‖proj w b - proj w c‖ ≤ ‖(N - M) * block w b‖ / d

structure SVD {r : ℕ} (H : Mat r r) where
  left : Mat r r
  right : Mat r r
  singular : Fin r → ℝ
  left_orth : leftᵀ * left = 1
  right_orth : rightᵀ * right = 1
  singular_nonneg : ∀ j, 0 ≤ singular j
  factor : H = left * diagonal singular * rightᵀ

def SVD.sign {H : Mat r r} (s : SVD H) : Mat r r := s.left * s.rightᵀ

lemma SVD.sign_orth {H : Mat r r} (s : SVD H) : s.signᵀ * s.sign = 1 := by
  have h := mul_eq_one_comm.mp s.right_orth
  simp [SVD.sign, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc s.leftᵀ,
    s.left_orth, h]

/-- Real singular value decomposition (Stewart and Sun, 1990, Ch. I). -/
axiom singularValueDecomposition (H : Mat r r) : Nonempty (SVD H)

/-- Stewart and Sun (1990), Ch. I, Cor. 5.4 and Thm. 5.5.
Singular values of the cross Gram matrix are cosines of the canonical angles. -/
axiom canonicalAngle {U V : Mat n r} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (s : SVD (Uᵀ * V)) (j : Fin r) :
    1 - (s.singular j)^2 ≤ ‖U * Uᵀ - V * Vᵀ‖ ^ 2 ∧ s.singular j ≤ 1

end Spectrum

section Deterministic
variable {n r : ℕ} [NeZero n] [NeZero r]
variable {A B T : Mat n n} {w : Window n r}
variable {a : Eigenbasis A} {b : Eigenbasis B} {t : Eigenbasis T}

lemma op_sub_comm {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]
    (M N : Matrix i j ℝ) : ‖M - N‖ = ‖N - M‖ := norm_sub_rev _ _

lemma projector_bound (hA : A.IsHermitian) (hB : B.IsHermitian) (hT : T.IsHermitian)
    (w : Window n r) (a : Eigenbasis A) (b : Eigenbasis B) (t : Eigenbasis T)
    {x y d : ℝ} (hx : ‖A - T‖ ≤ x) (hy : ‖B - T‖ ≤ y)
    (hd : 0 < d) (hg : d + x + y ≤ gap w t) :
    ‖proj w a - proj w b‖ ≤ ‖(B - A) * block w a‖ / d := by
  apply davisKahan hA hB w a b d hd
  · intro i j hi
    have ha := abs_le.mp ((weyl hA hT a t (w.index j)).trans hx)
    have hb := abs_le.mp ((weyl hB hT b t i).trans hy)
    have hc := gap_upper w t j i hi
    change d ≤ b.values i - a.values (w.index j)
    change gap w t ≤ t.values i - t.values (w.index j) at hc
    linarith [ha.2, hb.1]
  · intro i j hi
    have ha := abs_le.mp ((weyl hA hT a t (w.index j)).trans hx)
    have hb := abs_le.mp ((weyl hB hT b t i).trans hy)
    have hc := gap_lower w t j i hi
    change d ≤ a.values (w.index j) - b.values i
    change gap w t ≤ t.values (w.index j) - t.values i at hc
    linarith [ha.1, hb.2]

lemma population_projector (hA : A.IsHermitian) (hT : T.IsHermitian)
    (w : Window n r) (a : Eigenbasis A) (t : Eigenbasis T)
    {x : ℝ} (hx : ‖A - T‖ ≤ x) (hd : 0 < gap w t - x) :
    ‖proj w a - proj w t‖ ≤ x / (gap w t - x) := by
  rw [op_sub_comm]
  refine (projector_bound hT hA hT w t a t (x := 0) (y := x)
    (by simp) hx hd (by linarith)).trans ?_
  exact div_le_div_of_nonneg_right
    ((op_mul _ _).trans (by simpa [block_norm] using hx)) hd.le

lemma diag_le {v : Fin r → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ j, |v j| ≤ c) :
    ‖diagonal v‖ ≤ c := by
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hc]
  simpa [Real.norm_eq_abs] using h

lemma abs_le_diag (v : Fin r → ℝ) (j : Fin r) : |v j| ≤ ‖diagonal v‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm v j

lemma diag_diff (hA : A.IsHermitian) (hT : T.IsHermitian) :
    ‖diagonal (evals w a) - diagonal (evals w t)‖ ≤ ‖A - T‖ := by
  rw [Matrix.diagonal_sub]
  exact diag_le (norm_nonneg _) fun j => weyl hA hT a t (w.index j)

def invDiag (v : Fin r → ℝ) : Mat r r := diagonal fun j => (v j)⁻¹

lemma diag_mul_inv {v : Fin r → ℝ} (h : ∀ j, v j ≠ 0) :
    diagonal v * invDiag v = 1 := by
  rw [invDiag, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases he : i = j
  · subst j; simp [h]
  · simp [Matrix.diagonal_apply_ne, Matrix.one_apply_ne, he]

lemma inv_diag_le {v : Fin r → ℝ} {d : ℝ} (hd : 0 < d)
    (h : ∀ j, d ≤ |v j|) : ‖invDiag v‖ ≤ d⁻¹ := by
  apply diag_le (inv_nonneg.mpr hd.le)
  intro j
  rw [abs_inv]
  exact inv_anti₀ hd (h j)

lemma inv_diag_diff {v u : Fin r → ℝ} {d e z : ℝ}
    (hd : 0 < d) (he : 0 < e) (hz : 0 ≤ z)
    (hv : ∀ j, d ≤ |v j|) (hu : ∀ j, e ≤ |u j|)
    (h : ∀ j, |v j - u j| ≤ z) :
    ‖invDiag v - invDiag u‖ ≤ z / (d * e) := by
  rw [invDiag, invDiag, Matrix.diagonal_sub]
  apply diag_le (by positivity)
  intro j
  change |(v j)⁻¹ - (u j)⁻¹| ≤ _
  have hv0 : v j ≠ 0 := by intro hj; have hj' := hv j; rw [hj, abs_zero] at hj'; linarith
  have hu0 : u j ≠ 0 := by intro hj; have hj' := hu j; rw [hj, abs_zero] at hj'; linarith
  have heq : (v j)⁻¹ - (u j)⁻¹ = (u j - v j) / (v j * u j) := by
    field_simp
  rw [heq, abs_div, abs_mul, abs_sub_comm]
  exact div_le_div₀ hz (h j) (mul_pos hd he)
    (mul_le_mul (hv j) (hu j) he.le (abs_nonneg _))

lemma diag_lower (hA : A.IsHermitian) (hT : T.IsHermitian) {x : ℝ}
    (hx : ‖A - T‖ ≤ x) (j : Fin r) : gap w t - x ≤ |evals w a j| := by
  have h := (weyl hA hT a t (w.index j)).trans hx
  change |evals w a j - evals w t j| ≤ x at h
  have hg := gap_abs w t j
  have hh := abs_add_le (evals w a j) (evals w t j - evals w a j)
  rw [show evals w a j + (evals w t j - evals w a j) = evals w t j by ring,
    abs_sub_comm] at hh
  exact by linarith

lemma proj_action (w : Window n r) (a : Eigenbasis A) (t : Eigenbasis T) :
    proj w a * block w t = block w a * ((block w a)ᵀ * block w t) := by
  simp [proj, Matrix.mul_assoc]

lemma commutator (hA : A.IsHermitian) (hT : T.IsHermitian)
    (w : Window n r) (a : Eigenbasis A) (t : Eigenbasis T) :
    let H := (block w a)ᵀ * block w t
    let L := diagonal (evals w a)
    ‖L * H - H * L‖ ≤ 2 * ‖A - T‖ := by
  dsimp
  have ht := congrArg Matrix.transpose (block_eigen w a)
  have hsym : Aᵀ = A := (Matrix.conjTranspose_eq_transpose_of_trivial A).symm.trans hA.eq
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, hsym] at ht
  have he : diagonal (evals w a) * ((block w a)ᵀ * block w t) -
      ((block w a)ᵀ * block w t) * diagonal (evals w t) =
      (block w a)ᵀ * ((A - T) * block w t) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, block_eigen w t,
      ← Matrix.mul_assoc (diagonal (evals w a)), ← ht]
    simp [Matrix.mul_assoc]
  have hx : ‖(block w a)ᵀ * ((A - T) * block w t)‖ ≤ ‖A - T‖ :=
    (op_mul _ _).trans (by simpa [op_transpose, block_norm] using op_mul (A - T) (block w t))
  have hh : ‖(block w a)ᵀ * block w t‖ ≤ 1 := by
    simpa [op_transpose, block_norm] using op_mul (block w a)ᵀ (block w t)
  have hy : ‖((block w a)ᵀ * block w t) *
      (diagonal (evals w t) - diagonal (evals w a))‖ ≤ ‖A - T‖ := by
    refine (op_mul _ _).trans ?_
    rw [op_sub_comm]
    calc
      _ ≤ 1 * ‖A - T‖ := mul_le_mul hh (diag_diff (w := w) (a := a) (t := t) hA hT)
        (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _
  calc
    _ = ‖(block w a)ᵀ * ((A - T) * block w t) +
        ((block w a)ᵀ * block w t) * (diagonal (evals w t) - diagonal (evals w a))‖ := by
      rw [← he, Matrix.mul_sub]; congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

lemma SVD.sign_dist_inverse {U V : Mat n r} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (s : SVD (Uᵀ * V)) {p : ℝ} (hp : ‖U * Uᵀ - V * Vᵀ‖ ≤ p)
    (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ‖s.sign - Uᵀ * V‖ ≤ p^2 ∧
      ∃ K : Mat r r, (Uᵀ * V) * K = 1 ∧ K * (Uᵀ * V) = 1 ∧ ‖K‖ ≤ (1 - p^2)⁻¹ := by
  have hb (j : Fin r) : 1 - p^2 ≤ s.singular j := by
    have hc := canonicalAngle hU hV s j
    have he := (sq_le_sq₀ (norm_nonneg _) hp0).mpr hp
    nlinarith [mul_nonneg (s.singular_nonneg j) (sub_nonneg.mpr hc.2)]
  have hd : 0 < 1 - p^2 := by nlinarith [sq_nonneg p, mul_pos (sub_pos.mpr hp1) (show 0 < 1 + p by linarith)]
  have hdiag : ‖diagonal (fun j => 1 - s.singular j)‖ ≤ p^2 := by
    apply diag_le (sq_nonneg _)
    intro j
    rw [abs_of_nonneg (sub_nonneg.mpr (canonicalAngle hU hV s j).2)]
    linarith [hb j]
  have hs : s.sign - Uᵀ * V = s.left * diagonal (fun j => 1 - s.singular j) * s.rightᵀ := by
    calc
      _ = s.left * s.rightᵀ - (s.left * diagonal s.singular * s.rightᵀ) := by
        exact congrArg (fun M => s.sign - M) s.factor
      _ = _ := by
        have hh := (Matrix.diagonal_sub (fun _ : Fin r => (1 : ℝ)) s.singular).symm
        rw [hh, Matrix.diagonal_one, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  have hl := op_orthonormal _ s.left_orth
  have hr := op_orthonormal _ s.right_orth
  have hK : ∀ j, s.singular j ≠ 0 := fun j => ne_of_gt (hd.trans_le (hb j))
  have hid := diag_mul_inv (v := s.singular) hK
  let K := s.right * invDiag s.singular * s.leftᵀ
  have hright : (Uᵀ * V) * K = 1 := calc
    _ = (s.left * diagonal s.singular * s.rightᵀ) * K :=
      congrArg (fun M => M * K) s.factor
    _ = s.left * (diagonal s.singular * invDiag s.singular) * s.leftᵀ := by
      dsimp [K]
      rw [← Matrix.mul_assoc _ (s.right * invDiag s.singular),
        Matrix.mul_assoc (s.left * diagonal s.singular), ← Matrix.mul_assoc s.rightᵀ,
        s.right_orth, Matrix.one_mul, Matrix.mul_assoc s.left]
    _ = 1 := by rw [hid, Matrix.mul_one, mul_eq_one_comm.mp s.left_orth]
  refine ⟨?_, K, hright, mul_eq_one_comm.mp hright, ?_⟩
  · rw [hs]
    exact (op_mul _ _).trans (by
      rw [op_transpose, hr, mul_one]
      exact (op_mul _ _).trans (by rwa [hl, one_mul]))
  · dsimp [K]
    exact (op_mul _ _).trans (by
      rw [op_transpose, hl, mul_one]
      exact (op_mul _ _).trans (by
        rw [hr, one_mul]
        exact inv_diag_le hd fun j => (hb j).trans (le_abs_self _)))

end Deterministic

section LeaveOneOut
variable {n r : ℕ} [NeZero n] [NeZero r]

def leave (m : Fin n) (A : Mat n n) : Mat n n :=
  fun i j => if i = m ∨ j = m then 0 else A i j

lemma leave_hermitian {A : Mat n n} (h : A.IsHermitian) (m : Fin n) :
    (leave m A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  have ht : Aᵀ = A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact h.eq
  ext i j
  change (if j = m ∨ i = m then 0 else A j i) = (if i = m ∨ j = m then 0 else A i j)
  by_cases hd : i = m ∨ j = m
  · rw [if_pos hd, if_pos (or_comm.mp hd)]
  · rw [if_neg hd, if_neg (mt or_comm.mp hd)]
    exact congrFun (congrFun ht i) j

lemma continuous_leave (m : Fin n) : Continuous (leave m : Mat n n → Mat n n) := by
  apply continuous_matrix
  intro i j
  unfold leave
  split_ifs
  · exact continuous_const
  · exact continuous_id.matrix_elem i j

lemma leave_residual {A : Mat n n} (h : A.IsHermitian) (m : Fin n) (X : Mat n r) :
    ‖(A - leave m A) * X‖ ≤ rowNorm (A * X) m + rowNorm A m * rowNorm X m := by
  classical
  let R := (A - leave m A) * X
  have hrow : R m = (A * X) m := by
    funext j
    simp [R, Matrix.mul_apply, leave]
  have hrest (i : Fin n) (hi : i ≠ m) (j : Fin r) : R i j = A m i * X m j := by
    have ht : Aᵀ = A := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact h.eq
    have hsym : A i m = A m i := congrFun (congrFun ht m) i
    simp only [R, Matrix.mul_apply, Matrix.sub_apply, leave, hi, false_or]
    rw [Finset.sum_eq_single m]
    · simp [hsym]
    · intro b _ hb
      simp [hb]
    · simp
  have hsum :
      ∑ i ∈ Finset.univ.erase m, rowNorm R i ^ 2 ≤
        rowNorm A m ^ 2 * rowNorm X m ^ 2 := by
    calc
      _ = (∑ i ∈ Finset.univ.erase m, A m i ^ 2) * rowNorm X m ^ 2 := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [row_sq, row_sq, Finset.mul_sum]
        simp only [hrest i (Finset.mem_erase.mp hi).1, mul_pow]
      _ ≤ _ := by
        rw [row_sq A]
        exact mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => sq_nonneg _)
          (sq_nonneg _)
  apply (op_le_frob R).trans
  apply (sq_le_sq₀ (frob_nonneg _) (add_nonneg (row_nonneg _ _)
    (mul_nonneg (row_nonneg _ _) (row_nonneg _ _)))).mp
  rw [frob_sq, ← Finset.sum_erase_add _ _ (Finset.mem_univ m)]
  change _ + vecNorm (R m) ^ 2 ≤ _
  rw [hrow]
  change _ + rowNorm (A * X) m ^ 2 ≤ _
  nlinarith [mul_nonneg (row_nonneg (A * X) m) (mul_nonneg (row_nonneg A m) (row_nonneg X m))]

lemma leave_dist {A : Mat n n} (h : A.IsHermitian) (m : Fin n) :
    ‖A - leave m A‖ ≤ 2 * twoInf A := by
  have hI : rowNorm (1 : Mat n n) m = 1 := by
    have hsq := row_sq (1 : Mat n n) m
    rw [Finset.sum_eq_single m] at hsq
    · simp at hsq
      rcases hsq with h | h
      · exact h
      · linarith [row_nonneg (1 : Mat n n) m]
    · intro i _ hi
      simp [Matrix.one_apply_ne (Ne.symm hi)]
    · simp
  have hr := leave_residual h m (1 : Mat n n)
  rw [Matrix.mul_one, Matrix.mul_one, hI, mul_one] at hr
  linarith [row_le_twoInf A m]

lemma leave_near {A T : Mat n n} (hA : A.IsHermitian) (m : Fin n)
    {D g : ℝ} (hE : ‖A - T‖ ≤ g * D) (hA1 : twoInf T ≤ g * D) :
    ‖leave m A - T‖ ≤ 5 * g * D := by
  have hrow : twoInf A ≤ 2 * g * D := by
    have h := twoInf_add (A - T) T
    rw [sub_add_cancel] at h
    linarith [twoInf_le_op (A - T)]
  have hd := leave_dist hA m
  have h := norm_add_le (leave m A - A) (A - T)
  rw [sub_add_sub_cancel, op_sub_comm (leave m A) A] at h
  linarith

end LeaveOneOut

section DeterministicBounds
variable {n r : ℕ} [NeZero n] [NeZero r]
variable {A T : Mat n n} {w : Window n r} {a : Eigenbasis A} {t : Eigenbasis T}

lemma noise_rows {g D : ℝ} (hE : ‖A - T‖ ≤ g * D) (hA1 : twoInf T ≤ g * D) :
    twoInf A ≤ 2 * g * D := by
  have h := twoInf_add (A - T) T
  rw [sub_add_cancel] at h
  linarith [twoInf_le_op (A - T)]

/-- The overlap, its commutator, and its alignment on the spectral event (Lemma 2). -/
lemma lemma2 (hA : A.IsHermitian) (hT : T.IsHermitian)
    (w : Window n r) (a : Eigenbasis A) (t : Eigenbasis T)
    {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1 / 32)
    (hD : 0 < gap w t) (hE : ‖A - T‖ ≤ g * gap w t)
    (s : SVD ((block w a)ᵀ * block w t)) :
    let H := (block w a)ᵀ * block w t
    let L := diagonal (evals w a)
    ‖s.sign - H‖ ≤ (2*g)^2 ∧
    ∃ K : Mat r r, H * K = 1 ∧ K * H = 1 ∧ ‖K‖ ≤ 16/15 ∧
      ‖K * (H * L - L * H)‖ ≤ (9/4) * g * gap w t := by
  dsimp
  let D := gap w t
  have hd : 0 < D - g * D := by nlinarith
  have hP : ‖proj w a - proj w t‖ ≤ 2*g := by
    apply (population_projector hA hT w a t hE hd).trans
    apply (div_le_iff₀ hd).mpr
    have hm := mul_nonneg (show 0 ≤ g*D by positivity) (show 0 ≤ 1 - 2*g by linarith)
    nlinarith
  obtain ⟨hs, K, hK, hK', hnorm⟩ :=
    SVD.sign_dist_inverse (block_orthonormal w a) (block_orthonormal w t)
      s hP (by positivity) (by linarith)
  have hnorm' : ‖K‖ ≤ 16/15 := by
    refine hnorm.trans ?_
    have hp : 0 < 1 - (2*g)^2 := by nlinarith [mul_nonneg hg (show 0 ≤ 1/32-g by linarith)]
    rw [inv_eq_one_div, div_le_iff₀ hp]
    nlinarith [mul_nonneg hg (show 0 ≤ 1/32-g by linarith)]
  refine ⟨hs, K, hK, hK', hnorm', ?_⟩
  apply (op_mul _ _).trans
  rw [op_sub_comm]
  have hb := (mul_le_mul hnorm' ((commutator hA hT w a t).trans
    (mul_le_mul_of_nonneg_left hE (by norm_num))) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 16/15))
  exact hb.trans (by nlinarith [show 0 ≤ g*D by positivity])

lemma alignment_rows {U V : Mat n r} {s : SVD (Uᵀ * V)}
    {K : Mat r r} (hK : (Uᵀ * V) * K = 1) (hKn : ‖K‖ ≤ 16/15)
    {g : ℝ} (_hg : 0 ≤ g) (hs : ‖s.sign - Uᵀ * V‖ ≤ (2*g)^2) :
    twoInf (U * s.sign - U * (Uᵀ * V)) ≤ 5 * g^2 * twoInf (U * (Uᵀ * V)) := by
  have he : U * s.sign - U * (Uᵀ * V) =
      U * (Uᵀ * V) * (K * (s.sign - Uᵀ * V)) := by
    rw [← Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.mul_assoc U, hK, Matrix.mul_one]
  rw [he]
  have hp := (op_mul K (s.sign - Uᵀ * V)).trans
    (mul_le_mul hKn hs (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 16/15))
  exact (twoInf_mul _ _).trans <| by
    apply (mul_le_mul_of_nonneg_left hp (twoInf_nonneg _)).trans
    nlinarith [mul_nonneg (sq_nonneg g) (twoInf_nonneg (U * (Uᵀ * V)))]

private lemma lemma1_scalar {g D x u y z d q : ℝ}
    (hg : 0 ≤ g) (hg' : g ≤ 1/32) (hD : 0 < D)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hy : 0 ≤ y)
    (h1 : x ≤ z + d) (h2 : (1-g)*D*d ≤ u)
    (h3 : (1-g)*D*z ≤ (9/4)*g*D*x + y)
    (h4 : (1-g)*D*q ≤ g*u) :
    D*x ≤ 2*(u+y) ∧ D*(z+q) ≤ 6*g*u+2*y := by
  have hd : 0 < (1-g)*D := mul_pos (by linarith) hD
  have hh := mul_le_mul_of_nonneg_left h1 hd.le
  have hx' : D*x ≤ 2*(u+y) := by
    have hb := mul_nonneg (show 0 ≤ D*x by positivity)
      (show 0 ≤ 1/2 - (13/4)*g by linarith)
    nlinarith
  refine ⟨hx', ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < 1-g by linarith)
  have hn := mul_le_mul_of_nonneg_left hx' (show 0 ≤ (9/4)*g by positivity)
  have hcu := mul_nonneg (show 0 ≤ g*u by positivity)
    (show 0 ≤ 1/2 - 6*g by linarith)
  have hcy := mul_nonneg hy (show 0 ≤ 1 - (13/2)*g by linarith)
  nlinarith

/-- Rowwise first-order expansion (Lemma 1), on the task's spectral event.
Both inequalities are multiplied by the positive population gap. -/
lemma lemma1 (hA : A.IsHermitian) (hT : T.IsHermitian)
    (w : Window n r) (a : Eigenbasis A) (t : Eigenbasis T)
    {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1/32)
    (hD : 0 < gap w t) (hE : ‖A - T‖ ≤ g * gap w t)
    (K : Mat r r)
    (hK : ((block w a)ᵀ * block w t) * K = 1)
    (hc : ‖K * (((block w a)ᵀ * block w t) * diagonal (evals w a) -
      diagonal (evals w a) * ((block w a)ᵀ * block w t))‖ ≤ (9/4)*g*gap w t)
    (m : Fin n) :
    let U := block w a
    let V := block w t
    let X := U * (Uᵀ * V)
    gap w t * rowNorm X m ≤ 2 * (rowNorm (A * V) m + rowNorm (A * (X - V)) m) ∧
    gap w t * rowNorm (X - A * V * invDiag (evals w t)) m ≤
      6*g*rowNorm (A * V) m + 2*rowNorm (A * (X - V)) m := by
  dsimp
  let U := block w a
  let V := block w t
  let H := Uᵀ * V
  let X := U * H
  let D := gap w t
  let L := diagonal (evals w a)
  let L' := invDiag (evals w a)
  let T' := invDiag (evals w t)
  let C := K * (H * L - L * H)
  let Y := A * (X - V)
  let F := A * V
  have hd : 0 < (1-g)*D := mul_pos (by linarith) hD
  have heq : D - g*D = (1-g)*D := by ring
  have hlam (j : Fin r) : (1-g)*D ≤ |evals w a j| := by
    rw [← heq]
    exact diag_lower hA hT hE j
  have h1 : L * L' = 1 := diag_mul_inv fun j => by
    have h := hd.trans_le (hlam j)
    exact abs_pos.mp h
  have hinv := inv_diag_le hd hlam
  have hinv' : ‖L' - T'‖ ≤ g / ((1-g)*D) := by
    have h := inv_diag_diff hd hD (show 0 ≤ g*D by positivity) hlam (gap_abs w t)
      (fun j => (weyl hA hT a t (w.index j)).trans hE)
    refine h.trans_eq ?_
    change g * D / ((1-g)*D*D) = g / ((1-g)*D)
    field_simp
  have hcomm : X*C = U*(H*L - L*H) := by
    dsimp [X,C]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc U H K, hK, Matrix.mul_one]
  have hU : A * U = U * L := block_eigen w a
  have hid : X - F*L' = (X*C + Y)*L' := by
    have hleft : X*C + Y = X*L - F := by
      rw [hcomm]
      change U * (H * L - L * H) + A * (U * H - V) = U * H * L - A * V
      rw [Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc A, hU]
      simp only [Matrix.mul_assoc]
      abel
    rw [hleft, Matrix.sub_mul, Matrix.mul_assoc X, h1, Matrix.mul_one]

  have hz : (1-g)*D*rowNorm (X - F*L') m ≤
      (9/4)*g*D*rowNorm X m + rowNorm Y m := by
    have h := row_mul (X*C + Y) L' m
    rw [← hid] at h
    have hh : rowNorm (X*C + Y) m ≤ rowNorm X m * ((9/4)*g*D) + rowNorm Y m :=
      (row_add (X*C) Y m).trans <|
      add_le_add_left ((row_mul X C m).trans
        (mul_le_mul_of_nonneg_left hc (row_nonneg _ _))) _
    have h' := h.trans (mul_le_mul hh hinv (norm_nonneg _) (add_nonneg
      (mul_nonneg (row_nonneg X m) (show 0 ≤ (9/4)*g*D by positivity)) (row_nonneg Y m)))
    rw [← div_eq_mul_inv] at h'
    have hm := (le_div_iff₀ hd).mp h'
    linear_combination hm
  have hf : (1-g)*D*rowNorm (F*L') m ≤ rowNorm F m := by
    have h := (row_mul F L' m).trans (mul_le_mul_of_nonneg_left hinv (row_nonneg _ _))
    rw [← div_eq_mul_inv] at h
    exact (mul_comm _ _).trans_le ((le_div_iff₀ hd).mp h)
  have hq : (1-g)*D*rowNorm (F*(L'-T')) m ≤ g*rowNorm F m := by
    have h := (row_mul F (L'-T') m).trans (mul_le_mul_of_nonneg_left hinv' (row_nonneg _ _))
    rw [← mul_div_assoc, mul_comm (rowNorm F m) g] at h
    exact (mul_comm _ _).trans_le ((le_div_iff₀ hd).mp h)
  have hx := row_add (X-F*L') (F*L') m
  rw [sub_add_cancel] at hx
  obtain ⟨hfirst, hsecond⟩ := lemma1_scalar hg hg' hD
    (row_nonneg X m) (row_nonneg F m) (row_nonneg Y m) hx hf hz hq
  refine ⟨hfirst, ?_⟩
  have he : X - F*T' = (X-F*L') + F*(L'-T') := by rw [Matrix.mul_sub]; abel
  rw [show U * (Uᵀ * V) - A * V * T' = X - F*T' by rfl, he]
  exact (mul_le_mul_of_nonneg_left (row_add _ _ m) hD.le).trans hsecond

end DeterministicBounds

section LemmaThree
variable {n r : ℕ} [NeZero n] [NeZero r]
variable {A T : Mat n n} {w : Window n r} {t : Eigenbasis T}

def kappa (w : Window n r) (t : Eigenbasis T) : ℝ :=
  ‖diagonal (evals w t)‖ / gap w t

lemma kappa_ge_one (hD : 0 < gap w t) : 1 ≤ kappa w t := by
  rw [kappa, le_div_iff₀ hD, one_mul]
  let j : Fin r := Classical.choice inferInstance
  exact (gap_abs w t j).trans (abs_le_diag _ _)

lemma kappa_mul_gap (hD : 0 < gap w t) :
    kappa w t * gap w t = ‖diagonal (evals w t)‖ :=
  div_mul_cancel₀ _ hD.ne'

lemma block_frob {A : Mat n n} (w : Window n r) (a : Eigenbasis A) :
    frob (block w a) = Real.sqrt r := by
  rw [← frob_transpose]
  have h (j : Fin r) : rowNorm (block w a)ᵀ j ^ 2 = 1 := by
    rw [row_sq]
    have he := congrFun (congrFun (block_orthonormal w a) j) j
    simpa [Matrix.mul_apply, pow_two] using he
  rw [frob]
  simp [h]

/-- Leave-one-out projection and the deterministic bounds (B.9)–(B.13). -/
lemma lemma3 (hA : A.IsHermitian) (hT : T.IsHermitian)
    (w : Window n r) (a : Eigenbasis A) (t : Eigenbasis T)
    {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1/32)
    (hD : 0 < gap w t) (hE : ‖A - T‖ ≤ g * gap w t)
    (hA1 : twoInf T ≤ g * gap w t) (hk : 32*kappa w t*g ≤ 1)
    (K : Mat r r)
    (hK : ((block w a)ᵀ * block w t) * K = 1) (hKnorm : ‖K‖ ≤ 16/15)
    (hc : ‖K * (((block w a)ᵀ * block w t) * diagonal (evals w a) -
      diagonal (evals w a) * ((block w a)ᵀ * block w t))‖ ≤ (9/4)*g*gap w t)
    (m : Fin n) (b : Eigenbasis (leave m A)) :
    let X := block w a * ((block w a)ᵀ * block w t)
    let Xm := proj w b * block w t
    let Vm := Xm - block w t
    ‖proj w a - proj w b‖ ≤ 3*kappa w t*rowNorm X m ∧
    rowNorm (A * (X-Xm)) m ≤ 3*kappa w t*twoInf A*rowNorm X m ∧
    gap w t*rowNorm X m ≤ 4*(rowNorm (A*block w t) m + rowNorm (A*Vm) m) ∧
    ‖Vm‖ ≤ 6*g ∧
    twoInf Vm ≤ 4*kappa w t*twoInf X + twoInf (block w t) := by
  dsimp
  let U := block w a
  let V := block w t
  let H := Uᵀ * V
  let X := U * H
  let Xm := proj w b * V
  let Vm := Xm - V
  let D := gap w t
  let κ := kappa w t
  let L := diagonal (evals w a)
  let C := K * (H*L - L*H)
  let R := A - leave m A
  have hk1 : 1 ≤ κ := kappa_ge_one hD
  have hk0 : 0 ≤ κ := by linarith
  have hgd : 0 ≤ g*D := mul_nonneg hg hD.le
  have hnear := leave_near hA m hE hA1
  have hrows := noise_rows hE hA1
  have hL : ‖L‖ ≤ (κ+g)*D := by
    have h := norm_add_le (L - diagonal (evals w t)) (diagonal (evals w t))
    rw [sub_add_cancel, ← kappa_mul_gap hD (w := w) (t := t)] at h
    have hd := (diag_diff (w := w) (a := a) (t := t) hA hT).trans hE
    change ‖L - diagonal (evals w t)‖ ≤ g*D at hd
    linarith
  have hAX : A*X = X*L - X*C := by
    have hc' : X*C = U*(H*L - L*H) := by
      dsimp [X,C]
      rw [← Matrix.mul_assoc, Matrix.mul_assoc U H K, hK, Matrix.mul_one]
    have he : A*U = U*L := block_eigen w a
    rw [hc']
    change A*(U*H) = (U*H)*L - U*(H*L - L*H)
    rw [← Matrix.mul_assoc A, he, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    abel
  have hAXn : rowNorm (A*X) m ≤ ((κ+4*g)*D)*rowNorm X m := by
    rw [hAX]
    have hl := (row_mul X L m).trans (mul_le_mul_of_nonneg_left hL (row_nonneg X m))
    have hc' := (row_mul X C m).trans (mul_le_mul_of_nonneg_left hc (row_nonneg X m))
    have ht := row_sub (X*L) (X*C) m
    nlinarith [mul_nonneg hgd (row_nonneg X m)]
  have hres : ‖R*X‖ ≤ (6/5)*κ*D*rowNorm X m := by
    have ht := leave_residual hA m X
    change ‖R*X‖ ≤ _ at ht
    have hrow := (row_le_twoInf A m).trans hrows
    have hb := mul_le_mul_of_nonneg_right hrow (row_nonneg X m)
    have hcoef : (κ+6*g)*D ≤ (6/5)*κ*D := by
      exact mul_le_mul_of_nonneg_right (by linarith) hD.le
    exact (ht.trans (by nlinarith only [hAXn, hb] : _ ≤ ((κ+6*g)*D)*rowNorm X m)).trans
      (mul_le_mul_of_nonneg_right hcoef (row_nonneg X m))
  have hproj : ‖proj w a - proj w b‖ ≤ 3*κ*rowNorm X m := by
    have hd : 0 < D-g*D-5*g*D := by
      have hh : 0 < 1-6*g := by linarith
      nlinarith [mul_pos hh hD]
    have hp := projector_bound hA (leave_hermitian hA m) hT w a b t
      hE hnear hd (by change D-g*D-5*g*D+g*D+5*g*D ≤ D; ring_nf; rfl)
    have hRK : (leave m A - A) * U = -(R*X*K) := by
      rw [show leave m A - A = -R by dsimp [R]; abel, Matrix.neg_mul]
      congr 1
      have hK' : H*K = 1 := hK
      dsimp [X]
      simp only [Matrix.mul_assoc, hK', Matrix.mul_one]
    rw [hRK, norm_neg] at hp
    have hnum := (op_mul (R*X) K).trans <|
      mul_le_mul hres hKnorm (norm_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hk0) hD.le) (row_nonneg X m))
    refine hp.trans ((div_le_div_of_nonneg_right hnum hd.le).trans ?_)
    apply (div_le_iff₀ hd).mpr
    have hcoef : (6/5)*D*(16/15) ≤ 3*(D-g*D-5*g*D) := by
      nlinarith [mul_nonneg (show 0 ≤ 1/32-g by linarith) hD.le]
    nlinarith only [mul_le_mul_of_nonneg_right hcoef (mul_nonneg hk0 (row_nonneg X m))]
  have hpX : ‖X-Xm‖ ≤ 3*κ*rowNorm X m := by
    rw [show X-Xm = (proj w a - proj w b)*V by rw [Matrix.sub_mul, proj_action]]
    exact (op_mul _ _).trans (by simpa [V, block_norm] using hproj)
  have hsecond : rowNorm (A*(X-Xm)) m ≤ 3*κ*twoInf A*rowNorm X m := by
    have hh := (row_mul A (X-Xm) m).trans
      (mul_le_mul (row_le_twoInf A m) hpX (norm_nonneg _) (twoInf_nonneg _))
    convert hh using 1
    ring
  have hb11 : D*rowNorm X m ≤ 4*(rowNorm (A*V) m + rowNorm (A*Vm) m) := by
    have hf := (lemma1 hA hT w a t hg hg' hD hE K hK hc m).1
    have hx : A * (X - V) = A*(X-Xm) + A*Vm := by
      rw [← Matrix.mul_add]
      congr 1
      dsimp [Vm]; abel
    change D*rowNorm X m ≤ 2*(rowNorm (A*V) m + rowNorm (A*(X-V)) m) at hf
    rw [hx] at hf
    have hcoef : 3*κ*twoInf A ≤ D/4 := by
      have hh := mul_le_mul_of_nonneg_left hrows (show 0 ≤ 3*κ by positivity)
      have hgk := mul_le_mul_of_nonneg_right hk hD.le
      change 32*κ*g*D ≤ 1*D at hgk
      nlinarith
    have hsmall := hsecond.trans (mul_le_mul_of_nonneg_right hcoef (row_nonneg X m))
    linarith [row_add (A*(X-Xm)) (A*Vm) m]
  have hV : ‖Vm‖ ≤ 6*g := by
    have hid : Vm = (proj w b - proj w t)*V := by
      rw [Matrix.sub_mul]
      change proj w b * V - V = proj w b * V - proj w t * block w t
      rw [proj_action w t t, block_orthonormal, Matrix.mul_one]
    rw [hid]
    have hd : 0 < D - 5*g*D := by
      nlinarith [mul_nonneg (show 0 ≤ 1/32-g by linarith) hD.le]
    have hp := population_projector (leave_hermitian hA m) hT w b t hnear hd
    refine (op_mul _ _).trans ((by simpa [V, block_norm] using hp : _ ≤ _).trans ?_)
    apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg (show 0 ≤ 1-30*g by linarith) hgd]
  have hVrow : twoInf Vm ≤ 4*κ*twoInf X + twoInf V := by
    have hsum : Xm - V = (- (X-Xm) + X) + (-V) := by abel
    have h := twoInf_add (- (X-Xm) + X) (-V)
    rw [← hsum] at h
    have h' := twoInf_add (- (X-Xm)) X
    have hp : twoInf (-(X-Xm)) ≤ 3*κ*rowNorm X m :=
      (twoInf_le_op _).trans (by simpa only [norm_neg] using hpX)
    have hVn : twoInf (-V) ≤ twoInf V := twoInf_le fun j => (row_neg V j).trans_le (row_le_twoInf V j)
    have ha := mul_le_mul_of_nonneg_left (row_le_twoInf X m) (show 0 ≤ 3*κ by positivity)
    nlinarith only [h, h', hp, hVn, ha,
      mul_nonneg (show 0 ≤ κ-1 by linarith) (twoInf_nonneg X)]
  exact ⟨hproj, hsecond, hb11, hV, hVrow⟩

end LemmaThree

instance matrixMeasurableSpace {m n : ℕ} : MeasurableSpace (Mat m n) := borel _

instance matrixBorelSpace {m n : ℕ} : BorelSpace (Mat m n) := ⟨rfl⟩

section Probability

open Set

variable {n r : ℕ} [NeZero n] [NeZero r]
variable {Ω : Type*} [MeasurableSpace Ω]

def population (μ : Measure Ω) (A : Ω → Mat n n) : Mat n n :=
  fun i j => ∫ ω, A ω i j ∂μ

lemma population_hermitian (μ : Measure Ω) (A : Ω → Mat n n)
    (h : ∀ ω, (A ω).IsHermitian) : (population μ A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  apply integral_congr_ae
  filter_upwards with ω
  have hs : (A ω)ᵀ = A ω := (Matrix.conjTranspose_eq_transpose_of_trivial _).symm.trans (h ω).eq
  exact congrFun (congrFun hs i) j

def nearSet (T : Mat n n) (d : ℝ) : Set (Mat n n) :=
  {M | M.IsHermitian ∧ ‖M - T‖ ≤ d / 4}

lemma measurable_nearSet (T : Mat n n) (d : ℝ) : MeasurableSet (nearSet T d) := by
  have hs : MeasurableSet {M : Mat n n | Mᵀ = M} :=
    measurableSet_eq_fun continuous_id.matrix_transpose.measurable measurable_id
  have hb : MeasurableSet {M : Mat n n | ‖M - T‖ ≤ d/4} :=
    measurableSet_le ((continuous_id.sub continuous_const).norm.measurable) measurable_const
  change MeasurableSet ({M : Mat n n | M.IsHermitian} ∩ {M | ‖M - T‖ ≤ d/4})
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hs.inter hb

def nearProjector (T : Mat n n) (w : Window n r) (t : Eigenbasis T) (M : Mat n n) : Mat n n := by
  classical
  exact if h : M ∈ nearSet T (gap w t) then proj w (eigenbasis h.1) else 0

lemma nearProjector_eq {T M : Mat n n} (hT : T.IsHermitian)
    (w : Window n r) (t : Eigenbasis T) (b : Eigenbasis M) (hD : 0 < gap w t)
    (hM : M ∈ nearSet T (gap w t)) :
    nearProjector T w t M = proj w b := by
  rw [nearProjector, dif_pos hM]
  have h := projector_bound hM.1 hM.1 hT w (eigenbasis hM.1) b t hM.2 hM.2
    (show 0 < gap w t / 2 by positivity)
    (show gap w t / 2 + gap w t / 4 + gap w t / 4 ≤ gap w t by linarith)
  have hh : ‖proj w (eigenbasis hM.1) - proj w b‖ ≤ 0 := by simpa using h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)

lemma measurable_nearProjector {T : Mat n n} (hT : T.IsHermitian)
    (w : Window n r) (t : Eigenbasis T) (hD : 0 < gap w t) :
    Measurable (nearProjector T w t) := by
  let S := nearSet T (gap w t)
  let F : S → Mat n n := fun M => proj w (eigenbasis M.property.1)
  let c : ℝ≥0 := ⟨(gap w t / 2)⁻¹, inv_nonneg.mpr (by positivity)⟩
  have hf : Continuous F := by
    apply (LipschitzWith.of_dist_le_mul (K := c) ?_).continuous
    intro M N
    change dist (F M) (F N) ≤ (c:ℝ) * dist (M:Mat n n) (N:Mat n n)
    rw [dist_eq_norm, dist_eq_norm]
    have hp := projector_bound M.property.1 N.property.1 hT w
      (eigenbasis M.property.1) (eigenbasis N.property.1) t M.property.2 N.property.2
      (show 0 < gap w t / 2 by positivity)
      (show gap w t / 2 + gap w t / 4 + gap w t / 4 ≤ gap w t by linarith)
    refine hp.trans ?_
    rw [div_eq_mul_inv, mul_comm]
    have hnorm := op_mul (N.val - M.val) (block w (eigenbasis M.property.1))
    rw [block_norm, mul_one, op_sub_comm N.val M.val] at hnorm
    exact mul_le_mul_of_nonneg_left hnorm c.property
  intro E hE
  classical
  have he : nearProjector T w t ⁻¹' E =
      Subtype.val '' (F ⁻¹' E) ∪ (if (0 : Mat n n) ∈ E then Sᶜ else ∅) := by
    classical
    ext M
    by_cases hm : M ∈ S
    · have hnot : M ∉ Sᶜ := by simpa using hm
      have hi : M ∈ Subtype.val '' (F ⁻¹' E) ↔ F ⟨M,hm⟩ ∈ E := by
        constructor
        · rintro ⟨⟨N,hN⟩, hNE, rfl⟩
          exact hNE
        · intro h; exact ⟨⟨M,hm⟩,h,rfl⟩
      change nearProjector T w t M ∈ E ↔ _
      rw [nearProjector, dif_pos hm]
      change F ⟨M,hm⟩ ∈ E ↔ _
      rw [Set.mem_union, hi]
      split_ifs <;> simp [hnot]
    · have hnot : M ∉ Subtype.val '' (F ⁻¹' E) := by
        rintro ⟨⟨N,hN⟩, _, rfl⟩
        exact hm hN
      change nearProjector T w t M ∈ E ↔ _
      rw [nearProjector, dif_neg hm]
      by_cases h0 : (0 : Mat n n) ∈ E <;> simp [h0, hnot, hm]
  rw [he]
  apply MeasurableSet.union ((measurable_nearSet T _).subtype_image (hf.measurable hE))
  split_ifs
  · exact (measurable_nearSet T _).compl
  · exact MeasurableSet.empty

/-- Hypotheses on the modulus in A4. At zero the ratio condition uses its
positive-domain meaning, thereby including the moduli used in the paper. -/
structure RowModulus (φ : ℝ → ℝ) : Prop where
  continuous : ContinuousOn φ (Ici 0)
  monotone : MonotoneOn φ (Ici 0)
  zero : φ 0 = 0
  ratio : AntitoneOn (fun x => φ x / x) (Ioi 0)

lemma RowModulus.nonneg {φ : ℝ → ℝ} (h : RowModulus φ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ φ x := h.zero ▸ h.monotone (by simp) hx hx

def rowRadius (φ : ℝ → ℝ) (D : ℝ) (W : Mat n r) : ℝ :=
  D * twoInf W * φ (frob W / (Real.sqrt n * twoInf W))

lemma rowRatio_le_one (W : Mat n r) :
    frob W / (Real.sqrt n * twoInf W) ≤ 1 := by
  have hn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n)))
  by_cases hz : twoInf W = 0
  · simp [hz]
  apply (div_le_iff₀ (mul_pos hn (lt_of_le_of_ne (twoInf_nonneg W) (Ne.symm hz)))).mpr
  simpa using frob_le_rows W

lemma rowRadius_one {φ : ℝ → ℝ} (hφ : RowModulus φ) {D : ℝ} (hD : 0 ≤ D) (W : Mat n r) :
    rowRadius φ D W ≤ D * φ 1 * twoInf W := by
  have ht := hφ.monotone (show 0 ≤ frob W / (Real.sqrt n * twoInf W) from
    div_nonneg (frob_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (twoInf_nonneg W)))
    (show (0:ℝ) ≤ 1 by norm_num) (rowRatio_le_one W)
  unfold rowRadius
  rw [mul_comm D (twoInf W), mul_assoc, mul_comm (twoInf W)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hD) (twoInf_nonneg _)

def leaveRadius (φ : ℝ → ℝ) (D g : ℝ) (W : Mat n r) : ℝ :=
  D * φ g * max (twoInf W) (frob W / (Real.sqrt n * g))

lemma continuous_leaveRadius (φ : ℝ → ℝ) (D g : ℝ) :
    Continuous (leaveRadius φ D g : Mat n r → ℝ) :=
  continuous_const.mul (continuous_twoInf.max (continuous_frob.div_const _))

/-- Equation (B.23), including the zero matrix. -/
lemma rowRadius_leave {φ : ℝ → ℝ} (hφ : RowModulus φ) {D g : ℝ}
    (hD : 0 ≤ D) (hg : 0 < g) (W : Mat n r) :
    rowRadius φ D W ≤ leaveRadius φ D g W := by
  let f := frob W
  let s := Real.sqrt (n : ℝ)
  let u := twoInf W
  have hs : 0 < s := Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n)))
  have hu : 0 ≤ u := twoInf_nonneg _
  have hf : 0 ≤ f := frob_nonneg _
  have hφg := hφ.nonneg hg.le
  change D*u*φ (f/(s*u)) ≤ D*φ g*max u (f/(s*g))
  by_cases hu0 : u = 0
  · rw [hu0, mul_zero, zero_mul]
    exact mul_nonneg (mul_nonneg hD hφg) (le_trans (by norm_num) (le_max_left 0 _))
  have hsu : 0 < s*u := mul_pos hs (lt_of_le_of_ne hu (Ne.symm hu0))
  by_cases hw : f/(s*u) ≤ g
  · have hm := hφ.monotone (div_nonneg hf hsu.le) hg.le hw
    calc
      _ ≤ D*u*φ g := mul_le_mul_of_nonneg_left hm (mul_nonneg hD hu)
      _ = D*φ g*u := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg hD hφg)
  · have hx := lt_of_not_ge hw
    have hm := hφ.ratio hg (hg.trans hx) hx.le
    dsimp at hm
    have hh := (div_le_iff₀ (hg.trans hx)).mp hm
    have he : u * (φ g / g * (f / (s*u))) = φ g * (f / (s*g)) := by
      field_simp [ne_of_gt hs, hg.ne', hu0]
    calc
      _ ≤ D*u*(φ g/g*(f/(s*u))) := mul_le_mul_of_nonneg_left hh (mul_nonneg hD hu)
      _ = D*φ g*(f/(s*g)) := by rw [mul_assoc D u, he, ← mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg hD hφg)

/-- Finite union bound in the form used by the two row concentration events. -/
lemma finite_row_event {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Fin n → Ω → Prop} (hP : ∀ m, MeasurableSet {ω | P m ω})
    {δ : ℝ} (h : ∀ m, 1-δ/n ≤ μ.real {ω | P m ω}) :
    MeasurableSet {ω | ∀ m, P m ω} ∧ 1-δ ≤ μ.real {ω | ∀ m, P m ω} := by
  have he : {ω | ∀ m, P m ω} = ⋂ m, {ω | P m ω} := by ext ω; simp
  have hme := he ▸ MeasurableSet.iInter hP
  refine ⟨hme, ?_⟩
  have hc : {ω | ∀ m, P m ω}ᶜ = ⋃ m, {ω | P m ω}ᶜ := by
    rw [he, compl_iInter]
  have hf (m : Fin n) : μ.real ({ω | P m ω}ᶜ) ≤ δ/n := by
    rw [measureReal_compl (hP m), probReal_univ]
    linarith [h m]
  have hf' := (measureReal_iUnion_fintype_le (μ := μ) (fun m : Fin n => {ω | P m ω}ᶜ)).trans
    (Finset.sum_le_sum fun m _ => hf m)
  rw [← hc, measureReal_compl hme, probReal_univ] at hf'
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simpa [hn] using (show 1 - δ ≤ μ.real {ω | ∀ m, P m ω} by
    simp [hn, mul_div_cancel₀] at hf'; linarith)

/-- Independence permits applying a fixed-matrix tail bound to a random test matrix. -/
lemma independent_tail {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y)
    (hi : IndepFun X Y μ) {bad : Set (α × β)} (hbad : MeasurableSet bad)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ y, μ.real {ω | (X ω, y) ∈ bad} ≤ δ) :
    μ.real {ω | (X ω, Y ω) ∈ bad} ≤ δ := by
  have hlaw := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hi
  have hmap (y : β) :
      (μ.map X) ((fun x => (x,y)) ⁻¹' bad) ≤ ENNReal.ofReal δ := by
    have hm : Measurable (fun x : α => (x,y)) := measurable_id.prodMk measurable_const
    rw [Measure.map_apply hX (hbad.preimage hm)]
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal (h y)
  have hp : μ {ω | (X ω,Y ω) ∈ bad} ≤ ENNReal.ofReal δ := by
    change μ ((fun ω => (X ω,Y ω)) ⁻¹' bad) ≤ _
    rw [← Measure.map_apply (hX.prodMk hY) hbad, hlaw, Measure.prod_apply_symm hbad]
    calc
      _ ≤ ∫⁻ _ : β, ENNReal.ofReal δ ∂(μ.map Y) := lintegral_mono hmap
      _ = _ := by rw [lintegral_const, Measure.map_apply hY MeasurableSet.univ]; simp
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hp).trans_eq (ENNReal.toReal_ofReal hδ)

end Probability

section RowConcentration
open Set
variable {n r : ℕ} [NeZero n] [NeZero r] {Ω : Type*} [MeasurableSpace Ω]

def RowConcentration (μ : Measure Ω) (A : Ω → Mat n n) (T : Mat n n)
    (φ : ℝ → ℝ) (D δ : ℝ) : Prop :=
  ∀ (m : Fin n) (W : Mat n r),
    1 - δ/n ≤ μ.real {ω | rowNorm ((A ω - T)*W) m ≤ rowRadius φ D W}

lemma measurable_row_product {A : Ω → Mat n n} (hA : Measurable A)
    (T : Mat n n) (W : Mat n r) (m : Fin n) :
    Measurable (fun ω => rowNorm ((A ω - T)*W) m) :=
  ((continuous_row m).comp ((continuous_id.sub continuous_const).matrix_mul
    continuous_const)).measurable.comp hA

/-- The two rowwise estimates of Lemma 4, on a single measurable event. -/
lemma lemma4 {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → Mat n n}
    (hA : Measurable A) {T : Mat n n} (w : Window n r) (t : Eigenbasis T)
    {φ : ℝ → ℝ} (hφ : RowModulus φ) {δ : ℝ} (hD : 0 < gap w t)
    (h4 : RowConcentration (r := r) μ A T φ (gap w t) δ) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1-δ ≤ μ.real E ∧ ∀ ω ∈ E,
      twoInf ((A ω-T)*block w t) ≤ gap w t*φ 1*twoInf (block w t) ∧
      twoInf (A ω*block w t) ≤
        (‖diagonal (evals w t)‖ + gap w t*φ 1)*twoInf (block w t) := by
  let V := block w t
  let D := gap w t
  let P := fun (m : Fin n) ω => rowNorm ((A ω-T)*V) m ≤ D*φ 1*twoInf V
  have hP (m : Fin n) : MeasurableSet {ω | P m ω} :=
    measurableSet_le (measurable_row_product hA T V m) measurable_const
  have hp (m : Fin n) : 1-δ/n ≤ μ.real {ω | P m ω} :=
    (h4 m V).trans (measureReal_mono fun _ h => h.trans (rowRadius_one hφ hD.le V))
  obtain ⟨hm, hb⟩ := finite_row_event hP hp
  refine ⟨{ω | ∀ m, P m ω}, hm, hb, ?_⟩
  intro ω hω
  have hfirst := twoInf_le hω
  refine ⟨hfirst, ?_⟩
  have he : A ω*V = (A ω-T)*V + V*diagonal (evals w t) := by
    rw [← block_eigen w t, ← Matrix.add_mul, sub_add_cancel]
  rw [he]
  have hh := twoInf_add ((A ω-T)*V) (V*diagonal (evals w t))
  have ht := twoInf_mul V (diagonal (evals w t))
  linarith

def leaveTest {T : Mat n n} (w : Window n r) (t : Eigenbasis T) (m : Fin n)
    (M : Mat n n) : Mat n r :=
  nearProjector T w t (leave m M) * block w t - block w t

lemma measurable_leaveTest {T : Mat n n} (hT : T.IsHermitian)
    (w : Window n r) (t : Eigenbasis T) (hD : 0 < gap w t) (m : Fin n) :
    Measurable (leaveTest w t m) := by
  unfold leaveTest
  exact (((continuous_id.matrix_mul (continuous_const (y := block w t))).sub
    continuous_const).measurable.comp
    ((measurable_nearProjector hT w t hD).comp (continuous_leave m).measurable))

lemma row_mask (A T : Mat n n) (W : Mat n r) (m : Fin n) :
    rowNorm ((A - leave m A - T)*W) m = rowNorm ((A-T)*W) m := by
  unfold rowNorm
  congr 1
  funext j
  simp [Matrix.mul_apply, leave]

/-- The event E1 of Lemma 5. The inputs in A2 are the two masks with disjoint
supports, which retain exactly the two respective vectors of entries. -/
lemma lemma5_event {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → Mat n n}
    (hA : Measurable A) {T : Mat n n} (hT : T.IsHermitian)
    (w : Window n r) (t : Eigenbasis T) {φ : ℝ → ℝ} (hφ : RowModulus φ)
    {δ g : ℝ} (hδ : 0 ≤ δ) (hg : 0 < g) (hD : 0 < gap w t)
    (h2 : ∀ m, IndepFun (fun ω => A ω - leave m (A ω)) (fun ω => leave m (A ω)) μ)
    (h4 : RowConcentration (r := r) μ A T φ (gap w t) δ) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1-δ ≤ μ.real E ∧ ∀ ω ∈ E, ∀ m,
      rowNorm ((A ω-T)*leaveTest w t m (A ω)) m ≤
        leaveRadius φ (gap w t) g (leaveTest w t m (A ω)) := by
  let P := fun (m : Fin n) ω => rowNorm ((A ω - T)*leaveTest w t m (A ω)) m ≤
    leaveRadius φ (gap w t) g (leaveTest w t m (A ω))
  have hrows (m : Fin n) : MeasurableSet {ω | P m ω} ∧
      1-δ/n ≤ μ.real {ω | P m ω} := by
    let X : Ω → Mat n n := fun ω => A ω - leave m (A ω)
    let G : Mat n n → Mat n r := fun M => nearProjector T w t M * block w t - block w t
    let Y : Ω → Mat n r := fun ω => G (leave m (A ω))
    have hG : Measurable G := by
      exact ((continuous_id.matrix_mul (continuous_const (y := block w t))).sub
        continuous_const).measurable.comp (measurable_nearProjector hT w t hD)
    have hx : Measurable X := hA.sub ((continuous_leave m).measurable.comp hA)
    have hy : Measurable Y := hG.comp ((continuous_leave m).measurable.comp hA)
    let bad : Set (Mat n n × Mat n r) := {p |
      leaveRadius φ (gap w t) g p.2 < rowNorm ((p.1-T)*p.2) m}
    have hb₁ : Continuous (fun p : Mat n n × Mat n r => leaveRadius φ (gap w t) g p.2) :=
      (continuous_leaveRadius (n := n) (r := r) φ (gap w t) g).comp continuous_snd
    have hb₂ : Continuous (fun p : Mat n n × Mat n r => rowNorm ((p.1-T)*p.2) m) :=
      (continuous_row m).comp ((continuous_fst.sub continuous_const).matrix_mul continuous_snd)
    have hb : MeasurableSet bad := measurableSet_lt hb₁.measurable hb₂.measurable
    have hi : IndepFun X Y μ := (h2 m).comp measurable_id hG
    have hh (W : Mat n r) : μ.real {ω | (X ω,W) ∈ bad} ≤ δ/n := by
      have hm : MeasurableSet {ω | rowNorm ((A ω-T)*W) m ≤ rowRadius φ (gap w t) W} :=
        measurableSet_le (measurable_row_product hA T W m) measurable_const
      have hs : {ω | (X ω,W) ∈ bad} ⊆
          {ω | rowNorm ((A ω-T)*W) m ≤ rowRadius φ (gap w t) W}ᶜ := by
        intro ω hω
        change leaveRadius φ (gap w t) g W < rowNorm ((A ω - leave m (A ω) - T)*W) m at hω
        rw [row_mask] at hω
        exact not_le.mpr ((rowRadius_leave hφ hD.le hg W).trans_lt hω)
      refine (measureReal_mono hs).trans ?_
      rw [measureReal_compl hm, probReal_univ]
      linarith [h4 m W]
    have hbad := independent_tail hx hy hi hb (div_nonneg hδ (by positivity)) hh
    have he : {ω | (X ω,Y ω) ∈ bad} = {ω | P m ω}ᶜ := by
      ext ω
      change leaveRadius φ (gap w t) g (Y ω) <
        rowNorm ((A ω - leave m (A ω) - T)*Y ω) m ↔
        ¬ rowNorm ((A ω - T)*Y ω) m ≤ leaveRadius φ (gap w t) g (Y ω)
      rw [row_mask, not_le]
    have hmeas : MeasurableSet {ω | (X ω,Y ω) ∈ bad} := by
      change MeasurableSet ((fun ω => (X ω,Y ω)) ⁻¹' bad)
      exact hb.preimage (hx.prodMk hy)
    rw [he] at hmeas
    have hp : MeasurableSet {ω | P m ω} := by simpa using hmeas.compl
    rw [he, measureReal_compl hp, probReal_univ] at hbad
    exact ⟨hp, by linarith⟩
  obtain ⟨hm,hpr⟩ := finite_row_event (fun m => (hrows m).1) (fun m => (hrows m).2)
  exact ⟨{ω | ∀ m, P m ω}, hm, hpr, fun _ h => h⟩

/-- The deterministic simplification of E1 on the spectral event (B.21)–(B.24). -/
lemma lemma5_bound {A T : Mat n n} (w : Window n r) (t : Eigenbasis T)
    {X V : Mat n r} {φ : ℝ → ℝ} (hφ : RowModulus φ)
    {g : ℝ} (hg : 0 < g) (hD : 0 < gap w t)
    (m : Fin n) (hV : ‖V‖ ≤ 6*g)
    (hVrow : twoInf V ≤ 4*kappa w t*twoInf X + twoInf (block w t))
    (h : rowNorm ((A-T)*V) m ≤ leaveRadius φ (gap w t) g V) :
    rowNorm (A*V) m ≤ 6*g*twoInf T +
      gap w t*φ g*(4*kappa w t*twoInf X + 6*twoInf (block w t)) := by
  have hn : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n)))
  have hk : 0 ≤ kappa w t := zero_le_one.trans (kappa_ge_one hD)
  have hf := (frob_le_cols V).trans
    (mul_le_mul_of_nonneg_left hV (Real.sqrt_nonneg _))
  have hstar := frob_le_rows (block w t)
  rw [block_frob] at hstar
  simp only [Fintype.card_fin] at hf hstar
  have hrat : frob V / (Real.sqrt (n:ℝ)*g) ≤ 6*twoInf (block w t) := by
    apply (div_le_iff₀ (mul_pos hn hg)).mpr
    exact hf.trans (by
      convert mul_le_mul_of_nonneg_right hstar (show 0 ≤ 6*g by positivity) using 1
      ring)
  have hmax : max (twoInf V) (frob V / (Real.sqrt (n:ℝ)*g)) ≤
      4*kappa w t*twoInf X + 6*twoInf (block w t) := by
    apply max_le
    · linarith [twoInf_nonneg (block w t)]
    · linarith [mul_nonneg (show 0 ≤ 4*kappa w t by positivity) (twoInf_nonneg X)]
  have he : A*V = T*V + (A-T)*V := by rw [← Matrix.add_mul, add_sub_cancel]
  rw [he]
  have h1 := (row_mul T V m).trans
    (mul_le_mul (row_le_twoInf T m) hV (norm_nonneg _) (twoInf_nonneg _))
  have h2 := h.trans (mul_le_mul_of_nonneg_left hmax (mul_nonneg hD.le (hφ.nonneg hg.le)))
  have ha := row_add (T*V) ((A-T)*V) m
  linarith

end RowConcentration

section Conclusion
open Set
variable {n r : ℕ} [NeZero n] [NeZero r] {Ω : Type*} [MeasurableSpace Ω]

lemma gamma_pos {T : Mat n n} (w : Window n r) (t : Eigenbasis T) {g : ℝ}
    (hg : 0 ≤ g) (hD : 0 < gap w t) (hA1 : twoInf T ≤ g*gap w t) : 0 < g := by
  by_contra! hf
  have hg0 : g = 0 := le_antisymm hf hg
  rw [hg0, zero_mul] at hA1
  have hT : T = 0 := by
    ext i j
    have hi := (row_le_twoInf T i).trans hA1
    have he : WithLp.toLp 2 (T i) = 0 := norm_le_zero_iff.mp hi
    exact congrFun (congrArg (WithLp.ofLp) he) j
  have he := block_eigen w t
  have hleft : T * block w t = 0 :=
    (congrArg (fun M : Mat n n => M * block w t) hT).trans (Matrix.zero_mul _)
  have hz0 : (0 : Mat n r) = block w t * diagonal (evals w t) := hleft.symm.trans he
  have hz := congrArg (fun M : Mat n r => (block w t)ᵀ * M) hz0
  change (block w t)ᵀ * 0 = (block w t)ᵀ * (block w t * diagonal (evals w t)) at hz
  rw [Matrix.mul_zero, ← Matrix.mul_assoc, block_orthonormal, Matrix.one_mul] at hz
  let j : Fin r := Classical.choice inferInstance
  have hj := congrFun (congrFun hz j) j
  have hj' : evals w t j = 0 := by simpa using hj.symm
  have hh := gap_abs w t j
  rw [hj', abs_zero] at hh
  linarith

private lemma absorption {k g p q x u z v c : ℝ}
    (hk : 1 ≤ k) (hg : 0 ≤ g) (hgs : g ≤ 1/32) (hp : 0 ≤ p)
    (hpq : p ≤ q) (hkg : 32*k*g ≤ 1) (hkp : 32*k*p ≤ 1)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hfirst : x ≤ 4*((k+q)*u + (6*v + p*(4*k*x + 6*u))))
    (hsecond : z ≤ 6*g*(k+q)*u + 2*(6*k*g*x + (6*v + p*(4*k*x + 6*u))))
    (halign : c ≤ 5*g^2*x) :
    x+c ≤ 1024*((k+q)*u+v) ∧
    z+c ≤ 1024*(k*(k+q)*(g+p)*u+v) := by
  let a := (k+q)*u
  let e := g+p
  have ha : 0 ≤ a := mul_nonneg (by linarith) hu
  have he : 0 ≤ e := add_nonneg hg hp
  have hk0 : 0 ≤ k := by linarith
  have hb33 : x ≤ 56*a + 48*v := by
    have hh := mul_le_mul_of_nonneg_right hkp hx
    have hq := mul_le_mul_of_nonneg_right hpq hu
    have hku := mul_nonneg hk0 hu
    change x ≤ 56*((k+q)*u) + 48*v
    nlinarith only [hfirst, hh, hq, hku]
  have hg2 : 5*g^2 ≤ g := by nlinarith [mul_nonneg hg (show 0 ≤ 1-5*g by linarith)]
  have hc := halign.trans (mul_le_mul_of_nonneg_right hg2 hx)
  have hc' := hc.trans (by nlinarith only
    [mul_le_mul_of_nonneg_right hgs hx, hx] : _ ≤ x)
  constructor
  · linarith
  · have hke : k*e ≤ 1/16 := by dsimp [e]; nlinarith only [hkg,hkp]
    have h1 : e ≤ k*e := by simpa [one_mul] using mul_le_mul_of_nonneg_right hk he
    have h2 : 0 ≤ k*e := mul_nonneg hk0 he
    have hpu : p*u ≤ e*a := by
      have hpa : p ≤ e*(k+q) := by
        dsimp [e]
        nlinarith [mul_nonneg (add_nonneg hg hp) (show 0 ≤ k+q-1 by linarith)]
      simpa [a, mul_assoc] using mul_le_mul_of_nonneg_right hpa hu
    have hga : g*a ≤ e*a := mul_le_mul_of_nonneg_right (by dsimp [e]; linarith) ha
    have hcx : g*x ≤ k*e*x :=
      mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right hp).trans h1) hx
    have hzx : z+c ≤ 18*e*a + 13*(k*e)*x + 12*v := by
      dsimp [e,a] at *
      nlinarith only [hsecond,hc,hpu,hga,hcx,mul_nonneg (mul_nonneg hk0 hp) hx]
    have hxa := mul_le_mul_of_nonneg_left hb33 (show 0 ≤ 13*(k*e) by positivity)
    have hvv := mul_le_mul_of_nonneg_right hke hv
    have haa := mul_le_mul_of_nonneg_right h1 ha
    have hn := mul_nonneg h2 ha
    dsimp [e,a] at *
    nlinarith only [hzx,hxa,hvv,haa,hn,hv]

/-- The estimates (B.25)–(B.33) and the final first-order decomposition,
on the intersection of the three events. -/
lemma on_good_event {A T : Mat n n} (hA : A.IsHermitian) (hT : T.IsHermitian)
    (w : Window n r) (a : Eigenbasis A) (t : Eigenbasis T)
    {φ : ℝ → ℝ} (hφ : RowModulus φ) {g : ℝ} (hg : 0 < g)
    (hD : 0 < gap w t) (hA1 : twoInf T ≤ g*gap w t)
    (hsmall : 32*kappa w t*max g (φ g) ≤ 1)
    (hE : ‖A-T‖ ≤ g*gap w t)
    (hfour₁ : twoInf ((A-T)*block w t) ≤ gap w t*φ 1*twoInf (block w t))
    (hfour₂ : twoInf (A*block w t) ≤
      (‖diagonal (evals w t)‖ + gap w t*φ 1)*twoInf (block w t))
    (hfive : ∀ m, rowNorm ((A-T)*leaveTest w t m A) m ≤
      leaveRadius φ (gap w t) g (leaveTest w t m A))
    (s : SVD ((block w a)ᵀ * block w t)) :
    let U := block w a
    let V := block w t
    let D := gap w t
    let κ := kappa w t
    let F := A*V*invDiag (evals w t)
    twoInf U ≤ 1024*((κ+φ 1)*twoInf V + g*twoInf T/D) ∧
    twoInf (U*s.sign-F) ≤ 1024*(κ*(κ+φ 1)*(g+φ g)*twoInf V + g*twoInf T/D) ∧
    twoInf (U*s.sign-V) ≤ twoInf (U*s.sign-F) + φ 1*twoInf V := by
  dsimp
  let U := block w a
  let V := block w t
  let X := U*(Uᵀ*V)
  let F := A*V*invDiag (evals w t)
  let D := gap w t
  let κ := kappa w t
  let x := twoInf X
  let u := twoInf V
  let v := g*twoInf T/D
  let p := φ g
  let q := φ 1
  have hk := kappa_ge_one (w := w) (t := t) hD
  have hk0 : 0 ≤ κ := zero_le_one.trans hk
  have hP : 0 ≤ p := hφ.nonneg hg.le
  have hkg := (mul_le_mul_of_nonneg_left (le_max_left g p) (show 0 ≤ 32*κ by positivity)).trans hsmall
  have hkp := (mul_le_mul_of_nonneg_left (le_max_right g p) (show 0 ≤ 32*κ by positivity)).trans hsmall
  have hg' : g ≤ 1/32 := by
    have hh := mul_le_mul_of_nonneg_right hk hg.le
    linarith only [hkg, hh]
  have hPQ : p ≤ q := hφ.monotone hg.le (by norm_num : (0:ℝ) ≤ 1) (by linarith)
  obtain ⟨hs, K, hK, _, hKn, hC⟩ := lemma2 hA hT w a t hg.le hg' hD hE s
  have hArow := noise_rows hE hA1
  have hFrow (m : Fin n) : rowNorm (A*V) m ≤ (κ+q)*D*u := by
    have hh := (row_le_twoInf (A*V) m).trans hfour₂
    rw [← kappa_mul_gap (w := w) (t := t) hD] at hh
    convert hh using 1
    dsimp [D, κ, q, u, V]
    ring
  have hrow (m : Fin n) :
      D*rowNorm X m ≤ 4*((κ+q)*D*u + (6*g*twoInf T + D*p*(4*κ*x+6*u))) ∧
      D*rowNorm (X-F) m ≤
        6*g*((κ+q)*D*u) + 2*(6*κ*g*D*x + (6*g*twoInf T + D*p*(4*κ*x+6*u))) := by
    let b := eigenbasis (leave_hermitian hA m)
    let Xm := proj w b * V
    let Vm := Xm - V
    have hn : leave m A ∈ nearSet T D := by
      refine ⟨leave_hermitian hA m, (leave_near hA m hE hA1).trans ?_⟩
      change 5*g*D ≤ D/4
      nlinarith [mul_nonneg (show 0 ≤ 1/32-g by linarith) hD.le]
    have he : leaveTest w t m A = Vm := by
      unfold leaveTest
      rw [nearProjector_eq hT w t b hD hn]
    obtain ⟨_, hm1, hm2, hm3, hm4⟩ := lemma3 hA hT w a t hg.le hg' hD hE hA1
      hkg K hK hKn hC m b
    have hp := hfive m
    rw [he] at hp
    have hm5 := lemma5_bound w t hφ hg hD m hm3 hm4 hp
    have hf := hFrow m
    constructor
    · linarith only [hm2, hm5, hf]
    · have hdecomp : A * (X - V) = A * (X - Xm) + A * Vm := by
        rw [← Matrix.mul_add]; congr 1; dsimp [Vm]; abel
      have hl := (lemma1 hA hT w a t hg.le hg' hD hE K hK hC m).2
      change D*rowNorm (X-F) m ≤ 6*g*rowNorm (A*V) m + 2*rowNorm (A*(X-V)) m at hl
      rw [hdecomp] at hl
      have hnear1 := (row_add (A*(X-Xm)) (A*Vm) m)
      have hnear2 : rowNorm (A*(X-Xm)) m ≤ 6*κ*g*D*x := by
        have hb : 0 ≤ 2*g*D := by positivity
        have hrowsprod := mul_le_mul hArow (row_le_twoInf X m) (row_nonneg X m) hb
        calc
          _ ≤ 3*κ*twoInf A*rowNorm X m := hm1
          _ = 3*κ*(twoInf A*rowNorm X m) := mul_assoc _ _ _
          _ ≤ 3*κ*(2*g*D*x) := mul_le_mul_of_nonneg_left hrowsprod (by positivity)
          _ = _ := by ring
      have hh := mul_le_mul_of_nonneg_left hf (show 0 ≤ 6*g by positivity)
      linarith only [hl, hnear1, hnear2, hm5, hh]
  have hz1 : x ≤ 4*((κ+q)*u+(6*v+p*(4*κ*x+6*u))) := by
    apply le_of_mul_le_mul_left _ hD
    have h := twoInf_le (fun m => (le_div_iff₀ hD).mpr
      ((mul_comm _ _).trans_le (hrow m).1))
    have he := (le_div_iff₀ hD).mp h
    dsimp [x, v]
    convert he using 1 <;> (field_simp [show D ≠ 0 from hD.ne'] <;> ring)
  have hz2 : twoInf (X-F) ≤ 6*g*(κ+q)*u + 2*(6*κ*g*x + (6*v+p*(4*κ*x+6*u))) := by
    apply le_of_mul_le_mul_left _ hD
    have h := twoInf_le (fun m => (le_div_iff₀ hD).mpr
      ((mul_comm _ _).trans_le (hrow m).2))
    have he := (le_div_iff₀ hD).mp h
    dsimp [v]
    convert he using 1 <;> (field_simp [show D ≠ 0 from hD.ne'] <;> ring)
  let c := twoInf (U*s.sign-X)
  have hc : c ≤ 5*g^2*x := alignment_rows hK hKn hg.le hs
  have hv : 0 ≤ v := div_nonneg (mul_nonneg hg.le (twoInf_nonneg T)) hD.le
  obtain ⟨hb1,hb2⟩ := absorption hk hg.le hg' hP hPQ hkg hkp
    (twoInf_nonneg X) (twoInf_nonneg V) hv hz1 hz2 hc
  have hrowU : twoInf U ≤ x+c := by
    apply twoInf_le
    intro m
    rw [← row_orthogonal U s.sign s.sign_orth]
    have ha := row_add X (U*s.sign-X) m
    rw [add_sub_cancel] at ha
    exact ha.trans (add_le_add (row_le_twoInf X m) (row_le_twoInf _ m))
  have hrowF : twoInf (U*s.sign-F) ≤ twoInf (X-F)+c := by
    have ha := twoInf_add (X-F) (U*s.sign-X)
    rw [show X-F+(U*s.sign-X) = U*s.sign-F by abel] at ha
    exact ha
  refine ⟨hrowU.trans hb1, hrowF.trans hb2, ?_⟩
  have ht : diagonal (evals w t) * invDiag (evals w t) = 1 :=
    diag_mul_inv fun j => abs_pos.mp (hD.trans_le (gap_abs w t j))
  have hpop : (T*V)*invDiag (evals w t) = V := by
    rw [show T*V = V*diagonal (evals w t) from block_eigen w t, Matrix.mul_assoc, ht, Matrix.mul_one]
  have hf : F-V = (A-T)*V*invDiag (evals w t) := by
    rw [Matrix.sub_mul, Matrix.sub_mul, hpop]
  have hfirst : twoInf (F-V) ≤ q*u := by
    rw [hf]
    have hInv := inv_diag_le hD (gap_abs w t)
    have hh := (twoInf_mul ((A-T)*V) (invDiag (evals w t))).trans
      (mul_le_mul hfour₁ hInv (norm_nonneg _) (mul_nonneg (mul_nonneg hD.le (hφ.nonneg (by norm_num))) (twoInf_nonneg V)))
    exact hh.trans_eq (by change D*q*u*D⁻¹ = q*u; field_simp [show D ≠ 0 from hD.ne'])
  have htotal := twoInf_add (U*s.sign-F) (F-V)
  rw [sub_add_sub_cancel] at htotal
  linarith

lemma inter_prob {μ : Measure Ω} [IsProbabilityMeasure μ] {E F : Set Ω}
    (hE : MeasurableSet E) (hF : MeasurableSet F) {d e : ℝ}
    (h₁ : 1-d ≤ μ.real E) (h₂ : 1-e ≤ μ.real F) :
    1-(d+e) ≤ μ.real (E ∩ F) := by
  have h := measureReal_union_le (μ := μ) Eᶜ Fᶜ
  rw [← Set.compl_inter, measureReal_compl (hE.inter hF),
    measureReal_compl hE, measureReal_compl hF, probReal_univ] at h
  linarith

/-- Theorem 2.1 of Abbe, Fan, Wang and Zhong, with a universal constant 1024
for the two bounds written with an absolute implicit constant in the paper.
The measurable event works for every choice of ordered sample eigenbasis.
The sign evaluates a chosen SVD as in (2.5). -/
theorem theorem_2_1 (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → Mat n n)
    (hMeas : Measurable A) (hSym : ∀ ω, (A ω).IsHermitian)
    (w : Window n r) (t : Eigenbasis (population μ A)) (hGap : 0 < gap w t)
    (g δ₀ δ₁ : ℝ) (hg : 0 ≤ g) (_hδ₀ : δ₀ ∈ Ioo (0:ℝ) 1)
    (hδ₁ : δ₁ ∈ Ioo (0:ℝ) 1) (φ : ℝ → ℝ)
    (hA1 : twoInf (population μ A) ≤ g*gap w t)
    (hA2 : ∀ m, IndepFun (fun ω => A ω - leave m (A ω)) (fun ω => leave m (A ω)) μ)
    (hA3small : 32*kappa w t*max g (φ g) ≤ 1)
    (hA3 : 1-δ₀ ≤ μ.real {ω | ‖A ω-population μ A‖ ≤ g*gap w t})
    (hφ : RowModulus φ)
    (hA4 : RowConcentration (r := r) μ A (population μ A) φ (gap w t) δ₁) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1-δ₀-2*δ₁ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ a : Eigenbasis (A ω),
      let U := block w a
      let V := block w t
      let F := A ω*V*invDiag (evals w t)
      let D := gap w t
      let κ := kappa w t
      let Q := (Classical.choice (singularValueDecomposition (Uᵀ*V))).sign
      twoInf U ≤ 1024*((κ+φ 1)*twoInf V + g*twoInf (population μ A)/D) ∧
      twoInf (U*Q-F) ≤ 1024*(κ*(κ+φ 1)*(g+φ g)*twoInf V + g*twoInf (population μ A)/D) ∧
      twoInf (U*Q-V) ≤ twoInf (U*Q-F) + φ 1*twoInf V := by
  let T := population μ A
  let E₀ := {ω | ‖A ω-T‖ ≤ g*gap w t}
  have hm₀ : MeasurableSet E₀ :=
    measurableSet_le (hMeas.sub measurable_const).norm measurable_const
  have hT := population_hermitian μ A hSym
  have hg0 := gamma_pos w t hg hGap hA1
  obtain ⟨E₁, hm₁, hp₁, hv₁⟩ := lemma4 hMeas w t hφ hGap hA4
  obtain ⟨E₂, hm₂, hp₂, hv₂⟩ := lemma5_event hMeas hT w t hφ hδ₁.1.le hg0 hGap hA2 hA4
  have h := inter_prob (hm₀.inter hm₁) hm₂ (inter_prob hm₀ hm₁ hA3 hp₁) hp₂
  refine ⟨E₀ ∩ E₁ ∩ E₂, (hm₀.inter hm₁).inter hm₂, by linarith, ?_⟩
  intro ω hω a
  obtain ⟨h41,h42⟩ := hv₁ ω hω.1.2
  exact on_good_event (hSym ω) hT w a t hφ hg0 hGap hA1 hA3small hω.1.1
    h41 h42 (hv₂ ω hω.2) (Classical.choice (singularValueDecomposition _))

end Conclusion

#print axioms theorem_2_1

end EntrywiseEigenvector
