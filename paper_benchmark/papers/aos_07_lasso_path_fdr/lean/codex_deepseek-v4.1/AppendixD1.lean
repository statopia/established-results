import AppendixB5

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator

namespace LassoFDR
noncomputable section

/-! ### Lemma D.1: support size at large regularization -/

/-- The columns of `X` indexed by `S` are linearly independent. -/
def FullColRankOn {n p : ℕ} (X : Mat n p) (S : Finset (Fin p)) : Prop :=
  ∀ v : Vec p, support v ⊆ S → matVec X v = 0 → v = 0

/-- Generic-position property of the Gaussian Lasso problem, cited to
Tibshirani [33]. Almost surely all submatrices with at most `n` columns have
full column rank, and every Lasso solution has at most `n` nonzero entries. -/
axiom generic_position_lasso
    {n p : ℕ → ℕ} {δ ε σ : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (hσ : 0 ≤ σ)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hν : IsPriorLaw ν ε)
    (fam : LassoFamily n p σ ν) :
    ∃ E : ∀ k, Set (Sample (n k) (p k)),
      (∀ k, MeasurableSet (E k)) ∧
      TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) E ∧
      (∀ k ω, ω ∈ E k →
        (∀ S : Finset (Fin (p k)), S.card ≤ n k → FullColRankOn (Xof ω) S) ∧
        (∀ lam : ℝ, 0 < lam → (support (fam.betaHat k ω lam)).card ≤ n k))

lemma fullColRankOn_mono {n p : ℕ} {X : Mat n p} {S T : Finset (Fin p)}
    (hT : T ⊆ S) (h : FullColRankOn X S) : FullColRankOn X T := by
  intro v hv hv0
  exact h v (hv.trans hT) hv0

/-- Vectors whose support is contained in `S`, as a submodule of `Vec p`. -/
def coordSubspace (p : ℕ) (S : Finset (Fin p)) : Submodule ℝ (Vec p) where
  carrier := {v : Vec p | support v ⊆ S}
  zero_mem' := by
    simp [support]
  add_mem' := by
    intro v w hv hw j hj
    by_contra hnot
    have hvj : v j = 0 := by
      by_contra h
      exact hnot (hv (by simpa [support] using h))
    have hwj : w j = 0 := by
      by_contra h
      exact hnot (hw (by simpa [support] using h))
    have hsum : (v + w) j = 0 := by simp [hvj, hwj]
    have hmem : (v + w) j ≠ 0 := by simpa [support] using hj
    exact hmem hsum
  smul_mem' := by
    intro c v hv j hj
    have hcv : (c • v) j ≠ 0 := by simpa [support] using hj
    have hvj : v j ≠ 0 := by
      intro h0
      exact hcv (by simp [h0])
    exact hv (by simpa [support] using hvj)

lemma restrictTo_add {p : ℕ} (S : Finset (Fin p)) (v w : Vec p) :
    restrictTo S (v + w) = restrictTo S v + restrictTo S w := by
  ext j
  by_cases hj : j ∈ S <;> simp [restrictTo, hj]

lemma restrictTo_smul {p : ℕ} (S : Finset (Fin p)) (c : ℝ) (v : Vec p) :
    restrictTo S (c • v) = c • restrictTo S v := by
  ext j
  by_cases hj : j ∈ S <;> simp [restrictTo, hj]

lemma inner_matVec_eq_inner_transpose {n p : ℕ} (X : Mat n p) (v : Vec p) (u : Vec n) :
    inner ℝ (matVec X v) u = inner ℝ v (matVec X.transpose u) := by
  have hconj : X.conjTranspose = X.transpose := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  have hadj : Matrix.toEuclideanLin X.transpose = LinearMap.adjoint (Matrix.toEuclideanLin X) := by
    rw [← hconj]
    exact Matrix.toEuclideanLin_conjTranspose_eq_adjoint X
  have h := LinearMap.adjoint_inner_right (Matrix.toEuclideanLin X) v u
  change inner ℝ (Matrix.toEuclideanLin X v) u =
    inner ℝ v (Matrix.toEuclideanLin X.transpose u)
  rw [hadj]
  exact h.symm

lemma restricted_eq_zero_of_fullColRankOn {n p : ℕ} {X : Mat n p} {S : Finset (Fin p)}
    (hrank : FullColRankOn X S) :
    ∀ w : Vec p, support w ⊆ S →
      restrictTo S (matVec X.transpose (matVec X w)) = 0 → w = 0 := by
  intro w hw hres
  apply hrank w hw
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_matVec_eq_inner_transpose]
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j ∈ S
  · have hcoord : (matVec X.transpose (matVec X w)) j = 0 := by
      have := congrFun (congrArg WithLp.ofLp hres) j
      simpa [restrictTo, hj] using this
    simp [hcoord]
  · have hwj : w j = 0 := by
      by_contra hne
      exact hj (hw (by simpa [support] using hne))
    simp [hwj]

/-- Solve `Xᵀ X u = rhs` on `S`, assuming full column rank on `S`. -/
lemma exists_restricted_preimage {n p : ℕ} (X : Mat n p) (S : Finset (Fin p))
    (hrank : FullColRankOn X S) (h : Vec p) :
    ∃ u : Vec p, support u ⊆ S ∧
      restrictTo S (matVec X.transpose (matVec X u)) = restrictTo S h := by
  classical
  let V := coordSubspace p S
  let T : V →ₗ[ℝ] V :=
    { toFun := fun v =>
        ⟨restrictTo S (matVec X.transpose (matVec X v.1)),
          support_restrictTo_subset S _⟩
      map_add' := by
        intro v w
        apply Subtype.ext
        change restrictTo S (matVec X.transpose (matVec X (v.1 + w.1))) =
          restrictTo S (matVec X.transpose (matVec X v.1)) +
            restrictTo S (matVec X.transpose (matVec X w.1))
        rw [matVec_add X v.1 w.1,
          matVec_add X.transpose (matVec X v.1) (matVec X w.1)]
        exact restrictTo_add S _ _
      map_smul' := by
        intro c v
        apply Subtype.ext
        change restrictTo S (matVec X.transpose (matVec X (c • v.1))) =
          c • restrictTo S (matVec X.transpose (matVec X v.1))
        rw [matVec_smul X c v.1,
          matVec_smul X.transpose c (matVec X v.1)]
        exact restrictTo_smul S c _ }
  have hinj : Function.Injective T := by
    intro v w hvw
    have hdiff : T (v - w) = 0 := by
      rw [map_sub, hvw, sub_self]
    have hval : restrictTo S (matVec X.transpose (matVec X (v.1 - w.1))) = 0 := by
      have := congrArg Subtype.val hdiff
      simpa [T] using this
    have hsub : support (v.1 - w.1) ⊆ S := by
      intro j hj
      by_contra hnot
      have hvj : v.1 j = 0 := by
        by_contra h
        exact hnot (v.2 (by simpa [support] using h))
      have hwj : w.1 j = 0 := by
        by_contra h
        exact hnot (w.2 (by simpa [support] using h))
      have h0 : (v.1 - w.1) j = 0 := by simp [hvj, hwj]
      have hmem : (v.1 - w.1) j ≠ 0 := by simpa [support] using hj
      exact hmem h0
    have hzero := restricted_eq_zero_of_fullColRankOn hrank (v.1 - w.1) hsub hval
    exact Subtype.ext (sub_eq_zero.mp hzero)
  have hsurj : Function.Surjective T := LinearMap.surjective_of_injective hinj
  let target : V := ⟨restrictTo S h, support_restrictTo_subset S h⟩
  obtain ⟨u, hu⟩ := hsurj target
  refine ⟨u.1, u.2, ?_⟩
  have := congrArg Subtype.val hu
  simpa [T, target] using this

lemma abs_add_subgradient_le {b1 b2 g : ℝ} (hg : |g| ≤ 1)
    (hsign : b1 ≠ 0 → g = if 0 < b1 then (1 : ℝ) else -1) :
    |b1| + g * (b2 - b1) ≤ |b2| := by
  by_cases hb1 : b1 = 0
  · subst hb1
    simp only [abs_zero, zero_add, sub_zero]
    calc
      g * b2 ≤ |g * b2| := le_abs_self _
      _ = |g| * |b2| := abs_mul _ _
      _ ≤ 1 * |b2| := mul_le_mul_of_nonneg_right hg (abs_nonneg _)
      _ = |b2| := one_mul _
  · rw [hsign hb1]
    by_cases hpos : 0 < b1
    · rw [if_pos hpos, abs_of_pos hpos]
      have : b1 + (1 : ℝ) * (b2 - b1) = b2 := by ring
      rw [this]
      exact le_abs_self b2
    · have hneg : b1 < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hb1
      rw [if_neg hpos, abs_of_neg hneg]
      have : -b1 + (-1 : ℝ) * (b2 - b1) = -b2 := by ring
      rw [this]
      exact neg_le_abs b2

lemma subgradient_monotone_coord {b1 b2 g1 g2 : ℝ}
    (hg1 : |g1| ≤ 1) (hg2 : |g2| ≤ 1)
    (hs1 : b1 ≠ 0 → g1 = if 0 < b1 then (1 : ℝ) else -1)
    (hs2 : b2 ≠ 0 → g2 = if 0 < b2 then (1 : ℝ) else -1) :
    0 ≤ (g2 - g1) * (b2 - b1) := by
  have h1 := abs_add_subgradient_le (b1 := b1) (b2 := b2) hg1 hs1
  have h2 := abs_add_subgradient_le (b1 := b2) (b2 := b1) hg2 hs2
  nlinarith

/-- Deterministic prediction stability of the Lasso (equation (D.4)). -/
lemma lasso_pred_nonexpansive {n p : ℕ} (X : Mat n p) (y1 y2 : Vec n)
    {lam : ℝ} (hlam : 0 < lam) {b1 b2 : Vec p}
    (h1 : ∀ c : Vec p, lassoObj X y1 lam b1 ≤ lassoObj X y1 lam c)
    (h2 : ∀ c : Vec p, lassoObj X y2 lam b2 ≤ lassoObj X y2 lam c) :
    ‖matVec X b1 - matVec X b2‖ ≤ ‖y1 - y2‖ := by
  obtain ⟨g1, hg1abs, hg1sign, hkkt1⟩ := lasso_minimizer_kkt X y1 hlam h1
  obtain ⟨g2, hg2abs, hg2sign, hkkt2⟩ := lasso_minimizer_kkt X y2 hlam h2
  let d : Vec p := b2 - b1
  have hmono : 0 ≤ inner ℝ d (g2 - g1) := by
    rw [PiLp.inner_apply]
    apply Finset.sum_nonneg
    intro j _
    have hcoord := subgradient_monotone_coord (b1 := b1 j) (b2 := b2 j)
      (g1 := g1 j) (g2 := g2 j) (hg1abs j) (hg2abs j)
      (fun h => hg1sign j h) (fun h => hg2sign j h)
    simpa [d, PiLp.sub_apply] using hcoord
  have hkkt : matVec X.transpose (y2 - y1) -
      matVec X.transpose (matVec X d) = lam • (g2 - g1) := by
    have hlin : matVec X.transpose (y2 - y1) -
        matVec X.transpose (matVec X d) =
        matVec X.transpose (y2 - matVec X b2) -
          matVec X.transpose (y1 - matVec X b1) := by
      dsimp [d]
      rw [matVec_sub X b2 b1,
        matVec_sub X.transpose (matVec X b2) (matVec X b1),
        matVec_sub X.transpose y2 y1,
        matVec_sub X.transpose y2 (matVec X b2),
        matVec_sub X.transpose y1 (matVec X b1)]
      abel
    rw [hlin, hkkt2, hkkt1, ← smul_sub]
  have hdot : inner ℝ (matVec X d) (y2 - y1) =
      inner ℝ (matVec X d) (matVec X d) + lam * inner ℝ d (g2 - g1) := by
    have h : inner ℝ d (matVec X.transpose (y2 - y1) -
        matVec X.transpose (matVec X d)) = inner ℝ d (lam • (g2 - g1)) := by
      rw [hkkt]
    rw [inner_sub_right, inner_smul_right] at h
    have h1 : inner ℝ d (matVec X.transpose (y2 - y1)) =
        inner ℝ (matVec X d) (y2 - y1) :=
      (inner_matVec_eq_inner_transpose X d (y2 - y1)).symm
    have h2 : inner ℝ d (matVec X.transpose (matVec X d)) =
        inner ℝ (matVec X d) (matVec X d) :=
      (inner_matVec_eq_inner_transpose X d (matVec X d)).symm
    rw [h1, h2] at h
    linarith
  have hnorm_sq_le : ‖matVec X d‖ ^ 2 ≤ ‖matVec X d‖ * ‖y2 - y1‖ := by
    have h1' : ‖matVec X d‖ ^ 2 ≤ inner ℝ (matVec X d) (y2 - y1) := by
      rw [← real_inner_self_eq_norm_sq]
      rw [hdot]
      nlinarith [hmono, hlam]
    have h2' : inner ℝ (matVec X d) (y2 - y1) ≤ ‖matVec X d‖ * ‖y2 - y1‖ :=
      real_inner_le_norm _ _
    linarith
  have hxy : ‖matVec X b1 - matVec X b2‖ = ‖matVec X d‖ := by
    dsimp [d]
    rw [matVec_sub]
    exact norm_sub_rev (matVec X b1) (matVec X b2)
  rw [hxy]
  by_cases h0 : ‖matVec X d‖ = 0
  · rw [h0]
    exact norm_nonneg _
  · have hpos : 0 < ‖matVec X d‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hle : ‖matVec X d‖ ^ 2 ≤ ‖matVec X d‖ * ‖y2 - y1‖ := hnorm_sq_le
    have hle' : ‖matVec X d‖ * ‖matVec X d‖ ≤ ‖matVec X d‖ * ‖y2 - y1‖ := by
      simpa [pow_two] using hle
    have := (mul_le_mul_iff_right₀ hpos).mp hle'
    simpa [norm_sub_rev] using this

/-- Key estimate (D.15): for a Lasso minimizer `b` with support `S`, if `X_S`
has full column rank and `b` has at most `n` nonzero entries, then
`λ √|S| ≤ 2 ‖X‖₂ ‖y‖`. -/
lemma lasso_D15_bound {n p : ℕ} (X : Mat n p) (y : Vec n) {lam : ℝ} (hlam : 0 < lam)
    {b : Vec p} (hmin : ∀ c : Vec p, lassoObj X y lam b ≤ lassoObj X y lam c)
    (hsupp : (support b).card ≤ n)
    (hrank : FullColRankOn X (support b)) :
    lam * Real.sqrt ((support b).card : ℝ) ≤ 2 * opNorm2 X * ‖y‖ := by
  classical
  let S : Finset (Fin p) := support b
  obtain ⟨g, hgabs, hgsign, hkkt⟩ := lasso_minimizer_kkt X y hlam hmin
  obtain ⟨v, hvsupp, hvEq⟩ := exists_restricted_preimage X S hrank g
  obtain ⟨u, husupp, huEq⟩ := exists_restricted_preimage X S hrank (matVec X.transpose y)
  -- Equality `b = u - lam • v`.
  have hbu : b = u - lam • v := by
    let w : Vec p := b - (u - lam • v)
    have hwsupp : support w ⊆ S := by
      intro j hj
      by_contra hnot
      have hbj : b j = 0 := by
        by_contra h
        exact hnot (by simpa [S, support] using h)
      have huj : u j = 0 := by
        by_contra h
        exact hnot (husupp (by simpa [support] using h))
      have hvj : v j = 0 := by
        by_contra h
        exact hnot (hvsupp (by simpa [support] using h))
      have hwj : w j = 0 := by simp [w, hbj, huj, hvj]
      have hmem : w j ≠ 0 := by simpa [support] using hj
      exact hmem hwj
    have hres : restrictTo S (matVec X.transpose (matVec X w)) = 0 := by
      ext j
      by_cases hj : j ∈ S
      · have hbj_ne : b j ≠ 0 := by
          have : j ∈ support b := by simpa [S] using hj
          simpa [support] using this
        have hkkt_sub : matVec X.transpose y -
            matVec X.transpose (matVec X b) = lam • g := by
          simpa [matVec_sub] using hkkt
        have hkkt_j := congrFun (congrArg WithLp.ofLp hkkt_sub) j
        have hkkt_j' : (matVec X.transpose y) j -
            (matVec X.transpose (matVec X b)) j = lam * g j := by
          simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using hkkt_j
        have hXb_j : (matVec X.transpose (matVec X b)) j =
            (matVec X.transpose y) j - lam * g j := by
          linarith
        have hXv_j : (matVec X.transpose (matVec X v)) j = g j := by
          have := congrFun (congrArg WithLp.ofLp hvEq) j
          simpa [restrictTo, hj] using this
        have hXu_j : (matVec X.transpose (matVec X u)) j =
            (matVec X.transpose y) j := by
          have := congrFun (congrArg WithLp.ofLp huEq) j
          simpa [restrictTo, hj] using this
        have hlin : matVec X.transpose (matVec X w) j =
            (matVec X.transpose (matVec X b)) j -
              (matVec X.transpose (matVec X u)) j +
              lam * (matVec X.transpose (matVec X v)) j := by
          have hw_eq : w = b - u + lam • v := by
            dsimp [w]
            abel
          rw [hw_eq]
          have h1 : matVec X (b - u + lam • v) =
              matVec X b - matVec X u + lam • matVec X v := by
            rw [matVec_add, matVec_sub, matVec_smul]
          rw [h1]
          have h2 : matVec X.transpose (matVec X b - matVec X u + lam • matVec X v) =
              matVec X.transpose (matVec X b) - matVec X.transpose (matVec X u) +
                lam • matVec X.transpose (matVec X v) := by
            rw [matVec_add, matVec_sub, matVec_smul]
          rw [h2]
          simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [show (restrictTo S (matVec X.transpose (matVec X w))) j =
          (matVec X.transpose (matVec X w)) j by simp [restrictTo, hj]]
        rw [hlin, hXb_j, hXu_j, hXv_j]
        ring
        simp
      · simp [restrictTo, hj]
    have hwzero := restricted_eq_zero_of_fullColRankOn hrank w hwsupp hres
    dsimp [w] at hwzero
    exact sub_eq_zero.mp hwzero
  -- Orthogonality of `y - Xu` with `Xu`.
  have horth_u : inner ℝ (matVec X u) (y - matVec X u) = 0 := by
    rw [inner_matVec_eq_inner_transpose]
    rw [PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ S
    · have hcoord : (matVec X.transpose (y - matVec X u)) j = 0 := by
        have hsub : matVec X.transpose (y - matVec X u) =
            matVec X.transpose y - matVec X.transpose (matVec X u) := by
          rw [matVec_sub]
        rw [hsub]
        have hXu_j : (matVec X.transpose (matVec X u)) j =
            (matVec X.transpose y) j := by
          have := congrFun (congrArg WithLp.ofLp huEq) j
          simpa [restrictTo, hj] using this
        simp [hXu_j]
      simp [hcoord]
    · have huj : u j = 0 := by
        by_contra hne
        exact hj (husupp (by simpa [support] using hne))
      simp [huj]
  have hnorm_y_split : ‖y‖ ^ 2 = ‖matVec X u‖ ^ 2 + ‖y - matVec X u‖ ^ 2 := by
    have hy : y = matVec X u + (y - matVec X u) := by abel
    conv_lhs => rw [hy]
    rw [norm_add_sq_real, horth_u]
    ring
  have hres_u_le : ‖y - matVec X u‖ ≤ ‖y‖ := by
    have hsq : ‖y - matVec X u‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [hnorm_y_split]
      nlinarith [sq_nonneg ‖matVec X u‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hres_b_le : ‖y - matVec X b‖ ≤ ‖y‖ := by
    have hsq := lasso_resid_sq_le_of_isMin X y lam b hlam.le hmin
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hdiff_eq : y - matVec X b =
      lam • matVec X v + (y - matVec X u) := by
    rw [hbu, matVec_sub, matVec_smul]
    abel
  have hlamXv_le : lam * ‖matVec X v‖ ≤ 2 * ‖y‖ := by
    have hnorm_eq : ‖lam • matVec X v‖ = lam * ‖matVec X v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
    have htri : ‖lam • matVec X v‖ ≤
        ‖y - matVec X b‖ + ‖y - matVec X u‖ := by
      have : lam • matVec X v = (y - matVec X b) - (y - matVec X u) := by
        rw [hdiff_eq]
        abel
      rw [this]
      exact norm_sub_le _ _
    calc
      lam * ‖matVec X v‖ = ‖lam • matVec X v‖ := hnorm_eq.symm
      _ ≤ ‖y - matVec X b‖ + ‖y - matVec X u‖ := htri
      _ ≤ ‖y‖ + ‖y‖ := add_le_add hres_b_le hres_u_le
      _ = 2 * ‖y‖ := by ring
  -- Lower bound on `√|S|` via `g_S`.
  have hg_sum_sq : ‖restrictTo S g‖ ^ 2 = (S.card : ℝ) := by
    rw [norm_sq_eq_sum_sq]
    have hterm : ∀ j : Fin p, (restrictTo S g j) ^ 2 =
        if j ∈ S then (1 : ℝ) else 0 := by
      intro j
      by_cases hj : j ∈ S
      · have hbj_ne : b j ≠ 0 := by
          have : j ∈ support b := by simpa [S] using hj
          simpa [support] using this
        have hgj : |g j| = 1 := by
          rw [hgsign j hbj_ne]
          split_ifs <;> norm_num
        have hsq : (g j) ^ 2 = 1 := by
          rw [← sq_abs, hgj]; norm_num
        simp [restrictTo, hj, hsq]
      · simp [restrictTo, hj]
    calc
      ∑ j : Fin p, (restrictTo S g j) ^ 2
          = ∑ j : Fin p, (if j ∈ S then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl
            intro j _
            exact hterm j
      _ = (S.card : ℝ) := by
            rw [Finset.sum_ite_mem]
            simp
  have hg_le_op : ‖restrictTo S g‖ ≤ opNorm2 X * ‖matVec X v‖ := by
    have hg_eq : restrictTo S g =
        restrictTo S (matVec X.transpose (matVec X v)) := hvEq.symm
    calc
      ‖restrictTo S g‖ = ‖restrictTo S (matVec X.transpose (matVec X v))‖ := by rw [hg_eq]
      _ ≤ ‖matVec X.transpose (matVec X v)‖ := norm_restrictTo_le _ _
      _ ≤ opNorm2 X * ‖matVec X v‖ := norm_matVec_transpose_le X _
  have hsqrt_le : Real.sqrt (S.card : ℝ) ≤ opNorm2 X * ‖matVec X v‖ := by
    have hsq : Real.sqrt (S.card : ℝ) ^ 2 = ‖restrictTo S g‖ ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _), hg_sum_sq]
    have hnonneg : 0 ≤ Real.sqrt (S.card : ℝ) := Real.sqrt_nonneg _
    have hsqle : Real.sqrt (S.card : ℝ) ^ 2 ≤ (opNorm2 X * ‖matVec X v‖) ^ 2 := by
      rw [hsq]
      exact pow_le_pow_left₀ (norm_nonneg _) hg_le_op 2
    exact (sq_le_sq₀ hnonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsqle
  calc
    lam * Real.sqrt (S.card : ℝ) ≤ lam * (opNorm2 X * ‖matVec X v‖) :=
      mul_le_mul_of_nonneg_left hsqrt_le hlam.le
    _ = opNorm2 X * (lam * ‖matVec X v‖) := by ring
    _ ≤ opNorm2 X * (2 * ‖y‖) :=
      mul_le_mul_of_nonneg_left hlamXv_le (norm_nonneg _)
    _ = 2 * opNorm2 X * ‖y‖ := by ring

lemma lemma_D1 {n p : ℕ → ℕ} {δ ε σ : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (hσ : 0 ≤ σ)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hp : Tendsto p atTop atTop)
    (hν : IsPriorLaw ν ε)
    (fam : LassoFamily n p σ ν)
    (c : ℝ) (hc : 0 < c) :
    ∃ lam0 : ℝ, 0 < lam0 ∧
      ∃ E : ∀ k, Set (Sample (n k) (p k)),
        (∀ k, MeasurableSet (E k)) ∧
        TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) E ∧
        (∀ k ω, ω ∈ E k → ∀ lam : ℝ, lam > lam0 →
          ((support (fam.betaHat k ω lam)).card : ℝ) / (p k : ℝ) ≤ c) := by
  classical
  haveI : IsProbabilityMeasure ν := hν.1
  haveI : ∀ k, IsProbabilityMeasure (modelMeasure (n k) (p k) σ ν) := fun k => by
    unfold modelMeasure
    infer_instance
  obtain ⟨c5, hc5, hY⟩ := ySq_bound_probOne hδ hε0 hε1 hnp hp hν
  let σ0 : ℝ := 1 + (Real.sqrt δ)⁻¹
  let M : ℝ := σ0 + 1
  have hMpos : 0 < M := by
    dsimp [M, σ0]
    have : 0 ≤ (Real.sqrt δ)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg δ)
    linarith
  let C : ℝ := 4 * M ^ 2 * c5
  have hCpos : 0 < C := by dsimp [C]; positivity
  let lam0 : ℝ := Real.sqrt (C / c) + 1
  have hlam0pos : 0 < lam0 := by
    dsimp [lam0]
    have : 0 ≤ Real.sqrt (C / c) := Real.sqrt_nonneg _
    linarith
  have hOpDesign : TendstoProbOne (fun k => designMeasure (n k) (p k))
      (fun k X => opNorm2 (matOfDesign X) ≤ M) := by
    have hlt := (opNorm2_design_tendstoInProb hδ hnp).tendstoProbOne_lt
      (fun k => measurable_opNorm2_matOfDesign) (ε := (1 : ℝ)) (by norm_num)
    refine TendstoProbOne.mono_eventually ?_ hlt
    filter_upwards with k X hX
    have habs : |opNorm2 (matOfDesign X) - σ0| < 1 := by simpa [σ0] using hX
    have hxlt : opNorm2 (matOfDesign X) < σ0 + 1 := by
      linarith [(abs_lt.mp habs).2]
    dsimp [M]
    exact hxlt.le
  have hOp : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => opNorm2 (Xof ω) ≤ M) := by
    have hlift := TendstoProbOne.lift_fst_prod
      (Ω := fun k => Fin (n k) × Fin (p k) → ℝ)
      (α := fun k => Fin (n k) × Fin (p k) → ℝ)
      (β := fun k => (Fin (p k) → ℝ) × (Fin (n k) → ℝ))
      (μ := fun k => designMeasure (n k) (p k))
      (ν := fun k => (priorMeasure (p k) ν).prod (noiseMeasure (n k) σ))
      hOpDesign
    have hEq : (fun k => (designMeasure (n k) (p k)).prod
          ((priorMeasure (p k) ν).prod (noiseMeasure (n k) σ))) =
        (fun k => modelMeasure (n k) (p k) σ ν) := by
      funext k; rfl
    have hEvent : (fun k (ω : Sample (n k) (p k)) =>
        ω.1 ∈ {X : Fin (n k) × Fin (p k) → ℝ | opNorm2 (matOfDesign X) ≤ M}) =
        (fun k (ω : Sample (n k) (p k)) => opNorm2 (Xof ω) ≤ M) := by
      funext k ω; rfl
    rw [hEq] at hlift
    simpa [hEvent] using hlift
  have hYmeas : ∀ k, MeasurableSet
      {ω : Sample (n k) (p k) | ‖yOf ω‖ ^ 2 ≤ c5 * (p k : ℝ)} := fun k =>
    measurableSet_le measurable_norm_sq_yOf measurable_const
  have hOpMeas : ∀ k, MeasurableSet
      {ω : Sample (n k) (p k) | opNorm2 (Xof ω) ≤ M} := fun k =>
    measurableSet_le measurable_opNorm2_Xof measurable_const
  obtain ⟨EGen, hEGenmeas, hEGenprob, hGenSpec⟩ :=
    generic_position_lasso (n := n) (p := p) (σ := σ)
      hδ hε0 hε1 hσ hnp hν fam
  let ED1 : ∀ k, Set (Sample (n k) (p k)) := fun k =>
    {ω | opNorm2 (Xof ω) ≤ M} ∩ {ω | ‖yOf ω‖ ^ 2 ≤ c5 * (p k : ℝ)} ∩ EGen k
  have hED1meas : ∀ k, MeasurableSet (ED1 k) := fun k =>
    ((hOpMeas k).inter (hYmeas k)).inter (hEGenmeas k)
  have hOpY : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k => {ω | opNorm2 (Xof ω) ≤ M} ∩ {ω | ‖yOf ω‖ ^ 2 ≤ c5 * (p k : ℝ)}) :=
    TendstoProbOne.inter hOpMeas hYmeas hOp hY
  have hED1prob : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) ED1 :=
    TendstoProbOne.inter (fun k => (hOpMeas k).inter (hYmeas k)) hEGenmeas hOpY hEGenprob
  refine Exists.intro lam0 ?_
  refine And.intro hlam0pos ?_
  refine Exists.intro ED1 ?_
  refine And.intro hED1meas ?_
  refine And.intro hED1prob ?_
  intro k ω hω lam hlam
  rcases hω with ⟨⟨hop, hy2⟩, hgen⟩
  obtain ⟨hgen_full, hgen2⟩ := hGenSpec k ω hgen
  have hlam_pos : 0 < lam := lt_trans hlam0pos hlam
  by_cases hpk0 : p k = 0
  · simpa [hpk0] using hc.le
  · have hpk_pos : 0 < p k := Nat.pos_of_ne_zero hpk0
    have hpR : (0 : ℝ) < (p k : ℝ) := Nat.cast_pos.mpr hpk_pos
    let S := support (fam.betaHat k ω lam)
    have hS_le_n : S.card ≤ n k := hgen2 lam hlam_pos
    have hrank : FullColRankOn (Xof ω) S := hgen_full S hS_le_n
    have hmin : ∀ cvec : Vec (p k),
        lassoObj (Xof ω) (yOf ω) lam (fam.betaHat k ω lam) ≤
          lassoObj (Xof ω) (yOf ω) lam cvec :=
      fam.isMin_betaHat k ω lam hlam_pos
    have hD15 := lasso_D15_bound (Xof ω) (yOf ω) hlam_pos hmin hS_le_n hrank
    have hop_nonneg : 0 ≤ opNorm2 (Xof ω) := norm_nonneg _
    have hCbound : lam ^ 2 * (S.card : ℝ) ≤ C * (p k : ℝ) := by
      have hsq : (lam * Real.sqrt (S.card : ℝ)) ^ 2 ≤
          (2 * opNorm2 (Xof ω) * ‖yOf ω‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hD15 2
      have hleft : (lam * Real.sqrt (S.card : ℝ)) ^ 2 = lam ^ 2 * (S.card : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have hop2 : opNorm2 (Xof ω) ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ hop_nonneg hop 2
      have hright : (2 * opNorm2 (Xof ω) * ‖yOf ω‖) ^ 2 ≤ C * (p k : ℝ) := by
        calc
          (2 * opNorm2 (Xof ω) * ‖yOf ω‖) ^ 2
              = 4 * opNorm2 (Xof ω) ^ 2 * ‖yOf ω‖ ^ 2 := by ring
          _ ≤ 4 * M ^ 2 * (c5 * (p k : ℝ)) := by
                have h1 : opNorm2 (Xof ω) ^ 2 * ‖yOf ω‖ ^ 2 ≤ M ^ 2 * (c5 * (p k : ℝ)) :=
                  mul_le_mul hop2 hy2 (sq_nonneg _) (sq_nonneg _)
                nlinarith
          _ = C * (p k : ℝ) := by dsimp [C]; ring
      rw [← hleft]
      exact hsq.trans hright
    have hlam_sq_gt : C / c < lam ^ 2 := by
      have hlt : Real.sqrt (C / c) < lam := by
        dsimp [lam0] at hlam
        linarith
      have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg (C / c)) (by norm_num : (2 : ℕ) ≠ 0)
      rwa [Real.sq_sqrt (div_pos hCpos hc).le] at hsq
    have hC_lt : C / lam ^ 2 < c := by
      rw [div_lt_iff₀ (sq_pos_of_pos hlam_pos)]
      have := (div_lt_iff₀ hc).mp hlam_sq_gt
      nlinarith [mul_comm c (lam ^ 2)]
    have hdiv : ((S.card : ℝ) / (p k : ℝ)) ≤ C / lam ^ 2 := by
      rw [div_le_div_iff₀ hpR (sq_pos_of_pos hlam_pos)]
      calc
        (S.card : ℝ) * lam ^ 2 = lam ^ 2 * (S.card : ℝ) := by ring
        _ ≤ C * (p k : ℝ) := hCbound
        _ = C * (p k : ℝ) := rfl
    exact hdiv.trans hC_lt.le

end
end LassoFDR
