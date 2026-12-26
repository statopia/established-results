import NoiselessCoupling

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator

namespace LassoFDR
noncomputable section

/-! ## Noiseless comparison (Appendix D, D.4--D.12)

This module formalizes the comparison between the noiseless Lasso solution on
the projected sample and the noisy Lasso solution, at a fixed regularization
parameter `λ`.

The quantitative versions of the external AMP count results below capture the
small-`σ` uniformities stated in the paper (Appendix D):
* Bayati--Montanari [3], Proposition 3.6, states that the spectral constants
  `a1, a2, a3` have positive limits as `σ → 0`.
* Bayati--Montanari [3], Equation (3.21), gives a near-saturated count of order
  `C a p` uniformly for small `σ`.
* Bayati--Montanari [3], Theorem 1.5 (and Theorem 1.8), gives a small-coefficient
  count at threshold `c ω` of order `ω p / 4` uniformly for small `σ`.
-/

/-- Continuity of the AMP state in `λ` for every `σ ≥ 0` (including `σ = 0`),
together with existence and continuity in `σ`.  External: Corollary 1.7 of [3]
and Theorem 1 of [6].  This is the form used in Appendix D of the paper. -/
axiom exists_continuous_ampState_nonneg {ν : Measure ℝ} {ε δ : ℝ}
    (hν : IsPriorLaw ν ε) (hδ : 0 < δ) :
    ∃ F : ℝ → ℝ → ℝ × ℝ,
      (∀ σ lam, 0 ≤ σ → 0 < lam →
        IsAMPState ν δ σ lam (F σ lam).1 (F σ lam).2) ∧
      (∀ σ, 0 ≤ σ → ∀ lam, 0 < lam → ContinuousAt (fun l => F σ l) lam) ∧
      (∀ lam, 0 < lam → ContinuousOn (fun σ => F σ lam) (Set.Ici 0))

/-- Proposition 3.6 of Bayati--Montanari [3] with the paper's statement that
its positive constants have positive limits as `σ → 0`. -/
axiom bayati_montanari_proposition_3_6_small_sigma
    {n p : ℕ → ℕ} {δ ε : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hν : IsPriorLaw ν ε)
    {lamMin lamMax : ℝ} (hlamMin : 0 < lamMin) (hlamLt : lamMin < lamMax) :
    ∃ c2 c3 c4 σ₀ : ℝ, 0 < c2 ∧ 0 < c3 ∧ 0 < c4 ∧ 0 < σ₀ ∧
      ∀ σ : ℝ, 0 < σ → σ < σ₀ →
        ∃ c2' c3' c4' : ℝ, c2 ≤ c2' ∧ c3 ≤ c3' ∧ c4 ≤ c4' ∧
          ∀ (fam : LassoFamily n p σ ν),
            ∃ E : ∀ k, Set (Sample (n k) (p k)),
              (∀ k, MeasurableSet (E k)) ∧
              TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) E ∧
              (∀ k ω, ω ∈ E k → ∀ lam0, lam0 ∈ Set.Icc lamMin lamMax →
                ∀ T' : Finset (Fin (p k)),
                  (T'.card : ℝ) ≤ c3' * (p k : ℝ) →
                  SubMatrixGood (Xof ω)
                    ((Finset.univ.filter (fun j : Fin (p k) =>
                      1 - c2' ≤ |lassoGrad (Xof ω) (yOf ω)
                        (fam.betaHat k ω lam0) lam0 j|)) ∪ T') c4')

/-- Equation (3.21) of Bayati--Montanari [3], quantitatively in the near-saturation
parameter `a` uniformly for small `σ`. -/
axiom amp_eq_3_21_count_small_a
    {n p : ℕ → ℕ} {δ ε lam : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (hlam : 0 < lam)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hν : IsPriorLaw ν ε) :
    ∃ C σ₀ : ℝ, 0 < C ∧ 0 < σ₀ ∧
      ∀ σ : ℝ, 0 < σ → σ < σ₀ →
        ∀ (fam : LassoFamily n p σ ν), ∀ a : ℝ, 0 < a → a < 1 →
          ∃ E : ∀ k, Set (Sample (n k) (p k)),
            (∀ k, MeasurableSet (E k)) ∧
            TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) E ∧
            (∀ k ωs, ωs ∈ E k →
              ((Finset.univ.filter (fun j : Fin (p k) =>
                (1 - a) * lam ≤ |(matVec (Xof ωs).transpose
                  (yOf ωs - matVec (Xof ωs) (fam.betaHat k ωs lam))) j| ∧
                |(matVec (Xof ωs).transpose
                  (yOf ωs - matVec (Xof ωs) (fam.betaHat k ωs lam))) j| < lam)).card : ℝ)
                ≤ C * a * (p k : ℝ))

/-- Theorem 1.5 of Bayati--Montanari [3] in the quantitative small-`σ` form used
in (D.10): for every `ω ∈ (0,1)`, at most `ω p / 4` nonzero coordinates lie below
`c ω`. -/
axiom amp_small_coefficient_count_small_sigma
    {n p : ℕ → ℕ} {δ ε lam : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (hlam : 0 < lam)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hν : IsPriorLaw ν ε) :
    ∃ c σ₀ : ℝ, 0 < c ∧ 0 < σ₀ ∧
      ∀ σ : ℝ, 0 < σ → σ < σ₀ →
        ∀ (fam : LassoFamily n p σ ν), ∀ ω : ℝ, 0 < ω → ω < 1 →
          ∃ E : ∀ k, Set (Sample (n k) (p k)),
            (∀ k, MeasurableSet (E k)) ∧
            TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) E ∧
            (∀ k ωs, ωs ∈ E k →
              ((Finset.univ.filter (fun j : Fin (p k) =>
                0 < |fam.betaHat k ωs lam j| ∧
                  |fam.betaHat k ωs lam j| < c * ω)).card : ℝ)
                ≤ ω * (p k : ℝ) / 4)

/-! ### Deterministic lemmas (D.4--D.9) -/

lemma matVec_transpose_resdiff_eq {n p : ℕ} (X : Mat n p) (y0 yσ : Vec n)
    (b0 bσ : Vec p) {lam : ℝ} {g0 gσ : Vec p}
    (hkkt0 : matVec X.transpose (y0 - matVec X b0) = lam • g0)
    (hkktσ : matVec X.transpose (yσ - matVec X bσ) = lam • gσ) :
    matVec X.transpose (yσ - matVec X bσ - y0 + matVec X b0) =
      lam • (gσ - g0) := by
  have hsplit : yσ - matVec X bσ - y0 + matVec X b0 =
      (yσ - matVec X bσ) - (y0 - matVec X b0) := by abel
  rw [hsplit, matVec_sub X.transpose, hkktσ, hkkt0, ← smul_sub]

/-- If `j ∈ supp b0` and `bσ_j = 0`, then the KKT subgradient of `bσ` at `j`
cannot have absolute value `≥ 1` under strict KKT. -/
lemma abs_lt_one_of_inactive_strict {n p : ℕ} (X : Mat n p) (y : Vec n)
    {lam : ℝ} (hlam : 0 < lam) {b : Vec p}
    (hmin : ∀ c : Vec p, lassoObj X y lam b ≤ lassoObj X y lam c)
    (hstrict : ∀ j : Fin p, b j = 0 →
      |(matVec X.transpose (y - matVec X b)) j| < lam)
    {g : Vec p} (hg : matVec X.transpose (y - matVec X b) = lam • g)
    {j : Fin p} (hbj : b j = 0) : |g j| < 1 := by
  have h := hstrict j hbj
  rw [hg] at h
  have hcoord : |(lam • g) j| = lam * |g j| := by
    simp [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hlam]
  rw [hcoord] at h
  nlinarith [hlam, h]

/-- Lemma D.7: if the noise level is small enough that `2 r_c σ < a λ`, then every
coordinate in `supp b0` that is not `(1-a)`-saturated for the noisy KKT subgradient
has a large inner product with the residual difference. -/
lemma support_sdiff_subset_largeInner {n p : ℕ} (X : Mat n p) (y0 yσ : Vec n)
    {lam a rc σ : ℝ} (hlam : 0 < lam) (ha : 0 < a) (ha1 : a < 1)
    (hsmall : 2 * rc * σ < a * lam)
    {b0 bσ : Vec p}
    (hmin0 : ∀ c : Vec p, lassoObj X y0 lam b0 ≤ lassoObj X y0 lam c)
    (hminσ : ∀ c : Vec p, lassoObj X yσ lam bσ ≤ lassoObj X yσ lam c) :
    ∃ g0 gσ : Vec p,
      (∀ j, |g0 j| ≤ 1) ∧
      (∀ j, b0 j ≠ 0 → g0 j = if 0 < b0 j then (1 : ℝ) else -1) ∧
      matVec X.transpose (y0 - matVec X b0) = lam • g0 ∧
      (∀ j, |gσ j| ≤ 1) ∧
      (∀ j, bσ j ≠ 0 → gσ j = if 0 < bσ j then (1 : ℝ) else -1) ∧
      matVec X.transpose (yσ - matVec X bσ) = lam • gσ ∧
      support b0 \ (Finset.univ.filter (fun j : Fin p => 1 - a ≤ |gσ j|)) ⊆
        Finset.univ.filter (fun j : Fin p =>
          |(matVec X.transpose
            (yσ - matVec X bσ - y0 + matVec X b0)) j| > 2 * rc * σ) := by
  classical
  obtain ⟨g0, hg0abs, hg0sign, hkkt0⟩ := lasso_minimizer_kkt X y0 hlam hmin0
  obtain ⟨gσ, hgσabs, hgσsign, hkktσ⟩ := lasso_minimizer_kkt X yσ hlam hminσ
  refine ⟨g0, gσ, hg0abs, hg0sign, hkkt0, hgσabs, hgσsign, hkktσ, ?_⟩
  intro j hj
  have hjmem : j ∈ support b0 := (Finset.mem_sdiff.mp hj).1
  have hjnot : j ∉ Finset.univ.filter (fun i : Fin p => 1 - a ≤ |gσ i|) :=
    (Finset.mem_sdiff.mp hj).2
  have hb0j : b0 j ≠ 0 := by simpa [support] using hjmem
  have hgσlt : |gσ j| < 1 - a := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hjnot
    exact hjnot
  have hg0eq := hg0sign j hb0j
  have hg0abs1 : |g0 j| = 1 := by
    rw [hg0eq]
    split_ifs <;> norm_num
  have hdiff_gt : a < |gσ j - g0 j| := by
    have htri : |g0 j| ≤ |g0 j - gσ j| + |gσ j| := by
      have h := abs_add_le (g0 j - gσ j) (gσ j)
      have hsum : g0 j - gσ j + gσ j = g0 j := by ring
      rw [hsum] at h
      exact h
    have hsub : |g0 j - gσ j| = |gσ j - g0 j| := by rw [abs_sub_comm]
    linarith
  have hres := matVec_transpose_resdiff_eq X y0 yσ b0 bσ hkkt0 hkktσ
  have hcoord : |(matVec X.transpose
      (yσ - matVec X bσ - y0 + matVec X b0)) j| =
      lam * |gσ j - g0 j| := by
    rw [hres]
    simp [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hlam]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hcoord]
  have hlt : a * lam < lam * |gσ j - g0 j| := by
    have := mul_lt_mul_of_pos_left hdiff_gt hlam
    linarith
  linarith

/-- Lemma D.9, support inclusion: on the event of D.7 and strict KKT for `bσ`,
`supp (b0 - bσ) ⊆ S_a^σ ∪ S'`. -/
lemma support_sub_subset_union {n p : ℕ} (X : Mat n p) (y0 yσ : Vec n)
    {lam a rc σ : ℝ} (hlam : 0 < lam) (ha : 0 < a) (ha1 : a < 1)
    (hsmall : 2 * rc * σ < a * lam)
    {b0 bσ : Vec p}
    (hmin0 : ∀ c : Vec p, lassoObj X y0 lam b0 ≤ lassoObj X y0 lam c)
    (hminσ : ∀ c : Vec p, lassoObj X yσ lam bσ ≤ lassoObj X yσ lam c)
    (hstrict : ∀ j : Fin p, bσ j = 0 →
      |(matVec X.transpose (yσ - matVec X bσ)) j| < lam) :
    ∃ gσ : Vec p,
      (∀ j, |gσ j| ≤ 1) ∧
      (∀ j, bσ j ≠ 0 → gσ j = if 0 < bσ j then (1 : ℝ) else -1) ∧
      matVec X.transpose (yσ - matVec X bσ) = lam • gσ ∧
      support (b0 - bσ) ⊆
        (Finset.univ.filter (fun j : Fin p => 1 - a ≤ |gσ j|)) ∪
        (Finset.univ.filter (fun j : Fin p =>
          |(matVec X.transpose
            (yσ - matVec X bσ - y0 + matVec X b0)) j| > 2 * rc * σ)) := by
  classical
  obtain ⟨g0, gσ, hg0abs, hg0sign, hkkt0, hgσabs, hgσsign, hkktσ, hD7⟩ :=
    support_sdiff_subset_largeInner X y0 yσ hlam ha ha1 hsmall hmin0 hminσ
  refine ⟨gσ, hgσabs, hgσsign, hkktσ, ?_⟩
  intro j hj
  have hne : b0 j ≠ bσ j := by
    have h : (b0 - bσ) j ≠ 0 := by simpa [support] using hj
    rwa [PiLp.sub_apply, sub_ne_zero] at h
  by_contra hnot
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    not_or, not_le, not_lt] at hnot
  have hgσlt : |gσ j| < 1 - a := hnot.1
  have hlarge_le : |(matVec X.transpose
      (yσ - matVec X bσ - y0 + matVec X b0)) j| ≤ 2 * rc * σ := hnot.2
  have hbσ0 : bσ j = 0 := by
    by_contra hbσne
    have hsign := hgσsign j hbσne
    have h1 : |gσ j| = 1 := by
      rw [hsign]
      split_ifs <;> norm_num
    linarith
  have hb00 : b0 j = 0 := by
    by_contra hb0ne
    have hmem0 : j ∈ support b0 := by simpa [support] using hb0ne
    have hnotSa : j ∉ Finset.univ.filter (fun i : Fin p => 1 - a ≤ |gσ i|) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      exact hgσlt
    have hmemD7 : j ∈ Finset.univ.filter (fun i : Fin p =>
        |(matVec X.transpose
          (yσ - matVec X bσ - y0 + matVec X b0)) i| > 2 * rc * σ) :=
      hD7 (Finset.mem_sdiff.mpr ⟨hmem0, hnotSa⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmemD7
    linarith
  rw [hb00, hbσ0] at hne
  exact hne rfl

/-- Lemma D.9, norm bound: a good submatrix on `supp (b0 - bσ)` plus (D.4) bounds
`‖b0 - bσ‖` by `‖y0 - yσ‖ / c₄`. -/
lemma norm_sub_le_of_good_submatrix {n p : ℕ} (X : Mat n p) (y0 yσ : Vec n)
    (b0 bσ : Vec p) {S : Finset (Fin p)} {c4 : ℝ} (hc4 : 0 < c4)
    (hsub : support (b0 - bσ) ⊆ S)
    (hgood : SubMatrixGood X S c4)
    (hnonexp : ‖matVec X b0 - matVec X bσ‖ ≤ ‖y0 - yσ‖) :
    c4 * ‖b0 - bσ‖ ≤ ‖y0 - yσ‖ := by
  have h1 := hgood (b0 - bσ) hsub
  have h2 : matVec X (b0 - bσ) = matVec X b0 - matVec X bσ := matVec_sub X b0 bσ
  rw [h2] at h1
  exact h1.trans hnonexp

/-! ### Deterministic count bound (D.5) -/

/-- Variant of `large_inner_count_of_opNorm` with an explicit operator-norm bound `M`. -/
lemma large_inner_count_of_opNorm_bound {n p : ℕ} (X : Mat n p) (u : Vec n)
    {δ M r c : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hM : 0 ≤ M)
    (hnpos : 0 < n) (hnp_lt : (n : ℝ) < (δ + 1) * (p : ℝ))
    (hop : opNorm2 X ≤ M)
    (hr : Real.sqrt (((δ + 1) * M ^ 2) / c) + 1 < r)
    (hu : ‖u‖ = 1) :
    ((Finset.univ.filter (fun j : Fin p =>
      r / Real.sqrt (n : ℝ) < |(matVec X.transpose u) j|)).card : ℝ) ≤
        c * (p : ℝ) := by
  let A : ℝ := (δ + 1) * M ^ 2
  have hδp : 0 < δ + 1 := by linarith
  have hAnonneg : 0 ≤ A := by dsimp [A]; positivity
  have hAcnonneg : 0 ≤ A / c := div_nonneg hAnonneg hc.le
  have hsqrt_lt : Real.sqrt (A / c) < r := by
    have : Real.sqrt (A / c) ≤ Real.sqrt (A / c) + 1 := by linarith
    exact lt_of_le_of_lt this hr
  have hrpos : 0 < r := lt_of_le_of_lt (Real.sqrt_nonneg _) hsqrt_lt
  have hsq : (Real.sqrt (A / c)) ^ 2 < r ^ 2 :=
    pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) (by norm_num)
  rw [Real.sq_sqrt hAcnonneg] at hsq
  have hAr : A < c * r ^ 2 := by
    have := (div_lt_iff₀ hc).mp hsq
    simpa [mul_comm] using this
  have hcount := card_large_inner_le_mul X u (le_of_eq hu) hrpos hnpos
  have hop_sq : opNorm2 X ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hop 2
  have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hnum : (n : ℝ) * opNorm2 X ^ 2 ≤ (n : ℝ) * M ^ 2 :=
    mul_le_mul_of_nonneg_left hop_sq hn_nonneg
  have hdiv : (n : ℝ) * opNorm2 X ^ 2 / r ^ 2 ≤
      (n : ℝ) * M ^ 2 / r ^ 2 :=
    div_le_div_of_nonneg_right hnum (sq_nonneg r)
  have hdiv2 : (n : ℝ) * M ^ 2 / r ^ 2 ≤
      ((δ + 1) * (p : ℝ)) * M ^ 2 / r ^ 2 := by
    have hsq_nonneg : 0 ≤ M ^ 2 := sq_nonneg _
    have h := mul_le_mul_of_nonneg_right hnp_lt.le hsq_nonneg
    exact div_le_div_of_nonneg_right h (sq_nonneg r)
  have hAr' : A / r ^ 2 < c := by
    rw [div_lt_iff₀ (sq_pos_of_pos hrpos)]
    linarith
  have hfinal : ((δ + 1) * (p : ℝ)) * M ^ 2 / r ^ 2 ≤ c * (p : ℝ) := by
    have heq : ((δ + 1) * (p : ℝ)) * M ^ 2 / r ^ 2 =
        (p : ℝ) * (A / r ^ 2) := by
      dsimp [A]
      field_simp [hrpos.ne']
    rw [heq]
    calc
      (p : ℝ) * (A / r ^ 2) ≤ (p : ℝ) * c :=
        mul_le_mul_of_nonneg_left hAr'.le (Nat.cast_nonneg p)
      _ = c * (p : ℝ) := by ring
  exact hcount.trans (hdiv.trans (hdiv2.trans hfinal))

/-- Deterministic D.5: if `‖u‖, ‖v‖ ≤ 2 σ √n`, then at most `c p` coordinates
have `|X_jᵀ(u+v)| > 2 r_c σ`, provided `r_c` is chosen large enough. -/
lemma count_large_inner_add {n p : ℕ} (X : Mat n p) (u v : Vec n)
    {δ σ rc c M : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hc : 0 < c) (hM : 0 ≤ M)
    (hnpos : 0 < n) (hnp_lt : (n : ℝ) < (δ + 1) * (p : ℝ))
    (hop : opNorm2 X ≤ M)
    (hu : ‖u‖ ≤ 2 * σ * Real.sqrt (n : ℝ))
    (hv : ‖v‖ ≤ 2 * σ * Real.sqrt (n : ℝ))
    (hr : 2 * (Real.sqrt (((δ + 1) * M ^ 2) / (c / 2)) + 1) < rc) :
    ((Finset.univ.filter (fun j : Fin p =>
      |(matVec X.transpose (u + v)) j| > 2 * rc * σ)).card : ℝ) ≤
        c * (p : ℝ) := by
  classical
  have hc2 : 0 < c / 2 := by linarith
  have hrpos : 0 < rc := by
    have hnonneg : 0 ≤ Real.sqrt (((δ + 1) * M ^ 2) / (c / 2)) := Real.sqrt_nonneg _
    nlinarith
  let U : Finset (Fin p) := Finset.univ.filter (fun j : Fin p =>
    |(matVec X.transpose u) j| > rc * σ)
  let V : Finset (Fin p) := Finset.univ.filter (fun j : Fin p =>
    |(matVec X.transpose v) j| > rc * σ)
  let T : Finset (Fin p) := Finset.univ.filter (fun j : Fin p =>
    |(matVec X.transpose (u + v)) j| > 2 * rc * σ)
  have hsub : T ⊆ U ∪ V := by
    intro j hj
    simp only [T, U, V, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hnot
    have hUle : |(matVec X.transpose u) j| ≤ rc * σ := by
      by_contra hgt
      have hmem : j ∈ U := by simp [U, lt_of_not_ge hgt]
      exact hnot (Or.inl hmem)
    have hVle : |(matVec X.transpose v) j| ≤ rc * σ := by
      by_contra hgt
      have hmem : j ∈ V := by simp [V, lt_of_not_ge hgt]
      exact hnot (Or.inr hmem)
    have hsum : |(matVec X.transpose (u + v)) j| ≤
        |(matVec X.transpose u) j| + |(matVec X.transpose v) j| := by
      have hlin : matVec X.transpose (u + v) =
          matVec X.transpose u + matVec X.transpose v := matVec_add X.transpose u v
      rw [hlin]
      simp only [PiLp.add_apply]
      exact abs_add_le _ _
    linarith
  have hcard : (T.card : ℝ) ≤ (U.card : ℝ) + (V.card : ℝ) := by
    have hnat : T.card ≤ U.card + V.card := card_le_card_union_of_subset T U V hsub
    exact_mod_cast hnat
  have hU : (U.card : ℝ) ≤ (c / 2) * (p : ℝ) := by
    by_cases hu0 : u = 0
    · have hrcσ : 0 ≤ rc * σ := mul_nonneg hrpos.le hσ.le
      have hempty : U = ∅ := by
        ext j
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_lt]
        rw [hu0, matVec_zero, PiLp.zero_apply, abs_zero]
        exact hrcσ
      rw [hempty]
      simp only [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg hc2.le (Nat.cast_nonneg p)
    · have hnormpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let r : ℝ := ‖u‖
      have hrpos : 0 < r := hnormpos
      let e : Vec n := r⁻¹ • u
      have he_norm : ‖e‖ = 1 := by
        dsimp [e]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrpos)]
        exact inv_mul_cancel₀ hrpos.ne'
      have hscale : matVec X.transpose u = r • matVec X.transpose e := by
        have hu_eq : u = r • e := by
          dsimp [e]
          rw [smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
        conv_lhs => rw [hu_eq]
        exact matVec_smul X.transpose r e
      have hU_sub : U ⊆ Finset.univ.filter (fun j : Fin p =>
          (rc / 2) / Real.sqrt (n : ℝ) < |(matVec X.transpose e) j|) := by
        intro j hj
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hcoord : (matVec X.transpose u) j =
            r * (matVec X.transpose e) j := by
          rw [hscale]
          simp [PiLp.smul_apply, smul_eq_mul]
        rw [hcoord, abs_mul, abs_of_pos hrpos] at hj
        have hdiv : rc * σ / r < |(matVec X.transpose e) j| := by
          rw [div_lt_iff₀ hrpos]
          nlinarith
        have hden : r ≤ 2 * σ * Real.sqrt (n : ℝ) := hu
        have hsigma_pos : 0 < σ := hσ
        have hsqrtn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hnpos)
        have hlower : (rc / 2) / Real.sqrt (n : ℝ) ≤ rc * σ / r := by
          rw [div_le_div_iff₀ hsqrtn_pos hrpos]
          have h1 : (rc / 2) * r ≤ (rc / 2) * (2 * σ * Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hden (by positivity)
          have h2 : (rc / 2) * (2 * σ * Real.sqrt (n : ℝ)) =
              rc * σ * Real.sqrt (n : ℝ) := by ring
          nlinarith
        linarith
      have hcount := large_inner_count_of_opNorm_bound X e hδ hc2 hM hnpos hnp_lt hop
        (r := rc / 2) (by
          have := hr
          linarith) he_norm
      have hle : (U.card : ℝ) ≤
          ((Finset.univ.filter (fun j : Fin p =>
            (rc / 2) / Real.sqrt (n : ℝ) < |(matVec X.transpose e) j|)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hU_sub)
      exact hle.trans hcount
  have hV : (V.card : ℝ) ≤ (c / 2) * (p : ℝ) := by
    by_cases hv0 : v = 0
    · have hrcσ : 0 ≤ rc * σ := mul_nonneg hrpos.le hσ.le
      have hempty : V = ∅ := by
        ext j
        simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_lt]
        rw [hv0, matVec_zero, PiLp.zero_apply, abs_zero]
        exact hrcσ
      rw [hempty]
      simp only [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg hc2.le (Nat.cast_nonneg p)
    · have hnormpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let r : ℝ := ‖v‖
      have hrpos : 0 < r := hnormpos
      let e : Vec n := r⁻¹ • v
      have he_norm : ‖e‖ = 1 := by
        dsimp [e]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrpos)]
        exact inv_mul_cancel₀ hrpos.ne'
      have hscale : matVec X.transpose v = r • matVec X.transpose e := by
        have hv_eq : v = r • e := by
          dsimp [e]
          rw [smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
        conv_lhs => rw [hv_eq]
        exact matVec_smul X.transpose r e
      have hV_sub : V ⊆ Finset.univ.filter (fun j : Fin p =>
          (rc / 2) / Real.sqrt (n : ℝ) < |(matVec X.transpose e) j|) := by
        intro j hj
        simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hcoord : (matVec X.transpose v) j =
            r * (matVec X.transpose e) j := by
          rw [hscale]
          simp [PiLp.smul_apply, smul_eq_mul]
        rw [hcoord, abs_mul, abs_of_pos hrpos] at hj
        have hdiv : rc * σ / r < |(matVec X.transpose e) j| := by
          rw [div_lt_iff₀ hrpos]
          nlinarith
        have hden : r ≤ 2 * σ * Real.sqrt (n : ℝ) := hv
        have hsqrtn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hnpos)
        have hlower : (rc / 2) / Real.sqrt (n : ℝ) ≤ rc * σ / r := by
          rw [div_le_div_iff₀ hsqrtn_pos hrpos]
          have h1 : (rc / 2) * r ≤ (rc / 2) * (2 * σ * Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hden (by positivity)
          have h2 : (rc / 2) * (2 * σ * Real.sqrt (n : ℝ)) =
              rc * σ * Real.sqrt (n : ℝ) := by ring
          nlinarith
        linarith
      have hcount := large_inner_count_of_opNorm_bound X e hδ hc2 hM hnpos hnp_lt hop
        (r := rc / 2) (by
          have := hr
          linarith) he_norm
      have hle : (V.card : ℝ) ≤
          ((Finset.univ.filter (fun j : Fin p =>
            (rc / 2) / Real.sqrt (n : ℝ) < |(matVec X.transpose e) j|)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hV_sub)
      exact hle.trans hcount
  have hsum : (c / 2) * (p : ℝ) + (c / 2) * (p : ℝ) = c * (p : ℝ) := by ring
  linarith

/-! ### Probability lifting helpers -/

section ProbabilityLift

variable {n p : ℕ → ℕ} {δ ε σ : ℝ} {ν : Measure ℝ}

lemma measurable_zOf_norm_sq_div_n (k : ℕ) :
    Measurable (fun ω : Sample (n k) (p k) =>
      ‖zOf ω‖ ^ 2 / (n k : ℝ)) := by
  have hcont : Continuous (fun ω : Sample (n k) (p k) => ‖zOf ω‖) :=
    continuous_norm.comp continuous_zOf
  exact ((hcont.measurable.pow_const 2).div_const _)

lemma wlln_noise_avg_sq_model
    (hδ : 0 < δ)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hp : Tendsto p atTop atTop) [IsProbabilityMeasure ν] :
    TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => ‖zOf ω‖ ^ 2 / (n k : ℝ)) (σ ^ 2) := by
  have hn_real := tendsto_natCast_atTop_of_ratio hδ hnp hp
  have hn : Tendsto n atTop atTop := tendsto_natCast_atTop_iff.mp hn_real
  have hnoise := wlln_noise_avg_sq (r := n) σ hn
  have h1 := TendstoInProb.lift_snd_prod
    (Ω := fun k => Fin (p k) → ℝ) (μ := fun k => priorMeasure (p k) ν)
    (ν := fun k => Fin (n k) → ℝ) (μ' := fun k => noiseMeasure (n k) σ)
    hnoise
  have h2 := TendstoInProb.lift_snd_prod
    (Ω := fun k => Fin (n k) × Fin (p k) → ℝ) (μ := fun k => designMeasure (n k) (p k))
    (ν := fun k => (Fin (p k) → ℝ) × (Fin (n k) → ℝ))
    (μ' := fun k => (priorMeasure (p k) ν).prod (noiseMeasure (n k) σ))
    h1
  refine TendstoInProb.congr_eventually ?_ h2
  exact Eventually.of_forall fun k ω => by rfl

lemma tendstoProbOne_noise_avg_sq
    (hδ : 0 < δ)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hp : Tendsto p atTop atTop) [IsProbabilityMeasure ν] {tol : ℝ} (htol : 0 < tol) :
    TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => |‖zOf ω‖ ^ 2 / (n k : ℝ) - σ ^ 2| < tol) := by
  haveI : ∀ k, IsProbabilityMeasure (modelMeasure (n k) (p k) σ ν) := fun k => by
    unfold modelMeasure
    infer_instance
  have h := (wlln_noise_avg_sq_model (n := n) (p := p) (δ := δ) (σ := σ) (ν := ν)
    hδ hnp hp).tendstoProbOne_lt (fun k => measurable_zOf_norm_sq_div_n (n := n) (p := p) (k := k)) htol
  exact h

lemma tendstoProbOne_opNorm_le
    (hδ : 0 < δ)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ)) [IsProbabilityMeasure ν]
    (c : ℝ) (hc : 1 + (Real.sqrt δ)⁻¹ < c) :
    TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => opNorm2 (Xof ω) ≤ c) := by
  haveI : ∀ k, IsProbabilityMeasure (modelMeasure (n k) (p k) σ ν) := fun k => by
    unfold modelMeasure
    infer_instance
  let cX : ℝ := 1 + (Real.sqrt δ)⁻¹
  have hgap : 0 < c - cX := by
    dsimp [cX]
    linarith
  have hbase : TendstoProbOne (fun k => designMeasure (n k) (p k))
      (fun k X => |opNorm2 (matOfDesign X) - cX| < c - cX) :=
    (opNorm2_design_tendstoInProb hδ hnp).tendstoProbOne_lt
      (fun k => measurable_opNorm2_matOfDesign) hgap
  have hlift := TendstoProbOne.lift_fst_prod
    (Ω := fun k => Fin (n k) × Fin (p k) → ℝ)
    (α := fun k => Fin (n k) × Fin (p k) → ℝ)
    (β := fun k => (Fin (p k) → ℝ) × (Fin (n k) → ℝ))
    (μ := fun k => designMeasure (n k) (p k))
    (ν := fun k => (priorMeasure (p k) ν).prod (noiseMeasure (n k) σ))
    hbase
  have hlift' : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => |opNorm2 (Xof ω) - cX| < c - cX) := by
    simpa [modelMeasure, Xof, matOfDesign] using hlift
  refine TendstoProbOne.mono (fun k ω hω => ?_) hlift'
  change |opNorm2 (Xof ω) - cX| < c - cX at hω
  have hlt := (abs_lt.mp hω).2
  exact ((sub_lt_sub_iff_right cX).mp hlt).le

end ProbabilityLift

/-! ### Auxiliary comparison lemmas for `V` and `T` -/

lemma abs_Vof_sub_le_support_diff_est {n p : ℕ}
    (est₁ est₂ : Sample n p → ℝ → Vec p) (ω : Sample n p) (lam : ℝ) :
    |(Vof est₁ ω lam : ℝ) - (Vof est₂ ω lam : ℝ)| ≤
      ((support (est₁ ω lam) \ support (est₂ ω lam)).card : ℝ) +
        ((support (est₂ ω lam) \ support (est₁ ω lam)).card : ℝ) := by
  classical
  rw [Vof_eq_support_filter est₁ ω lam, Vof_eq_support_filter est₂ ω lam]
  exact abs_card_filter_sub_le_sdiff _ _ _

lemma abs_Tof_sub_le_support_diff_est {n p : ℕ}
    (est₁ est₂ : Sample n p → ℝ → Vec p) (ω : Sample n p) (lam : ℝ) :
    |(Tof est₁ ω lam : ℝ) - (Tof est₂ ω lam : ℝ)| ≤
      ((support (est₁ ω lam) \ support (est₂ ω lam)).card : ℝ) +
        ((support (est₂ ω lam) \ support (est₁ ω lam)).card : ℝ) := by
  classical
  rw [Tof_eq_support_filter est₁ ω lam, Tof_eq_support_filter est₂ ω lam]
  exact abs_card_filter_sub_le_sdiff _ _ _

lemma SubMatrixGood.mono {n p : ℕ} {X : Mat n p} {S T : Finset (Fin p)} {c : ℝ}
    (hST : S ⊆ T) (h : SubMatrixGood X T c) : SubMatrixGood X S c := by
  intro v hv
  exact h v (hv.trans hST)

end
end LassoFDR
