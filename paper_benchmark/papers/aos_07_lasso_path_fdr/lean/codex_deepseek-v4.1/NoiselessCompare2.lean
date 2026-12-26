import NoiselessCompare

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator

namespace LassoFDR
noncomputable section

/-! ## Quantitative noiseless comparison (Appendix D, D.4--D.12) -/

lemma abs_coord_le_norm {p : ℕ} (v : Vec p) (j : Fin p) : |v j| ≤ ‖v‖ := by
  have hsq : |v j| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [sq_abs, norm_sq_eq_sum_sq]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ j)
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq

/-- Deterministic D.10 core: if the noisy coefficient vector has few entries below
`ν` and its distance to the noiseless vector has square bounded by `K p`, then
`supp bσ \ supp b0` has at most `ω p / 2` elements, provided `K / ν² ≤ ω / 4`. -/
lemma card_support_sigma_sdiff_zero_le {p : ℕ} (b0 bσ : Vec p) {ν ω K : ℝ}
    (hν : 0 < ν) (hω : 0 < ω)
    (hnorm : ‖bσ - b0‖ ^ 2 ≤ K * (p : ℝ))
    (hK : K / ν ^ 2 ≤ ω / 4)
    (hsmall : ((Finset.univ.filter (fun j : Fin p =>
      0 < |bσ j| ∧ |bσ j| < ν)).card : ℝ) ≤ ω * (p : ℝ) / 4) :
    ((support bσ \ support b0).card : ℝ) ≤ ω * (p : ℝ) / 2 := by
  classical
  let S : Finset (Fin p) := support bσ \ support b0
  let U : Finset (Fin p) := S.filter (fun j => |bσ j| < ν)
  let T : Finset (Fin p) := S.filter (fun j => ¬ |bσ j| < ν)
  have hsubST : S ⊆ U ∪ T := by
    intro j hj
    simp only [U, T, Finset.mem_union, Finset.mem_filter]
    by_cases h : |bσ j| < ν
    · exact Or.inl ⟨hj, h⟩
    · exact Or.inr ⟨hj, h⟩
  have hcardNat : S.card ≤ U.card + T.card := card_le_card_union_of_subset S U T hsubST
  have hU : (U.card : ℝ) ≤ ω * (p : ℝ) / 4 := by
    have hUsub : U ⊆ Finset.univ.filter (fun j : Fin p =>
        0 < |bσ j| ∧ |bσ j| < ν) := by
      intro j hj
      have hjS : j ∈ S := (Finset.mem_filter.mp hj).1
      have hlt : |bσ j| < ν := (Finset.mem_filter.mp hj).2
      have hsupp : j ∈ support bσ := (Finset.mem_sdiff.mp hjS).1
      have hne : bσ j ≠ 0 := by simpa [support] using hsupp
      have hpos : 0 < |bσ j| := abs_pos.mpr hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hpos, hlt⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hUsub)).trans hsmall
  have hT : (T.card : ℝ) ≤ ω * (p : ℝ) / 4 := by
    have hpoint : ∀ j ∈ T, (bσ j) ^ 2 = (bσ j - b0 j) ^ 2 := by
      intro j hj
      have hjS : j ∈ S := (Finset.mem_filter.mp hj).1
      have hnot : j ∉ support b0 := (Finset.mem_sdiff.mp hjS).2
      have hb0 : b0 j = 0 := by
        by_contra hne
        exact hnot (by simpa [support] using hne)
      rw [hb0, sub_zero]
    have hsum1 : (T.card : ℝ) * ν ^ 2 ≤ ∑ j ∈ T, (bσ j) ^ 2 := by
      calc
        (T.card : ℝ) * ν ^ 2 = ∑ _j ∈ T, ν ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ T, (bσ j) ^ 2 := by
          apply Finset.sum_le_sum
          intro j hj
          have hge : ν ≤ |bσ j| := by
            have hnot : ¬ |bσ j| < ν := (Finset.mem_filter.mp hj).2
            exact le_of_not_gt hnot
          have hsq : ν ^ 2 ≤ |bσ j| ^ 2 := pow_le_pow_left₀ hν.le hge 2
          simpa [sq_abs] using hsq
    have hsum2 : ∑ j ∈ T, (bσ j) ^ 2 ≤ ∑ j : Fin p, (bσ j - b0 j) ^ 2 := by
      calc
        ∑ j ∈ T, (bσ j) ^ 2 = ∑ j ∈ T, (bσ j - b0 j) ^ 2 :=
          Finset.sum_congr rfl hpoint
        _ ≤ ∑ j : Fin p, (bσ j - b0 j) ^ 2 := by
          exact Finset.sum_le_univ_sum_of_nonneg (fun j => sq_nonneg _)
    have hsum3 : ∑ j : Fin p, (bσ j - b0 j) ^ 2 = ‖bσ - b0‖ ^ 2 := by
      rw [norm_sq_eq_sum_sq]
      simp [PiLp.sub_apply]
    have hTbase : (T.card : ℝ) * ν ^ 2 ≤ ‖bσ - b0‖ ^ 2 := by
      calc
        (T.card : ℝ) * ν ^ 2 ≤ ∑ j ∈ T, (bσ j) ^ 2 := hsum1
        _ ≤ ∑ j : Fin p, (bσ j - b0 j) ^ 2 := hsum2
        _ = ‖bσ - b0‖ ^ 2 := hsum3
    have hTle : (T.card : ℝ) * ν ^ 2 ≤ K * (p : ℝ) := hTbase.trans hnorm
    have hν2pos : 0 < ν ^ 2 := sq_pos_of_pos hν
    have hTdiv : (T.card : ℝ) ≤ K * (p : ℝ) / ν ^ 2 := by
      rw [le_div_iff₀ hν2pos]
      simpa [mul_comm] using hTle
    have hfrac : K * (p : ℝ) / ν ^ 2 = (K / ν ^ 2) * (p : ℝ) := by ring
    rw [hfrac] at hTdiv
    have hpnonneg : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
    calc
      (T.card : ℝ) ≤ (K / ν ^ 2) * (p : ℝ) := hTdiv
      _ ≤ (ω / 4) * (p : ℝ) := mul_le_mul_of_nonneg_right hK hpnonneg
      _ = ω * (p : ℝ) / 4 := by ring
  have hcard : (S.card : ℝ) ≤ (U.card : ℝ) + (T.card : ℝ) := by exact_mod_cast hcardNat
  have hsum : ω * (p : ℝ) / 4 + ω * (p : ℝ) / 4 = ω * (p : ℝ) / 2 := by ring
  dsimp [S] at hcard ⊢
  linarith

/-- Deterministic D.11: the coordinates of `supp b0` missing from `supp bσ` are
contained in the near-saturated inactive set (bounded by (3.21)) together with
the large-inner-product set of D.5/D.7. -/
lemma card_support_zero_sdiff_sigma_le {n p : ℕ} (X : Mat n p) (y0 yσ : Vec n)
    {lam a rc σ cA cL : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (ha1 : a < 1)
    (hsmall : 2 * rc * σ < a * lam)
    {b0 bσ : Vec p}
    (hmin0 : ∀ c : Vec p, lassoObj X y0 lam b0 ≤ lassoObj X y0 lam c)
    (hminσ : ∀ c : Vec p, lassoObj X yσ lam bσ ≤ lassoObj X yσ lam c)
    (hstrict : ∀ j : Fin p, bσ j = 0 →
      |(matVec X.transpose (yσ - matVec X bσ)) j| < lam)
    (hK21 : ((Finset.univ.filter (fun j : Fin p =>
      (1 - a) * lam ≤ |(matVec X.transpose (yσ - matVec X bσ)) j| ∧
      |(matVec X.transpose (yσ - matVec X bσ)) j| < lam)).card : ℝ) ≤ cA * (p : ℝ))
    (hL : ((Finset.univ.filter (fun j : Fin p =>
      |(matVec X.transpose (yσ - matVec X bσ - y0 + matVec X b0)) j| >
        2 * rc * σ)).card : ℝ) ≤ cL * (p : ℝ)) :
    ((support b0 \ support bσ).card : ℝ) ≤ cA * (p : ℝ) + cL * (p : ℝ) := by
  classical
  obtain ⟨g0, gσ, hg0abs, hg0sign, hkkt0, hgσabs, hgσsign, hkktσ, hD7⟩ :=
    support_sdiff_subset_largeInner X y0 yσ hlam ha ha1 hsmall hmin0 hminσ
  let S : Finset (Fin p) := support b0 \ support bσ
  let Sa : Finset (Fin p) := Finset.univ.filter (fun j : Fin p => 1 - a ≤ |gσ j|)
  let K : Finset (Fin p) := Finset.univ.filter (fun j : Fin p =>
    (1 - a) * lam ≤ |(matVec X.transpose (yσ - matVec X bσ)) j| ∧
    |(matVec X.transpose (yσ - matVec X bσ)) j| < lam)
  let L : Finset (Fin p) := Finset.univ.filter (fun j : Fin p =>
    |(matVec X.transpose (yσ - matVec X bσ - y0 + matVec X b0)) j| >
      2 * rc * σ)
  let A : Finset (Fin p) := S ∩ Sa
  let B : Finset (Fin p) := S \ Sa
  have hsub : S ⊆ A ∪ B := by
    intro j hj
    simp only [A, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases h : j ∈ Sa
    · exact Or.inl ⟨hj, h⟩
    · exact Or.inr ⟨hj, h⟩
  have hcardNat : S.card ≤ A.card + B.card := card_le_card_union_of_subset S A B hsub
  have hA : (A.card : ℝ) ≤ cA * (p : ℝ) := by
    have hAsub : A ⊆ K := by
      intro j hj
      have hjS : j ∈ S := (Finset.mem_inter.mp hj).1
      have hjSa : j ∈ Sa := (Finset.mem_inter.mp hj).2
      have hbσ0 : bσ j = 0 := by
        have hnot : j ∉ support bσ := (Finset.mem_sdiff.mp hjS).2
        by_contra hne
        exact hnot (by simpa [support] using hne)
      have hlt := hstrict j hbσ0
      have hg : 1 - a ≤ |gσ j| := by
        simpa [Sa] using hjSa
      have hkktj : (matVec X.transpose (yσ - matVec X bσ)) j = lam * gσ j := by
        rw [hkktσ]
        simp [PiLp.smul_apply, smul_eq_mul]
      have hlower : (1 - a) * lam ≤ |(matVec X.transpose (yσ - matVec X bσ)) j| := by
        rw [hkktj, abs_mul, abs_of_pos hlam]
        have := mul_le_mul_of_nonneg_right hg hlam.le
        simpa [mul_comm] using this
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hlower, hlt⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hAsub)).trans hK21
  have hB : (B.card : ℝ) ≤ cL * (p : ℝ) := by
    have hBsub : B ⊆ L := by
      intro j hj
      have hjS : j ∈ S := (Finset.mem_sdiff.mp hj).1
      have hjnot : j ∉ Sa := (Finset.mem_sdiff.mp hj).2
      have hmem0 : j ∈ support b0 := (Finset.mem_sdiff.mp hjS).1
      have hmemD7 : j ∈ Finset.univ.filter (fun i : Fin p =>
          |(matVec X.transpose (yσ - matVec X bσ - y0 + matVec X b0)) i| >
            2 * rc * σ) := hD7 (Finset.mem_sdiff.mpr ⟨hmem0, hjnot⟩)
      simpa [L] using hmemD7
    exact (Nat.cast_le.mpr (Finset.card_le_card hBsub)).trans hL
  have hcard : (S.card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by exact_mod_cast hcardNat
  dsimp [S] at hcard ⊢
  linarith


/-! ### Projection and norm helpers -/

lemma betaOf_projNoiseless {n p : ℕ} (ω : Sample n p) :
    betaOf (projNoiseless ω) = betaOf ω := rfl

lemma Xof_projNoiseless {n p : ℕ} (ω : Sample n p) :
    Xof (projNoiseless ω) = Xof ω := rfl

lemma yOf_projNoiseless {n p : ℕ} (ω : Sample n p) :
    yOf (projNoiseless ω) = matVec (Xof ω) (betaOf ω) := by
  unfold yOf
  rw [Xof_projNoiseless, betaOf_projNoiseless]
  simp [projNoiseless, zOf]

lemma yOf_eq_noiseless_add_z {n p : ℕ} (ω : Sample n p) :
    yOf ω = yOf (projNoiseless ω) + zOf ω := by
  unfold yOf
  rw [Xof_projNoiseless, betaOf_projNoiseless]
  simp [projNoiseless, zOf]

lemma matVec_coord_sub_residual_eq {n p : ℕ} (X : Mat n p) (y0 yσ : Vec n)
    (b0 bσ : Vec p) :
    yσ - matVec X bσ - y0 + matVec X b0 =
      (yσ - y0) + (matVec X b0 - matVec X bσ) := by
  abel

lemma norm_z_le_two_sigma_sqrt_of_sq_bound {n : ℕ} {σ : ℝ} (z : Vec n)
    (hn : 0 < n) (hσ : 0 < σ)
    (hz : ‖z‖ ^ 2 < 4 * σ ^ 2 * (n : ℝ)) :
    ‖z‖ ≤ 2 * σ * Real.sqrt (n : ℝ) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsq : (2 * σ * Real.sqrt (n : ℝ)) ^ 2 = 4 * σ ^ 2 * (n : ℝ) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hnR.le]
    ring
  have hle : ‖z‖ ^ 2 ≤ (2 * σ * Real.sqrt (n : ℝ)) ^ 2 := by
    rw [hsq]
    exact hz.le
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hle

lemma sq_div_64_mul_le_div (ω δ : ℝ) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hδ : 0 < δ) :
    ω ^ 2 / (64 * (δ + 1)) ≤ ω / 64 := by
  have hden : 0 < 64 * (δ + 1) := by positivity
  rw [div_le_iff₀ hden]
  have hωsq : ω ^ 2 ≤ ω := by nlinarith
  have hδ1 : 1 ≤ δ + 1 := by linarith
  have h2 : ω ≤ ω * (δ + 1) := by
    simpa using mul_le_mul_of_nonneg_left hδ1 hω0
  have hle : ω ^ 2 ≤ ω * (δ + 1) := hωsq.trans h2
  have heq : ω / 64 * (64 * (δ + 1)) = ω * (δ + 1) := by
    field_simp [show δ + 1 ≠ 0 by linarith]
  linarith

/- Fixed-`λ` comparison of an arbitrary noiseless Lasso family with an arbitrary
noisy Lasso family, with the support-difference error controlled by `η p`. -/
set_option maxHeartbeats 1000000 in
lemma noiseless_compare_fixed_tol
    {n p : ℕ → ℕ} {δ ε lam : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (hlam : 0 < lam)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hp : Tendsto p atTop atTop)
    (hν : IsPriorLaw ν ε)
    (fam0 : LassoFamily n p 0 ν)
    {η : ℝ} (hη : 0 < η) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ →
      ∀ famσ : LassoFamily n p σ ν,
        ∃ E : ∀ k, Set (Sample (n k) (p k)),
          (∀ k, MeasurableSet (E k)) ∧
          TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) E ∧
          (∀ k ω, ω ∈ E k →
            |((Vof (fun ω' lam' => fam0.betaHat k (projNoiseless ω') lam') ω lam : ℝ) -
              (Vof (famσ.betaHat k) ω lam : ℝ))| ≤ η * (p k : ℝ) ∧
            |((Tof (fun ω' lam' => fam0.betaHat k (projNoiseless ω') lam') ω lam : ℝ) -
              (Tof (famσ.betaHat k) ω lam : ℝ))| ≤ η * (p k : ℝ)) := by
  classical
  haveI : IsProbabilityMeasure ν := hν.1
  haveI : ∀ k, IsProbabilityMeasure (modelMeasure (n k) (p k) 0 ν) := fun k => by
    unfold modelMeasure; infer_instance
  obtain ⟨c2, c3, c4, σ0prop, hc2, hc3, hc4, hσ0prop, hprop⟩ :=
    bayati_montanari_proposition_3_6_small_sigma (n := n) (p := p) (δ := δ) (ε := ε) (ν := ν)
      hδ hε0 hε1 hnp hν (lamMin := lam) (lamMax := lam + 1) hlam (by linarith)
  obtain ⟨C, σ0321, hCpos, hσ0321, h321⟩ :=
    amp_eq_3_21_count_small_a (n := n) (p := p) (δ := δ) (ε := ε) (lam := lam) (ν := ν)
      hδ hε0 hε1 hlam hnp hν
  obtain ⟨cs, σ0small, hcspos, hσ0small, hsmall⟩ :=
    amp_small_coefficient_count_small_sigma (n := n) (p := p) (δ := δ) (ε := ε)
      (lam := lam) (ν := ν) hδ hε0 hε1 hlam hnp hν
  let omega0 : ℝ := min (1 / 2) η
  have homega0_pos : 0 < omega0 := lt_min (by norm_num) hη
  have homega0_lt1 : omega0 < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have homega0_le_eta : omega0 ≤ η := min_le_right _ _
  let cLarge : ℝ := min (c3 / 2) (η / 4)
  have hcLarge_pos : 0 < cLarge := lt_min (by linarith) (by linarith)
  have hcLarge_lt_c3 : cLarge < c3 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hcLarge_le_eta4 : cLarge ≤ η / 4 := min_le_right _ _
  let a0 : ℝ := min (c2 / 2) (min (1 / 2) (η / (4 * C)))
  have ha0_pos : 0 < a0 := by
    dsimp [a0]
    exact lt_min (by linarith) (lt_min (by norm_num) (div_pos hη (by positivity)))
  have ha0_le_c2half : a0 ≤ c2 / 2 := min_le_left _ _
  have ha0_lt_c2 : a0 < c2 := lt_of_le_of_lt ha0_le_c2half (by linarith)
  have ha0_le_half : a0 ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have ha0_lt_one : a0 < 1 := lt_of_le_of_lt ha0_le_half (by norm_num)
  have hCa0_le : C * a0 ≤ η / 4 := by
    have hle : a0 ≤ η / (4 * C) := le_trans (min_le_right _ _) (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_left hle hCpos.le
    have heq : C * (η / (4 * C)) = η / 4 := by
      field_simp [hCpos.ne']
    linarith
  let cX : ℝ := 1 + (Real.sqrt δ)⁻¹
  let M : ℝ := cX + 1
  have hM_nonneg : 0 ≤ M := by
    dsimp [M, cX]
    have : 0 ≤ (Real.sqrt δ)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg δ)
    linarith
  have hcX_lt_M : cX < M := by dsimp [M]; linarith
  let rc : ℝ := 2 * (Real.sqrt (((δ + 1) * M ^ 2) / (cLarge / 2)) + 1) + 1
  have hrc_pos : 0 < rc := by
    dsimp [rc]
    have : 0 ≤ Real.sqrt (((δ + 1) * M ^ 2) / (cLarge / 2)) := Real.sqrt_nonneg _
    linarith
  have hrc_cond : 2 * (Real.sqrt (((δ + 1) * M ^ 2) / (cLarge / 2)) + 1) < rc := by
    dsimp [rc]; linarith
  let σ0D7 : ℝ := a0 * lam / (4 * rc)
  have hσ0D7_pos : 0 < σ0D7 := by dsimp [σ0D7]; positivity
  let σ0D10 : ℝ := c4 * cs * omega0 ^ 2 / (16 * (δ + 1))
  have hσ0D10_pos : 0 < σ0D10 := by
    dsimp [σ0D10]
    positivity
  let σ0 : ℝ := min (min (min σ0prop σ0321) (min σ0small σ0D7)) σ0D10
  have hσ0_pos : 0 < σ0 := by
    dsimp [σ0]
    exact lt_min (lt_min (lt_min hσ0prop hσ0321) (lt_min hσ0small hσ0D7_pos)) hσ0D10_pos
  refine ⟨σ0, hσ0_pos, ?_⟩
  intro σ hσpos hσσ0 famσ
  haveI : ∀ k, IsProbabilityMeasure (modelMeasure (n k) (p k) σ ν) := fun k => by
    unfold modelMeasure; infer_instance
  have hσ_lt_prop : σ < σ0prop := lt_of_lt_of_le hσσ0 (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hσ_lt_321 : σ < σ0321 := lt_of_lt_of_le hσσ0 (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hσ_lt_small : σ < σ0small := lt_of_lt_of_le hσσ0 (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hσ_lt_D7 : σ < σ0D7 := lt_of_lt_of_le hσσ0 (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hσ_lt_D10 : σ < σ0D10 := lt_of_lt_of_le hσσ0 (min_le_right _ _)
  obtain ⟨c2', c3', c4', hc2le, hc3le, hc4le, hpropFam⟩ := hprop σ hσpos hσ_lt_prop
  obtain ⟨Eprop, hEprop_meas, hEprop_prob, hEprop_spec⟩ := hpropFam famσ
  obtain ⟨E321, hE321_meas, hE321_prob, hE321_spec⟩ :=
    h321 σ hσpos hσ_lt_321 famσ a0 ha0_pos ha0_lt_one
  obtain ⟨Esmall, hEsmall_meas, hEsmall_prob, hEsmall_spec⟩ :=
    hsmall σ hσpos hσ_lt_small famσ omega0 homega0_pos homega0_lt1
  have hEnoise_meas : ∀ k, MeasurableSet
      {ω : Sample (n k) (p k) |
        |‖zOf ω‖ ^ 2 / (n k : ℝ) - σ ^ 2| < 3 * σ ^ 2} := fun k =>
    measurableSet_abs_sub_lt (measurable_zOf_norm_sq_div_n (n := n) (k := k)) (σ ^ 2) (3 * σ ^ 2)
  have hEnoise_prob : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => |‖zOf ω‖ ^ 2 / (n k : ℝ) - σ ^ 2| < 3 * σ ^ 2) :=
    tendstoProbOne_noise_avg_sq (n := n) (p := p) (δ := δ) (σ := σ) (ν := ν)
      hδ hnp hp (by positivity : 0 < 3 * σ ^ 2)
  have hEop_meas : ∀ k, MeasurableSet
      {ω : Sample (n k) (p k) | opNorm2 (Xof ω) ≤ M} := fun k =>
    measurableSet_le measurable_opNorm2_Xof measurable_const
  have hEop_prob : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => opNorm2 (Xof ω) ≤ M) :=
    tendstoProbOne_opNorm_le (n := n) (p := p) (δ := δ) (σ := σ) (ν := ν)
      hδ hnp M hcX_lt_M
  have hEkkt_prob : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => ∀ j : Fin (p k), famσ.betaHat k ω lam j = 0 →
        |(matVec (Xof ω).transpose
          (yOf ω - matVec (Xof ω) (famσ.betaHat k ω lam))) j| < lam) :=
    lasso_generic_strict_kkt (n := n) (p := p) (δ := δ) (ε := ε) (σ := σ)
      (lam := lam) (ν := ν) hδ hε0 hε1 hσpos.le hlam hnp hν famσ
  have hEkkt_meas : ∀ k, MeasurableSet
      {ω : Sample (n k) (p k) | ∀ j : Fin (p k), famσ.betaHat k ω lam j = 0 →
        |(matVec (Xof ω).transpose
          (yOf ω - matVec (Xof ω) (famσ.betaHat k ω lam))) j| < lam} :=
    fun k => by
      simpa [KKTEvent] using measurableSet_strict_kkt_fixed
        (famσ.betaHat k) lam (famσ.measurable_betaHat k lam)
  let E0 : ∀ k, Set (Sample (n k) (p k)) := fun k =>
    ((((({ω | |‖zOf ω‖ ^ 2 / (n k : ℝ) - σ ^ 2| < 3 * σ ^ 2} ∩
        {ω | opNorm2 (Xof ω) ≤ M}) ∩
        {ω | ∀ j : Fin (p k), famσ.betaHat k ω lam j = 0 →
          |(matVec (Xof ω).transpose
            (yOf ω - matVec (Xof ω) (famσ.betaHat k ω lam))) j| < lam}) ∩
        Eprop k) ∩ E321 k) ∩ Esmall k)
  have hE0_meas : ∀ k, MeasurableSet (E0 k) := by
    intro k
    exact (((( (hEnoise_meas k).inter (hEop_meas k)).inter (hEkkt_meas k)).inter
      (hEprop_meas k)).inter (hE321_meas k)).inter (hEsmall_meas k)
  have h12 : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k => {ω | |‖zOf ω‖ ^ 2 / (n k : ℝ) - σ ^ 2| < 3 * σ ^ 2} ∩
        {ω | opNorm2 (Xof ω) ≤ M}) :=
    TendstoProbOne.inter hEnoise_meas hEop_meas hEnoise_prob hEop_prob
  have h123 : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k => ({ω | |‖zOf ω‖ ^ 2 / (n k : ℝ) - σ ^ 2| < 3 * σ ^ 2} ∩
        {ω | opNorm2 (Xof ω) ≤ M}) ∩
        {ω | ∀ j : Fin (p k), famσ.betaHat k ω lam j = 0 →
          |(matVec (Xof ω).transpose
            (yOf ω - matVec (Xof ω) (famσ.betaHat k ω lam))) j| < lam}) :=
    TendstoProbOne.inter (fun k => (hEnoise_meas k).inter (hEop_meas k)) hEkkt_meas h12 hEkkt_prob
  have h1234 : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k => (({ω | |‖zOf ω‖ ^ 2 / (n k : ℝ) - σ ^ 2| < 3 * σ ^ 2} ∩
        {ω | opNorm2 (Xof ω) ≤ M}) ∩
        {ω | ∀ j : Fin (p k), famσ.betaHat k ω lam j = 0 →
          |(matVec (Xof ω).transpose
            (yOf ω - matVec (Xof ω) (famσ.betaHat k ω lam))) j| < lam}) ∩
        Eprop k) :=
    TendstoProbOne.inter
      (fun k => ((hEnoise_meas k).inter (hEop_meas k)).inter (hEkkt_meas k))
      hEprop_meas h123 hEprop_prob
  have h12345 : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k => (((({ω | |‖zOf ω‖ ^ 2 / (n k : ℝ) - σ ^ 2| < 3 * σ ^ 2} ∩
        {ω | opNorm2 (Xof ω) ≤ M}) ∩
        {ω | ∀ j : Fin (p k), famσ.betaHat k ω lam j = 0 →
          |(matVec (Xof ω).transpose
            (yOf ω - matVec (Xof ω) (famσ.betaHat k ω lam))) j| < lam}) ∩
        Eprop k) ∩ E321 k)) :=
    TendstoProbOne.inter
      (fun k => (((hEnoise_meas k).inter (hEop_meas k)).inter (hEkkt_meas k)).inter
        (hEprop_meas k))
      hE321_meas h1234 hE321_prob
  have hE0_prob : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) E0 := by
    simpa [E0] using
      TendstoProbOne.inter
        (fun k => ((((hEnoise_meas k).inter (hEop_meas k)).inter (hEkkt_meas k)).inter
          (hEprop_meas k)).inter (hE321_meas k))
        hEsmall_meas h12345 hEsmall_prob
  have hp_nat : ∀ᶠ k in atTop, 0 < p k := hp.eventually (Ioi_mem_atTop 0)
  have hpR : ∀ᶠ k in atTop, 0 < (p k : ℝ) := by
    filter_upwards [hp_nat] with k hk
    exact_mod_cast hk
  have hnReal_atTop : Tendsto (fun k => (n k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_of_ratio hδ hnp hp
  have hn_nat : ∀ᶠ k in atTop, 0 < n k := by
    have hR : ∀ᶠ k in atTop, 0 < (n k : ℝ) :=
      hnReal_atTop.eventually (Ioi_mem_atTop 0)
    filter_upwards [hR] with k hk
    exact_mod_cast hk
  have hnp_lt : ∀ᶠ k in atTop, (n k : ℝ) < (δ + 1) * (p k : ℝ) := by
    have hrat : ∀ᶠ k in atTop, (n k : ℝ) / (p k : ℝ) < δ + 1 :=
      hnp.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [hpR, hrat] with k hp0 hratk
    have := (div_lt_iff₀ hp0).mp hratk
    simpa [mul_comm] using this
  let Cset : ∀ k, Set (Sample (n k) (p k)) := fun k =>
    {ω | 0 < p k ∧ 0 < n k ∧ (n k : ℝ) < (δ + 1) * (p k : ℝ)}
  have hCset_meas : ∀ k, MeasurableSet (Cset k) := by
    intro k
    have h1 : MeasurableSet {_ω : Sample (n k) (p k) | 0 < p k} :=
      measurableSet_lt measurable_const measurable_const
    have h2 : MeasurableSet {_ω : Sample (n k) (p k) | 0 < n k} :=
      measurableSet_lt measurable_const measurable_const
    have h3 : MeasurableSet {_ω : Sample (n k) (p k) |
        (n k : ℝ) < (δ + 1) * (p k : ℝ)} :=
      measurableSet_lt measurable_const measurable_const
    exact h1.inter (h2.inter h3)
  let E : ∀ k, Set (Sample (n k) (p k)) := fun k => E0 k ∩ Cset k
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k =>
    (hE0_meas k).inter (hCset_meas k)
  have hCev : ∀ᶠ k in atTop, Cset k = Set.univ := by
    filter_upwards [hp_nat, hn_nat, hnp_lt] with k hpk hnk hnpk
    ext ω
    simp [Cset, hpk, hnk, hnpk]
  have hE_prob : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) E := by
    refine TendstoProbOne.congr_eventually ?_ hE0_prob
    filter_upwards [hCev] with k hk
    ext ω
    simp [E, hk]
  refine ⟨E, hE_meas, hE_prob, ?_⟩
  intro k ωs hωs
  rcases hωs with ⟨hE0ω, hpk, hnk, hnpLt⟩
  rcases hE0ω with ⟨⟨⟨⟨⟨hnoise, hop⟩, hkkt⟩, hpropW⟩, h321W⟩, hsmallW⟩
  simp only [Set.mem_setOf_eq] at hnoise hop hkkt
  have hpropW' := hEprop_spec k ωs hpropW
  have h321W' := hE321_spec k ωs h321W
  have hsmallW' := hEsmall_spec k ωs hsmallW
  have hpRk : (0 : ℝ) < (p k : ℝ) := by exact_mod_cast hpk
  have hnRk : (0 : ℝ) < (n k : ℝ) := by exact_mod_cast hnk
  have hσ_le_two : σ * 4 * rc < a0 * lam := by
    have h4 : 0 < 4 * rc := by positivity
    have := (lt_div_iff₀ h4).mp hσ_lt_D7
    nlinarith
  have hsmallD7 : 2 * rc * σ < a0 * lam := by
    have hpos2 : 0 < 2 * rc * σ := mul_pos (by positivity) hσpos
    have hhalf : 2 * rc * σ < σ * 4 * rc := by
      have : σ * 4 * rc - 2 * rc * σ = 2 * rc * σ := by ring
      linarith
    exact lt_trans hhalf hσ_le_two
  have hz_norm : ‖zOf ωs‖ ≤ 2 * σ * Real.sqrt (n k : ℝ) := by
    have hlt := (abs_lt.mp hnoise).2
    have hdiv : ‖zOf ωs‖ ^ 2 / (n k : ℝ) < 4 * σ ^ 2 := by linarith
    have hzsq : ‖zOf ωs‖ ^ 2 < 4 * σ ^ 2 * (n k : ℝ) := by
      have := (div_lt_iff₀ hnRk).mp hdiv
      simpa [mul_comm] using this
    exact norm_z_le_two_sigma_sqrt_of_sq_bound (zOf ωs) hnk hσpos hzsq
  let X : Mat (n k) (p k) := Xof ωs
  let y0 : Vec (n k) := yOf (projNoiseless ωs)
  let yσ : Vec (n k) := yOf ωs
  let b0 : Vec (p k) := fam0.betaHat k (projNoiseless ωs) lam
  let bσ : Vec (p k) := famσ.betaHat k ωs lam
  have hmin0 : ∀ c : Vec (p k), lassoObj X y0 lam b0 ≤ lassoObj X y0 lam c :=
    fam0.isMin_betaHat k (projNoiseless ωs) lam hlam
  have hminσ : ∀ c : Vec (p k), lassoObj X yσ lam bσ ≤ lassoObj X yσ lam c :=
    famσ.isMin_betaHat k ωs lam hlam
  have hyσ_eq : yσ = y0 + zOf ωs := by
    dsimp [y0, yσ]
    exact yOf_eq_noiseless_add_z ωs
  have hD4 : ‖matVec X b0 - matVec X bσ‖ ≤ ‖y0 - yσ‖ :=
    lasso_pred_nonexpansive X y0 yσ hlam hmin0 hminσ
  have hD4z : ‖matVec X b0 - matVec X bσ‖ ≤ ‖zOf ωs‖ := by
    have hy : y0 - yσ = -zOf ωs := by rw [hyσ_eq]; abel
    simpa [hy] using hD4
  let Lset : Finset (Fin (p k)) := Finset.univ.filter (fun j : Fin (p k) =>
    |(matVec X.transpose (yσ - matVec X bσ - y0 + matVec X b0)) j| > 2 * rc * σ)
  have hLcount : (Lset.card : ℝ) ≤ cLarge * (p k : ℝ) := by
    have hres : yσ - matVec X bσ - y0 + matVec X b0 =
        zOf ωs + (matVec X b0 - matVec X bσ) := by
      rw [hyσ_eq]
      abel
    have hc := count_large_inner_add (X := X) (u := zOf ωs)
      (v := matVec X b0 - matVec X bσ) hδ hσpos hcLarge_pos hM_nonneg hnk hnpLt hop
      hz_norm (hD4z.trans hz_norm) hrc_cond
    have hsum : zOf ωs + (matVec X b0 - matVec X bσ) =
        yσ - matVec X bσ - y0 + matVec X b0 := hres.symm
    simpa [Lset, hsum] using hc
  have hLcard_prop : (Lset.card : ℝ) ≤ c3' * (p k : ℝ) := by
    have h1 : cLarge * (p k : ℝ) ≤ c3' * (p k : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact le_trans hcLarge_lt_c3.le (hc3le)
    exact hLcount.trans h1
  have hpropWlam := hpropW' lam ⟨le_rfl, by linarith [hlam]⟩ Lset hLcard_prop
  have hsubUnion := support_sub_subset_union X y0 yσ hlam ha0_pos ha0_lt_one hsmallD7
    hmin0 hminσ hkkt
  obtain ⟨gσ, hgσabs, hgσsign, hkktσ, hsuppsub⟩ := hsubUnion
  have hgrad_eq : lassoGrad X yσ bσ lam = gσ := by
    unfold lassoGrad
    rw [hkktσ]
    simpa [smul_smul, inv_mul_cancel₀ hlam.ne'] using rfl
  have hSa_sub : Finset.univ.filter (fun j : Fin (p k) => 1 - a0 ≤ |gσ j|) ⊆
      Finset.univ.filter (fun j : Fin (p k) => 1 - c2' ≤ |lassoGrad X yσ bσ lam j|) := by
    intro j hj
    have hj' : 1 - a0 ≤ |gσ j| := (Finset.mem_filter.mp hj).2
    have hc2le' : c2 ≤ c2' := hc2le
    have ha_lt_c2' : a0 < c2' := lt_of_lt_of_le ha0_lt_c2 hc2le
    have h1 : 1 - c2' ≤ 1 - a0 := by linarith
    have h2 : 1 - c2' ≤ |gσ j| := le_trans h1 hj'
    rw [hgrad_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h2
  have hUnion_sub : (Finset.univ.filter (fun j : Fin (p k) => 1 - a0 ≤ |gσ j|)) ∪ Lset ⊆
      (Finset.univ.filter (fun j : Fin (p k) => 1 - c2' ≤ |lassoGrad X yσ bσ lam j|)) ∪ Lset := by
    intro j hj
    rcases Finset.mem_union.mp hj with h | h
    · exact Finset.mem_union_left _ (hSa_sub h)
    · exact Finset.mem_union_right _ h
  have hgood' : SubMatrixGood X
      ((Finset.univ.filter (fun j : Fin (p k) => 1 - a0 ≤ |gσ j|)) ∪ Lset) c4' :=
    SubMatrixGood.mono hUnion_sub hpropWlam
  have hgoodc : SubMatrixGood X
      ((Finset.univ.filter (fun j : Fin (p k) => 1 - a0 ≤ |gσ j|)) ∪ Lset) c4 := by
    intro v hv
    have h1 := hgood' v hv
    have hle : c4 * ‖v‖ ≤ c4' * ‖v‖ := by
      apply mul_le_mul_of_nonneg_right hc4le (norm_nonneg _)
    exact hle.trans h1
  have hsub := hsuppsub
  have hc4norm : c4 * ‖b0 - bσ‖ ≤ ‖zOf ωs‖ := by
    have h1 := norm_sub_le_of_good_submatrix X y0 yσ b0 bσ hc4 hsub hgoodc hD4
    have hy : y0 - yσ = -zOf ωs := by rw [hyσ_eq]; abel
    simpa [hy] using h1
  have hbnorm_le : ‖b0 - bσ‖ ≤ 2 * σ * Real.sqrt (n k : ℝ) / c4 := by
    rw [le_div_iff₀ hc4]
    have h := hc4norm.trans hz_norm
    simpa [mul_comm] using h
  have hKbound : ‖bσ - b0‖ ^ 2 ≤ (4 * σ ^ 2 * (δ + 1) / c4 ^ 2) * (p k : ℝ) := by
    have hnorm_eq : ‖bσ - b0‖ = ‖b0 - bσ‖ := norm_sub_rev _ _
    rw [hnorm_eq]
    have hsq : ‖b0 - bσ‖ ^ 2 ≤ (2 * σ * Real.sqrt (n k : ℝ) / c4) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) hbnorm_le 2
    calc
      ‖b0 - bσ‖ ^ 2 ≤ (2 * σ * Real.sqrt (n k : ℝ) / c4) ^ 2 := hsq
      _ = 4 * σ ^ 2 * (n k : ℝ) / c4 ^ 2 := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hnRk.le]
        ring
      _ ≤ 4 * σ ^ 2 * ((δ + 1) * (p k : ℝ)) / c4 ^ 2 := by
        have hnum : 4 * σ ^ 2 * (n k : ℝ) ≤ 4 * σ ^ 2 * ((δ + 1) * (p k : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hnpLt.le
          positivity
        exact div_le_div_of_nonneg_right hnum (sq_nonneg c4)
      _ = (4 * σ ^ 2 * (δ + 1) / c4 ^ 2) * (p k : ℝ) := by ring
  have hνsmall : 0 < cs * omega0 := mul_pos hcspos homega0_pos
  have hKratio : (4 * σ ^ 2 * (δ + 1) / c4 ^ 2) / (cs * omega0) ^ 2 ≤ omega0 / 4 := by
    have hApos : 0 < c4 * cs * omega0 ^ 2 / (16 * (δ + 1)) := by positivity
    have hσsq : σ ^ 2 < (c4 * cs * omega0 ^ 2 / (16 * (δ + 1))) ^ 2 := by
      exact pow_lt_pow_left₀ hσ_lt_D10 hσpos.le (by norm_num)
    have hδ1pos : 0 < δ + 1 := by linarith
    have hdenpos : 0 < c4 ^ 2 * cs ^ 2 * omega0 ^ 2 := by positivity
    have hA_sq : (c4 * cs * omega0 ^ 2 / (16 * (δ + 1))) ^ 2 =
        c4 ^ 2 * cs ^ 2 * omega0 ^ 4 / (256 * (δ + 1) ^ 2) := by
      field_simp [hδ1pos.ne']
      ring
    rw [hA_sq] at hσsq
    have hleft : 4 * σ ^ 2 * (δ + 1) <
        c4 ^ 2 * cs ^ 2 * omega0 ^ 4 / (64 * (δ + 1)) := by
      have h1 : 0 < 4 * (δ + 1) := by positivity
      have h2 := mul_lt_mul_of_pos_left hσsq h1
      have heq1 : 4 * (δ + 1) * (c4 ^ 2 * cs ^ 2 * omega0 ^ 4 / (256 * (δ + 1) ^ 2)) =
          c4 ^ 2 * cs ^ 2 * omega0 ^ 4 / (64 * (δ + 1)) := by
        field_simp [hδ1pos.ne']
        ring
      linarith
    have hratioEq : (4 * σ ^ 2 * (δ + 1) / c4 ^ 2) / (cs * omega0) ^ 2 =
        4 * σ ^ 2 * (δ + 1) / (c4 ^ 2 * cs ^ 2 * omega0 ^ 2) := by
      field_simp [hdenpos.ne']
    rw [hratioEq]
    have hdiv : 4 * σ ^ 2 * (δ + 1) / (c4 ^ 2 * cs ^ 2 * omega0 ^ 2) <
        (c4 ^ 2 * cs ^ 2 * omega0 ^ 4 / (64 * (δ + 1))) /
          (c4 ^ 2 * cs ^ 2 * omega0 ^ 2) :=
      div_lt_div_of_pos_right hleft hdenpos
    have hsimp : (c4 ^ 2 * cs ^ 2 * omega0 ^ 4 / (64 * (δ + 1))) /
        (c4 ^ 2 * cs ^ 2 * omega0 ^ 2) = omega0 ^ 2 / (64 * (δ + 1)) := by
      field_simp [hdenpos.ne', hδ1pos.ne']
    rw [hsimp] at hdiv
    have homega_sq_le : omega0 ^ 2 ≤ omega0 := by
      have hmul := mul_le_mul_of_nonneg_left homega0_lt1.le homega0_pos.le
      simpa [sq, mul_one] using hmul
    have hdivle : omega0 ^ 2 / (64 * (δ + 1)) ≤ omega0 / 64 :=
      sq_div_64_mul_le_div omega0 δ homega0_pos.le (le_of_lt homega0_lt1) hδ
    linarith
  have hSσ0 : ((support bσ \ support b0).card : ℝ) ≤ omega0 * (p k : ℝ) / 2 :=
    card_support_sigma_sdiff_zero_le b0 bσ hνsmall homega0_pos hKbound hKratio hsmallW'
  have hK21count : ((Finset.univ.filter (fun j : Fin (p k) =>
      (1 - a0) * lam ≤ |(matVec X.transpose (yσ - matVec X bσ)) j| ∧
      |(matVec X.transpose (yσ - matVec X bσ)) j| < lam)).card : ℝ) ≤
      (C * a0) * (p k : ℝ) := by
    have hw := h321W'
    dsimp [X, yσ] at hw ⊢
    simpa [mul_assoc] using hw
  have hS0σ_raw : ((support b0 \ support bσ).card : ℝ) ≤
      (C * a0) * (p k : ℝ) + cLarge * (p k : ℝ) :=
    card_support_zero_sdiff_sigma_le X y0 yσ hlam ha0_pos ha0_lt_one hsmallD7
      hmin0 hminσ hkkt hK21count hLcount
  have hS0σ : ((support b0 \ support bσ).card : ℝ) ≤ (η / 4) * (p k : ℝ) + (η / 4) * (p k : ℝ) := by
    have h1 : (C * a0) * (p k : ℝ) ≤ (η / 4) * (p k : ℝ) := by
      apply mul_le_mul_of_nonneg_right hCa0_le (Nat.cast_nonneg _)
    have h2 : cLarge * (p k : ℝ) ≤ (η / 4) * (p k : ℝ) := by
      apply mul_le_mul_of_nonneg_right hcLarge_le_eta4 (Nat.cast_nonneg _)
    linarith
  have hS0σ' : ((support b0 \ support bσ).card : ℝ) ≤ (η / 2) * (p k : ℝ) := by
    linarith
  have hSσ0' : ((support bσ \ support b0).card : ℝ) ≤ (η / 2) * (p k : ℝ) := by
    have h1 : omega0 * (p k : ℝ) / 2 ≤ (η / 2) * (p k : ℝ) := by
      have hp0 : 0 ≤ (p k : ℝ) := Nat.cast_nonneg _
      nlinarith [homega0_le_eta, hp0]
    exact hSσ0.trans h1
  let est0 : Sample (n k) (p k) → ℝ → Vec (p k) :=
    fun ω' lam' => fam0.betaHat k (projNoiseless ω') lam'
  let estσ : Sample (n k) (p k) → ℝ → Vec (p k) := famσ.betaHat k
  have hVraw := abs_Vof_sub_le_support_diff_est est0 estσ ωs lam
  have hTraw := abs_Tof_sub_le_support_diff_est est0 estσ ωs lam
  have hVbound : |((Vof est0 ωs lam : ℝ) - (Vof estσ ωs lam : ℝ))| ≤ η * (p k : ℝ) := by
    have hsum : ((support (est0 ωs lam) \ support (estσ ωs lam)).card : ℝ) +
        ((support (estσ ωs lam) \ support (est0 ωs lam)).card : ℝ) ≤ η * (p k : ℝ) := by
      have h1 : ((support b0 \ support bσ).card : ℝ) ≤ (η / 2) * (p k : ℝ) := hS0σ'
      have h2 : ((support bσ \ support b0).card : ℝ) ≤ (η / 2) * (p k : ℝ) := hSσ0'
      have hsum2 : (η / 2) * (p k : ℝ) + (η / 2) * (p k : ℝ) = η * (p k : ℝ) := by ring
      have hsumLe := add_le_add h1 h2
      rw [hsum2] at hsumLe
      simpa [est0, estσ, b0, bσ] using hsumLe
    exact hVraw.trans hsum
  have hTbound : |((Tof est0 ωs lam : ℝ) - (Tof estσ ωs lam : ℝ))| ≤ η * (p k : ℝ) := by
    have hsum : ((support (est0 ωs lam) \ support (estσ ωs lam)).card : ℝ) +
        ((support (estσ ωs lam) \ support (est0 ωs lam)).card : ℝ) ≤ η * (p k : ℝ) := by
      have h1 : ((support b0 \ support bσ).card : ℝ) ≤ (η / 2) * (p k : ℝ) := hS0σ'
      have h2 : ((support bσ \ support b0).card : ℝ) ≤ (η / 2) * (p k : ℝ) := hSσ0'
      have hsum2 : (η / 2) * (p k : ℝ) + (η / 2) * (p k : ℝ) = η * (p k : ℝ) := by ring
      have hsumLe := add_le_add h1 h2
      rw [hsum2] at hsumLe
      simpa [est0, estσ, b0, bσ] using hsumLe
    exact hTraw.trans hsum
  exact ⟨hVbound, hTbound⟩

end
end LassoFDR
