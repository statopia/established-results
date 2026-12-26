import FixedConvergence

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator

namespace LassoFDR
noncomputable section

/-! ## Theorem 2.1(d): tightness of the boundary curve -/

lemma theorem_2_1_d
    {n p : ℕ → ℕ} {δ ε σ : ℝ} {q : ℝ → ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (hσ : 0 ≤ σ)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hp : Tendsto p atTop atTop)
    (hqcont : ∀ u, 0 < u → u < uStar δ ε → ContinuousAt q u)
    (hqge : ∀ u, 0 < u → u < uStar δ ε → qStar δ ε u ≤ q u)
    (hqstrict : ∃ u0, 0 < u0 ∧ u0 < uStar δ ε ∧ qStar δ ε u0 < q u0) :
    ∃ ν : Measure ℝ, IsPriorLaw ν ε ∧
      ∃ lam0 η : ℝ, 0 < lam0 ∧ 0 < η ∧
        ∀ fam : LassoFamily n p σ ν,
          ¬ ∃ E : ∀ k, Set (Sample (n k) (p k)),
            (∀ k, MeasurableSet (E k)) ∧
            TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) E ∧
            (∀ k ω, ω ∈ E k → ∀ lam : ℝ, lam0 ≤ lam →
              FDPof (fam.betaHat k) ω lam ≥ q (TPPof (fam.betaHat k) ω lam) - η) := by
  classical
  obtain ⟨u0, hu0pos, hu0lt, hstrict⟩ := hqstrict
  have _ := hqge u0 hu0pos hu0lt
  let g : ℝ := q u0 - qStar δ ε u0
  have hgpos : 0 < g := sub_pos.mpr hstrict
  have hqcont_at : ContinuousAt q u0 := hqcont u0 hu0pos hu0lt
  rw [Metric.continuousAt_iff] at hqcont_at
  obtain ⟨δq, hδqpos, hqclose⟩ := hqcont_at (g / 8) (by linarith)
  let tolU : ℝ := min (u0 / 2) (δq / 2)
  have htolUpos : 0 < tolU := lt_min (by linarith) (by linarith)
  have htolU_le_dq : tolU ≤ δq / 2 := min_le_right _ _
  let tol : ℝ := min (g / 8) (tolU / 2)
  have htolpos : 0 < tol := lt_min (by linarith) (by linarith)
  have htol_g : tol ≤ g / 8 := min_le_left _ _
  have htol_U : tol ≤ tolU / 2 := min_le_right _ _
  obtain ⟨ν, α, τ, lam, hν, hlam_gt_one, hstate, htppClose, hfdpClose⟩ :=
    exists_sharpness_prior_and_state (δ := δ) (ε := ε) (σ := σ) (u := u0)
      hδ hε0 hε1 hσ hu0pos hu0lt zero_lt_one htolUpos (by linarith)
  have hlampos : 0 < lam := lt_trans zero_lt_one hlam_gt_one
  refine ⟨ν, hν, lam, g / 2, hlampos, by linarith, ?_⟩
  intro fam
  rintro ⟨E, hEmeas, hEprob, hEspec⟩
  haveI : IsProbabilityMeasure ν := hν.1
  let μ : ∀ k, Measure (Sample (n k) (p k)) :=
    fun k => modelMeasure (n k) (p k) σ ν
  haveI : ∀ k, IsProbabilityMeasure (μ k) := fun k => by
    dsimp [μ]
    unfold modelMeasure
    infer_instance
  let G : ∀ k, Set (Sample (n k) (p k)) := fun k =>
    {ω | |FDPof (fam.betaHat k) ω lam - fdpInfCurve ν ε α τ| < tol ∧
      |TPPof (fam.betaHat k) ω lam - tppInfCurve ν ε α τ| < tol}
  have hGprob : TendstoProbOne μ G := by
    have h := fixed_lambda_fdp_tpp_close (n := n) (p := p) (δ := δ) (ε := ε)
      (σ := σ) (lam := lam) (α := α) (τ := τ) (tol := tol) (ν := ν)
      hδ hε0 hε1 hσ hlampos hnp hp hν fam hstate htolpos
    simpa [μ, G] using h
  have hFmeas : ∀ k, Measurable (fun ω : Sample (n k) (p k) =>
      FDPof (fam.betaHat k) ω lam) := fun k =>
    measurable_FDPof_fixed (fam.betaHat k) lam (fam.measurable_betaHat k lam)
  have hTmeas : ∀ k, Measurable (fun ω : Sample (n k) (p k) =>
      TPPof (fam.betaHat k) ω lam) := fun k =>
    measurable_TPPof_fixed (fam.betaHat k) lam (fam.measurable_betaHat k lam)
  have hGmeas : ∀ k, MeasurableSet (G k) := fun k =>
    (measurableSet_abs_sub_lt (hFmeas k) _ _).inter
      (measurableSet_abs_sub_lt (hTmeas k) _ _)
  have hG_lt : ∀ k ω, ω ∈ G k →
      FDPof (fam.betaHat k) ω lam <
        q (TPPof (fam.betaHat k) ω lam) - g / 2 := by
    intro k ω hω
    have hFclose := hω.1
    have hTclose := hω.2
    have hF_lt : FDPof (fam.betaHat k) ω lam < qStar δ ε u0 + g / 4 := by
      have h1 := (abs_lt.mp hFclose).2
      have h2 := (abs_lt.mp hfdpClose).2
      linarith [h1, h2, htol_g, hgpos]
    have hT_u0 : |TPPof (fam.betaHat k) ω lam - u0| < δq := by
      have htri : |TPPof (fam.betaHat k) ω lam - u0| ≤
          |TPPof (fam.betaHat k) ω lam - tppInfCurve ν ε α τ| +
            |tppInfCurve ν ε α τ - u0| := abs_sub_le _ _ _
      have h1 : |TPPof (fam.betaHat k) ω lam - tppInfCurve ν ε α τ| < tolU / 2 :=
        lt_of_lt_of_le hTclose htol_U
      have h2 : |tppInfCurve ν ε α τ - u0| < tolU := htppClose
      linarith [htri, h1, h2, htolU_le_dq, hδqpos]
    have hq_gt : q u0 - g / 8 < q (TPPof (fam.betaHat k) ω lam) := by
      have hdist : dist (TPPof (fam.betaHat k) ω lam) u0 < δq := by
        simpa [Real.dist_eq] using hT_u0
      have hqdist := hqclose hdist
      have hqabs : |q (TPPof (fam.betaHat k) ω lam) - q u0| < g / 8 := by
        simpa [Real.dist_eq] using hqdist
      have := (abs_lt.mp hqabs).1
      linarith
    have hq_u0 : q u0 = qStar δ ε u0 + g := by
      dsimp [g]
      ring
    linarith [hF_lt, hq_gt, hq_u0]
  have hE_subset_compl : ∀ k, E k ⊆ (G k)ᶜ := by
    intro k ω hωE hωG
    have hspec := hEspec k ω hωE lam le_rfl
    have hlt := hG_lt k ω hωG
    linarith
  have hEprob' : TendstoProbOne μ E := by
    simpa [μ] using hEprob
  have hE_le : ∀ k, (μ k (E k)).toReal ≤ 1 - (μ k (G k)).toReal := by
    intro k
    calc
      (μ k (E k)).toReal ≤ (μ k (G k)ᶜ).toReal :=
        ENNReal.toReal_mono (measure_ne_top (μ k) _) (measure_mono (hE_subset_compl k))
      _ = 1 - (μ k (G k)).toReal := ENNReal.toReal_compl_eq_one_sub (μ k) (hGmeas k)
  have hUpper : Tendsto (fun k => 1 - (μ k (G k)).toReal) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hGprob
    simpa using h
  have hE_zero : Tendsto (fun k => (μ k (E k)).toReal) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun k => ENNReal.toReal_nonneg)
      (Eventually.of_forall hE_le) hUpper
  have hconf : (1 : ℝ) = 0 := tendsto_nhds_unique hEprob' hE_zero
  norm_num at hconf

end
end LassoFDR
