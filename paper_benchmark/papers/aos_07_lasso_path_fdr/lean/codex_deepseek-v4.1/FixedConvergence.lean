import Tightness

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator

namespace LassoFDR
noncomputable section

/-! ## Fixed-`λ` convergence for a fixed prior and state -/

lemma fixed_lambda_fdp_tpp_close_noisy
    {n p : ℕ → ℕ} {δ ε σ lam α τ tol : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ)
    (hlam : 0 < lam)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hp : Tendsto p atTop atTop)
    (hν : IsPriorLaw ν ε)
    (fam : LassoFamily n p σ ν)
    (hstate : IsAMPState ν δ σ lam α τ)
    (htol : 0 < tol) :
    TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω =>
        |FDPof (fam.betaHat k) ω lam - fdpInfCurve ν ε α τ| < tol ∧
        |TPPof (fam.betaHat k) ω lam - tppInfCurve ν ε α τ| < tol) := by
  classical
  haveI : IsProbabilityMeasure ν := hν.1
  haveI : ∀ k, IsProbabilityMeasure (modelMeasure (n k) (p k) σ ν) := fun k => by
    unfold modelMeasure
    infer_instance
  have hFT := amp_fixed_lambda_fdp_tpp (n := n) (p := p) (δ := δ) (ε := ε)
    (σ := σ) (lam := lam) (ν := ν) hδ hε0 hε1 hσ hlam hnp hp hν fam hstate
  have hFmeas : ∀ k, Measurable (fun ω : Sample (n k) (p k) =>
      FDPof (fam.betaHat k) ω lam) := fun k =>
    measurable_FDPof_fixed (fam.betaHat k) lam (fam.measurable_betaHat k lam)
  have hTmeas : ∀ k, Measurable (fun ω : Sample (n k) (p k) =>
      TPPof (fam.betaHat k) ω lam) := fun k =>
    measurable_TPPof_fixed (fam.betaHat k) lam (fam.measurable_betaHat k lam)
  have hFprob := hFT.1.tendstoProbOne_lt hFmeas htol
  have hTprob := hFT.2.tendstoProbOne_lt hTmeas htol
  exact TendstoProbOne.inter
    (fun k => measurableSet_abs_sub_lt (hFmeas k) _ _)
    (fun k => measurableSet_abs_sub_lt (hTmeas k) _ _)
    hFprob hTprob

/-- Ratio conversion from convergence of `V/p` and `T/p` to convergence of
the false discovery proportion and true positive proportion. -/
lemma tendstoInProb_fdp_tpp_of_VT
    {n p : ℕ → ℕ} {δ ε σ lam α τ : ℝ} {ν : Measure ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hp : Tendsto p atTop atTop)
    (hν : IsPriorLaw ν ε)
    (fam : LassoFamily n p σ ν)
    (hstate : IsAMPState ν δ σ lam α τ)
    (hV : TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => (Vof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ)) (fdInf ν ε α))
    (hT : TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => (Tof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ))
      (tdInf ν ε α τ)) :
    TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => FDPof (fam.betaHat k) ω lam) (fdpInfCurve ν ε α τ) ∧
    TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => TPPof (fam.betaHat k) ω lam) (tppInfCurve ν ε α τ) := by
  haveI : IsProbabilityMeasure ν := hν.1
  haveI : ∀ k, IsProbabilityMeasure (modelMeasure (n k) (p k) σ ν) := fun k => by
    unfold modelMeasure
    infer_instance
  have hk := kOf_div_p_tendsto (n := n) (p := p) (σ := σ) hε0.le hε1 hν hp
  have hk' : TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => (kOf ω : ℝ) / (p k : ℝ)) ε := hk
  have hpR : Tendsto (fun k => ((p k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp
  have hinv0 : Tendsto (fun k => ((p k : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hpR
  have hone : TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k _ => (1 : ℝ) / (p k : ℝ)) 0 := by
    have h1 : Tendsto (fun k => (1 : ℝ) / (p k : ℝ)) atTop (𝓝 0) := by
      simpa [one_div] using hinv0
    exact TendstoInProb.of_tendsto h1
  have hVT : TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => (Vof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ) +
        (Tof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ))
      (fdInf ν ε α + tdInf ν ε α τ) := hV.add hT
  have hVT' : TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => (((Vof (fam.betaHat k) ω lam + Tof (fam.betaHat k) ω lam : ℕ) : ℝ) /
        (p k : ℝ))) (fdInf ν ε α + tdInf ν ε α τ) := by
    refine TendstoInProb.congr ?_ rfl hVT
    intro k ω
    push_cast
    ring
  have hdenF : TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => max ((((Vof (fam.betaHat k) ω lam + Tof (fam.betaHat k) ω lam : ℕ) : ℝ) /
          (p k : ℝ))) (1 / (p k : ℝ)))
      (max (fdInf ν ε α + tdInf ν ε α τ) 0) :=
    tendstoInProb_max hVT' hone
  have hfdpos : 0 < fdInf ν ε α := fdInf_pos (ν := ν) hε1 (by
    have := hstate.alpha_pos
    exact lt_of_le_of_lt (le_max_right _ _) this)
  have htdnonneg : 0 ≤ tdInf ν ε α τ :=
    tdInf_nonneg hν hε0.le (by
      have := hstate.alpha_pos
      exact lt_of_le_of_lt (le_max_right _ _) this)
  have hsumpos : 0 < fdInf ν ε α + tdInf ν ε α τ := by linarith
  have hdenF' : TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => max ((((Vof (fam.betaHat k) ω lam + Tof (fam.betaHat k) ω lam : ℕ) : ℝ) /
          (p k : ℝ))) (1 / (p k : ℝ)))
      (fdInf ν ε α + tdInf ν ε α τ) := by
    simpa [max_eq_left hsumpos.le] using hdenF
  have hratio := TendstoInProb.div hV hdenF' hsumpos
  have hratio' : TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => ((Vof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ)) /
        max ((((Vof (fam.betaHat k) ω lam + Tof (fam.betaHat k) ω lam : ℕ) : ℝ) /
          (p k : ℝ))) (1 / (p k : ℝ)))
      (fdpInfCurve ν ε α τ) := by
    refine TendstoInProb.congr (fun k ω => rfl) ?_ hratio
    unfold fdpInfCurve tdInf
    ring
  have hFDP : TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => FDPof (fam.betaHat k) ω lam) (fdpInfCurve ν ε α τ) := by
    refine TendstoInProb.congr_eventually ?_ hratio'
    filter_upwards [hp.eventually (Ioi_mem_atTop 0)] with k hkpos
    intro ω
    exact (FDPof_eq_div_of_pos (fam.betaHat k) ω lam hkpos).symm
  have hdenT : TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => max ((kOf ω : ℝ) / (p k : ℝ)) (1 / (p k : ℝ))) (max ε 0) :=
    tendstoInProb_max hk' hone
  have hdenT' : TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => max ((kOf ω : ℝ) / (p k : ℝ)) (1 / (p k : ℝ))) ε := by
    simpa [max_eq_left hε0.le] using hdenT
  have hratioT := TendstoInProb.div hT hdenT' hε0
  have hratioT' : TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => ((Tof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ)) /
        max ((kOf ω : ℝ) / (p k : ℝ)) (1 / (p k : ℝ)))
      (tppInfCurve ν ε α τ) := by
    simpa [tppInfCurve] using hratioT
  have hTPP : TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => TPPof (fam.betaHat k) ω lam) (tppInfCurve ν ε α τ) := by
    refine TendstoInProb.congr_eventually ?_ hratioT'
    filter_upwards [hp.eventually (Ioi_mem_atTop 0)] with k hkpos
    intro ω
    exact (TPPof_eq_div_of_pos (fam.betaHat k) ω lam hkpos).symm
  exact ⟨hFDP, hTPP⟩

lemma fixed_lambda_fdp_tpp_close_noiseless
    {n p : ℕ → ℕ} {δ ε lam α τ tol : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hlam : 0 < lam)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hp : Tendsto p atTop atTop)
    (hν : IsPriorLaw ν ε)
    (fam : LassoFamily n p 0 ν)
    (hstate : IsAMPState ν δ 0 lam α τ)
    (htol : 0 < tol) :
    TendstoProbOne (fun k => modelMeasure (n k) (p k) 0 ν)
      (fun k ω =>
        |FDPof (fam.betaHat k) ω lam - fdpInfCurve ν ε α τ| < tol ∧
        |TPPof (fam.betaHat k) ω lam - tppInfCurve ν ε α τ| < tol) := by
  classical
  haveI : IsProbabilityMeasure ν := hν.1
  haveI : ∀ k, IsProbabilityMeasure (modelMeasure (n k) (p k) 0 ν) := fun k => by
    unfold modelMeasure
    infer_instance
  obtain ⟨F, hFstate, _hFcontLam, hFcontσ⟩ :=
    exists_continuous_ampState_nonneg (ν := ν) (ε := ε) (δ := δ) hν hδ
  obtain ⟨p0, _hp0, huniq⟩ :=
    exists_unique_ampState (ν := ν) (ε := ε) (δ := δ) (σ := 0) (lam := lam)
      hν hδ le_rfl hlam
  have hpair : F 0 lam = (α, τ) :=
    (huniq (F 0 lam) (hFstate 0 lam le_rfl hlam)).trans
      (huniq (α, τ) hstate).symm
  have hVmeas : ∀ k, Measurable (fun ω : Sample (n k) (p k) =>
      (Vof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ)) := fun k =>
    (measurable_Vof_fixed (fam.betaHat k) lam (fam.measurable_betaHat k lam)).div_const _
  have hTmeas : ∀ k, Measurable (fun ω : Sample (n k) (p k) =>
      (Tof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ)) := fun k =>
    (measurable_Tof_fixed (fam.betaHat k) lam (fam.measurable_betaHat k lam)).div_const _
  have hVTprob : ∀ eps > 0, TendstoProbOne (fun k => modelMeasure (n k) (p k) 0 ν)
      (fun k ω =>
        |(Vof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ) - fdInf ν ε α| < eps ∧
        |(Tof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ) - tdInf ν ε α τ| < eps) := by
    intro eps heps
    have h := tendstoProbOne_VT_tol_noiseless (n := n) (p := p) (δ := δ)
      (ε := ε) (lam := lam) (tol := eps) (ν := ν)
      hδ hε0 hε1 hlam hnp hp hν fam F hFstate hFcontσ heps
    simpa [hpair] using h
  have hV : TendstoInProb (fun k => modelMeasure (n k) (p k) 0 ν)
      (fun k ω => (Vof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ)) (fdInf ν ε α) := by
    refine TendstoInProb.of_probOne_bound ?_ ?_
    · intro k eps heps
      exact measurableSet_abs_sub_lt (hVmeas k) (fdInf ν ε α) eps
    · intro eps heps
      exact TendstoProbOne.mono (fun k ω hω => hω.1) (hVTprob eps heps)
  have hT : TendstoInProb (fun k => modelMeasure (n k) (p k) 0 ν)
      (fun k ω => (Tof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ))
      (tdInf ν ε α τ) := by
    refine TendstoInProb.of_probOne_bound ?_ ?_
    · intro k eps heps
      exact measurableSet_abs_sub_lt (hTmeas k) (tdInf ν ε α τ) eps
    · intro eps heps
      exact TendstoProbOne.mono (fun k ω hω => hω.2) (hVTprob eps heps)
  have hFT := tendstoInProb_fdp_tpp_of_VT (n := n) (p := p) (δ := δ)
    (ε := ε) (σ := 0) (lam := lam) (α := α) (τ := τ) (ν := ν)
    hε0 hε1 hp hν fam hstate hV hT
  have hFmeas : ∀ k, Measurable (fun ω : Sample (n k) (p k) =>
      FDPof (fam.betaHat k) ω lam) := fun k =>
    measurable_FDPof_fixed (fam.betaHat k) lam (fam.measurable_betaHat k lam)
  have hTmeas' : ∀ k, Measurable (fun ω : Sample (n k) (p k) =>
      TPPof (fam.betaHat k) ω lam) := fun k =>
    measurable_TPPof_fixed (fam.betaHat k) lam (fam.measurable_betaHat k lam)
  have hFprob := hFT.1.tendstoProbOne_lt hFmeas htol
  have hTprob := hFT.2.tendstoProbOne_lt hTmeas' htol
  exact TendstoProbOne.inter
    (fun k => measurableSet_abs_sub_lt (hFmeas k) _ _)
    (fun k => measurableSet_abs_sub_lt (hTmeas' k) _ _)
    hFprob hTprob

lemma fixed_lambda_fdp_tpp_close
    {n p : ℕ → ℕ} {δ ε σ lam α τ tol : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (hσ : 0 ≤ σ)
    (hlam : 0 < lam)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hp : Tendsto p atTop atTop)
    (hν : IsPriorLaw ν ε)
    (fam : LassoFamily n p σ ν)
    (hstate : IsAMPState ν δ σ lam α τ)
    (htol : 0 < tol) :
    TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω =>
        |FDPof (fam.betaHat k) ω lam - fdpInfCurve ν ε α τ| < tol ∧
        |TPPof (fam.betaHat k) ω lam - tppInfCurve ν ε α τ| < tol) := by
  rcases lt_or_eq_of_le hσ with hσpos | hσzero
  · exact fixed_lambda_fdp_tpp_close_noisy hδ hε0 hε1 hσpos hlam hnp hp hν fam hstate htol
  · subst hσzero
    exact fixed_lambda_fdp_tpp_close_noiseless hδ hε0 hε1 hlam hnp hp hν fam hstate htol

end
end LassoFDR
