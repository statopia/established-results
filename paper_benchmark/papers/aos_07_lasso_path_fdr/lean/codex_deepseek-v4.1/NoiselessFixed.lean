import NoiselessCompare2
import MeasurableLasso

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator

namespace LassoFDR
noncomputable section

/-! ## Noiseless fixed-`λ` limits and the noiseless trade-off theorem -/

lemma Vof_proj_eq {n p : ℕ} (est : Sample n p → ℝ → Vec p)
    (ω : Sample n p) (lam : ℝ) :
    Vof (fun ω' lam' => est (projNoiseless ω') lam') ω lam =
      Vof est (projNoiseless ω) lam := by
  rfl

lemma Tof_proj_eq {n p : ℕ} (est : Sample n p → ℝ → Vec p)
    (ω : Sample n p) (lam : ℝ) :
    Tof (fun ω' lam' => est (projNoiseless ω') lam') ω lam =
      Tof est (projNoiseless ω) lam := by
  rfl

/- The noiseless fixed-`λ` limit of `(V/p, T/p)`, obtained from the noisy
limit at a sufficiently small noise level plus the D.12 comparison. -/
set_option maxHeartbeats 800000 in
lemma tendstoProbOne_VT_tol_noiseless
    {n p : ℕ → ℕ} {δ ε lam tol : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (hlam : 0 < lam)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hp : Tendsto p atTop atTop)
    (hν : IsPriorLaw ν ε)
    (fam0 : LassoFamily n p 0 ν)
    (F : ℝ → ℝ → ℝ × ℝ)
    (hstate : ∀ σ lam, 0 ≤ σ → 0 < lam →
      IsAMPState ν δ σ lam (F σ lam).1 (F σ lam).2)
    (hFcont : ∀ lam, 0 < lam → ContinuousOn (fun σ => F σ lam) (Set.Ici 0))
    (htol : 0 < tol) :
    TendstoProbOne (fun k => modelMeasure (n k) (p k) 0 ν)
      (fun k ω =>
        |(Vof (fam0.betaHat k) ω lam : ℝ) / (p k : ℝ) -
          fdInf ν ε (F 0 lam).1| < tol ∧
        |(Tof (fam0.betaHat k) ω lam : ℝ) / (p k : ℝ) -
          tdInf ν ε (F 0 lam).1 (F 0 lam).2| < tol) := by
  classical
  haveI : IsProbabilityMeasure ν := hν.1
  haveI : ∀ k, IsProbabilityMeasure (modelMeasure (n k) (p k) 0 ν) := fun k => by
    unfold modelMeasure; infer_instance
  -- Continuity of the limiting curves at `σ = 0`.
  have hF0cont : ContinuousWithinAt (fun σ => F σ lam) (Set.Ioi 0) 0 :=
    ((hFcont lam hlam) 0 (Set.mem_Ici.mpr le_rfl)).mono Set.Ioi_subset_Ici_self
  have hfd_cont : ContinuousWithinAt (fun σ => fdInf ν ε (F σ lam).1) (Set.Ioi 0) 0 :=
    ((continuous_fdInf ν ε).continuousAt).comp_continuousWithinAt
      ((continuous_fst.continuousAt).comp_continuousWithinAt hF0cont)
  have h0map : F 0 lam ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 := by
    have hs := hstate 0 lam le_rfl hlam
    exact ⟨lt_of_le_of_lt (le_max_right _ _) hs.alpha_pos, hs.tau_pos⟩
  have hmap : Set.MapsTo (fun σ => F σ lam) (Set.Ioi 0) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
    intro σ hσ
    have hs := hstate σ lam hσ.le hlam
    exact ⟨lt_of_le_of_lt (le_max_right _ _) hs.alpha_pos, hs.tau_pos⟩
  have htd_cont : ContinuousWithinAt
      (fun σ => tdInf ν ε (F σ lam).1 (F σ lam).2) (Set.Ioi 0) 0 := by
    exact ContinuousWithinAt.comp
      (g := fun p : ℝ × ℝ => tdInf ν ε p.1 p.2)
      (f := fun σ : ℝ => F σ lam) (x := (0 : ℝ))
      (t := Set.Ioi 0 ×ˢ Set.Ioi 0) (s := Set.Ioi 0)
      ((continuousOn_tdInf_pair (ν := ν) ε) (F 0 lam) h0map)
      hF0cont hmap
  have hfd_tend := hfd_cont.tendsto
  have htd_tend := htd_cont.tendsto
  rw [Metric.tendsto_nhdsWithin_nhds] at hfd_tend htd_tend
  obtain ⟨δfd, hδfd_pos, hfdclose⟩ := hfd_tend (tol / 4) (by linarith)
  obtain ⟨δtd, hδtd_pos, htdclose⟩ := htd_tend (tol / 4) (by linarith)
  let δcurve : ℝ := min δfd δtd
  have hδcurve_pos : 0 < δcurve := lt_min hδfd_pos hδtd_pos
  -- D.12 comparison at tolerance `tol / 4` in units of `p`.
  obtain ⟨σ0cmp, hσ0cmp_pos, hcmp⟩ :=
    noiseless_compare_fixed_tol (n := n) (p := p) (δ := δ) (ε := ε) (lam := lam) (ν := ν)
      hδ hε0 hε1 hlam hnp hp hν fam0 (η := tol / 4) (by linarith)
  let σ : ℝ := min (δcurve / 2) (σ0cmp / 2)
  have hσ_pos : 0 < σ := lt_min (by linarith) (by linarith)
  have hσ_lt_curve : σ < δcurve := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hσ_lt_cmp : σ < σ0cmp := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  haveI : ∀ k, IsProbabilityMeasure (modelMeasure (n k) (p k) σ ν) := fun k => by
    unfold modelMeasure; infer_instance
  let famσ : LassoFamily n p σ ν := lassoFamily n p σ ν
  obtain ⟨Ecmp, hEcmp_meas, hEcmp_prob, hEcmp_spec⟩ :=
    hcmp σ hσ_pos hσ_lt_cmp famσ
  have hVTσ : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω =>
        |(Vof (famσ.betaHat k) ω lam : ℝ) / (p k : ℝ) -
          fdInf ν ε (F σ lam).1| < tol / 4 ∧
        |(Tof (famσ.betaHat k) ω lam : ℝ) / (p k : ℝ) -
          tdInf ν ε (F σ lam).1 (F σ lam).2| < tol / 4) :=
    tendstoProbOne_VT_tol_fixed (n := n) (p := p) (δ := δ) (ε := ε) (σ := σ)
      (lam := lam) (tol := tol / 4) (α := (F σ lam).1) (τ := (F σ lam).2) (ν := ν)
      hδ hε0 hε1 hσ_pos hlam hnp hν famσ (hstate σ lam hσ_pos.le hlam) (by linarith)
  have hVTσ_meas : ∀ k, MeasurableSet
      {ω : Sample (n k) (p k) |
        |(Vof (famσ.betaHat k) ω lam : ℝ) / (p k : ℝ) -
          fdInf ν ε (F σ lam).1| < tol / 4 ∧
        |(Tof (famσ.betaHat k) ω lam : ℝ) / (p k : ℝ) -
          tdInf ν ε (F σ lam).1 (F σ lam).2| < tol / 4} := fun k =>
    measurableSet_VT_tol_fixed (famσ.betaHat k) lam (tol / 4)
      (fdInf ν ε (F σ lam).1) (tdInf ν ε (F σ lam).1 (F σ lam).2)
      (famσ.measurable_betaHat k lam)
  have hp_pos_eventually : ∀ᶠ k in atTop, 0 < p k := hp.eventually (Ioi_mem_atTop 0)
  let Epos : ∀ k, Set (Sample (n k) (p k)) := fun k => {_ω | 0 < p k}
  have hEpos_meas : ∀ k, MeasurableSet (Epos k) := fun k =>
    measurableSet_lt measurable_const measurable_const
  have hEpos_prob : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) Epos := by
    unfold TendstoProbOne
    have heq : ∀ k, (modelMeasure (n k) (p k) σ ν (Epos k)).toReal =
        if 0 < p k then (1 : ℝ) else 0 := by
      intro k
      by_cases hk : 0 < p k
      · have huniv : Epos k = Set.univ := by ext ω; simp [Epos, hk]
        rw [huniv, measure_univ, ENNReal.toReal_one, if_pos hk]
      · have hempty : Epos k = ∅ := by ext ω; simp [Epos, hk]
        rw [hempty, measure_empty, ENNReal.toReal_zero, if_neg hk]
    have hlim : Tendsto (fun k => if 0 < p k then (1 : ℝ) else 0) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hp_pos_eventually] with k hk
      simp [hk]
    simpa [heq] using hlim
  let En : ∀ k, Set (Sample (n k) (p k)) := fun k =>
    ((Ecmp k ∩ {ω : Sample (n k) (p k) |
        |(Vof (famσ.betaHat k) ω lam : ℝ) / (p k : ℝ) -
          fdInf ν ε (F σ lam).1| < tol / 4 ∧
        |(Tof (famσ.betaHat k) ω lam : ℝ) / (p k : ℝ) -
          tdInf ν ε (F σ lam).1 (F σ lam).2| < tol / 4}) ∩ Epos k)
  have hEn_meas : ∀ k, MeasurableSet (En k) := fun k =>
    ((hEcmp_meas k).inter (hVTσ_meas k)).inter (hEpos_meas k)
  have hCmpVT : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k => Ecmp k ∩ {ω : Sample (n k) (p k) |
        |(Vof (famσ.betaHat k) ω lam : ℝ) / (p k : ℝ) -
          fdInf ν ε (F σ lam).1| < tol / 4 ∧
        |(Tof (famσ.betaHat k) ω lam : ℝ) / (p k : ℝ) -
          tdInf ν ε (F σ lam).1 (F σ lam).2| < tol / 4}) :=
    TendstoProbOne.inter hEcmp_meas hVTσ_meas hEcmp_prob hVTσ
  have hEn_prob : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) En := by
    have h1 := TendstoProbOne.inter
      (fun k => (hEcmp_meas k).inter (hVTσ_meas k)) hEpos_meas hCmpVT hEpos_prob
    exact h1
  let A : ∀ k, Set (Sample (n k) (p k)) := fun k =>
    {ω | |(Vof (fam0.betaHat k) ω lam : ℝ) / (p k : ℝ) -
          fdInf ν ε (F 0 lam).1| < tol ∧
      |(Tof (fam0.betaHat k) ω lam : ℝ) / (p k : ℝ) -
          tdInf ν ε (F 0 lam).1 (F 0 lam).2| < tol}
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k =>
    measurableSet_VT_tol_fixed (fam0.betaHat k) lam tol
      (fdInf ν ε (F 0 lam).1) (tdInf ν ε (F 0 lam).1 (F 0 lam).2)
      (fam0.measurable_betaHat k lam)
  have hpre : ∀ k, En k ⊆ (projNoiseless (n := n k) (p := p k)) ⁻¹' A k := by
    intro k ω hω
    rcases hω with ⟨⟨hcmpω, hvtω⟩, hposω⟩
    simp only [Set.mem_setOf_eq] at hcmpω hvtω hposω
    have hpR : (0 : ℝ) < (p k : ℝ) := by exact_mod_cast hposω
    have hcmpV := (hEcmp_spec k ω hcmpω).1
    have hcmpT := (hEcmp_spec k ω hcmpω).2
    have hVabs : |(Vof (fam0.betaHat k) (projNoiseless ω) lam : ℝ) / (p k : ℝ) -
        (Vof (famσ.betaHat k) ω lam : ℝ) / (p k : ℝ)| ≤ tol / 4 := by
      have h := hcmpV
      rw [Vof_proj_eq] at h
      rw [← sub_div, abs_div, abs_of_pos hpR, div_le_iff₀ hpR]
      exact h
    have hTabs : |(Tof (fam0.betaHat k) (projNoiseless ω) lam : ℝ) / (p k : ℝ) -
        (Tof (famσ.betaHat k) ω lam : ℝ) / (p k : ℝ)| ≤ tol / 4 := by
      have h := hcmpT
      rw [Tof_proj_eq] at h
      rw [← sub_div, abs_div, abs_of_pos hpR, div_le_iff₀ hpR]
      exact h
    have hfdσ0 : |fdInf ν ε (F σ lam).1 - fdInf ν ε (F 0 lam).1| < tol / 4 := by
      have hσδ : dist σ (0 : ℝ) < δfd := by
        have hlt : σ < δfd := lt_of_lt_of_le hσ_lt_curve (min_le_left _ _)
        simpa [Real.dist_eq, abs_of_pos hσ_pos] using hlt
      have hd := hfdclose (x := σ) (by exact hσ_pos) hσδ
      simpa [Real.dist_eq] using hd
    have htdσ0 : |tdInf ν ε (F σ lam).1 (F σ lam).2 -
        tdInf ν ε (F 0 lam).1 (F 0 lam).2| < tol / 4 := by
      have hσδ : dist σ (0 : ℝ) < δtd := by
        have hlt : σ < δtd := lt_of_lt_of_le hσ_lt_curve (min_le_right _ _)
        simpa [Real.dist_eq, abs_of_pos hσ_pos] using hlt
      have hd := htdclose (x := σ) (by exact hσ_pos) hσδ
      simpa [Real.dist_eq] using hd
    have hVtri : |(Vof (fam0.betaHat k) (projNoiseless ω) lam : ℝ) / (p k : ℝ) -
        fdInf ν ε (F 0 lam).1| ≤
        |(Vof (fam0.betaHat k) (projNoiseless ω) lam : ℝ) / (p k : ℝ) -
          (Vof (famσ.betaHat k) ω lam : ℝ) / (p k : ℝ)| +
        |(Vof (famσ.betaHat k) ω lam : ℝ) / (p k : ℝ) -
          fdInf ν ε (F σ lam).1| +
        |fdInf ν ε (F σ lam).1 - fdInf ν ε (F 0 lam).1| := by
      have h := abs_add_le
        (((Vof (fam0.betaHat k) (projNoiseless ω) lam : ℝ) / (p k : ℝ) -
          (Vof (famσ.betaHat k) ω lam : ℝ) / (p k : ℝ)) +
          ((Vof (famσ.betaHat k) ω lam : ℝ) / (p k : ℝ) -
            fdInf ν ε (F σ lam).1))
        (fdInf ν ε (F σ lam).1 - fdInf ν ε (F 0 lam).1)
      have heq : ((Vof (fam0.betaHat k) (projNoiseless ω) lam : ℝ) / (p k : ℝ) -
          (Vof (famσ.betaHat k) ω lam : ℝ) / (p k : ℝ)) +
          ((Vof (famσ.betaHat k) ω lam : ℝ) / (p k : ℝ) -
            fdInf ν ε (F σ lam).1) +
          (fdInf ν ε (F σ lam).1 - fdInf ν ε (F 0 lam).1) =
          (Vof (fam0.betaHat k) (projNoiseless ω) lam : ℝ) / (p k : ℝ) -
            fdInf ν ε (F 0 lam).1 := by ring
      rw [heq] at h
      calc
        |(Vof (fam0.betaHat k) (projNoiseless ω) lam : ℝ) / (p k : ℝ) -
            fdInf ν ε (F 0 lam).1|
            ≤ |((Vof (fam0.betaHat k) (projNoiseless ω) lam : ℝ) / (p k : ℝ) -
              (Vof (famσ.betaHat k) ω lam : ℝ) / (p k : ℝ)) +
              ((Vof (famσ.betaHat k) ω lam : ℝ) / (p k : ℝ) -
                fdInf ν ε (F σ lam).1)| + |fdInf ν ε (F σ lam).1 - fdInf ν ε (F 0 lam).1| := h
        _ ≤ (|(Vof (fam0.betaHat k) (projNoiseless ω) lam : ℝ) / (p k : ℝ) -
              (Vof (famσ.betaHat k) ω lam : ℝ) / (p k : ℝ)| +
              |(Vof (famσ.betaHat k) ω lam : ℝ) / (p k : ℝ) -
                fdInf ν ε (F σ lam).1|) + |fdInf ν ε (F σ lam).1 - fdInf ν ε (F 0 lam).1| := by
              gcongr
              exact abs_add_le _ _
    have hVlt : |(Vof (fam0.betaHat k) (projNoiseless ω) lam : ℝ) / (p k : ℝ) -
        fdInf ν ε (F 0 lam).1| < tol := by
      have hvtV := hvtω.1
      linarith
    have hTtri : |(Tof (fam0.betaHat k) (projNoiseless ω) lam : ℝ) / (p k : ℝ) -
        tdInf ν ε (F 0 lam).1 (F 0 lam).2| ≤
        |(Tof (fam0.betaHat k) (projNoiseless ω) lam : ℝ) / (p k : ℝ) -
          (Tof (famσ.betaHat k) ω lam : ℝ) / (p k : ℝ)| +
        |(Tof (famσ.betaHat k) ω lam : ℝ) / (p k : ℝ) -
          tdInf ν ε (F σ lam).1 (F σ lam).2| +
        |tdInf ν ε (F σ lam).1 (F σ lam).2 -
          tdInf ν ε (F 0 lam).1 (F 0 lam).2| := by
      have h := abs_add_le
        (((Tof (fam0.betaHat k) (projNoiseless ω) lam : ℝ) / (p k : ℝ) -
          (Tof (famσ.betaHat k) ω lam : ℝ) / (p k : ℝ)) +
          ((Tof (famσ.betaHat k) ω lam : ℝ) / (p k : ℝ) -
            tdInf ν ε (F σ lam).1 (F σ lam).2))
        (tdInf ν ε (F σ lam).1 (F σ lam).2 - tdInf ν ε (F 0 lam).1 (F 0 lam).2)
      have heq : ((Tof (fam0.betaHat k) (projNoiseless ω) lam : ℝ) / (p k : ℝ) -
          (Tof (famσ.betaHat k) ω lam : ℝ) / (p k : ℝ)) +
          ((Tof (famσ.betaHat k) ω lam : ℝ) / (p k : ℝ) -
            tdInf ν ε (F σ lam).1 (F σ lam).2) +
          (tdInf ν ε (F σ lam).1 (F σ lam).2 -
            tdInf ν ε (F 0 lam).1 (F 0 lam).2) =
          (Tof (fam0.betaHat k) (projNoiseless ω) lam : ℝ) / (p k : ℝ) -
            tdInf ν ε (F 0 lam).1 (F 0 lam).2 := by ring
      rw [heq] at h
      calc
        |(Tof (fam0.betaHat k) (projNoiseless ω) lam : ℝ) / (p k : ℝ) -
            tdInf ν ε (F 0 lam).1 (F 0 lam).2|
            ≤ |((Tof (fam0.betaHat k) (projNoiseless ω) lam : ℝ) / (p k : ℝ) -
              (Tof (famσ.betaHat k) ω lam : ℝ) / (p k : ℝ)) +
              ((Tof (famσ.betaHat k) ω lam : ℝ) / (p k : ℝ) -
                tdInf ν ε (F σ lam).1 (F σ lam).2)| +
              |tdInf ν ε (F σ lam).1 (F σ lam).2 -
                tdInf ν ε (F 0 lam).1 (F 0 lam).2| := h
        _ ≤ (|(Tof (fam0.betaHat k) (projNoiseless ω) lam : ℝ) / (p k : ℝ) -
              (Tof (famσ.betaHat k) ω lam : ℝ) / (p k : ℝ)| +
              |(Tof (famσ.betaHat k) ω lam : ℝ) / (p k : ℝ) -
                tdInf ν ε (F σ lam).1 (F σ lam).2|) +
              |tdInf ν ε (F σ lam).1 (F σ lam).2 -
                tdInf ν ε (F 0 lam).1 (F 0 lam).2| := by
              gcongr
              exact abs_add_le _ _
    have hTlt : |(Tof (fam0.betaHat k) (projNoiseless ω) lam : ℝ) / (p k : ℝ) -
        tdInf ν ε (F 0 lam).1 (F 0 lam).2| < tol := by
      have hvtT := hvtω.2
      linarith
    exact ⟨hVlt, hTlt⟩
  have hpre_prob : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k => (projNoiseless (n := n k) (p := p k)) ⁻¹' A k) :=
    TendstoProbOne.mono hpre hEn_prob
  exact tendstoProbOne_zero_of_proj hA_meas hpre_prob

end
end LassoFDR
