import AppendixB6
import AppendixC7

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator

namespace LassoFDR
noncomputable section

/-! ### Ratio approximation lemmas and compact-interval conversion -/

/-- The limiting FDP as a function of the empirical `(V/p, T/p, 1/p)` data. -/
def FDPapprox (v t s : ℝ) : ℝ := v / max (v + t) s

/-- The limiting TPP as a function of the empirical `(T/p, k/p, 1/p)` data. -/
def TPPapprox (t k s : ℝ) : ℝ := t / max k s

lemma FDPof_eq_FDPapprox {n p : ℕ} (est : Sample n p → ℝ → Vec p)
    (ω : Sample n p) (lam : ℝ) (hp : 0 < p) :
    FDPof est ω lam =
      FDPapprox ((Vof est ω lam : ℝ) / (p : ℝ))
        ((Tof est ω lam : ℝ) / (p : ℝ)) (1 / (p : ℝ)) := by
  rw [FDPof_eq_div_of_pos est ω lam hp]
  unfold FDPapprox
  congr 2
  push_cast
  ring

lemma TPPof_eq_TPPapprox {n p : ℕ} (est : Sample n p → ℝ → Vec p)
    (ω : Sample n p) (lam : ℝ) (hp : 0 < p) :
    TPPof est ω lam =
      TPPapprox ((Tof est ω lam : ℝ) / (p : ℝ))
        ((kOf ω : ℝ) / (p : ℝ)) (1 / (p : ℝ)) := by
  rw [TPPof_eq_div_of_pos est ω lam hp]
  rfl

lemma fdpInfCurve_eq_FDPapprox {ν : Measure ℝ} {ε α τ : ℝ}
    (hb : 0 < fdInf ν ε α + tdInf ν ε α τ) :
    FDPapprox (fdInf ν ε α) (tdInf ν ε α τ) 0 = fdpInfCurve ν ε α τ := by
  unfold FDPapprox fdpInfCurve
  rw [max_eq_left hb.le]

lemma tppInfCurve_eq_TPPapprox {ν : Measure ℝ} {ε α τ : ℝ} (hε : 0 < ε) :
    TPPapprox (tdInf ν ε α τ) ε 0 = tppInfCurve ν ε α τ := by
  unfold TPPapprox tppInfCurve
  rw [max_eq_left hε.le]

lemma FDPapprox_close_of_close
    {v0 t0 v t s bmin bmax vmax η eps : ℝ}
    (hv0 : 0 ≤ v0) (hvle : v0 ≤ vmax)
    (hbmin : 0 < bmin) (hble : bmin ≤ v0 + t0) (hble2 : v0 + t0 ≤ bmax)
    (heps : 0 < eps) (heps_b : eps ≤ bmin / 4)
    (hs : s < eps)
    (hv : |v - v0| < eps) (ht : |t - t0| < eps)
    (hbound : 2 * eps * (bmax + 2 * vmax) < η * bmin ^ 2) :
    |FDPapprox v t s - FDPapprox v0 t0 0| < η := by
  let b0 : ℝ := v0 + t0
  let b : ℝ := v + t
  have hb0_pos : 0 < b0 := lt_of_lt_of_le hbmin hble
  have hb0_le : b0 ≤ bmax := by simpa [b0] using hble2
  have hb_ge : bmin / 2 ≤ b := by
    have hv1 : -(eps) < v - v0 := (abs_lt.mp hv).1
    have ht1 : -(eps) < t - t0 := (abs_lt.mp ht).1
    have hepsb : 2 * eps ≤ bmin / 2 := by linarith
    dsimp [b]
    linarith
  have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) hb_ge
  have hs_lt_b : s ≤ b := by
    have hs_le : s ≤ eps := le_of_lt hs
    have : eps ≤ bmin / 4 := heps_b
    linarith
  have hmax_b : max b s = b := max_eq_left hs_lt_b
  have hmax_b0 : max b0 (0 : ℝ) = b0 := max_eq_left hb0_pos.le
  have hF1 : FDPapprox v t s = v / b := by
    simp [FDPapprox, b, hmax_b]
  have hF0 : FDPapprox v0 t0 0 = v0 / b0 := by
    simp [FDPapprox, b0, hmax_b0]
  rw [hF1, hF0]
  have hden_pos : 0 < b * b0 := mul_pos hb_pos hb0_pos
  have hid : v / b - v0 / b0 = (v * b0 - v0 * b) / (b * b0) := by
    field_simp [ne_of_gt hb_pos, ne_of_gt hb0_pos]
  rw [hid, abs_div, abs_of_pos hden_pos]
  have hdiff_b : |b - b0| ≤ |v - v0| + |t - t0| := by
    have : b - b0 = (v - v0) + (t - t0) := by dsimp [b, b0]; ring
    rw [this]
    exact abs_add_le _ _
  have hdiff_b_lt : |b - b0| < 2 * eps := by
    have := hdiff_b
    linarith
  have hnum1 : |v * b0 - v0 * b| ≤ |v - v0| * |b0| + |v0| * |b - b0| := by
    have hsplit : v * b0 - v0 * b = (v - v0) * b0 + v0 * (b0 - b) := by ring
    rw [hsplit]
    calc
      |(v - v0) * b0 + v0 * (b0 - b)|
          ≤ |(v - v0) * b0| + |v0 * (b0 - b)| := abs_add_le _ _
      _ = |v - v0| * |b0| + |v0| * |b - b0| := by
            rw [abs_mul, abs_mul, abs_sub_comm b0 b]
  have hnum2 : |v * b0 - v0 * b| ≤ eps * (bmax + 2 * vmax) := by
    have hb0abs : |b0| = b0 := abs_of_pos hb0_pos
    have hv0abs : |v0| = v0 := abs_of_nonneg hv0
    rw [hb0abs, hv0abs] at hnum1
    have h1 : |v - v0| * b0 ≤ eps * bmax := by
      exact mul_le_mul (le_of_lt hv) hb0_le (le_of_lt hb0_pos) (le_of_lt heps)
    have h2 : v0 * |b - b0| ≤ vmax * (2 * eps) := by
      exact mul_le_mul hvle (le_of_lt hdiff_b_lt) (abs_nonneg _) (le_trans hv0 hvle)
    nlinarith [hnum1, h1, h2]
  have hden_lb : bmin ^ 2 / 2 ≤ b * b0 := by
    have h1 : bmin / 2 ≤ b := hb_ge
    have h2 : bmin ≤ b0 := hble
    nlinarith [hbmin, hb_pos]
  have hB_nonneg : 0 ≤ eps * (bmax + 2 * vmax) := by
    have hbmax0 : 0 ≤ bmax := le_trans (le_of_lt hb0_pos) hb0_le
    have hvmax0 : 0 ≤ vmax := le_trans hv0 hvle
    nlinarith [heps, hbmax0, hvmax0]
  have hquot : |v * b0 - v0 * b| / (b * b0) ≤
      (eps * (bmax + 2 * vmax)) / (bmin ^ 2 / 2) := by
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    exact mul_le_mul hnum2 hden_lb (by positivity) hB_nonneg
  have hright : (eps * (bmax + 2 * vmax)) / (bmin ^ 2 / 2) < η := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hbound]
  exact lt_of_le_of_lt hquot hright

lemma TPPapprox_close_of_close
    {t0 k0 t k s tmax η eps : ℝ}
    (hk0 : 0 < k0) (htmax : |t0| ≤ tmax)
    (heps : 0 < eps) (heps_k : eps ≤ k0 / 4)
    (hs : s < eps)
    (ht : |t - t0| < eps) (hk : |k - k0| < eps)
    (hbound : 4 * eps * (k0 + tmax) < 3 * η * k0 ^ 2) :
    |TPPapprox t k s - TPPapprox t0 k0 0| < η := by
  have hk_lb : k0 - eps < k := by
    have := (abs_lt.mp hk).1
    linarith
  have hk_pos : 0 < k := by
    have : eps ≤ k0 / 4 := heps_k
    linarith
  have hk_ge : k0 / 2 ≤ k := by linarith
  have hs_lt_k : s ≤ k := by
    have : s < eps := hs
    have : eps ≤ k0 / 4 := heps_k
    linarith
  have hmax_k : max k s = k := max_eq_left hs_lt_k
  have hmax_k0 : max k0 (0 : ℝ) = k0 := max_eq_left hk0.le
  have hT1 : TPPapprox t k s = t / k := by
    simp [TPPapprox, hmax_k]
  have hT0 : TPPapprox t0 k0 0 = t0 / k0 := by
    simp [TPPapprox, hmax_k0]
  rw [hT1, hT0]
  have hden_pos : 0 < k * k0 := mul_pos hk_pos hk0
  have hid : t / k - t0 / k0 = (t * k0 - t0 * k) / (k * k0) := by
    field_simp [ne_of_gt hk_pos, ne_of_gt hk0]
  rw [hid, abs_div, abs_of_pos hden_pos]
  have hnum1 : |t * k0 - t0 * k| ≤ |t - t0| * k0 + |t0| * |k - k0| := by
    have hsplit : t * k0 - t0 * k = (t - t0) * k0 + t0 * (k0 - k) := by ring
    rw [hsplit]
    calc
      |(t - t0) * k0 + t0 * (k0 - k)|
          ≤ |(t - t0) * k0| + |t0 * (k0 - k)| := abs_add_le _ _
      _ = |t - t0| * k0 + |t0| * |k - k0| := by
            rw [abs_mul, abs_mul, abs_of_pos hk0, abs_sub_comm k0 k]
  have htmax0 : 0 ≤ tmax := le_trans (abs_nonneg t0) htmax
  have hnum2 : |t * k0 - t0 * k| ≤ eps * (k0 + tmax) := by
    have h1 : |t - t0| * k0 ≤ eps * k0 :=
      mul_le_mul_of_nonneg_right (le_of_lt ht) hk0.le
    have h2 : |t0| * |k - k0| ≤ tmax * eps :=
      mul_le_mul htmax (le_of_lt hk) (abs_nonneg _) htmax0
    nlinarith [hnum1, h1, h2]
  have hden_lb : 3 * k0 ^ 2 / 4 ≤ k * k0 := by
    have h1 : k0 / 2 ≤ k := hk_ge
    nlinarith [hk0]
  have hB_nonneg : 0 ≤ eps * (k0 + tmax) :=
    mul_nonneg heps.le (by linarith [hk0, htmax0])
  have hquot : |t * k0 - t0 * k| / (k * k0) ≤
      (eps * (k0 + tmax)) / (3 * k0 ^ 2 / 4) := by
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    exact mul_le_mul hnum2 hden_lb (by positivity) hB_nonneg
  have hright : (eps * (k0 + tmax)) / (3 * k0 ^ 2 / 4) < η := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hbound]
  exact lt_of_le_of_lt hquot hright

lemma tppInfCurve_pos_of_AMP {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {δ σ ε lam α τ : ℝ} (hν : IsPriorLaw ν ε) (hδ0 : 0 < δ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hα : 0 < α)
    (hstate : IsAMPState ν δ σ lam α τ) :
    0 < tppInfCurve ν ε α τ := by
  have he0 : 0 ≤ avgEps0 ν ε α τ := avgEps0_nonneg (ν := ν) (α := α) (τ := τ) hε0 hα
  have he1 : avgEps0 ν ε α τ < 1 := avgEps0_lt_one hν hε0 hα
  have hform : tppInfCurve ν ε α τ =
      (1 - avgEps0 ν ε α τ) * (2 * Phi (-α)) + avgEps0 ν ε α τ :=
    tppInfCurve_eq_avgEps0 hε0 hα
  rw [hform]
  have hP : 0 < Phi (-α) := Phi_pos _
  nlinarith [he0, he1]

lemma uniform_compact_boundary_noisy
    {n p : ℕ → ℕ} {δ ε σ lamMin lamMax : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hp : Tendsto p atTop atTop)
    (hν : IsPriorLaw ν ε)
    (fam : LassoFamily n p σ ν)
    (F : ℝ → ℝ → ℝ × ℝ)
    (hstate : ∀ lam, 0 < lam → IsAMPState ν δ σ lam (F σ lam).1 (F σ lam).2)
    (hFcont : ∀ lam, 0 < lam → ContinuousAt (fun l => F σ l) lam)
    (hlamMin : 0 < lamMin) (hlamLt : lamMin < lamMax)
    {η : ℝ} (hη : 0 < η) :
    ∃ E : ∀ k, Set (Sample (n k) (p k)),
      (∀ k, MeasurableSet (E k)) ∧
      TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) E ∧
      (∀ k ω, ω ∈ E k → ∀ lam ∈ Set.Icc lamMin lamMax,
        FDPof (fam.betaHat k) ω lam ≥ qStar δ ε (TPPof (fam.betaHat k) ω lam) - η) := by
  classical
  haveI : IsProbabilityMeasure ν := hν.1
  haveI : ∀ k, IsProbabilityMeasure (modelMeasure (n k) (p k) σ ν) := fun k => by
    unfold modelMeasure
    infer_instance
  let I : Set ℝ := Set.Icc lamMin lamMax
  let fdc : ℝ → ℝ := fun lam => fdInf ν ε (F σ lam).1
  let tdc : ℝ → ℝ := fun lam => tdInf ν ε (F σ lam).1 (F σ lam).2
  have hcurves := continuousOn_amp_curves (ν := ν) (ε := ε) (δ := δ) (σ := σ)
    hν F hstate hFcont (lamMax := lamMax) hlamMin
  have hfdc : ContinuousOn fdc I := by simpa [fdc, I] using hcurves.1
  have htdc : ContinuousOn tdc I := by simpa [tdc, I] using hcurves.2
  have hIne : I.Nonempty := ⟨lamMin, le_rfl, hlamLt.le⟩
  have hIcomp : IsCompact I := isCompact_Icc
  obtain ⟨lamTMin, hlamTMin, hTMinOn⟩ := hIcomp.exists_isMinOn hIne htdc
  obtain ⟨lamTMax, hlamTMax, hTMaxOn⟩ := hIcomp.exists_isMaxOn hIne htdc
  obtain ⟨lamBMin, hlamBMin, hBMinOn⟩ :=
    hIcomp.exists_isMinOn hIne (hfdc.add htdc)
  obtain ⟨lamBMax, hlamBMax, hBMaxOn⟩ :=
    hIcomp.exists_isMaxOn hIne (hfdc.add htdc)
  obtain ⟨lamVMax, hlamVMax, hVMaxOn⟩ := hIcomp.exists_isMaxOn hIne hfdc
  let uLow : ℝ := tdc lamTMin / ε
  let uHigh : ℝ := tdc lamTMax / ε
  let bMin : ℝ := fdc lamBMin + tdc lamBMin
  let bMax : ℝ := fdc lamBMax + tdc lamBMax
  let vMax : ℝ := fdc lamVMax
  let tMax : ℝ := tdc lamTMax
  have hlamTMin_pos : 0 < lamTMin := lt_of_lt_of_le hlamMin hlamTMin.1
  have hlamTMax_pos : 0 < lamTMax := lt_of_lt_of_le hlamMin hlamTMax.1
  have hlamBMin_pos : 0 < lamBMin := lt_of_lt_of_le hlamMin hlamBMin.1
  have hlamBMax_pos : 0 < lamBMax := lt_of_lt_of_le hlamMin hlamBMax.1
  have hlamVMax_pos : 0 < lamVMax := lt_of_lt_of_le hlamMin hlamVMax.1
  have hαTMin : 0 < (F σ lamTMin).1 :=
    lt_of_le_of_lt (le_max_right _ _) (hstate lamTMin hlamTMin_pos).alpha_pos
  have hαTMax : 0 < (F σ lamTMax).1 :=
    lt_of_le_of_lt (le_max_right _ _) (hstate lamTMax hlamTMax_pos).alpha_pos
  have hαBMin : 0 < (F σ lamBMin).1 :=
    lt_of_le_of_lt (le_max_right _ _) (hstate lamBMin hlamBMin_pos).alpha_pos
  have hαVMax : 0 < (F σ lamVMax).1 :=
    lt_of_le_of_lt (le_max_right _ _) (hstate lamVMax hlamVMax_pos).alpha_pos
  have huLow_pos : 0 < uLow := by
    have htpp := tppInfCurve_pos_of_AMP (ν := ν) (δ := δ) (σ := σ) (ε := ε)
      (lam := lamTMin) (α := (F σ lamTMin).1) (τ := (F σ lamTMin).2)
      hν hδ hε0 hε1 hαTMin (hstate lamTMin hlamTMin_pos)
    simpa [uLow, tppInfCurve, tdc] using htpp
  have huHigh_lt : uHigh < uStar δ ε := by
    have htpp := tppInfCurve_lt_uStar_of_AMP (ν := ν) (δ := δ) (σ := σ) (ε := ε)
      (lam := lamTMax) (α := (F σ lamTMax).1) (τ := (F σ lamTMax).2)
      hν hδ hε0 hε1 hlamTMax_pos (hstate lamTMax hlamTMax_pos)
    simpa [uHigh, tppInfCurve, tdc] using htpp
  have htdc_nonneg : ∀ lam ∈ I, 0 ≤ tdc lam := by
    intro lam hlam
    have hlampos : 0 < lam := lt_of_lt_of_le hlamMin hlam.1
    have hα : 0 < (F σ lam).1 :=
      lt_of_le_of_lt (le_max_right _ _) (hstate lam hlampos).alpha_pos
    exact tdInf_nonneg hν hε0.le hα
  have huLow_le_uHigh : uLow ≤ uHigh := by
    have hmin := hTMinOn hlamTMax
    have hdiv := div_le_div_of_nonneg_right hmin hε0.le
    simpa [uLow, uHigh] using hdiv
  have hbMin_pos : 0 < bMin := by
    have hfd := fdInf_pos (ν := ν) (ε := ε) (α := (F σ lamBMin).1) hε1 hαBMin
    have htd := tdInf_nonneg (ν := ν) (ε := ε) (α := (F σ lamBMin).1)
      (τ := (F σ lamBMin).2) hν hε0.le hαBMin
    dsimp [bMin, fdc, tdc]
    linarith
  have hbMax_pos : 0 < bMax := by
    have hBmin_le : bMin ≤ bMax := by
      have := hBMaxOn hlamBMin
      simpa [bMin, bMax, fdc, tdc] using this
    exact lt_of_lt_of_le hbMin_pos hBmin_le
  have htdc_argTMax_nonneg : 0 ≤ tMax := htdc_nonneg lamTMax hlamTMax
  have hvMax_nonneg : 0 ≤ vMax := by
    have hfd := fdInf_nonneg (ν := ν) (ε := ε) (α := (F σ lamVMax).1) hε1.le
    simpa [vMax, fdc] using hfd
  let lo : ℝ := uLow / 2
  let hi : ℝ := (uHigh + uStar δ ε) / 2
  have hlo_pos : 0 < lo := by dsimp [lo]; linarith
  have hhi_lt : hi < uStar δ ε := by dsimp [hi]; linarith
  have hlo_lt_hi : lo < hi := by dsimp [lo, hi]; linarith
  have hsubIoo : Set.Icc lo hi ⊆ Set.Ioo 0 (uStar δ ε) := by
    intro u hu
    exact ⟨by linarith [hlo_pos, hu.1], by linarith [hhi_lt, hu.2]⟩
  have hq_cont : ContinuousOn (fun u => qStar δ ε u) (Set.Icc lo hi) :=
    (continuousOn_qStar_Ioo hδ hε0 hε1).mono hsubIoo
  have hq_unif := (isCompact_Icc (a := lo) (b := hi)).uniformContinuousOn_of_continuous hq_cont
  let etaF : ℝ := η / 2
  let etaQ : ℝ := η / 2
  have hetaF : 0 < etaF := by dsimp [etaF]; linarith
  have hetaQ : 0 < etaQ := by dsimp [etaQ]; linarith
  rw [Metric.uniformContinuousOn_iff] at hq_unif
  obtain ⟨deltaQ, hdeltaQ, hqdelta⟩ := hq_unif etaQ hetaQ
  let tau : ℝ := min (min (uLow / 2) ((uStar δ ε - uHigh) / 2)) deltaQ
  have htau_pos : 0 < tau := by
    dsimp [tau]
    exact lt_min (lt_min (by linarith) (by linarith)) hdeltaQ
  have htau_lo : tau ≤ uLow / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have htau_hi : tau ≤ (uStar δ ε - uHigh) / 2 :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have htau_delta : tau ≤ deltaQ := min_le_right _ _
  let D1 : ℝ := bMax + 2 * vMax + 1
  let D2 : ℝ := ε + tMax + 1
  have hD1 : 0 < D1 := by dsimp [D1]; linarith [hbMax_pos, hvMax_nonneg]
  have hD2 : 0 < D2 := by dsimp [D2]; linarith [hε0, htdc_argTMax_nonneg]
  let e1 : ℝ := etaF * bMin ^ 2 / (4 * D1)
  let e2 : ℝ := tau * ε ^ 2 / (2 * D2)
  have he1 : 0 < e1 := by
    dsimp [e1]
    exact div_pos (mul_pos hetaF (sq_pos_of_pos hbMin_pos)) (by positivity)
  have he2 : 0 < e2 := by
    dsimp [e2]
    exact div_pos (mul_pos htau_pos (sq_pos_of_pos hε0)) (by positivity)
  let eps : ℝ := min (min (bMin / 8) (ε / 8)) (min e1 e2)
  have heps : 0 < eps := by
    dsimp [eps]
    exact lt_min (lt_min (by positivity) (by positivity)) (lt_min he1 he2)
  have heps_b : eps ≤ bMin / 4 := by
    have h1 : eps ≤ bMin / 8 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith [hbMin_pos, h1]
  have heps_k : eps ≤ ε / 4 := by
    have h1 : eps ≤ ε / 8 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith [hε0, h1]
  have heps_e1 : eps ≤ e1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have heps_e2 : eps ≤ e2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hboundF : 2 * eps * (bMax + 2 * vMax) < etaF * bMin ^ 2 := by
    have hmul1 : eps * (bMax + 2 * vMax) ≤ e1 * (bMax + 2 * vMax) :=
      mul_le_mul_of_nonneg_right heps_e1 (by linarith [hbMax_pos, hvMax_nonneg])
    have hltD : bMax + 2 * vMax < D1 := by dsimp [D1]; linarith
    have hmul2 : e1 * (bMax + 2 * vMax) ≤ e1 * D1 :=
      mul_le_mul_of_nonneg_left hltD.le he1.le
    have he1D : 2 * (e1 * D1) = etaF * bMin ^ 2 / 2 := by
      dsimp [e1]
      field_simp [hD1.ne']
      ring
    have hpos_eta : 0 < etaF * bMin ^ 2 := mul_pos hetaF (sq_pos_of_pos hbMin_pos)
    nlinarith
  have hboundT : 4 * eps * (ε + tMax) < 3 * tau * ε ^ 2 := by
    have hsum_nonneg : 0 ≤ ε + tMax := by linarith [hε0, htdc_argTMax_nonneg]
    have hmul1 : eps * (ε + tMax) ≤ e2 * (ε + tMax) :=
      mul_le_mul_of_nonneg_right heps_e2 hsum_nonneg
    have hltD : ε + tMax < D2 := by dsimp [D2]; linarith
    have hmul2 : e2 * (ε + tMax) ≤ e2 * D2 :=
      mul_le_mul_of_nonneg_left hltD.le he2.le
    have he2D : 2 * (e2 * D2) = tau * ε ^ 2 := by
      dsimp [e2]
      field_simp [hD2.ne']
    have hpos_tau : 0 < tau * ε ^ 2 := mul_pos htau_pos (sq_pos_of_pos hε0)
    have hmain : eps * (ε + tMax) ≤ e2 * D2 := le_trans hmul1 hmul2
    have h4main : 4 * (eps * (ε + tMax)) ≤ 4 * (e2 * D2) :=
      mul_le_mul_of_nonneg_left hmain (by norm_num)
    have h4eq : 4 * (e2 * D2) = 2 * (tau * ε ^ 2) := by
      calc
        4 * (e2 * D2) = 2 * (2 * (e2 * D2)) := by ring
        _ = 2 * (tau * ε ^ 2) := by rw [he2D]
    have hlt : 2 * (tau * ε ^ 2) < 3 * (tau * ε ^ 2) := by linarith
    have hleft : 4 * eps * (ε + tMax) = 4 * (eps * (ε + tMax)) := by ring
    linarith
  obtain ⟨EA2, hEA2meas, hEA2prob, hA2spec⟩ :=
    lemma_A2 (n := n) (p := p) (δ := δ) (ε := ε) (σ := σ) (ν := ν)
      hδ hε0 hε1 hσ hnp hp hν fam F hstate hFcont hlamMin hlamLt eps heps
  have hklim := kOf_div_p_tendsto (n := n) (p := p) (σ := σ) (ε := ε) (ν := ν)
    hε0.le hε1 hν hp
  have hkprobMeas : ∀ k, MeasurableSet
      {_ω : Sample (n k) (p k) | |(kOf _ω : ℝ) / (p k : ℝ) - ε| < eps} := by
    intro k
    exact measurableSet_abs_sub_lt measurable_kOf_div_p ε eps
  have hkprob : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => |(kOf ω : ℝ) / (p k : ℝ) - ε| < eps) :=
    hklim.tendstoProbOne_lt (fun k => measurable_kOf_div_p) heps
  let E0 : ∀ k, Set (Sample (n k) (p k)) := fun k =>
    EA2 k ∩ {ω | |(kOf ω : ℝ) / (p k : ℝ) - ε| < eps}
  have hE0meas : ∀ k, MeasurableSet (E0 k) := fun k =>
    (hEA2meas k).inter (hkprobMeas k)
  have hE0prob : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) E0 :=
    TendstoProbOne.inter hEA2meas hkprobMeas hEA2prob hkprob
  have hpR : Tendsto (fun k => (p k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp
  have hinv : Tendsto (fun k => (1 : ℝ) / (p k : ℝ)) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero.comp hpR
  have hs_event : ∀ᶠ k in atTop, (1 : ℝ) / (p k : ℝ) < eps :=
    hinv.eventually (Iio_mem_nhds heps)
  let E : ∀ k, Set (Sample (n k) (p k)) := fun k =>
    E0 k ∩ {_ω | 0 < p k ∧ (1 : ℝ) / (p k : ℝ) < eps}
  have hEmeas : ∀ k, MeasurableSet (E k) := by
    intro k
    have h1 : MeasurableSet {_ω : Sample (n k) (p k) | 0 < p k} :=
      measurableSet_lt measurable_const measurable_const
    have h2 : MeasurableSet {_ω : Sample (n k) (p k) | (1 : ℝ) / (p k : ℝ) < eps} :=
      measurableSet_lt measurable_const measurable_const
    exact (hE0meas k).inter (h1.inter h2)
  have hEprob : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) E := by
    refine TendstoProbOne.congr_eventually ?_ hE0prob
    filter_upwards [hp.eventually (Ioi_mem_atTop 0), hs_event] with k hk1 hk2
    ext ω
    change ω ∈ E0 k ↔ (ω ∈ E0 k ∧ (0 < p k ∧ (1 : ℝ) / (p k : ℝ) < eps))
    exact ⟨fun h => ⟨h, hk1, hk2⟩, fun h => h.1⟩
  refine ⟨E, hEmeas, hEprob, ?_⟩
  intro k ω hω lam hlam
  have hVT : ∀ lam ∈ Set.Icc lamMin lamMax,
      |(Vof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ) -
        fdInf ν ε (F σ lam).1| < eps ∧
      |(Tof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ) -
        tdInf ν ε (F σ lam).1 (F σ lam).2| < eps :=
    hA2spec k ω hω.1.1
  have hkclose : |(kOf ω : ℝ) / (p k : ℝ) - ε| < eps := hω.1.2
  obtain ⟨hpk, hsk⟩ := hω.2
  have hlampos : 0 < lam := lt_of_lt_of_le hlamMin hlam.1
  have hstate_lam := hstate lam hlampos
  have hα : 0 < (F σ lam).1 := lt_of_le_of_lt (le_max_right _ _) hstate_lam.alpha_pos
  have hVtol := (hVT lam hlam).1
  have hTtol := (hVT lam hlam).2
  let b : ℝ := fdc lam + tdc lam
  have hb_ge : bMin ≤ b := by simpa [b, fdc, tdc] using hBMinOn hlam
  have hb_le : b ≤ bMax := by simpa [b, fdc, tdc] using hBMaxOn hlam
  have hb_pos : 0 < b := lt_of_lt_of_le hbMin_pos hb_ge
  have hv0 : 0 ≤ fdc lam := fdInf_nonneg (ν := ν) (ε := ε) (α := (F σ lam).1) hε1.le
  have hvle : fdc lam ≤ vMax := by simpa [vMax, fdc] using hVMaxOn hlam
  have hFapprox := FDPapprox_close_of_close
    (v0 := fdc lam) (t0 := tdc lam)
    (v := (Vof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ))
    (t := (Tof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ))
    (s := (1 : ℝ) / (p k : ℝ))
    (bmin := bMin) (bmax := bMax) (vmax := vMax) (η := etaF) (eps := eps)
    hv0 hvle hbMin_pos (by simpa [b] using hb_ge) (by simpa [b] using hb_le)
    heps heps_b hsk hVtol hTtol hboundF
  have hFzero : FDPapprox (fdc lam) (tdc lam) 0 =
      fdpInfCurve ν ε (F σ lam).1 (F σ lam).2 :=
    fdpInfCurve_eq_FDPapprox (ν := ν) (ε := ε) (α := (F σ lam).1)
      (τ := (F σ lam).2) (by
        have hfd := fdInf_pos (ν := ν) (ε := ε) (α := (F σ lam).1) hε1 hα
        have htd := tdInf_nonneg (ν := ν) (ε := ε) (α := (F σ lam).1)
          (τ := (F σ lam).2) hν hε0.le hα
        linarith)
  have hFclose : |FDPof (fam.betaHat k) ω lam -
      fdpInfCurve ν ε (F σ lam).1 (F σ lam).2| < etaF := by
    calc
      |FDPof (fam.betaHat k) ω lam -
          fdpInfCurve ν ε (F σ lam).1 (F σ lam).2|
          = |FDPapprox ((Vof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ))
              ((Tof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ))
              ((1 : ℝ) / (p k : ℝ)) - FDPapprox (fdc lam) (tdc lam) 0| := by
                rw [FDPof_eq_FDPapprox (fam.betaHat k) ω lam hpk, hFzero]
      _ < etaF := hFapprox
  have htd_nonneg : 0 ≤ tdc lam := htdc_nonneg lam hlam
  have htd_le_tMax : tdc lam ≤ tMax := by simpa [tMax, tdc] using hTMaxOn hlam
  have htmax : |tdc lam| ≤ tMax := by
    rw [abs_of_nonneg htd_nonneg]
    exact htd_le_tMax
  have hTapprox := TPPapprox_close_of_close
    (t0 := tdc lam) (k0 := ε)
    (t := (Tof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ))
    (k := (kOf ω : ℝ) / (p k : ℝ)) (s := (1 : ℝ) / (p k : ℝ))
    (tmax := tMax) (η := tau) (eps := eps)
    hε0 htmax heps heps_k hsk hTtol hkclose hboundT
  have hTzero : TPPapprox (tdc lam) ε 0 =
      tppInfCurve ν ε (F σ lam).1 (F σ lam).2 :=
    tppInfCurve_eq_TPPapprox (ν := ν) (ε := ε) (α := (F σ lam).1)
      (τ := (F σ lam).2) hε0
  have hTclose : |TPPof (fam.betaHat k) ω lam -
      tppInfCurve ν ε (F σ lam).1 (F σ lam).2| < tau := by
    calc
      |TPPof (fam.betaHat k) ω lam -
          tppInfCurve ν ε (F σ lam).1 (F σ lam).2|
          = |TPPapprox ((Tof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ))
              ((kOf ω : ℝ) / (p k : ℝ)) ((1 : ℝ) / (p k : ℝ)) -
              TPPapprox (tdc lam) ε 0| := by
                rw [TPPof_eq_TPPapprox (fam.betaHat k) ω lam hpk, hTzero]
      _ < tau := hTapprox
  let tppInf : ℝ := tppInfCurve ν ε (F σ lam).1 (F σ lam).2
  let tppEmp : ℝ := TPPof (fam.betaHat k) ω lam
  have htppInf_low : uLow ≤ tppInf := by
    have hmin := hTMinOn hlam
    have hdiv := div_le_div_of_nonneg_right hmin hε0.le
    simpa [uLow, tppInf, tppInfCurve, tdc] using hdiv
  have htppInf_high : tppInf ≤ uHigh := by
    have hmax := hTMaxOn hlam
    have hdiv := div_le_div_of_nonneg_right hmax hε0.le
    simpa [uHigh, tppInf, tppInfCurve, tdc] using hdiv
  have htppInf_lo : lo ≤ tppInf := by
    dsimp [lo]
    linarith [huLow_pos, htppInf_low]
  have htppInf_hi : tppInf ≤ hi := by
    dsimp [hi]
    linarith [htppInf_high, huHigh_lt]
  have htppEmp_lo : lo ≤ tppEmp := by
    have hlow := (abs_lt.mp hTclose).1
    dsimp [lo]
    linarith [htppInf_low, htppInf_low, htau_lo, hlow]
  have htppEmp_hi : tppEmp ≤ hi := by
    have hhigh := (abs_lt.mp hTclose).2
    dsimp [hi]
    linarith [htppInf_high, htau_hi, hhigh]
  have htppInf_mem : tppInf ∈ Set.Icc lo hi := ⟨htppInf_lo, htppInf_hi⟩
  have htppEmp_mem : tppEmp ∈ Set.Icc lo hi := ⟨htppEmp_lo, htppEmp_hi⟩
  have hdelta_emp : dist tppEmp tppInf < deltaQ := by
    rw [Real.dist_eq]
    exact lt_of_lt_of_le hTclose htau_delta
  have hqclose := hqdelta tppEmp htppEmp_mem tppInf htppInf_mem hdelta_emp
  have hqclose_real : |qStar δ ε tppEmp - qStar δ ε tppInf| < etaQ := by
    simpa [Real.dist_eq] using hqclose
  have hbase := fdpInfCurve_ge_qStar_of_AMP
    (ν := ν) (δ := δ) (σ := σ) (ε := ε) (lam := lam)
    (α := (F σ lam).1) (τ := (F σ lam).2)
    hν hδ hε0 hε1 hlampos hstate_lam
  have hF_gt : fdpInfCurve ν ε (F σ lam).1 (F σ lam).2 - etaF <
      FDPof (fam.betaHat k) ω lam := by
    have := (abs_lt.mp hFclose).1
    linarith
  have hq_lt : qStar δ ε tppEmp < qStar δ ε tppInf + etaQ := by
    have := (abs_lt.mp hqclose_real).2
    linarith
  have hsum : etaF + etaQ = η := by dsimp [etaF, etaQ]; ring
  have hfinal_strict : qStar δ ε tppEmp - η < FDPof (fam.betaHat k) ω lam := by
    have h1 : qStar δ ε tppEmp - η < qStar δ ε tppInf - etaF := by
      linarith
    have h2 : qStar δ ε tppInf - etaF ≤
        fdpInfCurve ν ε (F σ lam).1 (F σ lam).2 - etaF := by linarith
    linarith
  exact hfinal_strict.le

end
end LassoFDR
