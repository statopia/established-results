import Theorem21Noiseless

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator

namespace LassoFDR
noncomputable section

/-! ### Boundary sharpness and finite-prior constructions -/

lemma continuousAt_xFn_alpha (α t : ℝ) :
    ContinuousAt (fun a : ℝ => xFn a t) α := by
  unfold xFn
  have h1 : Continuous (fun a : ℝ => Phi (t - a)) :=
    continuous_Phi.comp (continuous_const.sub continuous_id)
  have h2 : Continuous (fun a : ℝ => Phi (-a - t)) :=
    continuous_Phi.comp (continuous_id.neg.sub continuous_const)
  exact (h1.continuousAt).add h2.continuousAt

lemma continuousAt_yFn_alpha {α t : ℝ} (hα : 0 < α) :
    ContinuousAt (fun a : ℝ => yFn a t) α := by
  have hformula : ∀ᶠ a in 𝓝 α, yFn a t =
      (1 + a ^ 2) * xFn a t + t ^ 2 * (1 - xFn a t)
        - (a + t) * phi (a - t) + (t - a) * phi (a + t) := by
    filter_upwards [Ioi_mem_nhds hα] with a ha
    exact yFn_eq_formula ha
  have hx : ContinuousAt (fun a : ℝ => xFn a t) α := continuousAt_xFn_alpha α t
  have hphi1 : ContinuousAt (fun a : ℝ => phi (a - t)) α :=
    (continuous_phi.comp (continuous_id.sub continuous_const)).continuousAt
  have hphi2 : ContinuousAt (fun a : ℝ => phi (a + t)) α :=
    (continuous_phi.comp (continuous_id.add continuous_const)).continuousAt
  have hcont : ContinuousAt (fun a : ℝ =>
      (1 + a ^ 2) * xFn a t + t ^ 2 * (1 - xFn a t)
        - (a + t) * phi (a - t) + (t - a) * phi (a + t)) α := by
    have h1 : ContinuousAt (fun a : ℝ => (1 + a ^ 2) * xFn a t) α :=
      ((continuous_const.add (continuous_pow 2)).continuousAt).mul hx
    have h2 : ContinuousAt (fun a : ℝ => t ^ 2 * (1 - xFn a t)) α :=
      continuousAt_const.mul (continuousAt_const.sub hx)
    have h3 : ContinuousAt (fun a : ℝ => (a + t) * phi (a - t)) α :=
      ((continuous_id.add continuous_const).continuousAt).mul hphi1
    have h4 : ContinuousAt (fun a : ℝ => (t - a) * phi (a + t)) α :=
      ((continuous_const.sub continuous_id).continuousAt).mul hphi2
    exact ((h1.add h2).sub h3).add h4
  exact hcont.congr (hformula.mono fun a ha => ha.symm)

lemma C4b_at_tStar_strict {δ ε u : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hu0 : 0 < u) (hult : u < uStar δ ε) :
    (1 - ε * zetaStar δ ε u) * (2 * Phi (-(tStar δ ε u))) + ε * zetaStar δ ε u <
      min δ 1 := by
  let ζ : ℝ := zetaStar δ ε u
  let t : ℝ := tStar δ ε u
  let x : ℝ := 2 * Phi (-t)
  let c : ℝ := ε * ζ
  have hzs := zetaStar_spec hδ0 hε0 hε1 hu0 hult
  have hζ0 : 0 < ζ := hzs.1.1
  have hζlt : ζ < zetaMax δ ε := hzs.1.2
  have hc0 : 0 < c := mul_pos hε0 hζ0
  have hclt_es : c < epsStar δ := eps_mul_lt_epsStar_of_lt_zetaMax hε0 hζlt
  have hclt1 : c < 1 := lt_of_lt_of_le hclt_es (by
    by_cases hδ1 : δ < 1
    · exact (epsStar_lt_one hδ0 hδ1).le
    · have hδ : 1 ≤ δ := le_of_not_gt hδ1
      simp [epsStar, hδ1])
  have htpos : 0 < t := tStar_pos hδ0 hε0 hε1 hu0 hult
  have hx0 : 0 < x := by
    dsimp [x]
    have hP : 0 < Phi (-t) := Phi_pos _
    positivity
  have hx1 : x < 1 := x0_lt_one htpos
  have hc_eq_phi : c = phiDelta δ t := by
    simpa [c, t, ζ] using (tStar_phiDelta hδ0 hε0 hε1 hu0 hult).symm
  have hdeltaCrit_lt : deltaCrit t < δ := by
    by_cases hδ1 : δ < 1
    · exact deltaCrit_lt_of_gt_tCrit hδ0 hδ1 (tStar_gt_tCrit hδ0 hε0 hε1 hu0 hult)
    · have hδ : 1 ≤ δ := le_of_not_gt hδ1
      exact lt_of_lt_of_le (deltaCrit_lt_one htpos) hδ
  have hDpos : 0 < Dfun t := Dfun_pos t
  have hhpos : 0 < hFun t := hFun_pos htpos
  have hDne : Dfun t ≠ 0 := hDpos.ne'
  have hhne : hFun t ≠ 0 := hhpos.ne'
  have hc_mul : c * hFun t = δ - 2 * gFun t := by
    rw [hc_eq_phi]
    unfold phiDelta
    field_simp [hhne]
  have hDF : Dfun t = 2 * phi t + t * (1 - x) := by
    dsimp [Dfun, x]
  have hg : 2 * gFun t = (1 + t ^ 2) * x - 2 * t * phi t := by
    dsimp [gFun, x]
    ring
  have hh : hFun t = (1 + t ^ 2) * (1 - x) + 2 * t * phi t := by
    dsimp [hFun]
    rw [hg]
    ring
  have hdc : Dfun t * deltaCrit t = 2 * phi t := by
    unfold deltaCrit
    field_simp [hDne]
  have hprod : t * Dfun t * (δ - deltaCrit t) = δ * (t * Dfun t) - t * (2 * phi t) := by
    calc
      t * Dfun t * (δ - deltaCrit t)
          = δ * (t * Dfun t) - t * (Dfun t * deltaCrit t) := by ring
      _ = δ * (t * Dfun t) - t * (2 * phi t) := by rw [hdc]
  have hval : δ - ((1 - c) * x + c) =
      t * Dfun t * (δ - deltaCrit t) / hFun t := by
    rw [eq_div_iff hhne]
    calc
      (δ - ((1 - c) * x + c)) * hFun t
          = (δ - x - c * (1 - x)) * hFun t := by ring
      _ = (δ - x) * hFun t - (c * hFun t) * (1 - x) := by ring
      _ = (δ - x) * hFun t - (δ - 2 * gFun t) * (1 - x) := by rw [hc_mul]
      _ = (δ - x) * ((1 + t ^ 2) * (1 - x) + 2 * t * phi t) -
            (δ - ((1 + t ^ 2) * x - 2 * t * phi t)) * (1 - x) := by rw [hh, hg]
      _ = δ * (t * (2 * phi t + t * (1 - x))) - t * (2 * phi t) := by ring
      _ = δ * (t * Dfun t) - t * (2 * phi t) := by rw [hDF]
      _ = t * Dfun t * (δ - deltaCrit t) := by
            exact hprod.symm
  have hltδ : (1 - c) * x + c < δ := by
    have hpos : 0 < t * Dfun t * (δ - deltaCrit t) / hFun t := by
      exact div_pos (mul_pos (mul_pos htpos hDpos) (sub_pos.mpr hdeltaCrit_lt)) hhpos
    linarith
  by_cases hδ1 : δ < 1
  · exact lt_min hltδ (by linarith)
  · have hδ : 1 ≤ δ := le_of_not_gt hδ1
    have hmin : min δ 1 = 1 := min_eq_right hδ
    rw [hmin]
    have hlt1 : (1 - c) * x + c < 1 := by
      have hpos1c : 0 < 1 - c := by linarith [hclt1]
      have hstrict : (1 - c) * x < 1 - c := by
        have := mul_lt_mul_of_pos_left hx1 hpos1c
        linarith
      linarith
    exact hlt1

lemma u0_tStar {δ ε u : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hu0 : 0 < u) (hult : u < uStar δ ε) :
    2 * (1 - zetaStar δ ε u) * Phi (-(tStar δ ε u)) + zetaStar δ ε u = u := by
  let ζ : ℝ := zetaStar δ ε u
  have hspec := zetaStar_spec hδ0 hε0 hε1 hu0 hult
  have hU : Uzeta δ ε ζ = u := hspec.2
  rw [Uzeta_eq_zeta_add] at hU
  have hU' : 2 * (1 - ζ) * Phi (-(tRoot δ (ε * ζ))) + ζ = u := by
    linarith [hU]
  simpa [ζ, tStar] using hU'

lemma fdpInf_tStar_eq_qStar {δ ε u : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hu0 : 0 < u) :
    fdpInf ε (tStar δ ε u) u = qStar δ ε u := by
  unfold fdpInf
  rw [qStar_eq_div hε0 hu0.ne']
  let P := Phi (-(tStar δ ε u))
  have hP : 0 < P := Phi_pos _
  have h1 : 2 * (1 - ε) * P + ε * u ≠ 0 := by
    have h1pos : 0 < 1 - ε := by linarith
    have h2pos : 0 < 2 * (1 - ε) * P := by positivity
    have h3pos : 0 < ε * u := mul_pos hε0 hu0
    linarith
  have h2 : 2 * (1 - ε) + ε * (u / P) ≠ 0 := by
    have h1pos : 0 < 2 * (1 - ε) := by linarith
    have h2pos : 0 < ε * (u / P) := by positivity
    linarith
  rw [div_eq_div_iff h1 h2]
  field_simp [hP.ne', hε0.ne', hu0.ne']
  ring

lemma tStar_gt_alpha0 {δ ε u : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hu0 : 0 < u) (hult : u < uStar δ ε) :
    alpha0 δ < tStar δ ε u := by
  have htpos : 0 < tStar δ ε u := tStar_pos hδ0 hε0 hε1 hu0 hult
  by_cases hδ1 : δ < 1
  · let ζ : ℝ := zetaStar δ ε u
    have hζ0 : 0 < ζ := (zetaStar_spec hδ0 hε0 hε1 hu0 hult).1.1
    have hcpos : 0 < ε * ζ := mul_pos hε0 hζ0
    have hhpos : 0 < hFun (tStar δ ε u) := hFun_pos htpos
    have hF := Feps_tStar hδ0 hε0 hε1 hu0 hult
    have hform := Feps_eq_two_g_add (ε * ζ) (tStar δ ε u)
    have hprod : 0 < (ε * ζ) * hFun (tStar δ ε u) := mul_pos hcpos hhpos
    have hg : gFun (tStar δ ε u) < gFun (alpha0 δ) := by
      rw [alpha0_spec hδ0]
      dsimp [ζ] at hF hform hprod
      nlinarith
    exact (gFun_strictAnti.lt_iff_gt).mp hg
  · have hδ : 1 ≤ δ := le_of_not_gt hδ1
    have ha0 : alpha0 δ ≤ 0 := alpha0_le_zero_of_one_le hδ0 hδ
    linarith

/-! ### Finite sharpness priors -/

/-- The three-atom prior used in the sharpness construction: an atom at zero of
mass `1 - ε`, a weak nonzero atom of mass `ε (1 - ε₀)`, and a strong nonzero
atom of mass `ε ε₀`. -/
def threeAtomPrior (ε ε0 xL xH : ℝ) : Measure ℝ :=
  ENNReal.ofReal (ε * (1 - ε0)) • Measure.dirac xL +
  ENNReal.ofReal (ε * ε0) • Measure.dirac xH +
  ENNReal.ofReal (1 - ε) • Measure.dirac 0

lemma threeAtomPrior_apply_univ (ε ε0 xL xH : ℝ) :
    threeAtomPrior ε ε0 xL xH Set.univ =
      ENNReal.ofReal (ε * (1 - ε0)) + ENNReal.ofReal (ε * ε0) + ENNReal.ofReal (1 - ε) := by
  simp [threeAtomPrior, Measure.add_apply, Measure.smul_apply]

lemma threeAtomPrior_isProb {ε ε0 xL xH : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hε00 : 0 < ε0) (hε01 : ε0 < 1) :
    IsProbabilityMeasure (threeAtomPrior ε ε0 xL xH) := by
  constructor
  rw [threeAtomPrior_apply_univ]
  have h1 : 0 ≤ ε * (1 - ε0) := mul_nonneg hε0.le (by linarith)
  have h2 : 0 ≤ ε * ε0 := mul_nonneg hε0.le hε00.le
  have h3 : 0 ≤ 1 - ε := by linarith
  rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) h3]
  have hsum : ε * (1 - ε0) + ε * ε0 + (1 - ε) = 1 := by ring
  rw [hsum, ENNReal.ofReal_one]

lemma threeAtomPrior_nonzero {ε ε0 xL xH : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hε00 : 0 < ε0) (hε01 : ε0 < 1)
    (hxL : xL ≠ 0) (hxH : xH ≠ 0) :
    threeAtomPrior ε ε0 xL xH {x : ℝ | x ≠ 0} = ENNReal.ofReal ε := by
  have hnot0 : (0 : ℝ) ∉ {x : ℝ | x ≠ 0} := by simp
  have hL : xL ∈ {x : ℝ | x ≠ 0} := hxL
  have hH : xH ∈ {x : ℝ | x ≠ 0} := hxH
  have hmeas : MeasurableSet {x : ℝ | x ≠ 0} := (measurableSet_singleton 0).compl
  simp only [threeAtomPrior, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply',
    hmeas, Set.indicator_of_mem hL, Set.indicator_of_mem hH, Set.indicator_of_notMem hnot0]
  simp [smul_eq_mul]
  have h1 : 0 ≤ ε * (1 - ε0) := mul_nonneg hε0.le (by linarith)
  have h2 : 0 ≤ ε * ε0 := mul_nonneg hε0.le hε00.le
  rw [← ENNReal.ofReal_add h1 h2]
  congr 1
  ring

lemma integrable_threeAtomPrior_sq (ε ε0 xL xH : ℝ) :
    Integrable (fun x : ℝ => x ^ 2) (threeAtomPrior ε ε0 xL xH) := by
  unfold threeAtomPrior
  refine Integrable.add_measure ?_ ?_
  · refine Integrable.add_measure ?_ ?_
    · exact (integrable_dirac (f := fun x : ℝ => x ^ 2) (a := xL) (by simp)).smul_measure (by simp)
    · exact (integrable_dirac (f := fun x : ℝ => x ^ 2) (a := xH) (by simp)).smul_measure (by simp)
  · exact (integrable_dirac (f := fun x : ℝ => x ^ 2) (a := 0) (by simp)).smul_measure (by simp)

lemma threeAtomPrior_isPriorLaw {ε ε0 xL xH : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hε00 : 0 < ε0) (hε01 : ε0 < 1)
    (hxL : xL ≠ 0) (hxH : xH ≠ 0) :
    IsPriorLaw (threeAtomPrior ε ε0 xL xH) ε := by
  refine ⟨threeAtomPrior_isProb hε0 hε1 hε00 hε01, ?_, integrable_threeAtomPrior_sq _ _ _ _⟩
  exact threeAtomPrior_nonzero hε0 hε1 hε00 hε01 hxL hxH

lemma integral_threeAtomPrior (f : ℝ → ℝ) (ε ε0 xL xH : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hε00 : 0 < ε0) (hε01 : ε0 < 1) :
    ∫ x, f x ∂(threeAtomPrior ε ε0 xL xH) =
      (ε * (1 - ε0)) * f xL + (ε * ε0) * f xH + (1 - ε) * f 0 := by
  have hL : Integrable f (ENNReal.ofReal (ε * (1 - ε0)) • Measure.dirac xL) :=
    (integrable_dirac (f := f) (a := xL) (by simp)).smul_measure (by simp)
  have hH : Integrable f (ENNReal.ofReal (ε * ε0) • Measure.dirac xH) :=
    (integrable_dirac (f := f) (a := xH) (by simp)).smul_measure (by simp)
  have h0 : Integrable f (ENNReal.ofReal (1 - ε) • Measure.dirac 0) :=
    (integrable_dirac (f := f) (a := 0) (by simp)).smul_measure (by simp)
  have hLH : Integrable f (ENNReal.ofReal (ε * (1 - ε0)) • Measure.dirac xL +
      ENNReal.ofReal (ε * ε0) • Measure.dirac xH) := hL.add_measure hH
  unfold threeAtomPrior
  rw [integral_add_measure hLH h0, integral_add_measure hL hH]
  rw [integral_smul_measure, integral_smul_measure, integral_smul_measure]
  rw [integral_dirac, integral_dirac, integral_dirac]
  have h1 : (ENNReal.ofReal (ε * (1 - ε0))).toReal = ε * (1 - ε0) :=
    ENNReal.toReal_ofReal (mul_nonneg hε0.le (by linarith))
  have h2 : (ENNReal.ofReal (ε * ε0)).toReal = ε * ε0 :=
    ENNReal.toReal_ofReal (mul_nonneg hε0.le hε00.le)
  have h3 : (ENNReal.ofReal (1 - ε)).toReal = 1 - ε :=
    ENNReal.toReal_ofReal (by linarith)
  simp [h1, h2, h3, smul_eq_mul]

lemma priorXFn_threeAtomPrior {ε ε0 xL xH α τ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hε00 : 0 < ε0) (hε01 : ε0 < 1) :
    priorXFn (threeAtomPrior ε ε0 xL xH) α τ =
      (ε * (1 - ε0)) * xFn α (xL / τ) + (ε * ε0) * xFn α (xH / τ) +
        (1 - ε) * xFn α (0 / τ) := by
  unfold priorXFn
  exact integral_threeAtomPrior (fun x : ℝ => xFn α (x / τ)) ε ε0 xL xH
    hε0 hε1 hε00 hε01

lemma priorYFn_threeAtomPrior {ε ε0 xL xH α τ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hε00 : 0 < ε0) (hε01 : ε0 < 1) :
    priorYFn (threeAtomPrior ε ε0 xL xH) α τ =
      τ ^ 2 * ((ε * (1 - ε0)) * yFn α (xL / τ) + (ε * ε0) * yFn α (xH / τ) +
        (1 - ε) * yFn α (0 / τ)) := by
  unfold priorYFn
  rw [integral_threeAtomPrior (fun x : ℝ => yFn α (x / τ)) ε ε0 xL xH
    hε0 hε1 hε00 hε01]

lemma priorXFn_scaled_threeAtomPrior {ε ε0 rL rH α τ : ℝ}
    (hτ : τ ≠ 0) (hε0 : 0 < ε) (hε1 : ε < 1) (hε00 : 0 < ε0) (hε01 : ε0 < 1) :
    priorXFn (threeAtomPrior ε ε0 (τ * rL) (τ * rH)) α τ =
      (ε * (1 - ε0)) * xFn α rL + (ε * ε0) * xFn α rH + (1 - ε) * xFn α 0 := by
  rw [priorXFn_threeAtomPrior hε0 hε1 hε00 hε01]
  field_simp [hτ]
  ring_nf

lemma priorYFn_scaled_threeAtomPrior {ε ε0 rL rH α τ : ℝ}
    (hτ : τ ≠ 0) (hε0 : 0 < ε) (hε1 : ε < 1) (hε00 : 0 < ε0) (hε01 : ε0 < 1) :
    priorYFn (threeAtomPrior ε ε0 (τ * rL) (τ * rH)) α τ =
      τ ^ 2 * ((ε * (1 - ε0)) * yFn α rL + (ε * ε0) * yFn α rH + (1 - ε) * yFn α 0) := by
  rw [priorYFn_threeAtomPrior hε0 hε1 hε00 hε01]
  field_simp [hτ]
  ring_nf

/-! ### Perturbing the ideal boundary point -/

def eps0For (u α : ℝ) : ℝ :=
  (u - 2 * Phi (-α)) / (1 - 2 * Phi (-α))

lemma continuousAt_eps0For {u α : ℝ} (hxlt : 2 * Phi (-α) < 1) :
    ContinuousAt (fun a : ℝ => eps0For u a) α := by
  have hnum : ContinuousAt (fun a : ℝ => u - 2 * Phi (-a)) α :=
    continuousAt_const.sub ((continuous_Phi_neg.continuousAt).const_mul 2)
  have hden : ContinuousAt (fun a : ℝ => 1 - 2 * Phi (-a)) α :=
    continuousAt_const.sub ((continuous_Phi_neg.continuousAt).const_mul 2)
  exact hnum.div hden (by linarith)

lemma eps0For_tStar {δ ε u : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hu0 : 0 < u) (hult : u < uStar δ ε) :
    eps0For u (tStar δ ε u) = zetaStar δ ε u := by
  let t : ℝ := tStar δ ε u
  let ζ : ℝ := zetaStar δ ε u
  have hxlt : 2 * Phi (-t) < 1 := x0_lt_one (tStar_pos hδ0 hε0 hε1 hu0 hult)
  have hU := u0_tStar hδ0 hε0 hε1 hu0 hult
  have hU' : u = 2 * Phi (-t) + (1 - 2 * Phi (-t)) * ζ := by
    dsimp [t, ζ]
    linarith
  unfold eps0For
  change (u - 2 * Phi (-t)) / (1 - 2 * Phi (-t)) = ζ
  have hnum : u - 2 * Phi (-t) = (1 - 2 * Phi (-t)) * ζ := by linarith
  rw [hnum]
  field_simp [ne_of_gt (sub_pos.mpr hxlt)]

lemma eps0For_gt_zeta {δ ε u α : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hu0 : 0 < u) (hult : u < uStar δ ε)
    (hαt : tStar δ ε u < α) :
    zetaStar δ ε u < eps0For u α := by
  let t : ℝ := tStar δ ε u
  let ζ : ℝ := zetaStar δ ε u
  have hzspec := zetaStar_spec hδ0 hε0 hε1 hu0 hult
  have hζ0 : 0 < ζ := hzspec.1.1
  have hζ1 : ζ < 1 := lt_of_lt_of_le hzspec.1.2 (zetaMax_le_one δ ε)
  have htpos : 0 < t := tStar_pos hδ0 hε0 hε1 hu0 hult
  have hx_t_pos : 0 < 2 * Phi (-t) := x0_pos
  have hx_t_lt : 2 * Phi (-t) < 1 := x0_lt_one htpos
  have hx_a_lt_t : 2 * Phi (-α) < 2 * Phi (-t) := by
    have hneg : -α < -t := by linarith
    have hPhi := Phi_strictMono hneg
    linarith
  have hx_a_pos : 0 < 2 * Phi (-α) := x0_pos
  have hx_a_lt1 : 2 * Phi (-α) < 1 := lt_trans hx_a_lt_t hx_t_lt
  have hU := u0_tStar hδ0 hε0 hε1 hu0 hult
  unfold eps0For
  change ζ < (u - 2 * Phi (-α)) / (1 - 2 * Phi (-α))
  rw [lt_div_iff₀ (sub_pos.mpr hx_a_lt1)]
  have hz_lt1 : 0 < 1 - ζ := by linarith
  have hU' : u = 2 * Phi (-t) + (1 - 2 * Phi (-t)) * ζ := by linarith
  have hdiff : ζ * (1 - 2 * Phi (-α)) < u - 2 * Phi (-α) := by
    rw [hU']
    have hprod : 0 < (2 * Phi (-t) - 2 * Phi (-α)) * (1 - ζ) :=
      mul_pos (by linarith) hz_lt1
    nlinarith
  simpa [mul_comm] using hdiff

lemma eps0For_bounds {δ ε u α : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hu0 : 0 < u) (hult : u < uStar δ ε)
    (hαt : tStar δ ε u < α) :
    0 < eps0For u α ∧ eps0For u α < 1 := by
  let t : ℝ := tStar δ ε u
  have htpos : 0 < t := tStar_pos hδ0 hε0 hε1 hu0 hult
  have hul1 : u < 1 := lt_of_lt_of_le hult (uStar_le_one hδ0 hε0 hε1)
  have hx_t_pos : 0 < 2 * Phi (-t) := x0_pos
  have hx_t_lt : 2 * Phi (-t) < 1 := x0_lt_one htpos
  have hx_a_lt_t : 2 * Phi (-α) < 2 * Phi (-t) := by
    have hPhi := Phi_strictMono (show -α < -t by linarith)
    linarith
  have hx_a_pos : 0 < 2 * Phi (-α) := x0_pos
  have hx_a_lt1 : 2 * Phi (-α) < 1 := lt_trans hx_a_lt_t hx_t_lt
  have hgt := eps0For_gt_zeta hδ0 hε0 hε1 hu0 hult hαt
  have hζ0 : 0 < zetaStar δ ε u :=
    (zetaStar_spec hδ0 hε0 hε1 hu0 hult).1.1
  have hpos : 0 < eps0For u α := lt_trans hζ0 hgt
  have hlt : eps0For u α < 1 := by
    unfold eps0For
    rw [div_lt_one (sub_pos.mpr hx_a_lt1)]
    linarith
  exact ⟨hpos, hlt⟩

lemma eps0For_x0 {δ ε u α : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hu0 : 0 < u) (hult : u < uStar δ ε)
    (hαt : tStar δ ε u < α) :
    2 * Phi (-α) + (1 - 2 * Phi (-α)) * eps0For u α = u := by
  let t : ℝ := tStar δ ε u
  have htpos : 0 < t := tStar_pos hδ0 hε0 hε1 hu0 hult
  have hx_t_lt : 2 * Phi (-t) < 1 := x0_lt_one htpos
  have hx_a_lt1 : 2 * Phi (-α) < 1 := by
    have hlt : 2 * Phi (-α) < 2 * Phi (-t) := by
      have := Phi_strictMono (show -α < -t by linarith)
      linarith
    exact lt_trans hlt hx_t_lt
  have hne : 1 - 2 * Phi (-α) ≠ 0 := by linarith
  unfold eps0For
  field_simp [hne]
  ring

lemma FepsD_tStar_pos {δ ε u : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hu0 : 0 < u) (hult : u < uStar δ ε) :
    0 < FepsD (ε * zetaStar δ ε u) (tStar δ ε u) := by
  let t : ℝ := tStar δ ε u
  let ζ : ℝ := zetaStar δ ε u
  have htpos : 0 < t := tStar_pos hδ0 hε0 hε1 hu0 hult
  have hphi : phiDelta δ t = ε * ζ := tStar_phiDelta hδ0 hε0 hε1 hu0 hult
  have hFeq := FepsD_phiDelta_eq (δ := δ) htpos
  rw [hphi] at hFeq
  rw [hFeq]
  have hD : 0 < Dfun t := Dfun_pos t
  have hh : 0 < hFun t := hFun_pos htpos
  have hgap : 0 < δ - deltaCrit t := by
    by_cases hδ1 : δ < 1
    · exact sub_pos.mpr (deltaCrit_lt_of_gt_tCrit hδ0 hδ1
        (tStar_gt_tCrit hδ0 hε0 hε1 hu0 hult))
    · have hδ : 1 ≤ δ := le_of_not_gt hδ1
      exact sub_pos.mpr (lt_of_lt_of_le (deltaCrit_lt_one htpos) hδ)
  exact div_pos (mul_pos (mul_pos (by norm_num) hD) hgap) hh

lemma Xideal_tStar_eq {δ ε u : ℝ} :
    (1 - ε) * (2 * Phi (-(tStar δ ε u))) +
        ε * ((1 - zetaStar δ ε u) * (2 * Phi (-(tStar δ ε u))) + zetaStar δ ε u) =
      (1 - ε * zetaStar δ ε u) * (2 * Phi (-(tStar δ ε u))) + ε * zetaStar δ ε u := by
  ring

lemma Xideal_tStar_lt_delta {δ ε u : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hu0 : 0 < u) (hult : u < uStar δ ε) :
    (1 - ε) * (2 * Phi (-(tStar δ ε u))) +
        ε * ((1 - zetaStar δ ε u) * (2 * Phi (-(tStar δ ε u))) + zetaStar δ ε u) < δ := by
  rw [Xideal_tStar_eq]
  have hmin := C4b_at_tStar_strict hδ0 hε0 hε1 hu0 hult
  exact lt_of_lt_of_le hmin (min_le_left _ _)

lemma Feps_tStar_gt_near {δ ε u α : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hu0 : 0 < u) (hult : u < uStar δ ε)
    (hαt : tStar δ ε u < α)
    (hderiv : ∀ x ∈ Set.Icc (tStar δ ε u) α,
      0 < FepsD (ε * zetaStar δ ε u) x) :
    δ < Feps (ε * zetaStar δ ε u) α := by
  let c : ℝ := ε * zetaStar δ ε u
  let t : ℝ := tStar δ ε u
  have hFmono : StrictMonoOn (Feps c) (Set.Icc t α) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc t α)
    · exact (continuous_iff_continuousAt.mpr fun x =>
        (Feps_hasDerivAt c x).continuousAt).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      rw [Feps_deriv]
      exact hderiv x ⟨hx.1.le, hx.2.le⟩
  have hlt : Feps c t < Feps c α :=
    hFmono ⟨le_rfl, hαt.le⟩ ⟨hαt.le, le_rfl⟩ hαt
  have htF : Feps c t = δ := by
    simpa [c, t] using Feps_tStar hδ0 hε0 hε1 hu0 hult
  simpa [htF] using hlt

lemma Feps_gt_delta_of_gt_tStar {δ ε u α : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hu0 : 0 < u) (hult : u < uStar δ ε)
    (hαt : tStar δ ε u < α) :
    δ < Feps (ε * zetaStar δ ε u) α := by
  let t : ℝ := tStar δ ε u
  let ζ : ℝ := zetaStar δ ε u
  have hzspec := zetaStar_spec hδ0 hε0 hε1 hu0 hult
  have hc0 : 0 < ε * ζ := mul_pos hε0 hzspec.1.1
  have hclt_es : ε * ζ < epsStar δ :=
    eps_mul_lt_epsStar_of_lt_zetaMax hε0 hzspec.1.2
  have hc1 : ε * ζ < 1 := by
    by_cases hδ1 : δ < 1
    · exact lt_of_lt_of_le hclt_es (epsStar_lt_one hδ0 hδ1).le
    · have hδ : 1 ≤ δ := le_of_not_gt hδ1
      have hes : epsStar δ = 1 := by simp [epsStar, hδ1]
      simpa [hes] using hclt_es
  have hDmono := FepsD_strictMono_of_lt_one hc0 hc1
  have hDtpos : 0 < FepsD (ε * ζ) t := FepsD_tStar_pos hδ0 hε0 hε1 hu0 hult
  have hderiv : ∀ x ∈ Set.Icc t α, 0 < FepsD (ε * ζ) x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with hxt | hxtlt
    · simpa [hxt] using hDtpos
    · exact lt_trans hDtpos (hDmono hxtlt)
  exact Feps_tStar_gt_near hδ0 hε0 hε1 hu0 hult hαt hderiv

lemma exists_rH_gt_yFn {α y M : ℝ}
    (hα : 0 < α) (hM : yFn α M < y) (hy : y < 1 + α ^ 2) :
    ∃ rH : ℝ, M < rH ∧ yFn α rH = y := by
  have hlim := yFn_tendsto_atTop (α := α) hα
  have hev : ∀ᶠ r in atTop, y < yFn α r :=
    hlim.eventually (Ioi_mem_nhds hy)
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
  let T : ℝ := max M N + 1
  have hMT : M < T := by dsimp [T]; linarith [le_max_left M N]
  have hNT : N ≤ T := by dsimp [T]; linarith [le_max_right M N]
  have hT : y < yFn α T := hN T hNT
  have hmem : y ∈ Set.Icc (yFn α M) (yFn α T) := ⟨hM.le, hT.le⟩
  have hcont : ContinuousOn (fun r : ℝ => yFn α r) (Set.Icc M T) :=
    (continuous_yFn hα).continuousOn
  rcases intermediate_value_Icc hMT.le hcont hmem with ⟨rH, hrIcc, hrEq⟩
  have hMle : M ≤ rH := hrIcc.1
  have hne : rH ≠ M := by
    intro heq
    rw [heq] at hrEq
    linarith
  exact ⟨rH, lt_of_le_of_ne hMle (Ne.symm hne), hrEq⟩

lemma yFn_lt_top {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    yFn α t < 1 + α ^ 2 := by
  have hlim := yFn_tendsto_atTop (α := α) hα
  have hle_top : ∀ {u : ℝ}, 0 ≤ u → yFn α u ≤ 1 + α ^ 2 := by
    intro u hu
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop u] with s hs
    rcases eq_or_lt_of_le hs with rfl | hlt
    · exact le_rfl
    · exact (yFn_strictMonoOn hα (Set.mem_Ici.mpr hu)
        (Set.mem_Ici.mpr (le_trans hu hs)) hlt).le
  rcases lt_or_eq_of_le (hle_top ht) with hlt | heq
  · exact hlt
  · exfalso
    have hlt := yFn_strictMonoOn hα (Set.mem_Ici.mpr ht)
      (Set.mem_Ici.mpr (by linarith : 0 ≤ t + 1)) (by linarith : t < t + 1)
    change yFn α t < yFn α (t + 1) at hlt
    rw [heq] at hlt
    have hle := hle_top (u := t + 1) (by linarith)
    linarith

lemma exists_prior_atoms_for_target {α ε ε0 B M ζx δx : ℝ}
    (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε < 1) (hε00 : 0 < ε0) (hε01 : ε0 < 1)
    (hMpos : 0 < M) (hζx : 0 < ζx) (hδx : 0 < δx)
    (hMx : 1 - ζx < xFn α M)
    (hBhi : B < Feps (ε * ε0) α)
    (hMy : yFn α M < (B - (1 - ε * ε0) * EetaSq α) / (ε * ε0)) :
    ∃ rL rH : ℝ, 0 < rL ∧ M < rH ∧
      xFn α rL - xFn α 0 < δx ∧
      1 - ζx < xFn α rH ∧
      (1 - ε) * EetaSq α + ε * ((1 - ε0) * yFn α rL + ε0 * yFn α rH) = B := by
  let E : ℝ := EetaSq α
  let c : ℝ := ε * ε0
  let d : ℝ := ε * (1 - ε0)
  let Ybar : ℝ := (B - (1 - c) * E) / c
  have hcpos : 0 < c := mul_pos hε0 hε00
  have hdpos : 0 < d := mul_pos hε0 (by linarith)
  have hcne : c ≠ 0 := hcpos.ne'
  have hYbar_gt_M : yFn α M < Ybar := by
    simpa [Ybar, c, E] using hMy
  have hE_lt_M : E < yFn α M := by
    have h := yFn_strictMonoOn hα (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hMpos.le) hMpos
    simpa [E, yFn_zero] using h
  have hYbar_lt_top : Ybar < 1 + α ^ 2 := by
    have hF := Feps_of_C4a (α := α) (z := c) hα
    have hF' : Feps c α = (1 - c) * E + c * (1 + α ^ 2) := by
      simpa [E] using hF.symm
    have : B - (1 - c) * E < c * (1 + α ^ 2) := by nlinarith
    unfold Ybar
    rw [div_lt_iff₀ hcpos]
    simpa [mul_comm] using this
  let gapY : ℝ := (ε0 / (1 - ε0)) * (Ybar - yFn α M)
  have hgapY : 0 < gapY := by
    have hθpos : 0 < ε0 / (1 - ε0) := div_pos hε00 (by linarith)
    exact mul_pos hθpos (sub_pos.mpr hYbar_gt_M)
  have hxcont : ContinuousAt (fun r : ℝ => xFn α r) 0 := (xFn_continuous α).continuousAt
  have hycont : ContinuousAt (fun r : ℝ => yFn α r) 0 := (continuous_yFn hα).continuousAt
  have hxev0 : ∀ᶠ r in 𝓝 (0 : ℝ), xFn α r < xFn α 0 + δx :=
    hxcont.eventually (Iio_mem_nhds (by linarith : xFn α 0 < xFn α 0 + δx))
  have hxev : ∀ᶠ r in 𝓝 (0 : ℝ), xFn α r - xFn α 0 < δx := by
    filter_upwards [hxev0] with r hr
    linarith
  have hyev0 : ∀ᶠ r in 𝓝 (0 : ℝ), yFn α r < EetaSq α + gapY := by
    have hlt : yFn α 0 < yFn α 0 + gapY := by
      rw [yFn_zero]
      linarith
    have h := hycont.eventually (Iio_mem_nhds hlt)
    filter_upwards [h] with r hr
    rwa [yFn_zero] at hr
  have hyev : ∀ᶠ r in 𝓝 (0 : ℝ), yFn α r - EetaSq α < gapY := by
    filter_upwards [hyev0] with r hr
    linarith
  have hboth : ∀ᶠ r in 𝓝 (0 : ℝ), xFn α r - xFn α 0 < δx ∧ yFn α r - EetaSq α < gapY :=
    hxev.and hyev
  rcases Metric.eventually_nhds_iff.mp hboth with ⟨ρ, hρpos, hρ⟩
  let rL : ℝ := min (ρ / 2) 1
  have hrLpos : 0 < rL := lt_min (by linarith) zero_lt_one
  have hrLdist : dist rL 0 < ρ := by
    rw [Real.dist_eq]
    have hrle : rL ≤ ρ / 2 := min_le_left _ _
    have habs : |rL - 0| = rL := by simp [abs_of_pos hrLpos]
    rw [habs]
    linarith
  have hrLprops := hρ hrLdist
  have hxL_bound : xFn α rL - xFn α 0 < δx := hrLprops.1
  have hyL_bound : yFn α rL - EetaSq α < gapY := hrLprops.2
  let YH : ℝ := (B - (1 - ε) * E - d * yFn α rL) / c
  have hYbar_eq : Ybar = (B - (1 - ε) * E - d * E) / c := by
    dsimp [Ybar, d]
    congr 1
    ring
  have hYH_rel : YH = Ybar - (d / c) * (yFn α rL - E) := by
    dsimp [YH]
    rw [hYbar_eq]
    field_simp [hcne]
    ring
  have hratio : d / c = (1 - ε0) / ε0 := by
    dsimp [d, c]
    field_simp [hε0.ne', hε00.ne']
  have hYH_gt_M : yFn α M < YH := by
    rw [hYH_rel, hratio]
    have hgapY' : gapY = (ε0 / (1 - ε0)) * (Ybar - yFn α M) := rfl
    have hmul : (1 - ε0) / ε0 * (yFn α rL - E) < Ybar - yFn α M := by
      have h1 : 0 ≤ yFn α rL - E := by
        have hmono := yFn_strictMonoOn hα (Set.mem_Ici.mpr le_rfl)
          (Set.mem_Ici.mpr hrLpos.le) hrLpos
        have hEeq : yFn α 0 = E := by simpa [E] using yFn_zero α
        have hyl : E < yFn α rL := by simpa [hEeq] using hmono
        linarith
      -- multiply the smallness bound by the positive ratio
      have hposratio : 0 < (1 - ε0) / ε0 := div_pos (by linarith) hε00
      have hmul_lt := mul_lt_mul_of_pos_left hyL_bound hposratio
      have hcomp : ((1 - ε0) / ε0) * gapY = Ybar - yFn α M := by
        dsimp [gapY]
        field_simp [hε00.ne', (by linarith : (1 - ε0) ≠ 0)]
      rw [hcomp] at hmul_lt
      exact hmul_lt
    linarith
  have hYH_lt_top : YH < 1 + α ^ 2 := by
    rw [hYH_rel]
    have hle : E ≤ yFn α rL := by
      have hmono := yFn_strictMonoOn hα (Set.mem_Ici.mpr le_rfl)
        (Set.mem_Ici.mpr hrLpos.le) hrLpos
      have hEeq : yFn α 0 = E := by simpa [E] using yFn_zero α
      have hyl : E < yFn α rL := by simpa [hEeq] using hmono
      linarith
    have hddiv : 0 ≤ d / c := div_nonneg hdpos.le hcpos.le
    have hsubnonneg : 0 ≤ (d / c) * (yFn α rL - E) := mul_nonneg hddiv (by linarith)
    linarith
  obtain ⟨rH, hMrH, hyH⟩ := exists_rH_gt_yFn hα hYH_gt_M hYH_lt_top
  have hxH_bound : 1 - ζx < xFn α rH := by
    have hmono := xFn_strictMonoOn hα (Set.mem_Ici.mpr hMpos.le)
      (Set.mem_Ici.mpr (lt_trans hMpos hMrH).le) hMrH
    linarith
  have hsumY : (1 - ε) * E + ε * ((1 - ε0) * yFn α rL + ε0 * yFn α rH) = B := by
    have hEq : c * yFn α rH = B - (1 - ε) * E - d * yFn α rL := by
      rw [hyH]
      dsimp [YH]
      field_simp [hcne]
    dsimp [d, c] at hEq
    nlinarith
  refine ⟨rL, rH, hrLpos, hMrH, hxL_bound, hxH_bound, ?_⟩
  simpa [E] using hsumY

lemma measurable_FDPof_fixed {n p : ℕ} (est : Sample n p → ℝ → Vec p) (lam : ℝ)
    (hest : Measurable (fun ω : Sample n p => est ω lam)) :
    Measurable (fun ω : Sample n p => FDPof est ω lam) := by
  classical
  have hV : Measurable (fun ω : Sample n p => (Vof est ω lam : ℝ)) :=
    measurable_Vof_fixed est lam hest
  have hT : Measurable (fun ω : Sample n p => (Tof est ω lam : ℝ)) :=
    measurable_Tof_fixed est lam hest
  have hVn : Measurable (fun ω : Sample n p => ((Vof est ω lam + Tof est ω lam : ℕ) : ℝ)) := by
    have hEq : (fun ω : Sample n p => ((Vof est ω lam + Tof est ω lam : ℕ) : ℝ)) =
        fun ω => (Vof est ω lam : ℝ) + (Tof est ω lam : ℝ) := by
      funext ω
      push_cast
      rfl
    rw [hEq]
    exact hV.add hT
  unfold FDPof
  exact hV.div (hVn.max measurable_const)

lemma measurable_TPPof_fixed {n p : ℕ} (est : Sample n p → ℝ → Vec p) (lam : ℝ)
    (hest : Measurable (fun ω : Sample n p => est ω lam)) :
    Measurable (fun ω : Sample n p => TPPof est ω lam) := by
  classical
  have hT : Measurable (fun ω : Sample n p => (Tof est ω lam : ℝ)) :=
    measurable_Tof_fixed est lam hest
  have hk : Measurable (fun ω : Sample n p => ((kOf ω : ℕ) : ℝ)) := by
    have hcard : Measurable (fun ω : Sample n p =>
        ((Finset.univ.filter (fun j : Fin p => betaOf ω j ≠ 0)).card : ℝ)) := by
      apply measurable_filter_card_real
      intro j
      exact (measurable_betaOf_coord j) (measurableSet_singleton 0).compl
    have hEq : (fun ω : Sample n p => ((kOf ω : ℕ) : ℝ)) =
        fun ω => ((Finset.univ.filter (fun j : Fin p => betaOf ω j ≠ 0)).card : ℝ) := by
      funext ω
      rfl
    rw [hEq]
    exact hcard
  unfold TPPof
  exact hT.div (hk.max measurable_const)

set_option maxHeartbeats 800000 in
/-- For any point `(u, qStar u)` on the boundary, there is a finite three-atom
prior and an AMP state whose predicted `(TPP, FDP)` pair is arbitrarily close
to that point, with regularization parameter arbitrarily large. -/
lemma exists_sharpness_prior_and_state
    {δ ε σ u lam0 tolU tolF : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (hσ : 0 ≤ σ)
    (hu0 : 0 < u) (hult : u < uStar δ ε)
    (hlam0 : 0 < lam0) (htolU : 0 < tolU) (htolF : 0 < tolF) :
    ∃ (ν : Measure ℝ) (α τ lam : ℝ),
      IsPriorLaw ν ε ∧ lam0 < lam ∧ IsAMPState ν δ σ lam α τ ∧
      |tppInfCurve ν ε α τ - u| < tolU ∧
      |fdpInfCurve ν ε α τ - qStar δ ε u| < tolF := by
  classical
  let t : ℝ := tStar δ ε u
  have htpos : 0 < t := tStar_pos hδ0 hε0 hε1 hu0 hult
  have hα0_lt_t : alpha0 δ < t := tStar_gt_alpha0 hδ0 hε0 hε1 hu0 hult
  have hζ0 : 0 < zetaStar δ ε u :=
    (zetaStar_spec hδ0 hε0 hε1 hu0 hult).1.1
  have hUstar_eq := u0_tStar hδ0 hε0 hε1 hu0 hult
  have hxT_lt_one : 2 * Phi (-t) < 1 := x0_lt_one htpos
  have hxT_lt_u : 2 * Phi (-t) < u := by
    have hfactor : 0 < 1 - 2 * Phi (-t) := by linarith
    have hu_rep : u = 2 * Phi (-t) + zetaStar δ ε u * (1 - 2 * Phi (-t)) := by
      nlinarith [hUstar_eq]
    nlinarith [mul_pos hζ0 hfactor]
  have hPhi_cont_at : ContinuousAt (fun a : ℝ => Phi (-a)) t :=
    continuous_Phi_neg.continuousAt
  have hx_cont_at : ContinuousAt (fun a : ℝ => 2 * Phi (-a)) t :=
    hPhi_cont_at.const_mul 2
  let At : ℝ := 2 * (1 - ε) * Phi (-t)
  let Dt : ℝ := 2 * (1 - ε) * Phi (-t) + ε * u
  have hAt_pos : 0 < At := by
    dsimp [At]
    have hcoef : 0 < 2 * (1 - ε) := by linarith
    exact mul_pos hcoef (Phi_pos (-t))
  have hDt_pos : 0 < Dt := by
    dsimp [Dt]
    have hcoef : 0 < 2 * (1 - ε) := by linarith
    have hterm : 0 < 2 * (1 - ε) * Phi (-t) := mul_pos hcoef (Phi_pos (-t))
    have hEu : 0 < ε * u := mul_pos hε0 hu0
    linarith
  have hfd_cont_at : ContinuousAt (fun a : ℝ => fdpInf ε a u) t := by
    unfold fdpInf
    have hnum : ContinuousAt (fun a : ℝ => 2 * (1 - ε) * Phi (-a)) t := by
      have h := hPhi_cont_at.const_mul (2 * (1 - ε))
      simpa [mul_assoc] using h
    have hden : ContinuousAt (fun a : ℝ => 2 * (1 - ε) * Phi (-a) + ε * u) t :=
      hnum.add continuousAt_const
    exact hnum.div hden hDt_pos.ne'
  have hfd_t_eq : fdpInf ε t u = qStar δ ε u :=
    fdpInf_tStar_eq_qStar hε0 hε1 hu0
  let epsfun : ℝ → ℝ := fun a => eps0For u a
  let Efun : ℝ → ℝ := fun a => EetaSq a
  have heps_cont : ContinuousAt epsfun t :=
    continuousAt_eps0For (u := u) hxT_lt_one
  have hE_cont : ContinuousAt Efun t := by
    have h := continuousAt_yFn_alpha (α := t) (t := 0) htpos
    simpa [Efun, yFn_zero] using h
  let Yδfun : ℝ → ℝ := fun a =>
    (δ - (1 - ε * epsfun a) * Efun a) / (ε * epsfun a)
  have hcfun_cont : ContinuousAt (fun a : ℝ => ε * epsfun a) t :=
    continuousAt_const.mul heps_cont
  have hYδ_cont : ContinuousAt Yδfun t := by
    have hnum : ContinuousAt (fun a : ℝ => δ - (1 - ε * epsfun a) * Efun a) t :=
      continuousAt_const.sub ((continuousAt_const.sub hcfun_cont).mul hE_cont)
    refine hnum.div hcfun_cont ?_
    dsimp [epsfun]
    rw [eps0For_tStar hδ0 hε0 hε1 hu0 hult]
    exact (mul_pos hε0 hζ0).ne'
  have hε_t : epsfun t = zetaStar δ ε u := by
    dsimp [epsfun]
    exact eps0For_tStar hδ0 hε0 hε1 hu0 hult
  have hYδ_t : Yδfun t = 1 + t ^ 2 := by
    dsimp [Yδfun, Efun]
    rw [hε_t]
    set z : ℝ := ε * zetaStar δ ε u
    have hcne : z ≠ 0 := by
      dsimp [z]
      exact (mul_pos hε0 hζ0).ne'
    have hδ_eq : δ = (1 - z) * EetaSq t + z * (1 + t ^ 2) := by
      have hF := Feps_tStar hδ0 hε0 hε1 hu0 hult
      have hFform : Feps z t = (1 - z) * EetaSq t + z * (1 + t ^ 2) := by
        dsimp [z]
        exact (Feps_of_C4a (α := t) (z := ε * zetaStar δ ε u) htpos).symm
      rw [← hF]
      exact hFform
    rw [hδ_eq]
    field_simp [hcne]
    ring
  let hFmin : ℝ := tolF * At / (64 * ε)
  have hFmin_pos : 0 < hFmin := by
    dsimp [hFmin]
    exact div_pos (mul_pos htolF hAt_pos)
      (mul_pos (by norm_num : (0 : ℝ) < 64) hε0)
  let ζx : ℝ := min ((1 - 2 * Phi (-t)) / 4) (min (tolU / 16) hFmin)
  have hζxpos : 0 < ζx := by
    dsimp [ζx]
    exact lt_min (by linarith [hxT_lt_one]) (lt_min (by positivity) hFmin_pos)
  have hζx_xT : ζx ≤ (1 - 2 * Phi (-t)) / 4 := min_le_left _ _
  have hζx_U : ζx ≤ tolU / 16 :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hζx_Ft : ζx ≤ hFmin :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hζx_lt_one : ζx < 1 := by
    have hxT_pos : 0 < 2 * Phi (-t) := x0_pos
    linarith [hζx_xT]
  have hxT_ev : ∀ᶠ m : ℝ in atTop, 1 - ζx < xFn t m := by
    apply (xFn_tendsto_atTop (α := t)).eventually
    exact Ioi_mem_nhds (by linarith)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hxT_ev
  let M : ℝ := max N 0 + 1
  have hMpos : 0 < M := by
    dsimp [M]
    linarith [le_max_right N 0]
  have hMT : 1 - ζx < xFn t M := by
    exact hN M (by dsimp [M]; linarith [le_max_left N 0])
  have hyMT_top : yFn t M < 1 + t ^ 2 := yFn_lt_top htpos hMpos.le
  have hYfnM_cont : ContinuousAt (fun a : ℝ => yFn a M) t :=
    continuousAt_yFn_alpha (α := t) (t := M) htpos
  have hYdiff_cont : ContinuousAt (fun a : ℝ => Yδfun a - yFn a M) t :=
    hYδ_cont.sub hYfnM_cont
  have hYδ_ev : ∀ᶠ a in 𝓝 t, yFn a M < Yδfun a := by
    have h0 : 0 < Yδfun t - yFn t M := by
      rw [hYδ_t]
      exact sub_pos.mpr hyMT_top
    have hev := hYdiff_cont.eventually (Ioi_mem_nhds h0)
    filter_upwards [hev] with a ha
    linarith
  have hAfun_cont : ContinuousAt (fun a : ℝ => 2 * (1 - ε) * Phi (-a)) t := by
    have h := hPhi_cont_at.const_mul (2 * (1 - ε))
    simpa [mul_assoc] using h
  have hA_ev : ∀ᶠ a in 𝓝 t, At / 2 < 2 * (1 - ε) * Phi (-a) := by
    apply hAfun_cont.eventually
    exact Ioi_mem_nhds (by dsimp [At]; linarith [hAt_pos])
  have hxM_ev : ∀ᶠ a in 𝓝 t, 1 - ζx < xFn a M :=
    (continuous_xFn_alpha M).continuousAt.eventually (Ioi_mem_nhds hMT)
  have hx_lt1_ev : ∀ᶠ a in 𝓝 t, 2 * Phi (-a) < 1 :=
    hx_cont_at.eventually (Iio_mem_nhds hxT_lt_one)
  have hx_ltu_ev : ∀ᶠ a in 𝓝 t, 2 * Phi (-a) < u :=
    hx_cont_at.eventually (Iio_mem_nhds hxT_lt_u)
  have hfd_gt_ev : ∀ᶠ a in 𝓝 t, qStar δ ε u - tolF / 4 < fdpInf ε a u := by
    have h0 : qStar δ ε u - tolF / 4 < fdpInf ε t u := by
      rw [hfd_t_eq]
      linarith
    exact hfd_cont_at.eventually (Ioi_mem_nhds h0)
  have hall_ev : ∀ᶠ a in 𝓝 t,
      2 * Phi (-a) < 1 ∧ 2 * Phi (-a) < u ∧
        qStar δ ε u - tolF / 4 < fdpInf ε a u ∧
        At / 2 < 2 * (1 - ε) * Phi (-a) ∧
        1 - ζx < xFn a M ∧ yFn a M < Yδfun a :=
    hx_lt1_ev.and (hx_ltu_ev.and (hfd_gt_ev.and (hA_ev.and (hxM_ev.and hYδ_ev))))
  have hall_gt : ∀ᶠ a in 𝓝[>] t,
      t < a ∧ 2 * Phi (-a) < 1 ∧ 2 * Phi (-a) < u ∧
        qStar δ ε u - tolF / 4 < fdpInf ε a u ∧
        At / 2 < 2 * (1 - ε) * Phi (-a) ∧
        1 - ζx < xFn a M ∧ yFn a M < Yδfun a := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hall_ev] with a ha hprops
    exact ⟨ha, hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2.1,
      hprops.2.2.2.2.1, hprops.2.2.2.2.2⟩
  obtain ⟨α, htα, hxα_lt1, hxα_ltu, hfdα_gt, hAα_gt, hxMα, hyMα_lt_Yδ⟩ :=
    hall_gt.exists
  have hαpos : 0 < α := lt_trans htpos htα
  let x0 : ℝ := 2 * Phi (-α)
  have hx0_pos : 0 < x0 := x0_pos
  have hx0_lt_one : x0 < 1 := x0_lt_one hαpos
  let ε0 : ℝ := eps0For u α
  have hε0_bounds : 0 < ε0 ∧ ε0 < 1 := eps0For_bounds hδ0 hε0 hε1 hu0 hult htα
  have hε00 : 0 < ε0 := hε0_bounds.1
  have hε01 : ε0 < 1 := hε0_bounds.2
  have hx0_eq : x0 + (1 - x0) * ε0 = u := eps0For_x0 hδ0 hε0 hε1 hu0 hult htα
  have hu_eq : u = (1 - ε0) * x0 + ε0 := by
    rw [← hx0_eq]
    ring
  have hx0_lt_xT : x0 < 2 * Phi (-t) := by
    dsimp [x0]
    exact mul_lt_mul_of_pos_left
      (Phi_strictMono (show -α < -t by linarith)) (by norm_num)
  have hXideal_t_lt : (1 - ε) * (2 * Phi (-t)) + ε * u < δ := by
    let ζ := zetaStar δ ε u
    have hUrep : u = (1 - ζ) * (2 * Phi (-t)) + ζ := by
      rw [← hUstar_eq]
      ring
    have hXeq : (1 - ε) * (2 * Phi (-t)) + ε * u =
        (1 - ε * ζ) * (2 * Phi (-t)) + ε * ζ := by
      rw [hUrep]
      ring
    rw [hXeq]
    have hstrict := C4b_at_tStar_strict hδ0 hε0 hε1 hu0 hult
    exact lt_of_lt_of_le hstrict (min_le_left _ _)
  let Xideal : ℝ := (1 - ε) * x0 + ε * u
  have hXideal_lt : Xideal < δ := by
    have hcoef : 0 < 1 - ε := by linarith
    have hlt1 : (1 - ε) * x0 < (1 - ε) * (2 * Phi (-t)) :=
      mul_lt_mul_of_pos_left hx0_lt_xT hcoef
    have hstep : (1 - ε) * x0 + ε * u <
        (1 - ε) * (2 * Phi (-t)) + ε * u :=
      add_lt_add_left hlt1 (ε * u)
    dsimp [Xideal]
    exact lt_trans hstep hXideal_t_lt
  let A : ℝ := 2 * (1 - ε) * Phi (-α)
  have hApos : 0 < A := lt_trans (half_pos hAt_pos) hAα_gt
  have hA_eq : A = (1 - ε) * x0 := by
    dsimp [A, x0]
    ring
  let hF : ℝ := tolF * A / (4 * ε)
  have hFpos : 0 < hF := by
    dsimp [hF]
    exact div_pos (mul_pos htolF hApos) (mul_pos (by norm_num : (0 : ℝ) < 4) hε0)
  have hζx_half : ζx ≤ (1 - x0) / 2 := by
    have hx0_lt_xT' := hx0_lt_xT
    linarith [hζx_xT]
  have hζx_tolU : ζx ≤ tolU / (8 * ε0) := by
    rw [le_div_iff₀ (by positivity : 0 < 8 * ε0)]
    have hmul : ε0 * ζx ≤ ζx := by
      simpa using mul_le_mul_of_nonneg_right hε01.le hζxpos.le
    have hε0ζ : ε0 * ζx ≤ tolU / 16 := le_trans hmul hζx_U
    have h8 : 8 * (ε0 * ζx) ≤ tolU := by linarith
    have hcomm : ζx * (8 * ε0) = 8 * (ε0 * ζx) := by ring
    rw [hcomm]
    exact h8
  have hF_gt_eight : 8 * hFmin < hF := by
    have hlt2 : tolF * (At / 2) < tolF * A :=
      mul_lt_mul_of_pos_left hAα_gt htolF
    have hlt3 : (tolF * (At / 2)) / (4 * ε) < (tolF * A) / (4 * ε) :=
      div_lt_div_of_pos_right hlt2 (by positivity : 0 < 4 * ε)
    have hleft : 8 * hFmin = (tolF * (At / 2)) / (4 * ε) := by
      dsimp [hFmin]
      field_simp [hε0.ne']
      ring
    have hright : hF = (tolF * A) / (4 * ε) := rfl
    simpa [hleft, hright] using hlt3
  have hζx_F : ζx ≤ hF / (8 * ε0) := by
    rw [le_div_iff₀ (by positivity : 0 < 8 * ε0)]
    have hmul : ε0 * ζx ≤ ζx := by
      simpa using mul_le_mul_of_nonneg_right hε01.le hζxpos.le
    have hε0ζ : ε0 * ζx ≤ hFmin := le_trans hmul hζx_Ft
    have h8 : 8 * (ε0 * ζx) ≤ 8 * hFmin :=
      mul_le_mul_of_nonneg_left hε0ζ (by norm_num)
    have h8' : 8 * (ε0 * ζx) ≤ hF := le_trans h8 hF_gt_eight.le
    have hcomm : ζx * (8 * ε0) = 8 * (ε0 * ζx) := by ring
    rw [hcomm]
    exact h8'
  let gap : ℝ := δ - Xideal
  have hgap : 0 < gap := sub_pos.mpr hXideal_lt
  let δx : ℝ := min (min (tolU / (8 * (1 - ε0))) (hF / (8 * (1 - ε0))))
    (gap / (2 * ε * (1 - ε0)))
  have h1mε0 : 0 < 1 - ε0 := by linarith
  have hδxpos : 0 < δx := by
    dsimp [δx]
    exact lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hδx_tolU : δx ≤ tolU / (8 * (1 - ε0)) :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hδx_F : δx ≤ hF / (8 * (1 - ε0)) :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hδx_gap : δx ≤ gap / (2 * ε * (1 - ε0)) := min_le_right _ _
  let Xmax : ℝ := Xideal + ε * (1 - ε0) * δx
  have hXmax_lt : Xmax < δ := by
    have hle : ε * (1 - ε0) * δx ≤ gap / 2 := by
      have hnonneg : 0 ≤ ε * (1 - ε0) := mul_nonneg hε0.le h1mε0.le
      have hmul := mul_le_mul_of_nonneg_left hδx_gap hnonneg
      have hcancel : ε * (1 - ε0) * (gap / (2 * ε * (1 - ε0))) = gap / 2 := by
        field_simp [hε0.ne', h1mε0.ne']
      simpa [hcancel] using hmul
    dsimp [Xmax]
    dsimp [gap] at hle
    linarith
  let cLam : ℝ := (δ - Xmax) / δ
  have hcLampos : 0 < cLam := div_pos (sub_pos.mpr hXmax_lt) hδ0
  let c : ℝ := ε * ε0
  have hcpos : 0 < c := mul_pos hε0 hε00
  have hyM_lt_Yδ' : yFn α M < (δ - (1 - c) * EetaSq α) / c := by
    simpa [c, ε0, Yδfun, epsfun, Efun] using hyMα_lt_Yδ
  have htarget_lt_delta : (1 - c) * EetaSq α + c * yFn α M < δ := by
    have h := (lt_div_iff₀ hcpos).mp hyM_lt_Yδ'
    have hcomm : yFn α M * c = c * yFn α M := mul_comm _ _
    rw [hcomm] at h
    have h' := add_lt_add_right h ((1 - c) * EetaSq α)
    simpa [add_comm, sub_add_cancel] using h'
  let targetY : ℝ := (1 - c) * EetaSq α + c * yFn α M
  let gapB : ℝ := δ - targetY
  have hgapB : 0 < gapB := sub_pos.mpr htarget_lt_delta
  let T1 : ℝ := lam0 / (cLam * α)
  let T3 : ℝ := δ * σ ^ 2 / gapB + 1
  have hcLamα_pos : 0 < cLam * α := mul_pos hcLampos hαpos
  obtain ⟨τ, hτbig⟩ := exists_gt (max 1 (max T1 T3))
  have hτgt1 : 1 < τ := lt_of_le_of_lt (le_max_left _ _) hτbig
  have hτT1 : T1 < τ :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hτbig
  have hτT3 : T3 < τ :=
    lt_of_le_of_lt (le_trans (le_max_right T1 T3) (le_max_right 1 (max T1 T3))) hτbig
  have hτpos : 0 < τ := lt_trans zero_lt_one hτgt1
  have hτsqpos : 0 < τ ^ 2 := sq_pos_of_pos hτpos
  have hτsq_gt_tau : τ < τ ^ 2 := by
    calc
      τ = τ * 1 := by ring
      _ < τ * τ := mul_lt_mul_of_pos_left hτgt1 hτpos
      _ = τ ^ 2 := by ring
  have hsmallB : δ * σ ^ 2 / τ ^ 2 < gapB := by
    have hratio : δ * σ ^ 2 / gapB < τ := by
      dsimp [T3] at hτT3
      linarith
    have hmul : δ * σ ^ 2 < gapB * τ := by
      simpa [mul_comm] using (div_lt_iff₀ hgapB).mp hratio
    have hmul2 : gapB * τ < gapB * τ ^ 2 :=
      mul_lt_mul_of_pos_left hτsq_gt_tau hgapB
    have hstrict : δ * σ ^ 2 < gapB * τ ^ 2 := lt_trans hmul hmul2
    rw [div_lt_iff₀ hτsqpos]
    simpa [mul_comm] using hstrict
  let B : ℝ := δ - δ * σ ^ 2 / τ ^ 2
  have hB_gt_target : targetY < B := by
    have hsub : δ - gapB < δ - δ * σ ^ 2 / τ ^ 2 := sub_lt_sub_left hsmallB δ
    have hleft : δ - gapB = targetY := by
      dsimp [gapB]
      ring
    simpa [B, hleft] using hsub
  have hB_le_delta : B ≤ δ := by
    dsimp [B]
    have hterm : 0 ≤ δ * σ ^ 2 / τ ^ 2 := by positivity
    linarith
  have hε0_gt_zeta : zetaStar δ ε u < ε0 :=
    eps0For_gt_zeta hδ0 hε0 hε1 hu0 hult htα
  have hδ_lt_Feps : δ < Feps (ε * ε0) α := by
    have hδ_lt_zeta := Feps_gt_delta_of_gt_tStar hδ0 hε0 hε1 hu0 hult htα
    have hc_lt : ε * zetaStar δ ε u < ε * ε0 :=
      mul_lt_mul_of_pos_left hε0_gt_zeta hε0
    exact lt_trans hδ_lt_zeta (Feps_strictMono_eps hαpos hc_lt)
  have hB_lt_Feps : B < Feps (ε * ε0) α := lt_of_le_of_lt hB_le_delta hδ_lt_Feps
  let Ybar : ℝ := (B - (1 - c) * EetaSq α) / c
  have hYbar_gt_M : yFn α M < Ybar := by
    dsimp [Ybar]
    rw [lt_div_iff₀ hcpos]
    have h := hB_gt_target
    dsimp [targetY] at h
    have hmul : c * yFn α M < B - (1 - c) * EetaSq α := by linarith
    simpa [mul_comm] using hmul
  obtain ⟨rL, rH, hrLpos, hMrH, hxL_bound, hxH_gt, hsumY⟩ :=
    exists_prior_atoms_for_target (α := α) (ε := ε) (ε0 := ε0)
      (B := B) (M := M) (ζx := ζx) (δx := δx)
      hαpos hε0 hε1 hε00 hε01 hMpos hζxpos hδxpos
      hxMα hB_lt_Feps hYbar_gt_M
  have hrHpos : 0 < rH := lt_trans hMpos hMrH
  have hτne : τ ≠ 0 := hτpos.ne'
  have hxLne : τ * rL ≠ 0 := mul_ne_zero hτne hrLpos.ne'
  have hxHne : τ * rH ≠ 0 := mul_ne_zero hτne hrHpos.ne'
  let ν : Measure ℝ := threeAtomPrior ε ε0 (τ * rL) (τ * rH)
  have hν : IsPriorLaw ν ε :=
    threeAtomPrior_isPriorLaw hε0 hε1 hε00 hε01 hxLne hxHne
  have hXprior : priorXFn ν α τ =
      (ε * (1 - ε0)) * xFn α rL + (ε * ε0) * xFn α rH +
        (1 - ε) * xFn α 0 := by
    simpa [ν] using
      (priorXFn_scaled_threeAtomPrior (ε := ε) (ε0 := ε0) (rL := rL) (rH := rH)
        (α := α) (τ := τ) hτne hε0 hε1 hε00 hε01)
  have hYprior : priorYFn ν α τ =
      τ ^ 2 * ((ε * (1 - ε0)) * yFn α rL + (ε * ε0) * yFn α rH +
        (1 - ε) * yFn α 0) := by
    simpa [ν] using
      (priorYFn_scaled_threeAtomPrior (ε := ε) (ε0 := ε0) (rL := rL) (rH := rH)
        (α := α) (τ := τ) hτne hε0 hε1 hε00 hε01)
  have hbracket : (ε * (1 - ε0)) * yFn α rL + (ε * ε0) * yFn α rH +
      (1 - ε) * yFn α 0 = B := by
    rw [yFn_zero]
    calc
      (ε * (1 - ε0)) * yFn α rL + (ε * ε0) * yFn α rH +
          (1 - ε) * EetaSq α
          = ε * ((1 - ε0) * yFn α rL + ε0 * yFn α rH) +
              (1 - ε) * EetaSq α := by ring
      _ = B := by simpa [add_comm] using hsumY
  have hYeq : priorYFn ν α τ = τ ^ 2 * B := by
    rw [hYprior, hbracket]
  have htpp_eq : tppInfCurve ν ε α τ =
      (1 - ε0) * xFn α rL + ε0 * xFn α rH := by
    unfold tppInfCurve tdInf fdInf
    rw [hXprior, xFn_zero]
    field_simp [hε0.ne']
    ring
  have hpriorX_eq : priorXFn ν α τ =
      (1 - ε) * (2 * Phi (-α)) + ε * tppInfCurve ν ε α τ := by
    rw [hXprior, xFn_zero, htpp_eq]
    ring
  have hxL_ge : x0 ≤ xFn α rL := xFn_ge_x0 hαpos rL
  have hxL_lt : xFn α rL < x0 + δx := by
    have hxL_bound' : xFn α rL - x0 < δx := by
      simpa [x0, xFn_zero] using hxL_bound
    linarith
  have hxR_gt : 1 - ζx < xFn α rH := hxH_gt
  have hxR_le : xFn α rH ≤ 1 := (xFn_nonneg_le_one α rH hαpos).2
  have htpp_lower : u - ε0 * ζx < tppInfCurve ν ε α τ := by
    rw [htpp_eq, hu_eq]
    have h1 : (1 - ε0) * x0 ≤ (1 - ε0) * xFn α rL :=
      mul_le_mul_of_nonneg_left hxL_ge h1mε0.le
    have h2 : ε0 * (1 - ζx) < ε0 * xFn α rH :=
      mul_lt_mul_of_pos_left hxR_gt hε00
    have hsum : (1 - ε0) * x0 + ε0 * (1 - ζx) <
        (1 - ε0) * xFn α rL + ε0 * xFn α rH :=
      add_lt_add_of_le_of_lt h1 h2
    have hLHS : (1 - ε0) * x0 + ε0 - ε0 * ζx =
        (1 - ε0) * x0 + ε0 * (1 - ζx) := by ring
    rw [hLHS]
    exact hsum
  have htpp_upper : tppInfCurve ν ε α τ < u + (1 - ε0) * δx := by
    rw [htpp_eq, hu_eq]
    have h1 : (1 - ε0) * xFn α rL < (1 - ε0) * (x0 + δx) :=
      mul_lt_mul_of_pos_left hxL_lt h1mε0
    have h2 : ε0 * xFn α rH ≤ ε0 := by
      simpa using mul_le_mul_of_nonneg_left hxR_le hε00.le
    have hsum : (1 - ε0) * xFn α rL + ε0 * xFn α rH <
        (1 - ε0) * (x0 + δx) + ε0 :=
      add_lt_add_of_lt_of_le h1 h2
    have hRHS : (1 - ε0) * x0 + ε0 + (1 - ε0) * δx =
        (1 - ε0) * (x0 + δx) + ε0 := by ring
    rw [hRHS]
    exact hsum
  have hε0ζ_tolU : ε0 * ζx ≤ tolU / 8 := by
    have hmul := mul_le_mul_of_nonneg_left hζx_tolU hε00.le
    have hcancel : ε0 * (tolU / (8 * ε0)) = tolU / 8 := by
      field_simp [hε00.ne']
    simpa [hcancel] using hmul
  have hδU : (1 - ε0) * δx ≤ tolU / 8 := by
    have hmul := mul_le_mul_of_nonneg_left hδx_tolU h1mε0.le
    have hcancel : (1 - ε0) * (tolU / (8 * (1 - ε0))) = tolU / 8 := by
      field_simp [h1mε0.ne']
    simpa [hcancel] using hmul
  have htpp_abs : |tppInfCurve ν ε α τ - u| < tolU := by
    rw [abs_lt]
    constructor
    · linarith [htpp_lower, hε0ζ_tolU, htolU]
    · linarith [htpp_upper, hδU, htolU]
  have hε0ζ_F : ε0 * ζx ≤ hF / 8 := by
    have hmul := mul_le_mul_of_nonneg_left hζx_F hε00.le
    have hcancel : ε0 * (hF / (8 * ε0)) = hF / 8 := by
      field_simp [hε00.ne']
    simpa [hcancel] using hmul
  have hδF : (1 - ε0) * δx ≤ hF / 8 := by
    have hmul := mul_le_mul_of_nonneg_left hδx_F h1mε0.le
    have hcancel : (1 - ε0) * (hF / (8 * (1 - ε0))) = hF / 8 := by
      field_simp [h1mε0.ne']
    simpa [hcancel] using hmul
  have htpp_abs_hF : |tppInfCurve ν ε α τ - u| < hF := by
    rw [abs_lt]
    constructor <;> linarith [htpp_lower, htpp_upper, hε0ζ_F, hδF, hFpos]
  have htpp_pos : 0 < tppInfCurve ν ε α τ := by
    have h1ζpos : 0 < 1 - ζx := by linarith
    have hLpos : 0 < xFn α rL := lt_of_lt_of_le hx0_pos hxL_ge
    have hRpos : 0 < xFn α rH := lt_trans h1ζpos hxR_gt
    rw [htpp_eq]
    exact add_pos (mul_pos h1mε0 hLpos) (mul_pos hε00 hRpos)
  have hpriorX_lt_Xmax : priorXFn ν α τ < Xmax := by
    rw [hpriorX_eq]
    have hmul := mul_lt_mul_of_pos_left htpp_upper hε0
    have hRHS : (1 - ε) * (2 * Phi (-α)) +
        ε * (u + (1 - ε0) * δx) = Xmax := by
      dsimp [Xmax, Xideal, x0]
      ring
    rw [← hRHS]
    have hsum := add_lt_add_right hmul ((1 - ε) * (2 * Phi (-α)))
    simpa [add_comm] using hsum
  have hpriorX_lt_delta : priorXFn ν α τ < δ := lt_trans hpriorX_lt_Xmax hXmax_lt
  have hcLam_le : cLam ≤ 1 - priorXFn ν α τ / δ := by
    have hratio : priorXFn ν α τ / δ < Xmax / δ :=
      div_lt_div_of_pos_right hpriorX_lt_Xmax hδ0
    have hcEq : cLam = 1 - Xmax / δ := by
      dsimp [cLam]
      field_simp [hδ0.ne']
    rw [hcEq]
    linarith
  let lam : ℝ := (1 - priorXFn ν α τ / δ) * (α * τ)
  have hT1prod : lam0 < (cLam * α) * τ := by
    have := (div_lt_iff₀ hcLamα_pos).mp hτT1
    simpa [T1, mul_assoc, mul_left_comm, mul_comm] using this
  have hlam_gt : lam0 < lam := by
    have hfactor : cLam * α ≤ (1 - priorXFn ν α τ / δ) * α :=
      mul_le_mul_of_nonneg_right hcLam_le hαpos.le
    have hle : (cLam * α) * τ ≤ (1 - priorXFn ν α τ / δ) * (α * τ) := by
      have := mul_le_mul_of_nonneg_right hfactor hτpos.le
      simpa [mul_assoc] using this
    exact lt_of_lt_of_le hT1prod hle
  have htau_eq : τ ^ 2 = σ ^ 2 + priorYFn ν α τ / δ := by
    have hdiv : priorYFn ν α τ / δ = τ ^ 2 - σ ^ 2 := by
      rw [hYeq]
      dsimp [B]
      field_simp [hδ0.ne', hτpos.ne']
    rw [hdiv]
    ring
  have hstate : IsAMPState ν δ σ lam α τ := by
    refine ⟨?_, hτpos, htau_eq, rfl⟩
    exact max_lt (lt_trans hα0_lt_t htα) (lt_trans htpos htα)
  let tpp := tppInfCurve ν ε α τ
  have hfdp_eq_expr : fdpInfCurve ν ε α τ = A / (A + ε * tpp) := by
    have hden : fdInf ν ε α + tdInf ν ε α τ = A + ε * tpp := by
      have hsum : fdInf ν ε α + tdInf ν ε α τ = priorXFn ν α τ := by
        simp only [fdInf, tdInf]
        ring
      rw [hsum, hpriorX_eq]
      dsimp [A, tpp, x0]
      ring
    unfold fdpInfCurve
    rw [hden]
    dsimp [A, fdInf]
  have hdenA_pos : 0 < A + ε * tpp := by
    exact add_pos hApos (mul_pos hε0 htpp_pos)
  have hdenU_pos : 0 < A + ε * u := by
    exact add_pos hApos (mul_pos hε0 hu0)
  have hfdp_diff : |fdpInfCurve ν ε α τ - fdpInf ε α u| < tolF / 4 := by
    have hden_pos : 0 < (A + ε * tpp) * (A + ε * u) := mul_pos hdenA_pos hdenU_pos
    have hsub : A / (A + ε * tpp) - A / (A + ε * u) =
        A * (ε * u - ε * tpp) / ((A + ε * tpp) * (A + ε * u)) := by
      field_simp [hdenA_pos.ne', hdenU_pos.ne']
      ring
    have habs : |A / (A + ε * tpp) - A / (A + ε * u)| =
        A * ε * |tpp - u| / ((A + ε * tpp) * (A + ε * u)) := by
      rw [hsub]
      have hnum : A * (ε * u - ε * tpp) = -(A * ε * (tpp - u)) := by ring
      have hnumabs : |-(A * ε * (tpp - u))| = A * ε * |tpp - u| := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos hApos, abs_of_pos hε0]
      have hdenabs : |(A + ε * tpp) * (A + ε * u)| = (A + ε * tpp) * (A + ε * u) :=
        abs_of_pos hden_pos
      rw [hnum, abs_div, hdenabs, hnumabs]
    have hden_ge : A ^ 2 ≤ (A + ε * tpp) * (A + ε * u) := by
      have hp1 : 0 ≤ ε * tpp := mul_nonneg hε0.le htpp_pos.le
      have hp2 : 0 ≤ ε * u := mul_nonneg hε0.le hu0.le
      have h1 : 0 ≤ A * (ε * tpp) := mul_nonneg hApos.le hp1
      have h2 : 0 ≤ A * (ε * u) := mul_nonneg hApos.le hp2
      have h3 : 0 ≤ (ε * tpp) * (ε * u) := mul_nonneg hp1 hp2
      have hsum : 0 ≤ A * (ε * tpp) + A * (ε * u) + (ε * tpp) * (ε * u) := by
        exact add_nonneg (add_nonneg h1 h2) h3
      calc
        A ^ 2 ≤ A ^ 2 + (A * (ε * tpp) + A * (ε * u) +
            (ε * tpp) * (ε * u)) := le_add_of_nonneg_right hsum
        _ = (A + ε * tpp) * (A + ε * u) := by ring
    have hnum_le : A * ε * |tpp - u| ≤ A * ε * hF := by
      exact mul_le_mul_of_nonneg_left htpp_abs_hF.le (mul_pos hApos hε0).le
    have hright_eq : (A * ε * hF) / A ^ 2 = tolF / 4 := by
      dsimp [hF]
      field_simp [hApos.ne', hε0.ne']
    have hnum_lt : A * ε * |tpp - u| < A * ε * hF :=
      mul_lt_mul_of_pos_left htpp_abs_hF (mul_pos hApos hε0)
    have hquot_lt_raw : A * ε * |tpp - u| / ((A + ε * tpp) * (A + ε * u)) <
        (A * ε * hF) / A ^ 2 := by
      rw [div_lt_div_iff₀ hden_pos (sq_pos_of_pos hApos)]
      have hN'nonneg : 0 ≤ A * ε * hF :=
        (mul_pos (mul_pos hApos hε0) hFpos).le
      have h1 : (A * ε * |tpp - u|) * A ^ 2 < (A * ε * hF) * A ^ 2 :=
        mul_lt_mul_of_pos_right hnum_lt (sq_pos_of_pos hApos)
      have h2 : (A * ε * hF) * A ^ 2 ≤
          (A * ε * hF) * ((A + ε * tpp) * (A + ε * u)) :=
        mul_le_mul_of_nonneg_left hden_ge hN'nonneg
      exact lt_of_lt_of_le h1 h2
    have hquot_lt : A * ε * |tpp - u| / ((A + ε * tpp) * (A + ε * u)) < tolF / 4 := by
      rwa [hright_eq] at hquot_lt_raw
    have hleft_eq : |fdpInfCurve ν ε α τ - fdpInf ε α u| =
        A * ε * |tpp - u| / ((A + ε * tpp) * (A + ε * u)) := by
      rw [hfdp_eq_expr]
      unfold fdpInf
      exact habs
    rw [hleft_eq]
    exact hquot_lt
  have hAα_lt_At : A < At := by
    have hP := Phi_strictMono (show -α < -t by linarith)
    have hcoef : 0 < 2 * (1 - ε) := by linarith
    exact mul_lt_mul_of_pos_left hP hcoef
  have hfd_ideal_lt : fdpInf ε α u < qStar δ ε u := by
    have hdenα : 0 < 2 * (1 - ε) * Phi (-α) + ε * u := hdenU_pos
    have hdenAt : 0 < 2 * (1 - ε) * Phi (-t) + ε * u := hDt_pos
    have hlt : fdpInf ε α u < fdpInf ε t u := by
      unfold fdpInf
      rw [div_lt_div_iff₀ hdenα hdenAt]
      change A * (At + ε * u) < At * (A + ε * u)
      have hc : 0 < ε * u := mul_pos hε0 hu0
      have hmul : A * (ε * u) < At * (ε * u) :=
        mul_lt_mul_of_pos_right hAα_lt_At hc
      have hstep : A * At + A * (ε * u) < A * At + At * (ε * u) :=
        add_lt_add_of_le_of_lt le_rfl hmul
      have hleft : A * (At + ε * u) = A * At + A * (ε * u) := by ring
      have hright : At * (A + ε * u) = A * At + At * (ε * u) := by ring
      rw [hleft, hright]
      exact hstep
    rwa [hfd_t_eq] at hlt
  have hfd_ideal_close : |fdpInf ε α u - qStar δ ε u| < tolF / 4 := by
    have hneg : fdpInf ε α u - qStar δ ε u < 0 := sub_neg.mpr hfd_ideal_lt
    rw [abs_of_neg hneg, neg_sub]
    have hlt : qStar δ ε u - fdpInf ε α u < tolF / 4 := by
      linarith only [hfdα_gt]
    exact hlt
  have hfdp_close : |fdpInfCurve ν ε α τ - qStar δ ε u| < tolF := by
    have htri : |fdpInfCurve ν ε α τ - qStar δ ε u| ≤
        |fdpInfCurve ν ε α τ - fdpInf ε α u| +
          |fdpInf ε α u - qStar δ ε u| := abs_sub_le _ _ _
    have hsum : |fdpInfCurve ν ε α τ - fdpInf ε α u| +
        |fdpInf ε α u - qStar δ ε u| < tolF / 4 + tolF / 4 :=
      add_lt_add hfdp_diff hfd_ideal_close
    have hhalf : tolF / 4 + tolF / 4 < tolF := by linarith only [htolF]
    exact lt_of_le_of_lt htri (lt_trans hsum hhalf)
  refine ⟨ν, α, τ, lam, hν, hlam_gt, hstate, htpp_abs, hfdp_close⟩

end
end LassoFDR
