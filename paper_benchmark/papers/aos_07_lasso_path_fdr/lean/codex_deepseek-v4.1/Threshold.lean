import AppendixC

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

namespace LassoFDR
noncomputable section

/-! ### Equation (C.5): critical threshold parametrization -/

def Dfun (t : ℝ) : ℝ :=
  2 * phi t + t * (1 - 2 * Phi (-t))

def deltaCrit (t : ℝ) : ℝ :=
  (2 * phi t) / Dfun t

def epsCrit (t : ℝ) : ℝ :=
  (2 * phi t - 2 * t * Phi (-t)) / Dfun t

lemma Dfun_pos (t : ℝ) : 0 < Dfun t := by
  have hp : 0 < 2 * phi t := by
    have := phi_pos t
    positivity
  have hprod : 0 ≤ t * (1 - 2 * Phi (-t)) := by
    by_cases ht : 0 ≤ t
    · have hPhi : Phi (-t) ≤ 1 / 2 := by
        rw [← Phi_zero]
        exact Phi_mono (by linarith)
      have hq : 0 ≤ 1 - 2 * Phi (-t) := by linarith
      exact mul_nonneg ht hq
    · push_neg at ht
      have hPhi : 1 / 2 < Phi (-t) := by
        rw [← Phi_zero]
        exact Phi_strictMono (by linarith)
      have hq : 1 - 2 * Phi (-t) < 0 := by linarith
      exact mul_nonneg_of_nonpos_of_nonpos ht.le hq.le
  unfold Dfun
  linarith

lemma Dfun_zero : Dfun 0 = 2 * phi 0 := by
  simp [Dfun]

lemma Dfun_hasDerivAt (t : ℝ) :
    HasDerivAt Dfun (1 - 2 * Phi (-t)) t := by
  have hphi2 : HasDerivAt (fun s : ℝ => 2 * phi s) (2 * (-(t * phi t))) t :=
    (phi_hasDerivAt t).const_mul 2
  have hq0 : HasDerivAt (fun s : ℝ => 1 - 2 * Phi (-s)) (2 * phi t) t := by
    have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
    have hc := (Phi_hasDerivAt (-t)).comp t hneg
    have h2 : HasDerivAt (fun s : ℝ => 2 * Phi (-s)) (-(2 * phi t)) t := by
      simpa [Function.comp_def, phi_even] using hc.const_mul 2
    simpa using (hasDerivAt_const t (1 : ℝ)).sub h2
  have hmul := (hasDerivAt_id t).mul hq0
  have hsum := hphi2.add hmul
  have hfun : Dfun = fun s => 2 * phi s + s * (1 - 2 * Phi (-s)) := rfl
  rw [hfun]
  convert hsum using 1
  simp [id]
  ring

lemma continuous_Dfun : Continuous Dfun :=
  continuous_iff_continuousAt.mpr fun t => (Dfun_hasDerivAt t).continuousAt

lemma deltaCrit_hasDerivAt (t : ℝ) :
    HasDerivAt deltaCrit (-(2 * phi t * hFun t) / (Dfun t) ^ 2) t := by
  have hnum : HasDerivAt (fun s : ℝ => 2 * phi s) (2 * (-(t * phi t))) t :=
    (phi_hasDerivAt t).const_mul 2
  have hden := Dfun_hasDerivAt t
  have hdiv := hnum.div hden (Dfun_pos t).ne'
  have hfun : deltaCrit = fun s => (2 * phi s) / Dfun s := rfl
  rw [hfun]
  convert hdiv using 1
  unfold Dfun hFun gFun
  field_simp [phi_pos t |>.ne']
  ring

lemma deltaCrit_deriv (t : ℝ) :
    deriv deltaCrit t = -(2 * phi t * hFun t) / (Dfun t) ^ 2 :=
  (deltaCrit_hasDerivAt t).deriv

lemma deltaCrit_strictAntiOn : StrictAntiOn deltaCrit (Set.Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0)
  · have hnum : Continuous (fun t : ℝ => 2 * phi t) :=
      continuous_const.mul continuous_phi
    exact (hnum.div continuous_Dfun (fun x => (Dfun_pos x).ne')).continuousOn
  · intro t ht
    rw [interior_Ici] at ht
    rw [deltaCrit_deriv]
    have hphi : 0 < phi t := phi_pos t
    have hh : 0 < hFun t := hFun_pos ht
    have hD : 0 < (Dfun t) ^ 2 := sq_pos_of_pos (Dfun_pos t)
    have hreal : 0 < 2 * phi t * hFun t := by positivity
    have : -(2 * phi t * hFun t) / (Dfun t) ^ 2 < 0 := by
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hreal) hD
    exact this

lemma deltaCrit_zero : deltaCrit 0 = 1 := by
  unfold deltaCrit
  rw [Dfun_zero]
  have hp : phi 0 ≠ 0 := (phi_pos 0).ne'
  field_simp [hp]

lemma deltaCrit_continuousOn_Ici : ContinuousOn deltaCrit (Set.Ici 0) := by
  -- continuity follows from the total quotient formula because Dfun is never zero
  have hcont : Continuous deltaCrit := by
    have hcontφ : Continuous (fun t : ℝ => 2 * phi t) := continuous_const.mul continuous_phi
    exact hcontφ.div continuous_Dfun (fun t => (Dfun_pos t).ne')
  exact hcont.continuousOn

lemma Dfun_tendsto_atTop : Tendsto Dfun atTop atTop := by
  have hΦ : Tendsto (fun t : ℝ => Phi (-t)) atTop (𝓝 0) :=
    tendsto_Phi_atBot.comp tendsto_neg_atTop_atBot
  have hq : Tendsto (fun t : ℝ => 1 - 2 * Phi (-t)) atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)).sub (hΦ.const_mul 2)
    simpa using h
  have hev : ∀ᶠ t in atTop, (1 / 2 : ℝ) ≤ 1 - 2 * Phi (-t) :=
    hq.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hlinear : Tendsto (fun t : ℝ => t * (1 / 2 : ℝ)) atTop atTop :=
    Filter.Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2) Filter.tendsto_id
  have hlinear' : Tendsto (fun t : ℝ => t * (1 - 2 * Phi (-t))) atTop atTop := by
    refine Filter.tendsto_atTop_mono' atTop ?_ hlinear
    filter_upwards [hev, eventually_ge_atTop (0 : ℝ)] with t ht ht0
    exact mul_le_mul_of_nonneg_left ht ht0
  have hsum : Tendsto (fun t : ℝ => 2 * phi t + t * (1 - 2 * Phi (-t))) atTop atTop := by
    refine Filter.tendsto_atTop_mono' atTop ?_ hlinear'
    filter_upwards with t
    have hφn : 0 ≤ 2 * phi t := by
      have := phi_nonneg t
      positivity
    linarith
  simpa [Dfun] using hsum

lemma deltaCrit_tendsto_atTop_zero : Tendsto deltaCrit atTop (𝓝 0) := by
  have hnum : Tendsto (fun t : ℝ => 2 * phi t) atTop (𝓝 0) := by
    simpa using phi_tendsto_atTop_zero.const_mul 2
  exact hnum.div_atTop Dfun_tendsto_atTop

lemma deltaCrit_tendsto_zero_at_zero : Tendsto deltaCrit (𝓝 0) (𝓝 1) := by
  have hcont : Continuous deltaCrit :=
    continuous_iff_continuousAt.mpr fun t => (deltaCrit_hasDerivAt t).continuousAt
  have h : Tendsto deltaCrit (𝓝 0) (𝓝 (deltaCrit 0)) := hcont.continuousAt
  simpa [deltaCrit_zero] using h

lemma deltaCrit_lt_one {t : ℝ} (ht : 0 < t) : deltaCrit t < 1 := by
  unfold deltaCrit
  rw [div_lt_one (Dfun_pos t)]
  unfold Dfun
  have hq : 0 < 1 - 2 * Phi (-t) := by
    have hPhi : Phi (-t) < 1 / 2 := by
      rw [← Phi_zero]
      exact Phi_strictMono (by linarith)
    linarith
  have hprod : 0 < t * (1 - 2 * Phi (-t)) := mul_pos ht hq
  linarith

lemma deltaCrit_pos (t : ℝ) : 0 < deltaCrit t := by
  unfold deltaCrit
  exact div_pos (mul_pos (by norm_num) (phi_pos t)) (Dfun_pos t)

lemma crit_identity (t : ℝ) :
    2 * gFun t * Dfun t + (2 * phi t - 2 * t * Phi (-t)) * hFun t = 2 * phi t := by
  simp only [gFun, Dfun, hFun]
  ring

lemma phiDelta_eq {δ t : ℝ} (ht : 0 < t) (hδt : δ = deltaCrit t) :
    (δ - 2 * gFun t) / hFun t = epsCrit t := by
  subst δ
  unfold deltaCrit epsCrit
  rw [div_eq_iff (hFun_pos ht).ne']
  have hD : Dfun t ≠ 0 := (Dfun_pos t).ne'
  simp only [Dfun, hFun, gFun] at hD ⊢
  rw [sub_div]
  field_simp [hD]
  have hid := crit_identity t
  simp only [gFun, Dfun, hFun] at hid
  linarith

lemma epsCrit_pos (t : ℝ) : 0 < epsCrit t := by
  unfold epsCrit
  have hA : 0 < 2 * phi t - 2 * t * Phi (-t) := by
    have h := rFun_neg t
    unfold rFun at h
    linarith
  exact div_pos hA (Dfun_pos t)

lemma epsCrit_lt_one {t : ℝ} (ht : 0 < t) : epsCrit t < 1 := by
  unfold epsCrit
  rw [div_lt_one (Dfun_pos t)]
  unfold Dfun
  linarith

lemma Feps_eq_two_g_add (ε t : ℝ) :
    Feps ε t = 2 * gFun t + ε * hFun t := by
  simp only [Feps, hFun]
  ring

lemma Feps_epsCrit (t : ℝ) : Feps (epsCrit t) t = deltaCrit t := by
  rw [Feps_eq_two_g_add]
  unfold epsCrit deltaCrit
  have hD : Dfun t ≠ 0 := (Dfun_pos t).ne'
  simp only [Dfun, gFun, hFun] at hD ⊢
  field_simp [hD]
  have hid := crit_identity t
  simp only [gFun, Dfun, hFun] at hid
  linarith

lemma rFun_sub_eq_Dfun (t : ℝ) : t - 2 * rFun t = Dfun t := by
  simp only [rFun, Dfun]
  ring

lemma FepsD_epsCrit (t : ℝ) : FepsD (epsCrit t) t = 0 := by
  simp only [FepsD, epsCrit]
  have hD : Dfun t ≠ 0 := (Dfun_pos t).ne'
  have hD' : t - 2 * rFun t ≠ 0 := by rwa [rFun_sub_eq_Dfun]
  rw [show 2 * (1 - (2 * phi t - 2 * t * Phi (-t)) / Dfun t) * (2 * rFun t) +
      (2 * phi t - 2 * t * Phi (-t)) / Dfun t * (2 * t) =
      4 * rFun t + 2 * ((2 * phi t - 2 * t * Phi (-t)) / Dfun t) * (t - 2 * rFun t) by ring]
  rw [rFun_sub_eq_Dfun]
  field_simp [hD]
  simp only [rFun]
  ring

def phiDelta (δ t : ℝ) : ℝ :=
  (δ - 2 * gFun t) / hFun t

lemma phiDelta_hasDerivAt {δ t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => phiDelta δ s) (-(FepsD (phiDelta δ t) t) / hFun t) t := by
  have hnum : HasDerivAt (fun s : ℝ => δ - 2 * gFun s)
      (-(2 * (2 * rFun t))) t := by
    have hg := (gFun_hasDerivAt t).const_mul 2
    simpa using (hasDerivAt_const t δ).sub hg
  have hden := hFun_hasDerivAt t
  have hdiv := hnum.div hden (hFun_pos ht).ne'
  have hfun : (fun s => phiDelta δ s) =
      fun s => (δ - 2 * gFun s) / hFun s := rfl
  rw [hfun]
  convert hdiv using 1
  unfold phiDelta FepsD
  field_simp [(hFun_pos ht).ne']
  ring

lemma FepsD_phiDelta_eq {δ t : ℝ} (ht : 0 < t) :
    FepsD (phiDelta δ t) t =
      2 * Dfun t * (δ - deltaCrit t) / hFun t := by
  unfold phiDelta deltaCrit
  have hh : hFun t ≠ 0 := (hFun_pos ht).ne'
  have hD : Dfun t ≠ 0 := (Dfun_pos t).ne'
  simp only [Dfun, hFun, gFun, rFun, FepsD] at hh hD ⊢
  field_simp [hh, hD]
  ring

lemma phiDelta_hasDerivAt_formula {δ t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => phiDelta δ s)
      (-(2 * Dfun t * (δ - deltaCrit t)) / (hFun t) ^ 2) t := by
  have h := phiDelta_hasDerivAt (δ := δ) ht
  convert h using 1
  rw [FepsD_phiDelta_eq ht]
  field_simp [(hFun_pos ht).ne']

lemma phiDelta_deriv_formula {δ t : ℝ} (ht : 0 < t) :
    deriv (phiDelta δ) t =
      -(2 * Dfun t * (δ - deltaCrit t)) / (hFun t) ^ 2 :=
  (phiDelta_hasDerivAt_formula ht).deriv

lemma phiDelta_deriv_pos_of_lt {δ t : ℝ} (ht : 0 < t) (h : δ < deltaCrit t) :
    0 < deriv (phiDelta δ) t := by
  rw [phiDelta_deriv_formula ht]
  have hneg : -(2 * Dfun t * (δ - deltaCrit t)) > 0 := by
    have hum : 0 < 2 * Dfun t * (deltaCrit t - δ) := by
      have hD := Dfun_pos t
      have hdiff : 0 < deltaCrit t - δ := sub_pos.mpr h
      positivity
    linarith
  exact div_pos hneg (sq_pos_of_pos (hFun_pos ht))

lemma phiDelta_deriv_neg_of_gt {δ t : ℝ} (ht : 0 < t) (h : deltaCrit t < δ) :
    deriv (phiDelta δ) t < 0 := by
  rw [phiDelta_deriv_formula ht]
  have hneg : -(2 * Dfun t * (δ - deltaCrit t)) < 0 := by
    have hD := Dfun_pos t
    have hdiff : 0 < δ - deltaCrit t := sub_pos.mpr h
    have hpos : 0 < 2 * Dfun t * (δ - deltaCrit t) := by positivity
    linarith
  exact div_neg_of_neg_of_pos hneg (sq_pos_of_pos (hFun_pos ht))

lemma continuous_deltaCrit : Continuous deltaCrit := by
  have hnum : Continuous (fun t : ℝ => 2 * phi t) :=
    continuous_const.mul continuous_phi
  exact hnum.div continuous_Dfun (fun t => (Dfun_pos t).ne')

def tCrit (δ : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ deltaCrit t ≤ δ}

lemma tCrit_set_nonempty {δ : ℝ} (hδ : 0 < δ) :
    ({t : ℝ | 0 ≤ t ∧ deltaCrit t ≤ δ}).Nonempty := by
  have hlt : ∀ᶠ t in atTop, deltaCrit t < δ :=
    deltaCrit_tendsto_atTop_zero.eventually (Iio_mem_nhds hδ)
  rcases Filter.eventually_atTop.mp hlt with ⟨T, hT⟩
  refine ⟨max T 0, ?_, (hT (max T 0) (le_max_left _ _)).le⟩
  exact le_max_right _ _

lemma tCrit_set_bddBelow (δ : ℝ) :
    BddBelow {t : ℝ | 0 ≤ t ∧ deltaCrit t ≤ δ} := by
  refine ⟨0, ?_⟩
  intro t ht
  exact ht.1

lemma tCrit_set_closed (δ : ℝ) :
    IsClosed {t : ℝ | 0 ≤ t ∧ deltaCrit t ≤ δ} := by
  have hset : {t : ℝ | 0 ≤ t ∧ deltaCrit t ≤ δ} =
      Set.Ici 0 ∩ deltaCrit ⁻¹' Set.Iic δ := by
    ext t; simp [and_comm]
  rw [hset]
  exact isClosed_Ici.inter (IsClosed.preimage continuous_deltaCrit isClosed_Iic)

lemma tCrit_mem {δ : ℝ} (hδ : 0 < δ) :
    tCrit δ ∈ {t : ℝ | 0 ≤ t ∧ deltaCrit t ≤ δ} := by
  unfold tCrit
  exact IsClosed.csInf_mem (tCrit_set_closed δ) (tCrit_set_nonempty hδ)
    (tCrit_set_bddBelow δ)

lemma tCrit_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ tCrit δ :=
  (tCrit_mem hδ).1

lemma tCrit_le_deltaCrit {δ : ℝ} (hδ : 0 < δ) : deltaCrit (tCrit δ) ≤ δ :=
  (tCrit_mem hδ).2

lemma deltaCrit_tCrit_eq {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    deltaCrit (tCrit δ) = δ := by
  have hmem := tCrit_mem hδ0
  have hle : deltaCrit (tCrit δ) ≤ δ := hmem.2
  by_contra hne
  have hlt : deltaCrit (tCrit δ) < δ := lt_of_le_of_ne hle hne
  have hgap : 0 < δ - deltaCrit (tCrit δ) := sub_pos.mpr hlt
  have hcontAt : ContinuousAt (fun t => deltaCrit t) (tCrit δ) :=
    continuous_deltaCrit.continuousAt
  rcases (Metric.continuousAt_iff.mp hcontAt) (δ - deltaCrit (tCrit δ)) hgap with
    ⟨η, hηpos, hη⟩
  let r : ℝ := min (η / 2) (tCrit δ / 2)
  have hrpos : 0 < r := by
    have htpos : 0 < tCrit δ := by
      have h0le := hmem.1
      rcases lt_or_eq_of_le h0le with hpos | h0
      · exact hpos
      · rw [← h0, deltaCrit_zero] at hlt
        linarith
    exact lt_min (by linarith) (by linarith)
  let t' : ℝ := tCrit δ - r
  have ht'pos : 0 < t' := by
    have hrle : r ≤ tCrit δ / 2 := min_le_right _ _
    have htpos : 0 < tCrit δ := by
      rcases lt_or_eq_of_le hmem.1 with hpos | h0
      · exact hpos
      · rw [← h0, deltaCrit_zero] at hlt
        linarith
    dsimp [t']
    linarith
  have ht'lt : t' < tCrit δ := by dsimp [t']; linarith
  have hrleη : r ≤ η / 2 := min_le_left _ _
  have hdist : dist t' (tCrit δ) < η := by
    rw [Real.dist_eq]
    have habs : |t' - tCrit δ| = r := by
      rw [show t' - tCrit δ = -r by dsimp [t']; ring, abs_neg, abs_of_pos hrpos]
    rw [habs]
    linarith
  have hval := hη hdist
  have hup := (abs_lt.mp hval).2
  have hdelta_lt : deltaCrit t' < δ := by linarith
  have ht'mem : t' ∈ {t : ℝ | 0 ≤ t ∧ deltaCrit t ≤ δ} :=
    ⟨ht'pos.le, hdelta_lt.le⟩
  have hle' : tCrit δ ≤ t' := by
    unfold tCrit
    exact csInf_le (tCrit_set_bddBelow δ) ht'mem
  linarith

lemma tCrit_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 < tCrit δ := by
  rcases lt_or_eq_of_le (tCrit_nonneg hδ0) with hpos | h0
  · exact hpos
  · have heq := deltaCrit_tCrit_eq hδ0 hδ1
    rw [← h0, deltaCrit_zero] at heq
    linarith

def epsStar (δ : ℝ) : ℝ :=
  if δ < 1 then epsCrit (tCrit δ) else 1

lemma epsStar_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 < epsStar δ := by
  simp [epsStar, hδ1, epsCrit_pos]

lemma epsStar_lt_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : epsStar δ < 1 := by
  simp only [epsStar, if_pos hδ1]
  exact epsCrit_lt_one (tCrit_pos hδ0 hδ1)

lemma epsStar_eq_epsCrit {δ : ℝ} (hδ1 : δ < 1) : epsStar δ = epsCrit (tCrit δ) := by
  simp [epsStar, hδ1]

lemma Feps_epsStar_tCrit {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Feps (epsStar δ) (tCrit δ) = δ := by
  rw [epsStar_eq_epsCrit hδ1, Feps_epsCrit, deltaCrit_tCrit_eq hδ0 hδ1]

lemma FepsD_epsStar_tCrit {δ : ℝ} (hδ1 : δ < 1) :
    FepsD (epsStar δ) (tCrit δ) = 0 := by
  rw [epsStar_eq_epsCrit hδ1, FepsD_epsCrit]

lemma phiDelta_at_tCrit {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    phiDelta δ (tCrit δ) = epsStar δ := by
  unfold phiDelta
  have h := phiDelta_eq (t := tCrit δ) (tCrit_pos hδ0 hδ1)
    (deltaCrit_tCrit_eq hδ0 hδ1).symm
  simpa [epsStar_eq_epsCrit hδ1] using h

lemma one_sub_deltaCrit_eq {t : ℝ} (ht : 0 < t) :
    1 - deltaCrit t = (1 - 2 * Phi (-t)) * (1 - epsCrit t) := by
  unfold deltaCrit epsCrit
  field_simp [(Dfun_pos t).ne']
  simp only [Dfun]
  ring

lemma one_sub_delta_tCrit_eq {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ = (1 - 2 * Phi (-(tCrit δ))) * (1 - epsStar δ) := by
  have h := one_sub_deltaCrit_eq (tCrit_pos hδ0 hδ1)
  rw [deltaCrit_tCrit_eq hδ0 hδ1, ← epsStar_eq_epsCrit hδ1] at h
  exact h

lemma continuousOn_phiDelta (δ : ℝ) : ContinuousOn (phiDelta δ) (Set.Ioi 0) := by
  intro x hx
  exact (phiDelta_hasDerivAt (δ := δ) hx).continuousAt.continuousWithinAt

lemma hFun_tendsto_atTop : Tendsto hFun atTop atTop := by
  have hΦ : Tendsto (fun t : ℝ => Phi (-t)) atTop (𝓝 0) :=
    tendsto_Phi_atBot.comp tendsto_neg_atTop_atBot
  have hq : Tendsto (fun t : ℝ => 1 - 2 * Phi (-t)) atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)).sub (hΦ.const_mul 2)
    simpa using h
  have hev : ∀ᶠ t in atTop, (1 / 2 : ℝ) ≤ 1 - 2 * Phi (-t) :=
    hq.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hquad : Tendsto (fun t : ℝ => (t ^ 2 + 1) * (1 / 2 : ℝ)) atTop atTop := by
    have hsq : Tendsto (fun t : ℝ => t ^ 2 + 1) atTop atTop := by
      refine Filter.tendsto_atTop_mono' atTop ?_ (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
      filter_upwards with t
      nlinarith [sq_nonneg t]
    exact Filter.Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2) hsq
  have hmain : Tendsto (fun t : ℝ => (t ^ 2 + 1) * (1 - 2 * Phi (-t))) atTop atTop := by
    refine Filter.tendsto_atTop_mono' atTop ?_ hquad
    filter_upwards [hev, eventually_ge_atTop (0 : ℝ)] with t ht ht0
    have hpos : 0 ≤ t ^ 2 + 1 := by positivity
    exact mul_le_mul_of_nonneg_left ht hpos
  have hmono : Tendsto (fun t : ℝ => (1 + t ^ 2) * (1 - 2 * Phi (-t)) + 2 * t * phi t)
      atTop atTop := by
    refine Filter.tendsto_atTop_mono' atTop ?_ hmain
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hφ : 0 ≤ 2 * t * phi t := by
      have := phi_nonneg t
      positivity
    nlinarith
  have hfun : hFun = fun t => (1 + t ^ 2) * (1 - 2 * Phi (-t)) + 2 * t * phi t := by
    funext t
    exact gFun_eq_hFun t
  rw [hfun]
  exact hmono

lemma phiDelta_tendsto_atTop_zero (δ : ℝ) : Tendsto (phiDelta δ) atTop (𝓝 0) := by
  have hg : Tendsto (fun t : ℝ => 2 * gFun t) atTop (𝓝 0) := by
    simpa using gFun_tendsto_zero.const_mul 2
  have hnum : Tendsto (fun t : ℝ => δ - 2 * gFun t) atTop (𝓝 δ) := by
    simpa using tendsto_const_nhds (x := δ).sub hg
  exact hnum.div_atTop hFun_tendsto_atTop

lemma phiDelta_strictMonoOn_Ioo_tCrit {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    StrictMonoOn (phiDelta δ) (Set.Ioo 0 (tCrit δ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact (continuousOn_phiDelta δ).mono Set.Ioo_subset_Ioi_self
  · intro t ht
    rw [interior_Ioo] at ht
    have hdt : δ < deltaCrit t := by
      rw [← deltaCrit_tCrit_eq hδ0 hδ1]
      exact deltaCrit_strictAntiOn (le_of_lt ht.1) (tCrit_nonneg hδ0) ht.2
    exact phiDelta_deriv_pos_of_lt ht.1 hdt

lemma phiDelta_strictAntiOn_Ioi_tCrit {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    StrictAntiOn (phiDelta δ) (Set.Ioi (tCrit δ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact (continuousOn_phiDelta δ).mono (fun t ht => lt_of_le_of_lt (tCrit_nonneg hδ0) ht)
  · intro t ht
    rw [interior_Ioi] at ht
    have ht0 : 0 < t := lt_of_le_of_lt (tCrit_nonneg hδ0) ht
    have hdt : deltaCrit t < δ := by
      rw [← deltaCrit_tCrit_eq hδ0 hδ1]
      exact deltaCrit_strictAntiOn (tCrit_nonneg hδ0) (le_of_lt ht0) ht
    exact phiDelta_deriv_neg_of_gt ht0 hdt

lemma phiDelta_strictAntiOn_Ioi_zero_of_one_le {δ : ℝ} (hδ : 1 ≤ δ) :
    StrictAntiOn (phiDelta δ) (Set.Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact continuousOn_phiDelta δ
  · intro t ht
    rw [interior_Ioi] at ht
    have hdt : deltaCrit t < δ := lt_of_lt_of_le (deltaCrit_lt_one ht) hδ
    exact phiDelta_deriv_neg_of_gt ht hdt

lemma continuous_gFun : Continuous gFun :=
  continuous_iff_continuousAt.mpr fun t => (gFun_hasDerivAt t).continuousAt

lemma continuous_hFun : Continuous hFun :=
  continuous_iff_continuousAt.mpr fun t => (hFun_hasDerivAt t).continuousAt

lemma phiDelta_one_eq {t : ℝ} (ht : 0 < t) :
    phiDelta 1 t = 1 - t ^ 2 / hFun t := by
  unfold phiDelta
  have hh : hFun t ≠ 0 := (hFun_pos ht).ne'
  have hident : hFun t = 1 + t ^ 2 - 2 * gFun t := rfl
  rw [hident]
  field_simp [show 1 + t ^ 2 - 2 * gFun t ≠ 0 by simpa [hident] using hh]
  ring

lemma t_sq_div_hFun_tendsto_zero_nhdsGT :
    Tendsto (fun t : ℝ => t ^ 2 / hFun t) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  let C : ℝ := 2 * phi 1
  have hCpos : 0 < C := by
    dsimp [C]
    exact mul_pos (by norm_num) (phi_pos 1)
  have hid : Tendsto (fun t : ℝ => t) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    (continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hbound : Tendsto (fun t : ℝ => t / C) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_comm] using hid.mul_const C⁻¹
  refine squeeze_zero' ?_ ?_ hbound
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have htpos : 0 < t := ht
    exact div_nonneg (sq_nonneg t) (hFun_pos htpos).le
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t ht ht1
    have htpos : 0 < t := ht
    have htle1 : t < 1 := ht1
    have hphi : phi 1 ≤ phi t := by
      rcases eq_or_lt_of_le htle1.le with heq | hlt
      · rw [heq]
      · have habs : |t| < |(1 : ℝ)| := by
          rw [abs_of_pos htpos, abs_one]
          exact hlt
        exact (phi_lt_phi_of_abs_lt habs).le
    have hh : 2 * t * phi 1 ≤ hFun t := by
      have hhEq : hFun t = (1 + t ^ 2) * (1 - 2 * Phi (-t)) + 2 * t * phi t :=
        gFun_eq_hFun t
      have hq : 0 ≤ 1 - 2 * Phi (-t) := by
        have hP : Phi (-t) ≤ 1 / 2 := by
          rw [← Phi_zero]
          exact Phi_mono (by linarith)
        linarith
      have hterm1 : 0 ≤ (1 + t ^ 2) * (1 - 2 * Phi (-t)) := by positivity
      have hterm2 : 2 * t * phi 1 ≤ 2 * t * phi t := by
        exact mul_le_mul_of_nonneg_left hphi (by positivity)
      linarith
    have hhpos : 0 < hFun t := hFun_pos htpos
    have hCeq : C * t = 2 * t * phi 1 := by dsimp [C]; ring
    rw [div_le_iff₀ hhpos]
    have : t ^ 2 ≤ (t / C) * hFun t := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hCpos).mpr
      nlinarith [show C * t * (2 * t * phi 1) = (C * t) ^ 2 by rw [hCeq]; ring,
        show 0 ≤ C * t by positivity]
    refine this

lemma exists_phiDelta_lt_zero_near_zero {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ t0, 0 < t0 ∧ phiDelta δ t0 < 0 := by
  have hcont : ContinuousAt gFun 0 := continuous_gFun.continuousAt
  have hgt : δ / 2 < gFun 0 := by
    rw [gFun_zero]
    linarith
  have hev : ∀ᶠ t in nhds (0 : ℝ), δ / 2 < gFun t :=
    hcont.eventually (Ioi_mem_nhds hgt)
  rcases Metric.eventually_nhds_iff.mp hev with ⟨η, hηpos, hη⟩
  let tCritVal := tCrit δ
  have htcrit : 0 < tCritVal := tCrit_pos hδ0 hδ1
  let r : ℝ := min (η / 2) (tCritVal / 2)
  have hrpos : 0 < r := lt_min (by linarith) (by linarith)
  refine ⟨r, hrpos, ?_⟩
  have hdist : dist r (0 : ℝ) < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hrpos]
    have : r ≤ η / 2 := min_le_left _ _
    linarith
  have hgr : δ / 2 < gFun r := hη hdist
  have hnum : δ - 2 * gFun r < 0 := by linarith
  have hh : 0 < hFun r := hFun_pos hrpos
  unfold phiDelta
  exact div_neg_of_neg_of_pos hnum hh

lemma exists_phiDelta_gt_near_zero_of_one_le {δ ε : ℝ} (hδ : 1 ≤ δ)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ t0, 0 < t0 ∧ ε < phiDelta δ t0 := by
  rcases eq_or_lt_of_le hδ with hδeq | hδlt
  · subst δ
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ^ 2 / hFun t < 1 - ε :=
      t_sq_div_hFun_tendsto_zero_nhdsGT.eventually (Iio_mem_nhds (by linarith))
    rw [eventually_nhdsWithin_iff] at hev
    rcases Metric.eventually_nhds_iff.mp hev with ⟨η, hηpos, hη⟩
    let t0 : ℝ := η / 2
    have ht0 : 0 < t0 := by dsimp [t0]; linarith
    have hdist : dist t0 (0 : ℝ) < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
      dsimp [t0]
      linarith
    have hbound : t0 ^ 2 / hFun t0 < 1 - ε := hη hdist ht0
    refine ⟨t0, ht0, ?_⟩
    rw [phiDelta_one_eq ht0]
    linarith
  · have hδmin : 1 < δ := hδlt
    let B : ℝ := (δ - 1) / ε
    have hBpos : 0 < B := div_pos (by linarith) hε0
    have hcont : ContinuousAt hFun 0 := continuous_hFun.continuousAt
    have hh0 : hFun 0 = 0 := hFun_zero
    have hev : ∀ᶠ t in nhds (0 : ℝ), hFun t < B :=
      hcont.eventually (Iio_mem_nhds (by simpa [hh0] using hBpos))
    rcases Metric.eventually_nhds_iff.mp hev with ⟨η, hηpos, hη⟩
    let t0 : ℝ := η / 2
    have ht0 : 0 < t0 := by dsimp [t0]; linarith
    have hdist : dist t0 (0 : ℝ) < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
      dsimp [t0]
      linarith
    have hsmall : hFun t0 < B := hη hdist
    have hhpos : 0 < hFun t0 := hFun_pos ht0
    have hg_lt : gFun t0 < 1 / 2 := by
      rw [← gFun_zero]
      exact gFun_strictAnti ht0
    have hnum_lt : δ - 1 < δ - 2 * gFun t0 := by linarith
    have hnumpos : 0 < δ - 2 * gFun t0 := by linarith
    refine ⟨t0, ht0, ?_⟩
    unfold phiDelta
    have hquot : ε < (δ - 1) / hFun t0 := by
      rw [lt_div_iff₀ hhpos]
      have : hFun t0 * ε < δ - 1 := by
        have := (lt_div_iff₀ hε0).mp hsmall
        linarith
      linarith
    exact lt_trans hquot (div_lt_div_of_pos_right hnum_lt hhpos)

lemma exists_unique_phiDelta_gt_tCrit {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε0 : 0 < ε) (hεlt : ε < epsStar δ) :
    ∃! t, tCrit δ < t ∧ phiDelta δ t = ε := by
  have hcrit : phiDelta δ (tCrit δ) = epsStar δ := phiDelta_at_tCrit hδ0 hδ1
  have hTev : ∀ᶠ t in atTop, phiDelta δ t < ε :=
    (phiDelta_tendsto_atTop_zero δ).eventually (Iio_mem_nhds hε0)
  rcases Filter.eventually_atTop.mp hTev with ⟨T0, hT0⟩
  let T : ℝ := max (tCrit δ + 1) T0
  have hTgt : tCrit δ < T := by
    have := le_max_left (tCrit δ + 1) T0
    dsimp [T]
    linarith
  have hTlt : phiDelta δ T < ε := hT0 T (le_max_right _ _)
  have htcritpos : 0 < tCrit δ := tCrit_pos hδ0 hδ1
  have hcont : ContinuousOn (phiDelta δ) (Set.Icc (tCrit δ) T) :=
    (continuousOn_phiDelta δ).mono (fun t ht => lt_of_lt_of_le htcritpos ht.1)
  have hmem : ε ∈ Set.Icc (phiDelta δ T) (phiDelta δ (tCrit δ)) := by
    constructor
    · exact hTlt.le
    · rw [hcrit]
      exact hεlt.le
  have hIVT := intermediate_value_Icc' hTgt.le hcont hmem
  rcases hIVT with ⟨t, htIcc, htEq⟩
  have htgt : tCrit δ < t := by
    rcases lt_or_eq_of_le htIcc.1 with hlt | heq
    · exact hlt
    · exfalso
      rw [← heq, hcrit] at htEq
      linarith
  have hex : ∃ t, tCrit δ < t ∧ phiDelta δ t = ε := ⟨t, htgt, htEq⟩
  refine existsUnique_of_exists_of_unique hex ?_
  intro t1 t2 h1 h2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti := phiDelta_strictAntiOn_Ioi_tCrit hδ0 hδ1 h1.1 h2.1 hlt
    rw [h1.2, h2.2] at hanti
    exact lt_irrefl ε hanti
  · have hanti := phiDelta_strictAntiOn_Ioi_tCrit hδ0 hδ1 h2.1 h1.1 hgt
    rw [h1.2, h2.2] at hanti
    exact lt_irrefl ε hanti

lemma exists_unique_phiDelta_pos_of_one_le {δ ε : ℝ} (hδ : 1 ≤ δ)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃! t, 0 < t ∧ phiDelta δ t = ε := by
  rcases exists_phiDelta_gt_near_zero_of_one_le hδ hε0 hε1 with ⟨t0, ht0pos, ht0gt⟩
  have hTev : ∀ᶠ t in atTop, phiDelta δ t < ε :=
    (phiDelta_tendsto_atTop_zero δ).eventually (Iio_mem_nhds hε0)
  rcases Filter.eventually_atTop.mp hTev with ⟨T0, hT0⟩
  let T : ℝ := max (t0 + 1) T0
  have hTgt : t0 < T := by
    have := le_max_left (t0 + 1) T0
    dsimp [T]
    linarith
  have hTlt : phiDelta δ T < ε := hT0 T (le_max_right _ _)
  have hcont : ContinuousOn (phiDelta δ) (Set.Icc t0 T) :=
    (continuousOn_phiDelta δ).mono (fun t ht => lt_of_lt_of_le ht0pos ht.1)
  have hmem : ε ∈ Set.Icc (phiDelta δ T) (phiDelta δ t0) :=
    ⟨hTlt.le, ht0gt.le⟩
  have hIVT := intermediate_value_Icc' hTgt.le hcont hmem
  rcases hIVT with ⟨t, htIcc, htEq⟩
  have htpos : 0 < t := lt_of_lt_of_le ht0pos htIcc.1
  have hex : ∃ t, 0 < t ∧ phiDelta δ t = ε := ⟨t, htpos, htEq⟩
  refine existsUnique_of_exists_of_unique hex ?_
  intro t1 t2 h1 h2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti := phiDelta_strictAntiOn_Ioi_zero_of_one_le hδ h1.1 h2.1 hlt
    rw [h1.2, h2.2] at hanti
    exact lt_irrefl ε hanti
  · have hanti := phiDelta_strictAntiOn_Ioi_zero_of_one_le hδ h2.1 h1.1 hgt
    rw [h1.2, h2.2] at hanti
    exact lt_irrefl ε hanti

def tRoot (δ ε : ℝ) : ℝ :=
  if hδ : 0 < δ then
    if hδ1 : δ < 1 then
      if hε : 0 < ε ∧ ε < epsStar δ then
        Classical.choose (exists_unique_phiDelta_gt_tCrit hδ hδ1 hε.1 hε.2)
      else tCrit δ
    else
      if hε : 0 < ε ∧ ε < 1 then
        Classical.choose (exists_unique_phiDelta_pos_of_one_le (le_of_not_gt hδ1) hε.1 hε.2)
      else 0
  else 0

lemma tRoot_phiDelta_of_lt_one {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε0 : 0 < ε) (hεlt : ε < epsStar δ) :
    phiDelta δ (tRoot δ ε) = ε := by
  unfold tRoot
  rw [dif_pos hδ0, dif_pos hδ1, dif_pos ⟨hε0, hεlt⟩]
  exact (Classical.choose_spec (exists_unique_phiDelta_gt_tCrit hδ0 hδ1 hε0 hεlt)).1.2

lemma tRoot_gt_tCrit_of_lt_one {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε0 : 0 < ε) (hεlt : ε < epsStar δ) :
    tCrit δ < tRoot δ ε := by
  unfold tRoot
  rw [dif_pos hδ0, dif_pos hδ1, dif_pos ⟨hε0, hεlt⟩]
  exact (Classical.choose_spec (exists_unique_phiDelta_gt_tCrit hδ0 hδ1 hε0 hεlt)).1.1

lemma tRoot_phiDelta_of_one_le {δ ε : ℝ} (hδ0 : 0 < δ) (hδ : 1 ≤ δ)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    phiDelta δ (tRoot δ ε) = ε := by
  unfold tRoot
  have hnlt : ¬ δ < 1 := not_lt.mpr hδ
  rw [dif_pos hδ0, dif_neg hnlt, dif_pos ⟨hε0, hε1⟩]
  exact (Classical.choose_spec (exists_unique_phiDelta_pos_of_one_le hδ hε0 hε1)).1.2

lemma tRoot_pos_of_one_le {δ ε : ℝ} (hδ0 : 0 < δ) (hδ : 1 ≤ δ)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < tRoot δ ε := by
  unfold tRoot
  have hnlt : ¬ δ < 1 := not_lt.mpr hδ
  rw [dif_pos hδ0, dif_neg hnlt, dif_pos ⟨hε0, hε1⟩]
  exact (Classical.choose_spec (exists_unique_phiDelta_pos_of_one_le hδ hε0 hε1)).1.1

lemma phiDelta_eq_iff_Feps_eq {δ ε t : ℝ} (ht : 0 < t) :
    phiDelta δ t = ε ↔ Feps ε t = δ := by
  have hh : hFun t ≠ 0 := (hFun_pos ht).ne'
  constructor
  · intro h
    rw [Feps_eq_two_g_add]
    have := congrArg (fun z => z * hFun t) h
    unfold phiDelta at this
    field_simp [hh] at this
    linarith
  · intro h
    rw [Feps_eq_two_g_add] at h
    unfold phiDelta
    rw [div_eq_iff hh]
    linarith

lemma epsStar_pos_of_pos {δ : ℝ} (hδ0 : 0 < δ) : 0 < epsStar δ := by
  by_cases hδ1 : δ < 1
  · exact epsStar_pos hδ0 hδ1
  · simp [epsStar, hδ1]

lemma continuousAt_tRoot_lt_one {δ ε0 : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε0 : 0 < ε0) (hεlt : ε0 < epsStar δ) :
    ContinuousAt (fun ε => tRoot δ ε) ε0 := by
  rw [Metric.continuousAt_iff]
  intro η hη
  let t0 := tRoot δ ε0
  have ht0gt : tCrit δ < t0 := tRoot_gt_tCrit_of_lt_one hδ0 hδ1 hε0 hεlt
  have hgap : 0 < t0 - tCrit δ := sub_pos.mpr ht0gt
  let r : ℝ := min (η / 2) ((t0 - tCrit δ) / 2)
  have hrpos : 0 < r := lt_min (by linarith) (by linarith)
  let tlo : ℝ := t0 - r
  let thi : ℝ := t0 + r
  have htlo_gt : tCrit δ < tlo := by
    have hrle : r ≤ (t0 - tCrit δ) / 2 := min_le_right _ _
    dsimp [tlo]
    linarith
  have htlo_lt : tlo < t0 := by dsimp [tlo]; linarith
  have ht0_lt_thi : t0 < thi := by dsimp [thi]; linarith
  have hthi_gt : tCrit δ < thi := lt_trans ht0gt ht0_lt_thi
  have ht0eq : phiDelta δ t0 = ε0 :=
    tRoot_phiDelta_of_lt_one hδ0 hδ1 hε0 hεlt
  have hvhi : ε0 < phiDelta δ tlo := by
    rw [← ht0eq]
    exact phiDelta_strictAntiOn_Ioi_tCrit hδ0 hδ1 htlo_gt ht0gt htlo_lt
  have hvlo : phiDelta δ thi < ε0 := by
    rw [← ht0eq]
    exact phiDelta_strictAntiOn_Ioi_tCrit hδ0 hδ1 ht0gt hthi_gt ht0_lt_thi
  let δval : ℝ := min (min (ε0 - phiDelta δ thi) (phiDelta δ tlo - ε0))
    (min ε0 (epsStar δ - ε0))
  have hδvalpos : 0 < δval := by
    apply lt_min
    · exact lt_min (by linarith) (by linarith)
    · exact lt_min hε0 (by linarith)
  refine ⟨δval, hδvalpos, ?_⟩
  intro y hy
  have hyabs : |y - ε0| < δval := by simpa [Real.dist_eq] using hy
  have hδle1 : δval ≤ min (ε0 - phiDelta δ thi) (phiDelta δ tlo - ε0) := min_le_left _ _
  have hδle2 : δval ≤ min ε0 (epsStar δ - ε0) := min_le_right _ _
  have hypos : 0 < y := by
    have hle : δval ≤ ε0 := le_trans hδle2 (min_le_left _ _)
    linarith [(abs_lt.mp hyabs).1]
  have hylt : y < epsStar δ := by
    have hle : δval ≤ epsStar δ - ε0 := le_trans hδle2 (min_le_right _ _)
    linarith [(abs_lt.mp hyabs).2]
  have hylow : phiDelta δ thi < y := by
    have hle : δval ≤ ε0 - phiDelta δ thi := le_trans hδle1 (min_le_left _ _)
    linarith [(abs_lt.mp hyabs).1]
  have hyhigh : y < phiDelta δ tlo := by
    have hle : δval ≤ phiDelta δ tlo - ε0 := le_trans hδle1 (min_le_right _ _)
    linarith [(abs_lt.mp hyabs).2]
  have htygt : tCrit δ < tRoot δ y := tRoot_gt_tCrit_of_lt_one hδ0 hδ1 hypos hylt
  have htyeq : phiDelta δ (tRoot δ y) = y :=
    tRoot_phiDelta_of_lt_one hδ0 hδ1 hypos hylt
  have htlo_lt_ty : tlo < tRoot δ y := by
    by_contra hnot
    push_neg at hnot
    rcases lt_or_eq_of_le hnot with hlt | heq
    · have hanti := phiDelta_strictAntiOn_Ioi_tCrit hδ0 hδ1 htygt htlo_gt hlt
      rw [htyeq] at hanti
      linarith
    · rw [← heq, htyeq] at hyhigh
      exact (lt_irrefl y hyhigh).elim
  have hty_lt_thi : tRoot δ y < thi := by
    by_contra hnot
    push_neg at hnot
    rcases lt_or_eq_of_le hnot with hlt | heq
    · have hanti := phiDelta_strictAntiOn_Ioi_tCrit hδ0 hδ1 hthi_gt htygt hlt
      rw [htyeq] at hanti
      linarith
    · rw [heq, htyeq] at hylow
      linarith
  have hdist : dist (tRoot δ y) (tRoot δ ε0) < η := by
    rw [Real.dist_eq]
    have hrle : r ≤ η / 2 := min_le_left _ _
    have h1 : -η < tRoot δ y - t0 := by
      have : tlo < tRoot δ y := htlo_lt_ty
      dsimp [tlo] at this
      linarith
    have h2 : tRoot δ y - t0 < η := by
      have : tRoot δ y < thi := hty_lt_thi
      dsimp [thi] at this
      linarith
    exact abs_lt.mpr ⟨h1, h2⟩
  exact hdist

end
end LassoFDR
