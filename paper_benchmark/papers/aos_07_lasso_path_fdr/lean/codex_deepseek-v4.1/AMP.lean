import Asymptotics
import ProbabilityTools

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal

namespace LassoFDR
noncomputable section

/-! ### The AMP threshold `alpha0` and scalar functionals -/

lemma gFun_tendsto_atBot_atTop : Tendsto gFun atBot atTop := by
  have hneg : Tendsto (fun t : ℝ => -t) atBot atTop := tendsto_neg_atBot_atTop
  have hsq : Tendsto (fun t : ℝ => (-t) ^ 2) atBot atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hneg
  have hpoly : Tendsto (fun t : ℝ => (1 + (-t) ^ 2) / 2) atBot atTop := by
    have h1 : Tendsto (fun t : ℝ => 1 + (-t) ^ 2) atBot atTop :=
      tendsto_const_nhds.add_atTop hsq
    simpa [div_eq_mul_inv, mul_comm] using
      (Filter.Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2) h1)
  refine tendsto_atTop_mono' atBot ?_ hpoly
  filter_upwards [eventually_le_atBot 0] with t ht
  have hPhi : (1 / 2 : ℝ) ≤ Phi (-t) := by
    rw [← Phi_zero]
    exact Phi_mono (by linarith)
  have hterm : 0 ≤ (-t) * phi t := mul_nonneg (by linarith) (phi_nonneg t)
  have hg : gFun t = (1 + (-t) ^ 2) * Phi (-t) + (-t) * phi t := by
    unfold gFun
    ring
  rw [hg]
  nlinarith [sq_nonneg (-t), hPhi, hterm]

lemma gFun_continuous : Continuous gFun :=
  continuous_iff_continuousAt.mpr fun t => (gFun_hasDerivAt t).continuousAt

lemma existsUnique_gFun_eq {δ : ℝ} (hδ : 0 < δ) :
    ∃! t : ℝ, gFun t = δ / 2 := by
  have hhi : ∃ T : ℝ, δ / 2 < gFun T := by
    have hev : ∀ᶠ T in atBot, δ / 2 < gFun T :=
      gFun_tendsto_atBot_atTop.eventually (Ioi_mem_atTop (δ / 2))
    exact hev.exists
  have hlo : ∃ T : ℝ, gFun T < δ / 2 := by
    have hev : ∀ᶠ T in atTop, gFun T < δ / 2 :=
      gFun_tendsto_zero.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 2))
    exact hev.exists
  obtain ⟨T, hT⟩ := hhi
  obtain ⟨U, hU⟩ := hlo
  have hTU : T < U := by
    by_contra hnot
    have hUT : U ≤ T := le_of_not_gt hnot
    by_cases heq : U = T
    · subst U
      linarith
    · have hlt : U < T := lt_of_le_of_ne hUT heq
      have hle : gFun T < gFun U := gFun_strictAnti hlt
      linarith
  have hmem : δ / 2 ∈ Set.Icc (gFun U) (gFun T) := ⟨hU.le, hT.le⟩
  obtain ⟨t, htmem, hteq⟩ :=
    (intermediate_value_Icc' hTU.le gFun_continuous.continuousOn) hmem
  have hex : ∃ t, gFun t = δ / 2 := ⟨t, hteq⟩
  refine ⟨Classical.choose hex, Classical.choose_spec hex, fun y hy => ?_⟩
  exact gFun_strictAnti.injective (by simpa [Classical.choose_spec hex] using hy)

/-- The unique real root of `(1+t^2) Φ(-t) - t φ(t) = δ/2`. -/
def alpha0 (δ : ℝ) : ℝ :=
  if hδ : 0 < δ then Classical.choose (existsUnique_gFun_eq hδ) else 0

lemma alpha0_spec {δ : ℝ} (hδ : 0 < δ) : gFun (alpha0 δ) = δ / 2 := by
  unfold alpha0
  rw [dif_pos hδ]
  exact (Classical.choose_spec (existsUnique_gFun_eq hδ)).1

lemma alpha0_eq {δ t : ℝ} (hδ : 0 < δ) (ht : gFun t = δ / 2) : alpha0 δ = t := by
  have h1 := alpha0_spec hδ
  exact gFun_strictAnti.injective (h1.trans ht.symm)

lemma gFun_lt_half_of_pos {t : ℝ} (ht : 0 < t) : gFun t < 1 / 2 := by
  have h := gFun_strictAnti ht
  rwa [gFun_zero] at h

lemma alpha0_pos_of_lt_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 < alpha0 δ := by
  have h : gFun (alpha0 δ) < gFun 0 := by
    rw [alpha0_spec hδ0, gFun_zero]
    linarith
  exact (gFun_strictAnti.lt_iff_gt).mp h

lemma alpha0_zero_of_eq_one {δ : ℝ} (hδ : δ = 1) : alpha0 δ = 0 := by
  subst hδ
  exact alpha0_eq (by norm_num) gFun_zero

lemma alpha0_le_zero_of_one_le {δ : ℝ} (hδ0 : 0 < δ) (hδ : 1 ≤ δ) : alpha0 δ ≤ 0 := by
  by_contra hnot
  have hgt : 0 < alpha0 δ := lt_of_not_ge hnot
  have h : gFun (alpha0 δ) < gFun 0 := gFun_strictAnti hgt
  rw [gFun_zero, alpha0_spec hδ0] at h
  linarith

lemma alpha0_neg_of_one_lt {δ : ℝ} (hδ0 : 0 < δ) (hδ : 1 < δ) : alpha0 δ < 0 := by
  have h : gFun 0 < gFun (alpha0 δ) := by
    rw [gFun_zero, alpha0_spec hδ0]
    linarith
  exact (gFun_strictAnti.lt_iff_gt).mp h

/-! ### Scaled AMP functionals for a prior law -/

def priorXFn (ν : Measure ℝ) (α τ : ℝ) : ℝ :=
  ∫ x, xFn α (x / τ) ∂ν

def priorYFn (ν : Measure ℝ) (α τ : ℝ) : ℝ :=
  τ ^ 2 * ∫ x, yFn α (x / τ) ∂ν

lemma measurable_xFn (α : ℝ) : Measurable (fun t : ℝ => xFn α t) := by
  unfold xFn
  exact ((continuous_Phi.comp (continuous_id.sub continuous_const)).measurable).add
    ((continuous_Phi.comp (continuous_const.neg.sub continuous_id)).measurable)

lemma continuous_xFn_alpha (t : ℝ) : Continuous (fun α : ℝ => xFn α t) := by
  unfold xFn
  exact (continuous_Phi.comp (continuous_const.sub continuous_id)).add
    (continuous_Phi.comp (continuous_id.neg.sub continuous_const))

lemma continuous_xFn_both : Continuous (fun p : ℝ × ℝ => xFn p.1 p.2) := by
  unfold xFn
  have h1 : Continuous (fun p : ℝ × ℝ => Phi (p.2 - p.1)) :=
    continuous_Phi.comp (continuous_snd.sub continuous_fst)
  have h2 : Continuous (fun p : ℝ × ℝ => Phi (-p.1 - p.2)) :=
    continuous_Phi.comp ((continuous_fst.neg).sub continuous_snd)
  exact h1.add h2

lemma xFn_nonneg_le_one (α t : ℝ) (hα : 0 < α) : 0 ≤ xFn α t ∧ xFn α t ≤ 1 := by
  by_cases ht : 0 ≤ t
  · exact ⟨(xFn_pos_range hα ht).1.le, (xFn_pos_range hα ht).2.le⟩
  · have hneg : 0 ≤ -t := by linarith
    have h := xFn_pos_range hα hneg
    rw [xFn_neg] at h
    exact ⟨h.1.le, h.2.le⟩

lemma measurable_priorXFn_integrand (α τ : ℝ) :
    Measurable (fun x : ℝ => xFn α (x / τ)) :=
  (measurable_xFn α).comp (measurable_id.div_const τ)

lemma integrable_priorXFn {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {α τ : ℝ} (hα : 0 < α) : Integrable (fun x : ℝ => xFn α (x / τ)) ν := by
  refine Integrable.of_bound (measurable_priorXFn_integrand α τ).aestronglyMeasurable 1 ?_
  filter_upwards with x
  have h := xFn_nonneg_le_one α (x / τ) hα
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

lemma priorXFn_mem_nonneg {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun x : ℝ => x ^ 2) ν) {α τ : ℝ} (hα : 0 < α) :
    0 ≤ priorXFn ν α τ ∧ priorXFn ν α τ ≤ 1 := by
  unfold priorXFn
  constructor
  · exact integral_nonneg fun x => (xFn_nonneg_le_one α (x / τ) hα).1
  · have hle : (fun x : ℝ => xFn α (x / τ)) ≤ᵐ[ν] fun _ => (1 : ℝ) := by
      filter_upwards with x
      exact (xFn_nonneg_le_one α (x / τ) hα).2
    have hint := integrable_priorXFn (ν := ν) (τ := τ) hα
    calc
      (∫ x, xFn α (x / τ) ∂ν) ≤ ∫ _x : ℝ, (1 : ℝ) ∂ν :=
        integral_mono_ae hint (integrable_const 1) hle
      _ = 1 := by simp

lemma yFn_nonneg {α t : ℝ} (_hα : 0 ≤ α) : 0 ≤ yFn α t := by
  unfold yFn
  exact integral_nonneg fun w => mul_nonneg (sq_nonneg _) (phi_nonneg w)

lemma yFn_le_four_sq_add_two {α t : ℝ} (hα : 0 ≤ α) :
    yFn α t ≤ 4 * t ^ 2 + 2 := by
  unfold yFn
  have hbound : ∀ w : ℝ,
      (eta α (t + w) - t) ^ 2 * phi w ≤ (4 * t ^ 2 + 4 * t * w + 2 * w ^ 2) * phi w := by
    intro w
    have heta := eta_sq_le_sq (α := α) (x := t + w) hα
    have hsq : (eta α (t + w) - t) ^ 2 ≤ 4 * t ^ 2 + 4 * t * w + 2 * w ^ 2 := by
      have h1 : (eta α (t + w) - t) ^ 2 ≤ 2 * (eta α (t + w)) ^ 2 + 2 * t ^ 2 := by
        nlinarith [sq_nonneg (eta α (t + w) + t)]
      have h2 : 2 * (eta α (t + w)) ^ 2 + 2 * t ^ 2 ≤ 2 * (t + w) ^ 2 + 2 * t ^ 2 := by linarith
      nlinarith
    exact mul_le_mul_of_nonneg_right hsq (phi_nonneg w)
  have hf : Integrable (fun w : ℝ => (eta α (t + w) - t) ^ 2 * phi w) volume := by
    have h := integrable_yFn_integrand (α := α) (t := t) hα
    exact h
  let f1 : ℝ → ℝ := fun w => (4 * t ^ 2) * phi w
  let f2 : ℝ → ℝ := fun w => (4 * t) * (w * phi w)
  let f3 : ℝ → ℝ := fun w => 2 * (w ^ 2 * phi w)
  have hsum_eq : (fun w : ℝ => (4 * t ^ 2 + 4 * t * w + 2 * w ^ 2) * phi w) =
      f1 + f2 + f3 := by
    ext w
    simp only [Pi.add_apply, f1, f2, f3]
    ring
  have h1 : Integrable f1 volume := integrable_phi.const_mul (4 * t ^ 2)
  have h2 : Integrable f2 volume := integrable_x_mul_phi.const_mul (4 * t)
  have h3 : Integrable f3 volume := integrable_x2_mul_phi.const_mul 2
  have hg : Integrable (fun w : ℝ => (4 * t ^ 2 + 4 * t * w + 2 * w ^ 2) * phi w) volume := by
    rw [hsum_eq]
    exact (h1.add h2).add h3
  have hle := integral_mono_ae hf hg (Eventually.of_forall hbound)
  have heval : (∫ w : ℝ, (4 * t ^ 2 + 4 * t * w + 2 * w ^ 2) * phi w) = 4 * t ^ 2 + 2 := by
    have e1 : (∫ w : ℝ, f1 w) = (4 * t ^ 2) * ∫ w : ℝ, phi w := by
      change (∫ w : ℝ, (4 * t ^ 2) * phi w) = _
      exact integral_const_mul (4 * t ^ 2) phi
    have e2 : (∫ w : ℝ, f2 w) = (4 * t) * ∫ w : ℝ, w * phi w := by
      change (∫ w : ℝ, (4 * t) * (w * phi w)) = _
      exact integral_const_mul (4 * t) (fun w : ℝ => w * phi w)
    have e3 : (∫ w : ℝ, f3 w) = 2 * ∫ w : ℝ, w ^ 2 * phi w := by
      change (∫ w : ℝ, (2 : ℝ) * (w ^ 2 * phi w)) = _
      exact integral_const_mul (2 : ℝ) (fun w : ℝ => w ^ 2 * phi w)
    have h12 : (∫ w : ℝ, (f1 + f2) w) =
        (4 * t ^ 2) * (∫ w : ℝ, phi w) + (4 * t) * (∫ w : ℝ, w * phi w) := by
      rw [integral_add' h1 h2, e1, e2]
    calc
      (∫ w : ℝ, (4 * t ^ 2 + 4 * t * w + 2 * w ^ 2) * phi w)
          = ∫ w : ℝ, (f1 + f2 + f3) w := by rw [hsum_eq]
      _ = (∫ w : ℝ, (f1 + f2) w) + ∫ w : ℝ, f3 w := integral_add' (h1.add h2) h3
      _ = ((4 * t ^ 2) * (∫ w : ℝ, phi w) + (4 * t) * (∫ w : ℝ, w * phi w)) +
            (2 * (∫ w : ℝ, w ^ 2 * phi w)) := by rw [h12, e3]
      _ = ((4 * t ^ 2) * 1 + (4 * t) * 0) + 2 * 1 := by
            rw [integral_phi, integral_x_mul_phi, integral_x2_mul_phi]
      _ = 4 * t ^ 2 + 2 := by ring
  linarith

lemma measurable_eta_both : Measurable (fun p : ℝ × ℝ => eta p.1 p.2) := by
  unfold eta
  refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst.neg) ?_ ?_
  · exact measurable_snd.add measurable_fst
  · refine Measurable.ite (measurableSet_lt measurable_fst measurable_snd) ?_ measurable_const
    exact measurable_snd.sub measurable_fst

lemma measurable_yFn_alpha (t : ℝ) : Measurable (fun α : ℝ => yFn α t) := by
  unfold yFn
  have hmeas : Measurable
      (fun p : ℝ × ℝ => (eta p.1 (t + p.2) - t) ^ 2 * phi p.2) := by
    have h1 : Measurable (fun p : ℝ × ℝ => eta p.1 (t + p.2)) :=
      measurable_eta_both.comp (measurable_fst.prodMk (measurable_const.add measurable_snd))
    exact ((h1.sub measurable_const).pow_const 2).mul (continuous_phi.measurable.comp measurable_snd)
  have hjoint : StronglyMeasurable
      (Function.uncurry (fun α w : ℝ => (eta α (t + w) - t) ^ 2 * phi w)) := by
    simpa [Function.uncurry] using hmeas.stronglyMeasurable
  exact hjoint.integral_prod_right.measurable

set_option maxHeartbeats 800000 in
lemma measurable_yFn_both : Measurable (fun p : ℝ × ℝ => yFn p.1 p.2) := by
  unfold yFn
  let Q := (ℝ × ℝ) × ℝ
  have hetaQ : Measurable (fun q : Q => eta q.1.1 (q.1.2 + q.2)) := by
    have harg : Measurable (fun q : Q => (q.1.1, q.1.2 + q.2)) :=
      (measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).add measurable_snd)
    exact measurable_eta_both.comp harg
  have hmeas : Measurable
      (fun q : Q => (eta q.1.1 (q.1.2 + q.2) - q.1.2) ^ 2 * phi q.2) := by
    have hsub : Measurable (fun q : Q => eta q.1.1 (q.1.2 + q.2) - q.1.2) :=
      hetaQ.sub (measurable_snd.comp measurable_fst)
    exact (hsub.pow_const 2).mul (continuous_phi.measurable.comp measurable_snd)
  have hjoint : StronglyMeasurable
      (Function.uncurry (fun p : ℝ × ℝ => fun w : ℝ =>
        (eta p.1 (p.2 + w) - p.2) ^ 2 * phi w)) := by
    change StronglyMeasurable (fun q : Q =>
      (eta q.1.1 (q.1.2 + q.2) - q.1.2) ^ 2 * phi q.2)
    exact hmeas.stronglyMeasurable
  change Measurable (fun p : ℝ × ℝ => ∫ w : ℝ,
    (eta p.1 (p.2 + w) - p.2) ^ 2 * phi w)
  exact hjoint.integral_prod_right.measurable

set_option maxHeartbeats 1000000 in
lemma measurable_priorYFn_integrand (α τ : ℝ) :
    Measurable (fun x : ℝ => yFn α (x / τ)) := by
  have hpair : Measurable (fun x : ℝ => (α, x / τ)) :=
    measurable_const.prodMk (measurable_id.div_const τ)
  have hcomp : Measurable ((fun p : ℝ × ℝ => yFn p.1 p.2) ∘ fun x : ℝ => (α, x / τ)) :=
    measurable_yFn_both.comp hpair
  simpa only [Function.comp_apply] using hcomp

lemma integrable_priorYFn_integrand {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun x : ℝ => x ^ 2) ν) {α τ : ℝ}
    (hα : 0 ≤ α) (hτ : τ ≠ 0) :
    Integrable (fun x : ℝ => yFn α (x / τ)) ν := by
  have hquad : Integrable (fun x : ℝ => ((4 / τ ^ 2) * x ^ 2 + 2)) ν := by
    exact (hν2.const_mul (4 / τ ^ 2)).add (integrable_const (2 : ℝ))
  refine hquad.mono' (measurable_priorYFn_integrand α τ).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (yFn_nonneg hα)]
  calc
    yFn α (x / τ) ≤ 4 * (x / τ) ^ 2 + 2 := yFn_le_four_sq_add_two hα
    _ = (4 / τ ^ 2) * x ^ 2 + 2 := by
      rw [div_pow]
      field_simp [hτ]

lemma continuousOn_priorXFn {ν : Measure ℝ} [IsProbabilityMeasure ν] :
    ContinuousOn (fun p : ℝ × ℝ => priorXFn ν p.1 p.2)
      (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  let F : (ℝ × ℝ) → ℝ → ℝ := fun p x => xFn p.1 (x / p.2)
  have hmeas : ∀ p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0,
      AEStronglyMeasurable (F p) ν := by
    intro p _
    exact (measurable_priorXFn_integrand p.1 p.2).aestronglyMeasurable
  have hbound : ∀ p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0, ∀ᵐ x ∂ν, ‖F p x‖ ≤ (1 : ℝ) := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    filter_upwards with x
    have h := xFn_nonneg_le_one p.1 (x / p.2) hp1
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  have hint : Integrable (fun _ : ℝ => (1 : ℝ)) ν := integrable_const 1
  have hcont : ∀ᵐ x ∂ν, ContinuousOn (fun p : ℝ × ℝ => F p x) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
    filter_upwards with x
    have hxc : ContinuousOn (fun p : ℝ × ℝ => xFn p.1 (x / p.2))
        (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
      have hdiv : ContinuousOn (fun p : ℝ × ℝ => x / p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
        exact continuousOn_const.div (continuous_snd.continuousOn) (fun p hp => hp.2.ne')
      exact continuous_xFn_both.comp_continuousOn (continuous_fst.continuousOn.prodMk hdiv)
    simpa [F] using hxc
  simpa [priorXFn, F] using
    (continuousOn_of_dominated (μ := ν) (s := Set.Ioi 0 ×ˢ Set.Ioi 0)
      (F := F) hmeas hbound hint hcont)

/-! ### The AMP fixed point and predicted FDP/TPP curves -/

/-- The scalar state `(α, τ)` characterized by (A.1). -/
structure IsAMPState (ν : Measure ℝ) (δ σ lam α τ : ℝ) : Prop where
  alpha_pos : max (alpha0 δ) 0 < α
  tau_pos : 0 < τ
  tau_eq : τ ^ 2 = σ ^ 2 + priorYFn ν α τ / δ
  lambda_eq : lam = (1 - priorXFn ν α τ / δ) * (α * τ)

def fdInf (ν : Measure ℝ) (ε α : ℝ) : ℝ :=
  2 * (1 - ε) * Phi (-α)

def tdInf (ν : Measure ℝ) (ε α τ : ℝ) : ℝ :=
  priorXFn ν α τ - fdInf ν ε α

def fdpInfCurve (ν : Measure ℝ) (ε α τ : ℝ) : ℝ :=
  fdInf ν ε α / (fdInf ν ε α + tdInf ν ε α τ)

def tppInfCurve (ν : Measure ℝ) (ε α τ : ℝ) : ℝ :=
  tdInf ν ε α τ / ε

end
end LassoFDR

namespace LassoFDR
noncomputable section

/-! ### Prior decomposition, bounds, and continuity -/

lemma priorYFn_scaled {ν : Measure ℝ} (α τ : ℝ) (hτ : τ ≠ 0) :
    ∫ x, yFn α (x / τ) ∂ν = priorYFn ν α τ / τ ^ 2 := by
  unfold priorYFn
  field_simp [hτ]

lemma priorYFn_nonneg {ν : Measure ℝ} {α τ : ℝ} (hα : 0 ≤ α) :
    0 ≤ priorYFn ν α τ := by
  unfold priorYFn
  exact mul_nonneg (sq_nonneg τ) (integral_nonneg fun x => yFn_nonneg hα)

lemma priorYFn_le_bound {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun x : ℝ => x ^ 2) ν) {α τ : ℝ} (hα : 0 ≤ α) (hτ0 : 0 < τ) :
    priorYFn ν α τ ≤ 4 * (∫ x, x ^ 2 ∂ν) + 2 * τ ^ 2 := by
  unfold priorYFn
  have hint : Integrable (fun x : ℝ => yFn α (x / τ)) ν :=
    integrable_priorYFn_integrand hν2 hα hτ0.ne'
  have hle : (fun x : ℝ => yFn α (x / τ)) ≤ᵐ[ν] fun x => (4 / τ ^ 2) * x ^ 2 + 2 := by
    filter_upwards with x
    calc
      yFn α (x / τ) ≤ 4 * (x / τ) ^ 2 + 2 := yFn_le_four_sq_add_two hα
      _ = (4 / τ ^ 2) * x ^ 2 + 2 := by
        rw [div_pow]
        field_simp [hτ0.ne']
  have hint2 : Integrable (fun x : ℝ => (4 / τ ^ 2) * x ^ 2 + 2) ν :=
    (hν2.const_mul (4 / τ ^ 2)).add (integrable_const (2 : ℝ))
  have hmono := integral_mono_ae hint hint2 hle
  have heval : (∫ x : ℝ, (4 / τ ^ 2) * x ^ 2 + 2 ∂ν) =
      (4 / τ ^ 2) * (∫ x, x ^ 2 ∂ν) + 2 := by
    rw [integral_add (hν2.const_mul (4 / τ ^ 2)) (integrable_const (2 : ℝ))]
    rw [integral_const_mul, integral_const]
    simp [measureReal_def]
  rw [heval] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (sq_nonneg τ)
  have hsimp : τ ^ 2 * ((4 / τ ^ 2) * (∫ x, x ^ 2 ∂ν) + 2)
      = 4 * (∫ x, x ^ 2 ∂ν) + 2 * τ ^ 2 := by
    field_simp [hτ0.ne']
  rw [hsimp] at hmul
  exact hmul

lemma IsPriorLaw.measure_real_zero {ν : Measure ℝ} {ε : ℝ} (hν : IsPriorLaw ν ε)
    (hε0 : 0 ≤ ε) : (ν {0}).toReal = 1 - ε := by
  have hprob : IsProbabilityMeasure ν := hν.1
  have hν0le : ν ({0} : Set ℝ) ≤ 1 := by
    simpa [measure_univ] using measure_mono (μ := ν) (Set.subset_univ ({0} : Set ℝ))
  have hcompl : (ν (({0} : Set ℝ)ᶜ)).toReal = 1 - (ν {0}).toReal := by
    rw [measure_compl (measurableSet_singleton 0) (measure_ne_top ν _), measure_univ]
    rw [ENNReal.toReal_sub_of_le hν0le ENNReal.one_ne_top, ENNReal.toReal_one]
  have hset : (({0} : Set ℝ)ᶜ) = {x : ℝ | x ≠ 0} := by
    ext x
    simp
  have hεreal : (ν {x : ℝ | x ≠ 0}).toReal = ε := by
    rw [hν.2.1, ENNReal.toReal_ofReal hε0]
  rw [hset, hεreal] at hcompl
  linarith

lemma priorXFn_eq_fdInf_add_setIntegral {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {ε α τ : ℝ} (hν : IsPriorLaw ν ε) (hε0 : 0 ≤ ε) (hα : 0 < α) :
    priorXFn ν α τ = fdInf ν ε α +
      ∫ x in {x : ℝ | x ≠ 0}, xFn α (x / τ) ∂ν := by
  have hint : Integrable (fun x : ℝ => xFn α (x / τ)) ν :=
    integrable_priorXFn (ν := ν) (τ := τ) hα
  have hsplit := integral_add_compl (μ := ν) (s := ({0} : Set ℝ))
    (measurableSet_singleton 0) hint
  have hset : (({0} : Set ℝ)ᶜ) = {x : ℝ | x ≠ 0} := by
    ext x
    simp
  have hsing : (∫ x in ({0} : Set ℝ), xFn α (x / τ) ∂ν) =
      ν.real {0} * xFn α (0 / τ) := by
    rw [integral_singleton, smul_eq_mul]
  have hreal : ν.real {0} = 1 - ε := by
    simpa [measureReal_def] using IsPriorLaw.measure_real_zero hν hε0
  have hzero_val : xFn α (0 / τ) = 2 * Phi (-α) := by
    simp [xFn_zero]
  unfold priorXFn
  rw [← hsplit, hsing, hreal, hzero_val, hset]
  unfold fdInf
  ring

lemma fdInf_le_priorXFn {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {ε α τ : ℝ} (hν : IsPriorLaw ν ε) (hε0 : 0 ≤ ε) (hα : 0 < α) :
    fdInf ν ε α ≤ priorXFn ν α τ := by
  rw [priorXFn_eq_fdInf_add_setIntegral hν hε0 hα]
  have hnonneg : 0 ≤ ∫ x in {x : ℝ | x ≠ 0}, xFn α (x / τ) ∂ν :=
    setIntegral_nonneg_of_ae (Eventually.of_forall fun x => (xFn_nonneg_le_one α (x / τ) hα).1)
  linarith

lemma tdInf_nonneg {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {ε α τ : ℝ} (hν : IsPriorLaw ν ε) (hε0 : 0 ≤ ε) (hα : 0 < α) :
    0 ≤ tdInf ν ε α τ := by
  unfold tdInf
  have := fdInf_le_priorXFn (ν := ν) (ε := ε) (α := α) (τ := τ) hν hε0 hα
  linarith

lemma tdInf_le_eps {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {ε α τ : ℝ} (hν : IsPriorLaw ν ε) (hε0 : 0 ≤ ε) (hα : 0 < α) :
    tdInf ν ε α τ ≤ ε := by
  unfold tdInf
  rw [priorXFn_eq_fdInf_add_setIntegral hν hε0 hα]
  have hint_f : Integrable (fun x : ℝ => xFn α (x / τ)) ν :=
    integrable_priorXFn (ν := ν) (τ := τ) hα
  have hint_one : Integrable (fun _ : ℝ => (1 : ℝ)) ν := integrable_const 1
  have hle : (∫ x in {x : ℝ | x ≠ 0}, xFn α (x / τ) ∂ν) ≤
      ∫ x in {x : ℝ | x ≠ 0}, (1 : ℝ) ∂ν := by
    exact setIntegral_mono_on (f := fun x : ℝ => xFn α (x / τ))
      (g := fun _ : ℝ => (1 : ℝ)) (s := {x : ℝ | x ≠ 0})
      hint_f.integrableOn hint_one.integrableOn (by measurability)
      (fun x _ => (xFn_nonneg_le_one α (x / τ) hα).2)
  have hone : (∫ x in {x : ℝ | x ≠ 0}, (1 : ℝ) ∂ν) = ε := by
    rw [setIntegral_const]
    rw [measureReal_def, hν.2.1, ENNReal.toReal_ofReal hε0]
    simp [smul_eq_mul]
  linarith

lemma fdInf_nonneg {ν : Measure ℝ} {ε α : ℝ} (hε1 : ε ≤ 1) :
    0 ≤ fdInf ν ε α := by
  unfold fdInf
  have h1 : 0 ≤ 1 - ε := by linarith
  have h2 : 0 ≤ Phi (-α) := (Phi_pos (-α)).le
  have h3 : 0 ≤ 2 * (1 - ε) := by linarith
  exact mul_nonneg h3 h2

lemma fdInf_le_one {ν : Measure ℝ} {ε α : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hα : 0 < α) :
    fdInf ν ε α ≤ 1 := by
  have hx := (xFn_pos_range hα (le_refl (0 : ℝ))).2
  rw [xFn_zero] at hx
  have h1 : 0 ≤ 1 - ε := by linarith
  have h2 : 1 - ε ≤ 1 := by linarith
  have h3 : 0 ≤ 2 * Phi (-α) := mul_nonneg (by norm_num) (Phi_pos (-α)).le
  have h4 : 2 * Phi (-α) ≤ 1 := le_of_lt hx
  unfold fdInf
  calc
    2 * (1 - ε) * Phi (-α) = (1 - ε) * (2 * Phi (-α)) := by ring
    _ ≤ 1 * 1 := mul_le_mul h2 h4 h3 (by norm_num)
    _ = 1 := by norm_num

lemma tppInfCurve_nonneg {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {ε α τ : ℝ} (hν : IsPriorLaw ν ε) (hε0 : 0 < ε) (hα : 0 < α) :
    0 ≤ tppInfCurve ν ε α τ := by
  unfold tppInfCurve
  exact div_nonneg (tdInf_nonneg hν hε0.le hα) hε0.le

lemma tppInfCurve_le_one {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {ε α τ : ℝ} (hν : IsPriorLaw ν ε) (hε0 : 0 < ε) (hα : 0 < α) :
    tppInfCurve ν ε α τ ≤ 1 := by
  unfold tppInfCurve
  rw [div_le_one hε0]
  exact tdInf_le_eps hν hε0.le hα

/-! ### Continuity of `priorYFn` -/

lemma continuousAt_yFn_comp {x : ℝ} {p0 : ℝ × ℝ} (hp : 0 < p0.1) (hp2 : 0 < p0.2) :
    ContinuousAt (fun p : ℝ × ℝ => yFn p.1 (x / p.2)) p0 := by
  have hp1c : ContinuousAt (fun p : ℝ × ℝ => p.1) p0 := continuousAt_fst
  have hp2c : ContinuousAt (fun p : ℝ × ℝ => p.2) p0 := continuousAt_snd
  have hdiv : ContinuousAt (fun p : ℝ × ℝ => x / p.2) p0 :=
    continuousAt_const.div hp2c hp2.ne'
  have hx : ContinuousAt (fun p : ℝ × ℝ => xFn p.1 (x / p.2)) p0 :=
    (continuous_xFn_both.continuousAt).comp (hp1c.prodMk hdiv)
  have hphiA : ContinuousAt (fun p : ℝ × ℝ => phi (p.1 - x / p.2)) p0 :=
    (continuous_phi.continuousAt).comp (hp1c.sub hdiv)
  have hphiB : ContinuousAt (fun p : ℝ × ℝ => phi (p.1 + x / p.2)) p0 :=
    (continuous_phi.continuousAt).comp (hp1c.add hdiv)
  have hA : ContinuousAt
      (fun p : ℝ × ℝ => (1 + p.1 ^ 2) * xFn p.1 (x / p.2)) p0 :=
    (continuousAt_const.add (hp1c.pow 2)).mul hx
  have hB : ContinuousAt
      (fun p : ℝ × ℝ => (x / p.2) ^ 2 * (1 - xFn p.1 (x / p.2))) p0 :=
    (hdiv.pow 2).mul (continuousAt_const.sub hx)
  have hC : ContinuousAt
      (fun p : ℝ × ℝ => (p.1 + x / p.2) * phi (p.1 - x / p.2)) p0 :=
    (hp1c.add hdiv).mul hphiA
  have hD : ContinuousAt
      (fun p : ℝ × ℝ => (x / p.2 - p.1) * phi (p.1 + x / p.2)) p0 :=
    (hdiv.sub hp1c).mul hphiB
  have hH : ContinuousAt
      (fun p : ℝ × ℝ =>
        (1 + p.1 ^ 2) * xFn p.1 (x / p.2) +
          (x / p.2) ^ 2 * (1 - xFn p.1 (x / p.2)) -
          (p.1 + x / p.2) * phi (p.1 - x / p.2) +
          (x / p.2 - p.1) * phi (p.1 + x / p.2)) p0 :=
    ((hA.add hB).sub hC).add hD
  refine hH.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ p in 𝓝 p0, 0 < p.1 :=
    hp1c.eventually (Ioi_mem_nhds hp)
  filter_upwards [hev] with p hppos
  exact yFn_eq_formula (α := p.1) (t := x / p.2) hppos

lemma continuousAt_priorYFn {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun x : ℝ => x ^ 2) ν)
    (p0 : ℝ × ℝ) (hp0 : p0 ∈ Set.Ioi 0 ×ˢ Set.Ioi 0) :
    ContinuousAt (fun p : ℝ × ℝ => priorYFn ν p.1 p.2) p0 := by
  have hα0 : 0 < p0.1 := hp0.1
  have hτ0 : 0 < p0.2 := hp0.2
  let F : (ℝ × ℝ) → ℝ → ℝ := fun p x => yFn p.1 (x / p.2)
  let bound : ℝ → ℝ := fun x => (16 / p0.2 ^ 2) * x ^ 2 + 2
  have hF_meas : ∀ᶠ p in 𝓝 p0, AEStronglyMeasurable (F p) ν :=
    Eventually.of_forall fun p =>
      (measurable_priorYFn_integrand p.1 p.2).aestronglyMeasurable
  have h_bound : ∀ᶠ p in 𝓝 p0, ∀ᵐ x ∂ν, ‖F p x‖ ≤ bound x := by
    have hev1 : ∀ᶠ p in 𝓝 p0, 0 < p.1 :=
      continuous_fst.continuousAt.eventually (Ioi_mem_nhds hα0)
    have hev2 : ∀ᶠ p in 𝓝 p0, p0.2 / 2 < p.2 :=
      continuous_snd.continuousAt.eventually (Ioi_mem_nhds (by linarith))
    filter_upwards [hev1, hev2] with p hp1 hp2
    filter_upwards with x
    have hy : yFn p.1 (x / p.2) = ‖F p x‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (yFn_nonneg hp1.le)]
    rw [← hy]
    have hp2pos : 0 < p.2 := by linarith
    have h1 : yFn p.1 (x / p.2) ≤ 4 * (x / p.2) ^ 2 + 2 :=
      yFn_le_four_sq_add_two hp1.le
    have hx2 : x ^ 2 / p.2 ^ 2 ≤ x ^ 2 / (p0.2 / 2) ^ 2 := by
      apply div_le_div_of_nonneg_left (sq_nonneg x)
      · positivity
      · have hle : p0.2 / 2 ≤ p.2 := hp2.le
        nlinarith
    have h3 : (x / p.2) ^ 2 ≤ (x / (p0.2 / 2)) ^ 2 := by
      simpa [div_pow] using hx2
    have h4 : 4 * (x / (p0.2 / 2)) ^ 2 = (16 / p0.2 ^ 2) * x ^ 2 := by
      rw [div_pow]
      field_simp [hτ0.ne']
      ring
    linarith
  have hbound_int : Integrable bound ν :=
    (hν2.const_mul (16 / p0.2 ^ 2)).add (integrable_const (2 : ℝ))
  have h_cont : ∀ᵐ x ∂ν, ContinuousAt (fun p : ℝ × ℝ => F p x) p0 :=
    Eventually.of_forall fun x => continuousAt_yFn_comp (x := x) hα0 hτ0
  have hInt_cont : ContinuousAt (fun p : ℝ × ℝ => ∫ x, F p x ∂ν) p0 :=
    continuousAt_of_dominated (μ := ν) (F := F) (x₀ := p0) (bound := bound)
      hF_meas h_bound hbound_int h_cont
  have hmul_cont : ContinuousAt
      (fun p : ℝ × ℝ => p.2 ^ 2 * ∫ x, F p x ∂ν) p0 :=
    (continuous_snd.continuousAt.pow 2).mul hInt_cont
  simpa [priorYFn, F] using hmul_cont

lemma continuousOn_priorYFn {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun x : ℝ => x ^ 2) ν) :
    ContinuousOn (fun p : ℝ × ℝ => priorYFn ν p.1 p.2)
      (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  intro p hp
  exact (continuousAt_priorYFn hν2 p hp).continuousWithinAt

lemma continuousOn_priorXFn' {ν : Measure ℝ} [IsProbabilityMeasure ν] :
    ContinuousOn (fun p : ℝ × ℝ => priorXFn ν p.1 p.2)
      (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
  continuousOn_priorXFn

/-! ### External AMP results -/

/-- Existence and uniqueness of the AMP state (A.1), for `σ ≥ 0`.
This is an external result: Lemma A.1 and the discussion in its proof, citing
Theorem 1 of [6] (Bogdan et al.) and Corollary 1.7 of [3] (Bayati–Montanari). -/
axiom exists_unique_ampState {ν : Measure ℝ} {ε δ σ lam : ℝ}
    (hν : IsPriorLaw ν ε) (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlam : 0 < lam) :
    ∃! p : ℝ × ℝ, IsAMPState ν δ σ lam p.1 p.2

/-- Continuity of the AMP state in `(σ, λ)`, including its continuous extension at `σ = 0`.
External: Corollary 1.7 of [3] and Theorem 1 of [6]. -/
axiom exists_continuous_ampState {ν : Measure ℝ} {ε δ : ℝ}
    (hν : IsPriorLaw ν ε) (hδ : 0 < δ) :
    ∃ F : ℝ → ℝ → ℝ × ℝ,
      (∀ σ lam, 0 ≤ σ → 0 < lam →
        IsAMPState ν δ σ lam (F σ lam).1 (F σ lam).2) ∧
      (∀ σ, 0 < σ → ∀ lam, 0 < lam → ContinuousAt (fun l => F σ l) lam) ∧
      (∀ lam, 0 < lam → ContinuousOn (fun σ => F σ lam) (Set.Ici 0))

/-- Fixed-`λ` asymptotic limits for the Lasso (Lemma A.1).
External: Theorem 1 of [6] (Bogdan et al.); Theorem 1.5 of [3] (Bayati–Montanari). -/
axiom amp_fixed_lambda_limit
    {n p : ℕ → ℕ} {δ ε σ lam : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ) (hlam : 0 < lam)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hν : IsPriorLaw ν ε)
    (fam : LassoFamily n p σ ν)
    {α τ : ℝ} (hstate : IsAMPState ν δ σ lam α τ) :
    TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => (Vof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ)) (fdInf ν ε α) ∧
    TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => (Tof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ)) (tdInf ν ε α τ)

/-- Equation (3.21) of [3]: for fixed `λ` and any `ω > 0`, there exists `a > 0`
such that the number of near-saturated inactive coordinates is at most `ω p / 4`
with probability tending to one. External: Bayati–Montanari [3], Eq. (3.21). -/
axiom amp_eq_3_21_count
    {n p : ℕ → ℕ} {δ ε σ lam : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ) (hlam : 0 < lam)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hν : IsPriorLaw ν ε)
    (fam : LassoFamily n p σ ν)
    (ω : ℝ) (hω : 0 < ω) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
        (fun k ωs =>
          ((Finset.univ.filter (fun j : Fin (p k) =>
            (1 - a) * lam ≤ |(matVec (Xof ωs).transpose
                (yOf ωs - matVec (Xof ωs) (fam.betaHat k ωs lam))) j| ∧
            |(matVec (Xof ωs).transpose
                (yOf ωs - matVec (Xof ωs) (fam.betaHat k ωs lam))) j| < lam)).card : ℝ)
              ≤ ω * (p k : ℝ) / 4)

/-- Strict KKT inequality for inactive coordinates (generic position), [33].
External: Tibshirani / Candès–Plan [33]. -/
axiom lasso_generic_strict_kkt
    {n p : ℕ → ℕ} {δ ε σ lam : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (hσ : 0 ≤ σ) (hlam : 0 < lam)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hν : IsPriorLaw ν ε)
    (fam : LassoFamily n p σ ν) :
    TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ωs => ∀ j : Fin (p k), fam.betaHat k ωs lam j = 0 →
        |(matVec (Xof ωs).transpose
            (yOf ωs - matVec (Xof ωs) (fam.betaHat k ωs lam))) j| < lam)

/-- Theorem 1.5 of [3]: uniformly over a compact `λ`-interval, the number of
small nonzero Lasso coordinates is at most a fraction of `p`.
External: Bayati–Montanari [3], Theorem 1.5. -/
axiom amp_small_coefficient_count
    {n p : ℕ → ℕ} {δ ε σ : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hν : IsPriorLaw ν ε)
    (fam : LassoFamily n p σ ν)
    (lam : ℝ) (hlam : 0 < lam) (ω : ℝ) (hω : 0 < ω) :
    ∃ ν0 : ℝ, 0 < ν0 ∧
      TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
        (fun k ωs =>
          ((Finset.univ.filter (fun j : Fin (p k) =>
            fam.betaHat k ωs lam j ≠ 0 ∧
              |fam.betaHat k ωs lam j| < ν0)).card : ℝ) ≤ ω * (p k : ℝ) / 4)

end
end LassoFDR
