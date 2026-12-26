import ModelBase
import Iteration

open scoped RealInnerProductSpace ENNReal NNReal Topology
open Set Filter Real MeasureTheory
noncomputable section
set_option maxHeartbeats 1000000
namespace SGD

variable {A E : Type*} [MeasurableSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

-- Fubini for the conditional moment estimates used in (55).
theorem conditionally_bounded_lp {p : ℝ} (hp : 0 < p) (piLaw : ProbabilityMeasure E)
    (ν : ProbabilityMeasure A) (f : E × A → E) (hf : Measurable f)
    (b : E → ℝ) (hb : ∀ x, 0 ≤ b x) (hbLp : inLp (piLaw : Measure E) p b)
    (h : ∀ x, inLp (ν : Measure A) p (fun z => f (x,z)) ∧ lp (ν : Measure A) p (fun z => f (x,z)) ≤ b x) :
    inLp ((piLaw : Measure E).prod (ν : Measure A)) p f ∧
      lp ((piLaw : Measure E).prod (ν : Measure A)) p f ≤ lp (piLaw : Measure E) p b := by
  let P := (piLaw : Measure E).prod (ν : Measure A)
  have hfm : Measurable (fun w => ‖f w‖^p) := by fun_prop
  have hsec (x : E) : Integrable (fun z => ‖f (x,z)‖^p) (ν : Measure A) :=
    inLp_integrable_moment hp (h x).1
  have hle (x : E) : (∫ z, ‖f (x,z)‖^p ∂(ν : Measure A)) ≤ ‖b x‖^p := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb x)]
    exact (lp_le_iff_moment_le hp (hb x) _).mp (h x).2
  have hI : Integrable (fun w => ‖f w‖^p) P := by
    apply (integrable_prod_iff hfm.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall hsec, ?_⟩
    apply (inLp_integrable_moment hp hbLp).mono'
    · exact hfm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · filter_upwards [] with x
      simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      rw [abs_of_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
      exact hle x
  have hfLp : inLp P p f := by
    apply (integrable_norm_rpow_iff hf.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top).mp
    simpa [ENNReal.toReal_ofReal hp.le] using hI
  refine ⟨hfLp, ?_⟩
  unfold lp moment
  apply Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  · rw [integral_prod _ hI]
    exact integral_mono hI.integral_prod_left (inLp_integrable_moment hp hbLp) hle
  · positivity

variable {ν : ProbabilityMeasure A} {loss : E × A → ℝ} {grad : E × A → E}
variable {star : E} {p μ L : ℝ}
variable (H : Assumptions ν loss grad star p μ L)
include H

-- Finite forward moments: the one-step distance to the fixed optimum is
-- bounded by the contractive difference plus the displacement at the optimum.
theorem forward_centered_step [Nontrivial E] {γ : ℝ} (hγ : admissible p μ L γ)
    (law : ProbabilityMeasure E)
    (hLaw : inLp (law : Measure E) p (fun x => x-star)) :
    let next := stepLaw ν (update grad γ) (measurable_update H.grad_measurable γ) law
    inLp (next : Measure E) p (fun x => x-star) ∧
    lp (next : Measure E) p (fun x => x-star) ≤
      rho p μ L γ * lp (law : Measure E) p (fun x => x-star) +
      lp (ν : Measure A) p (fun z => update grad γ (star,z)-star) := by
  have hp0 : 0 < p := by linarith [H.p_gt_one]
  let q := rho p μ L γ
  have hq : 0 ≤ q := Real.rpow_nonneg (contractionPower_nonneg H hγ.1) _
  let F := update grad γ
  have hFm := measurable_update H.grad_measurable γ
  let P := (law : Measure E).prod (ν : Measure A)
  let diff : E × A → E := fun w => F w-F (star,w.2)
  let base : E × A → E := fun w => F (star,w.2)-star
  let B := lp (ν : Measure A) p (fun z => F (star,z)-star)
  have hdiff := conditionally_bounded_lp hp0 law ν diff
    (hFm.sub (hFm.comp (measurable_const.prodMk measurable_snd)))
    (fun x => q*‖x-star‖) (fun x => mul_nonneg hq (norm_nonneg _))
    (hLaw.norm.const_mul q) (fun x => ⟨(difference_update_moment H hγ.1 x star).1,
      one_step_lp H hγ.1 x star⟩)
  have hbase := conditionally_bounded_lp hp0 law ν base
    ((hFm.comp (measurable_const.prodMk measurable_snd)).sub measurable_const)
    (fun _ => B) (fun _ => lp_nonneg _ _) (memLp_const B)
    (fun x => ⟨base_displacement H, le_rfl⟩)
  have hd : lp P p diff ≤ q*lp (law : Measure E) p (fun x => x-star) := by
    have h := hdiff.2
    rw [show (fun x => q*‖x-star‖) = (fun x => q • ‖x-star‖) from rfl,
      lp_smul hp0 hLaw.norm, abs_of_nonneg hq, lp_norm hp0] at h
    exact h
  have hb : lp P p base ≤ B := by
    have h := hbase.2
    rw [lp_const hp0, Real.norm_eq_abs, abs_of_nonneg (lp_nonneg _ _)] at h
    exact h
  have hsum : (fun w => diff w+base w) = (fun w => F w-star) := by
    ext w
    dsimp [diff,base]
    abel
  have hsumLp : inLp P p (fun w => diff w+base w) := hdiff.1.add hbase.1
  have hsumBound := lp_add H.p_gt_one.le hdiff.1 hbase.1
  rw [hsum] at hsumLp hsumBound
  have hcent : Measurable (fun x : E => x-star) := measurable_id.sub measurable_const
  have hinLp : inLp (Measure.map F P) p (fun x => x-star) :=
    (memLp_map_measure_iff hcent.aestronglyMeasurable hFm.aemeasurable).mpr hsumLp
  have hnorm : lp (Measure.map F P) p (fun x => x-star) = lp P p (fun w => F w-star) := by
    unfold lp moment
    rw [integral_map hFm.aemeasurable (show Measurable (fun x : E => ‖x-star‖^p) from by fun_prop).aestronglyMeasurable]
  dsimp only
  change inLp (Measure.map F P) p (fun x => x-star) ∧ _
  refine ⟨hinLp,?_⟩
  change lp (Measure.map F P) p (fun x => x-star) ≤ _
  rw [hnorm]
  exact hsumBound.trans (by linarith [hd,hb])

-- A uniform forward-moment bound at the optimum, obtained by the usual
-- geometric recursion.  This also supplies the moment of the limiting law.
theorem uniform_forward_centered [Nontrivial E] {γ : ℝ} (hγ : admissible p μ L γ) (n : ℕ) :
    let law := iterateLaw ν (update grad γ) (measurable_update H.grad_measurable γ) n (pointLaw star)
    inLp (law : Measure E) p (fun x => x-star) ∧
    lp (law : Measure E) p (fun x => x-star) ≤
      lp (ν : Measure A) p (fun z => update grad γ (star,z)-star) / (1-rho p μ L γ) := by
  have hp0 : 0 < p := by linarith [H.p_gt_one]
  have hq := contractionPower_nonneg H hγ.1
  let r := rho p μ L γ
  have hr : 0 ≤ r := Real.rpow_nonneg hq _
  have hr' : r < 1 := by
    dsimp [r,rho]
    simpa using Real.rpow_lt_rpow hq hγ.2 (show 0 < 1/p by positivity)
  let B := lp (ν : Measure A) p (fun z => update grad γ (star,z)-star)
  have hB : 0 ≤ B := lp_nonneg _ _
  have hden : 0 < 1-r := by linarith
  induction n with
  | zero =>
    dsimp only [iterateLaw]
    have hm : Measure.map (fun x : E => x-star) (Measure.dirac star) = Measure.dirac 0 := by
      rw [Measure.map_dirac (by fun_prop)]
      simp
    have hi : inLp (Measure.dirac (0:E)) p id := by
      apply (memLp_congr_ae (f := fun _ : E => (0:E)) (g := id) _).mp (memLp_const 0)
      change ∀ᵐ x ∂Measure.dirac (0:E), (0:E) = x
      rw [ae_dirac_eq]
      simp
    have hi' : inLp (Measure.map (fun x : E => x-star) (Measure.dirac star)) p id := hm ▸ hi
    refine ⟨hi'.comp_of_map (measurable_id.sub measurable_const).aemeasurable,?_⟩
    change lp (Measure.dirac star) p (fun x => x-star) ≤ B/(1-r)
    unfold lp moment
    rw [integral_dirac _ star]
    simp [Real.zero_rpow hp0.ne', Real.zero_rpow (inv_ne_zero hp0.ne'), div_nonneg hB hden.le]
  | succ k ih =>
    have h := forward_centered_step H hγ _ ih.1
    dsimp only [iterateLaw]
    refine ⟨h.1,?_⟩
    have hb := mul_le_mul_of_nonneg_left ih.2 hr
    have hidentity : r*(B/(1-r))+B = B/(1-r) := by
      field_simp
      <;> ring
    exact h.2.trans (by linarith [hb,hidentity])

-- Lower semicontinuity of the p-th moment under weak convergence
-- (Portmanteau), applied to the finite uniform bound just proved.
theorem stationary_finite_moment [Nontrivial E] {γ : ℝ} (hγ : admissible p μ L γ)
    (piLaw : ProbabilityMeasure E)
    (hconv : Tendsto (fun n => iterateLaw ν (update grad γ)
      (measurable_update H.grad_measurable γ) n (pointLaw star)) atTop (𝓝 piLaw)) :
    inLp (piLaw : Measure E) p id := by
  have hp0 : 0 < p := by linarith [H.p_gt_one]
  let laws := fun n => iterateLaw ν (update grad γ) (measurable_update H.grad_measurable γ) n (pointLaw star)
  let C := lp (ν : Measure A) p (fun z => update grad γ (star,z)-star) / (1-rho p μ L γ)
  have hc : 0 ≤ C := (lp_nonneg p _).trans (uniform_forward_centered H hγ 0).2
  have hcBound (n : ℕ) : (∫⁻ x, ENNReal.ofReal (‖x-star‖^p) ∂(laws n : Measure E)) ≤ ENNReal.ofReal (C^p) := by
    have h := uniform_forward_centered H hγ n
    have hI := inLp_integrable_moment hp0 h.1
    rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun _ =>
      Real.rpow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal ((lp_le_iff_moment_le hp0 hc _).mp h.2)
  have hf : Continuous (fun x : E => ‖x-star‖^p) :=
    (continuous_id.sub continuous_const).norm.rpow_const (fun _ => Or.inr hp0.le)
  have hlimit := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := (piLaw : Measure E)) (μs := fun n => (laws n : Measure E)) hf
    (fun x => Real.rpow_nonneg (norm_nonneg _) _) (fun G hG =>
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto hconv hG)
  have hliminf : atTop.liminf (fun n => ∫⁻ x, ENNReal.ofReal (‖x-star‖^p) ∂(laws n : Measure E)) ≤
      ENNReal.ofReal (C^p) := by
    refine Filter.liminf_le_of_le (by isBoundedDefault) ?_
    intro b hb
    obtain ⟨n,hn⟩ := hb.exists
    exact hn.trans (hcBound n)
  have hfin := (hlimit.trans hliminf).trans_lt ENNReal.ofReal_lt_top
  have hLp : inLp (piLaw : Measure E) p (fun x => x-star) := by
    refine ⟨(measurable_id.sub measurable_const).aestronglyMeasurable,?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    simp_rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne
  have hsum : inLp (piLaw : Measure E) p (fun x => (x-star)+star) := hLp.add (memLp_const star)
  simpa only [sub_add_cancel] using hsum

end SGD
