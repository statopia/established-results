import FiniteMoment

open scoped RealInnerProductSpace ENNReal NNReal Topology
open Set Filter Real MeasureTheory
noncomputable section
set_option maxHeartbeats 1000000
namespace SGD

variable {A E : Type*} [MeasurableSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

variable {ν : ProbabilityMeasure A} {loss : E × A → ℝ} {grad : E × A → E}
variable {star : E} {p μ L : ℝ}
variable (H : Assumptions ν loss grad star p μ L)

def Stationary (ν : ProbabilityMeasure A) (grad : E × A → E) (hg : Measurable grad)
    (γ : ℝ) (piLaw : ProbabilityMeasure E) : Prop :=
  stepLaw ν (update grad γ) (measurable_update hg γ) piLaw = piLaw

include H

theorem exists_stationary [Nontrivial E] {γ : ℝ} (hγ : admissible p μ L γ) :
    ∃ piLaw : ProbabilityMeasure E,
      Stationary ν grad H.grad_measurable γ piLaw ∧
      (∀ σ, Stationary ν grad H.grad_measurable γ σ → σ = piLaw) ∧
      (∀ x, Tendsto (fun n => iterateLaw ν (update grad γ)
        (measurable_update H.grad_measurable γ) n (pointLaw x)) atTop (𝓝 piLaw)) ∧
      inLp (piLaw : Measure E) p id := by
  have hp : 0 < p := by linarith [H.p_gt_one]
  have hq := contractionPower_nonneg H hγ.1
  have hcontract (x y : E) (n : ℕ) :
      jointCost p (jointIterates ν (update grad γ) (measurable_update H.grad_measurable γ) n
        (pointLaw (x,y))) ≤ (ENNReal.ofReal (contractionPower p μ L γ))^n *
          ENNReal.ofReal (‖x-y‖^p) := by
    have h := jointCost_iterate hp hq ν (update grad γ) (measurable_update H.grad_measurable γ)
      (difference_update_moment H hγ.1) n (pointLaw (x,y))
    rwa [jointCost_point] at h
  obtain ⟨piLaw,hpi,huniq,hconv⟩ := wu_shao_diaconis_freedman hp ν (update grad γ)
    (measurable_update H.grad_measurable γ) star (base_displacement H) _ hq hγ.2 hcontract
  exact ⟨piLaw,hpi,huniq,hconv,stationary_finite_moment H hγ piLaw (hconv star)⟩

-- The stationary coupling in (14) starts by drawing its second coordinate
-- from the invariant law, independently of the subsequent iid observations.
theorem stationary_coupling [Nontrivial E] {γ : ℝ} (hγ : admissible p μ L γ)
    (piLaw : ProbabilityMeasure E) (hpiLaw : inLp (piLaw : Measure E) p id) (x : E) (n : ℕ) :
    lp (jointIterates ν (update grad γ) (measurable_update H.grad_measurable γ) n
      (initialCoupling x piLaw) : Measure (E×E)) p difference ≤
      rho p μ L γ ^ n * lp (piLaw : Measure E) p (fun y => x-y) := by
  have hp : 0 < p := by linarith [H.p_gt_one]
  have h := joint_lp_iterate hp (contractionPower_nonneg H hγ.1)
    ν (update grad γ) (measurable_update H.grad_measurable γ) (difference_update_moment H hγ.1)
    n (initialCoupling x piLaw) (initial_cost_finite hp x piLaw hpiLaw)
  rw [initial_lp] at h
  exact h

-- The actual marginal laws in the coupling in (14).
theorem stationary_coupling_marginals {γ : ℝ} (piLaw : ProbabilityMeasure E)
    (hpi : Stationary ν grad H.grad_measurable γ piLaw) (x : E) (n : ℕ) :
    let joint := jointIterates ν (update grad γ) (measurable_update H.grad_measurable γ) n
      (initialCoupling x piLaw)
    joint.map measurable_fst.aemeasurable =
      iterateLaw ν (update grad γ) (measurable_update H.grad_measurable γ) n (pointLaw x) ∧
    joint.map measurable_snd.aemeasurable = piLaw := by
  dsimp only
  constructor
  · rw [joint_iterates_fst, initialCoupling_fst]
  · rw [joint_iterates_snd, initialCoupling_snd]
    exact invariant_iterate ν (update grad γ) (measurable_update H.grad_measurable γ) piLaw hpi n

-- Rio (2009), moment inequality for a predictable vector and a
-- conditionally centered increment, as invoked in the paper's (55).
omit H in
axiom rio_martingale_increment {p : ℝ} (hp : 2 ≤ p)
    (piLaw : ProbabilityMeasure E) (ν : ProbabilityMeasure A)
    (u : E → E) (v : E × A → E)
    (hu : inLp ((piLaw : Measure E).prod (ν : Measure A)) p (fun w => u w.1))
    (hv : inLp ((piLaw : Measure E).prod (ν : Measure A)) p v)
    (hcenter : ∀ x, Integrable (fun z => v (x,z)) (ν : Measure A) ∧
      (∫ z, v (x,z) ∂(ν : Measure A)) = 0) :
    lp ((piLaw : Measure E).prod (ν : Measure A)) p (fun w => u w.1 + v w)^2 ≤
      lp ((piLaw : Measure E).prod (ν : Measure A)) p (fun w => u w.1)^2 +
      (p-1)*lp ((piLaw : Measure E).prod (ν : Measure A)) p v^2

-- (55): a stationary step satisfies the drift-plus-noise inequality.
theorem stationary_second_norm_bound [Nontrivial E] {γ : ℝ} (hp : 2 ≤ p) (hγ : 0 < γ)
    (hsmall : γ ≤ μ / ((6*p-5)*L^2))
    (hmzero : meanGradient ν grad star = 0)
    (piLaw : ProbabilityMeasure E) (hpiLaw : Stationary ν grad H.grad_measurable γ piLaw)
    (hpiLawLp : inLp (piLaw : Measure E) p id) :
    lp (piLaw : Measure E) p (fun x => x-star)^2 ≤
      (3*(p-1)*lp (ν : Measure A) p (fun z => grad (star,z))^2 / μ)*γ := by
  have hL : 0 < L := H.L_pos
  have hμ : 0 < μ := H.mu_pos
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  let P := (piLaw : Measure E).prod (ν : Measure A)
  let m := meanGradient ν grad
  have hm0 : m star = 0 := hmzero
  let R := lp (piLaw : Measure E) p (fun x => x-star)
  let B := lp (ν : Measure A) p (fun z => grad (star,z))
  have hR : 0 ≤ R := lp_nonneg p _
  have hB : 0 ≤ B := lp_nonneg p _
  have hX : inLp (piLaw : Measure E) p (fun x => x-star) := hpiLawLp.sub (memLp_const star)
  let r := 1-2*γ*μ+γ^2*L^2
  let u : E → E := fun x => x-star-γ • m x
  let noise : E × A → E := fun w => grad w - m w.1
  have hmnorm (x : E) : ‖m x‖ ≤ L*‖x-star‖ := by
    simpa [m, hm0] using mean_lipschitz H x star
  have hms (x : E) : μ*‖x-star‖^2 ≤ ⟪x-star,m x⟫ := by
    have h := H.strong_monotone x star
    change μ*‖x-star‖^2 ≤ ⟪m x-m star,x-star⟫ at h
    rw [hm0, sub_zero, real_inner_comm] at h
    exact h
  have hdet (x : E) : ‖u x‖^2 ≤ r*‖x-star‖^2 := by
    unfold u r
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hmnorm x) 2
    have hi := mul_le_mul_of_nonneg_left (hms x) (show 0 ≤ 2*γ by positivity)
    have hj := mul_le_mul_of_nonneg_left hsq (sq_nonneg γ)
    nlinarith
  have hr : 0 ≤ r := by
    obtain ⟨x,hx⟩ := exists_ne star
    have hpos : 0 < ‖x-star‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
    exact nonneg_of_mul_nonneg_left ((sq_nonneg ‖u x‖).trans (hdet x)) hpos
  have huBound (x : E) : ‖u x‖ ≤ Real.sqrt r * ‖x-star‖ := by
    have hh : (Real.sqrt r * ‖x-star‖)^2 = r*‖x-star‖^2 := by
      rw [mul_pow, Real.sq_sqrt hr]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ Real.sqrt r * ‖x-star‖)).mp
    rw [hh]
    exact hdet x
  have hU := conditionally_bounded_lp hp0 piLaw ν (fun w => u w.1)
    ((measurable_fst.sub measurable_const).sub (measurable_const.smul ((continuous_mean H).measurable.comp measurable_fst)))
    (fun x => Real.sqrt r * ‖x-star‖) (fun x => by positivity)
    (hX.norm.const_mul _) (fun x => by
      change inLp (ν : Measure A) p (fun _ => u x) ∧ lp (ν : Measure A) p (fun _ => u x) ≤ _
      exact ⟨memLp_const (u x), by rw [lp_const hp0]; exact huBound x⟩)
  have hULp : lp P p (fun w => u w.1) ≤ Real.sqrt r * R := by
    have h := hU.2
    rw [show (fun x => Real.sqrt r * ‖x-star‖) = (fun x => Real.sqrt r • ‖x-star‖) from rfl,
      lp_smul hp0 hX.norm, abs_of_nonneg (Real.sqrt_nonneg r), lp_norm hp0] at h
    exact h
  have hNoise (x : E) : inLp (ν : Measure A) p (fun z => noise (x,z)) ∧
      lp (ν : Measure A) p (fun z => noise (x,z)) ≤ 2*L*‖x-star‖ + B := by
    have hN : inLp (ν : Measure A) p (fun z => noise (x,z)) := by
      change inLp (ν : Measure A) p (fun z => grad (x,z)-m x)
      exact (grad_inLp H x).sub (memLp_const (m x))
    refine ⟨hN, ?_⟩
    have h := lp_add hp1 (grad_inLp H x) (memLp_const (-m x))
    rw [lp_const hp0, norm_neg] at h
    change lp (ν : Measure A) p (fun z => grad (x,z) + -m x) ≤ _ at h
    change lp (ν : Measure A) p (fun z => grad (x,z)-m x) ≤ _

    have hBnd : lp (ν : Measure A) p (fun z => grad (x,z)) + ‖m x‖ ≤ 2*L*‖x-star‖ + B := by
      dsimp [B]
      linarith [grad_lp_bound H x, hmnorm x]
    simpa only [sub_eq_add_neg] using h.trans hBnd
  have hV := conditionally_bounded_lp hp0 piLaw ν noise
    (H.grad_measurable.sub ((continuous_mean H).measurable.comp measurable_fst))
    (fun x => 2*L*‖x-star‖+B) (fun x => by positivity)
    ((hX.norm.const_mul _).add (memLp_const B)) hNoise
  have hVLp : lp P p noise ≤ 2*L*R+B := by
    have h := lp_add (ν := (piLaw : Measure E)) hp1 (hX.norm.const_mul (2*L)) (memLp_const B)
    rw [lp_const hp0, Real.norm_eq_abs, abs_of_nonneg hB] at h
    have h' := lp_smul (ν := (piLaw : Measure E)) hp0 hX.norm (2*L)
    rw [abs_of_pos (by positivity : 0 < 2*L), lp_norm hp0] at h'
    change lp (piLaw : Measure E) p (fun z => (2*L)*‖z-star‖) = 2*L*R at h'
    exact hV.2.trans (h.trans (by rw [h']))
  have hcenter (x : E) : Integrable (fun z => (-γ) • noise (x,z)) (ν : Measure A) ∧
      (∫ z, (-γ) • noise (x,z) ∂(ν : Measure A)) = 0 := by
    refine ⟨inLp_integrable hp1 ((hNoise x).1.const_smul _), ?_⟩
    rw [integral_smul]
    change (-γ) • (∫ z, grad (x,z)-m x ∂(ν : Measure A)) = 0
    rw [integral_sub (grad_integrable H x) (integrable_const _), integral_const]
    simp [m, meanGradient]
  have hRio := rio_martingale_increment hp piLaw ν u (fun w => (-γ) • noise w)
    hU.1 (hV.1.const_smul (-γ)) hcenter
  have hEq : (fun w => u w.1 + (-γ) • noise w) = (fun w => update grad γ w-star) := by
    ext w
    simp [u, noise, update, smul_sub]
    abel
  rw [hEq, lp_smul hp0 hV.1, abs_neg, abs_of_pos hγ] at hRio
  have hstat : Measure.map (update grad γ) P = (piLaw : Measure E) :=
    congrArg (fun q : ProbabilityMeasure E => (q : Measure E)) hpiLaw
  have hLpStat : lp P p (fun w => update grad γ w-star) = R := by
    change lp P p (fun w => update grad γ w-star) = lp (piLaw : Measure E) p (fun x => x-star)
    unfold lp moment
    rw [← integral_map (measurable_update H.grad_measurable γ).aemeasurable
      (show Measurable (fun x : E => ‖x-star‖^p) by fun_prop).aestronglyMeasurable, hstat]
  rw [hLpStat] at hRio
  have hUsq := pow_le_pow_left₀ (lp_nonneg p _) hULp 2
  rw [mul_pow, Real.sq_sqrt hr] at hUsq
  have hVsq := pow_le_pow_left₀ (lp_nonneg p noise) hVLp 2
  have hnoiseBound : lp P p noise^2 ≤ 6*L^2*R^2+3*B^2 := by
    nlinarith [sq_nonneg (L*R-B)]
  have hh := mul_le_mul_of_nonneg_left hnoiseBound (mul_nonneg (show 0 ≤ p-1 by linarith) (sq_nonneg γ))
  have hrec : R^2 ≤ (1-2*γ*μ+(6*p-5)*γ^2*L^2)*R^2+3*(p-1)*γ^2*B^2 := by
    unfold r at hUsq
    nlinarith
  have hγbound := (le_div_iff₀ (mul_pos (show 0 < 6*p-5 by linarith) (sq_pos_of_pos hL))).mp hsmall
  have hfactor : γ*μ ≤ 2*γ*μ-(6*p-5)*γ^2*L^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hγbound hγ.le]
  have hfin := mul_le_mul_of_nonneg_right hfactor (sq_nonneg R)
  have hbound : γ*μ*R^2 ≤ 3*(p-1)*γ^2*B^2 := by nlinarith
  change R^2 ≤ (3*(p-1)*B^2/μ)*γ
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hμ).mpr
  by_contra! hn
  have hh' := mul_lt_mul_of_pos_left hn hγ
  nlinarith

end SGD
