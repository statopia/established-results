import Contraction

open scoped RealInnerProductSpace ENNReal NNReal Topology
open Set Filter Real MeasureTheory
noncomputable section
set_option maxHeartbeats 80000
namespace SGD

variable {A E : Type*} [MeasurableSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def meanGradient (ν : ProbabilityMeasure A) (grad : E × A → E) (x : E) : E :=
  ∫ z, grad (x,z) ∂(ν : Measure A)

def update (grad : E × A → E) (γ : ℝ) (v : E × A) : E := v.1 - γ • grad v

theorem measurable_update {grad : E × A → E} (hg : Measurable grad) (γ : ℝ) :
    Measurable (update grad γ) := measurable_fst.sub (measurable_const.smul hg)

-- Equation (1) and Assumptions 1 and 2.  The real-valued expected loss
-- is represented by a Bochner integral, which requires integrability.
structure Assumptions (ν : ProbabilityMeasure A) (loss : E × A → ℝ)
    (grad : E × A → E) (star : E) (p μ L : ℝ) : Prop where
  loss_measurable : Measurable loss
  grad_measurable : Measurable grad
  loss_integrable : ∀ x : E, Integrable (fun z => loss (x,z)) (ν : Measure A)
  gradient : ∀ (x : E) (z : A), HasFDerivAt (fun y => loss (y,z)) (innerSL ℝ (grad (x,z))) x
  gradient_continuous : ∀ z : A, Continuous (fun x => grad (x,z))
  minimum : ∀ x : E, (∫ z, loss (star,z) ∂(ν : Measure A)) ≤ ∫ z, loss (x,z) ∂(ν : Measure A)
  p_gt_one : 1 < p
  mu_pos : 0 < μ
  L_pos : 0 < L
  strong_monotone : ∀ x y : E,
    μ*‖x-y‖^2 ≤ ⟪meanGradient ν grad x - meanGradient ν grad y, x-y⟫
  base_moment : inLp (ν : Measure A) p (fun z => grad (star,z))
  difference_moment : ∀ x y : E, inLp (ν : Measure A) p (fun z => grad (x,z)-grad (y,z))
  stochastic_lipschitz : ∀ x y : E,
    lp (ν : Measure A) p (fun z => grad (x,z)-grad (y,z)) ≤ L*‖x-y‖

variable {ν : ProbabilityMeasure A} {loss : E × A → ℝ} {grad : E × A → E}
variable {star : E} {p μ L : ℝ}
variable (H : Assumptions ν loss grad star p μ L)
include H

theorem grad_inLp (x : E) : inLp (ν : Measure A) p (fun z => grad (x,z)) := by
  have h : inLp (ν : Measure A) p (fun z => (grad (x,z)-grad (star,z))+grad (star,z)) := (H.difference_moment x star).add H.base_moment
  simpa only [sub_add_cancel] using h

theorem grad_integrable (x : E) : Integrable (fun z => grad (x,z)) (ν : Measure A) :=
  inLp_integrable H.p_gt_one.le (grad_inLp H x)

theorem mean_diff (x y : E) :
    meanGradient ν grad x - meanGradient ν grad y =
      ∫ z, grad (x,z)-grad (y,z) ∂(ν : Measure A) := by
  symm
  exact integral_sub (grad_integrable H x) (grad_integrable H y)

theorem mean_lipschitz (x y : E) :
    ‖meanGradient ν grad x - meanGradient ν grad y‖ ≤ L*‖x-y‖ := by
  rw [mean_diff H]
  exact (mean_norm_le_lp H.p_gt_one.le (H.difference_moment x y)).trans (H.stochastic_lipschitz x y)

theorem continuous_mean : Continuous (meanGradient ν grad) := by
  have hl : LipschitzWith ⟨L,H.L_pos.le⟩ (meanGradient ν grad) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [dist_eq_norm] using mean_lipschitz H x y
  exact hl.continuous

theorem grad_lp_bound (x : E) :
    lp (ν : Measure A) p (fun z => grad (x,z)) ≤
      L*‖x-star‖ + lp (ν : Measure A) p (fun z => grad (star,z)) := by
  have h := lp_add H.p_gt_one.le (H.difference_moment x star) H.base_moment
  simp only [sub_add_cancel] at h
  linarith [H.stochastic_lipschitz x star]

theorem difference_update_moment {γ : ℝ} (hγ : 0 < γ) (x y : E) :
    inLp (ν : Measure A) p (fun z => update grad γ (x,z)-update grad γ (y,z)) ∧
    moment (ν : Measure A) p (fun z => update grad γ (x,z)-update grad γ (y,z)) ≤
      contractionPower p μ L γ * ‖x-y‖^p := by
  let f : A → E := fun z => (-γ) • (grad (x,z)-grad (y,z))
  have hf : inLp (ν : Measure A) p f := (H.difference_moment x y).const_smul (-γ)
  have heq : (fun z => update grad γ (x,z)-update grad γ (y,z)) =
    (fun z => (x-y)+f z) := by
    ext z
    simp only [update, f, neg_smul, smul_sub]
    abel
  rw [heq]
  have hsum : inLp (ν : Measure A) p (fun z => (x-y)+f z) := (memLp_const (x-y)).add hf
  refine ⟨hsum, ?_⟩
  by_cases hxy : x = y
  · subst y
    simp [f, moment, Real.zero_rpow (show p ≠ 0 by linarith [H.p_gt_one])]
  have hb : lp (ν : Measure A) p f ≤ γ*L*‖x-y‖ := by
    dsimp [f]
    rw [lp_smul (by linarith [H.p_gt_one]) (H.difference_moment x y), abs_neg, abs_of_pos hγ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (H.stochastic_lipschitz x y) hγ.le
  have hmean : ⟪x-y, ∫ z, f z ∂(ν : Measure A)⟫ ≤ -μ*γ*‖x-y‖^2 := by
    dsimp [f]
    rw [integral_smul, ← mean_diff H, inner_smul_right, real_inner_comm (meanGradient ν grad x - meanGradient ν grad y) (x-y)]
    have hh := H.strong_monotone x y
    have := mul_le_mul_of_nonpos_left hh (show -γ ≤ 0 by linarith)
    linarith
  rcases lt_or_ge p 2 with hp | hp
  · exact contraction_small_moment H.p_gt_one hp H.mu_pos H.L_pos hγ _ (sub_ne_zero.mpr hxy) f hf hb hmean
  · exact contraction_large_moment hp H.mu_pos H.L_pos hγ _ (sub_ne_zero.mpr hxy) f hf hb hmean

-- Nonnegativity of (13) for a nonzero-dimensional parameter space.
theorem contractionPower_nonneg [Nontrivial E] {γ : ℝ} (hγ : 0 < γ) :
    0 ≤ contractionPower p μ L γ := by
  obtain ⟨x,hx⟩ := exists_ne (0:E)
  have h := (difference_update_moment H hγ x 0).2
  have hpos : 0 < ‖x-(0:E)‖^p := Real.rpow_pos_of_pos (by simpa using norm_pos_iff.mpr hx) _
  exact nonneg_of_mul_nonneg_left ((moment_nonneg p _).trans h) hpos

theorem one_step_lp [Nontrivial E] {γ : ℝ} (hγ : 0 < γ) (x y : E) :
    lp (ν : Measure A) p (fun z => update grad γ (x,z)-update grad γ (y,z)) ≤
      rho p μ L γ * ‖x-y‖ := by
  have hq := contractionPower_nonneg H hγ
  have hp0 : 0 < p := by linarith [H.p_gt_one]
  apply (lp_le_iff_moment_le hp0 (by unfold rho; positivity) _).mpr
  rw [Real.mul_rpow (by unfold rho; positivity) (norm_nonneg _), rho, one_div,
    Real.rpow_inv_rpow hq hp0.ne']
  exact (difference_update_moment H hγ x y).2

theorem base_displacement {γ : ℝ} :
    inLp (ν : Measure A) p (fun z => update grad γ (star,z)-star) := by
  have he : (fun z => update grad γ (star,z)-star) = (fun z => (-γ) • grad (star,z)) := by
    ext z
    simp [update]
  rw [he]
  exact H.base_moment.const_smul (-γ)


end SGD
