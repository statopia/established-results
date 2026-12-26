import Stationary
import Boundary
import Model
import LowerMoments
import Composition

open scoped RealInnerProductSpace ENNReal NNReal Topology
open Set Filter Real MeasureTheory

noncomputable section
namespace SGD

variable {A E : Type*} [MeasurableSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [Nontrivial E]

-- Geometric moment contraction (Theorem 1, arXiv:2610.20894v1).
-- Admissibility is precisely the strict step-size range (10)–(11):
-- see large_limit_iff and small_limit_iff.
theorem theorem1 {ν : ProbabilityMeasure A} {loss : E × A → ℝ}
    {grad : E × A → E} {star : E} {p μ L : ℝ}
    (H : Assumptions ν loss grad star p μ L) :
    (∀ γ : ℝ, (0 < γ ∧ γ < stepLimit p μ L) →
      0 ≤ rho p μ L γ ∧ rho p μ L γ < 1 ∧
      (rho p μ L γ)^p = contractionPower p μ L γ ∧
      (∀ x y : E, lp (ν : Measure A) p (fun z => update grad γ (x,z)-update grad γ (y,z))
        ≤ rho p μ L γ * ‖x-y‖) ∧
      ∃ piLaw : ProbabilityMeasure E,
        Stationary ν grad H.grad_measurable γ piLaw ∧
        (∀ σ, Stationary ν grad H.grad_measurable γ σ → σ = piLaw) ∧
        inLp (piLaw : Measure E) p id ∧
        (∀ x : E, Tendsto (fun n => iterateLaw ν (update grad γ)
          (measurable_update H.grad_measurable γ) n (pointLaw x)) atTop (𝓝 piLaw)) ∧
        (∀ (x : E) (n : ℕ),
          let joint := jointIterates ν (update grad γ) (measurable_update H.grad_measurable γ) n (initialCoupling x piLaw)
          joint.map measurable_fst.aemeasurable = iterateLaw ν (update grad γ) (measurable_update H.grad_measurable γ) n (pointLaw x) ∧
          joint.map measurable_snd.aemeasurable = piLaw) ∧
        (∀ (x : E) (n : ℕ), lp (jointIterates ν (update grad γ)
          (measurable_update H.grad_measurable γ) n (initialCoupling x piLaw) : Measure (E×E))
          p difference ≤ (rho p μ L γ)^n * ((∫ y, ‖x-y‖^p ∂(piLaw : Measure E))^(1/p)))) ∧
    (2 ≤ p → ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
      ∀ γ : ℝ, 0 < γ → γ < δ →
        ∀ piLaw : ProbabilityMeasure E,
          Stationary ν grad H.grad_measurable γ piLaw →
          lp (piLaw : Measure E) p (fun x => x-star)^2 ≤ C*γ) := by
  have hp0 : 0 < p := by linarith [H.p_gt_one]
  constructor
  · intro γ hγ
    have hadm := (stepLimit_iff H.p_gt_one H.mu_pos H.L_pos).mpr hγ
    have hq := contractionPower_nonneg H hγ.1
    have hρ : 0 ≤ rho p μ L γ := Real.rpow_nonneg hq _
    have hρlt : rho p μ L γ < 1 := by
      unfold rho
      simpa using Real.rpow_lt_rpow hq hadm.2 (show 0 < 1/p by positivity)
    have hρpow : (rho p μ L γ)^p = contractionPower p μ L γ := by
      unfold rho
      rw [one_div, Real.rpow_inv_rpow hq hp0.ne']
    refine ⟨hρ,hρlt,hρpow,one_step_lp H hγ.1,?_⟩
    obtain ⟨piLaw,hpi,huniq,hconv,hLp⟩ := exists_stationary H hadm
    exact ⟨piLaw,hpi,huniq,hLp,hconv,stationary_coupling_marginals H piLaw hpi,stationary_coupling H hadm piLaw hLp⟩
  · intro hp
    refine ⟨3*(p-1)*lp (ν : Measure A) p (fun z => grad (star,z))^2/μ,
      min (stepLimit p μ L) (μ/((6*p-5)*L^2)), ?_, ?_, ?_⟩
    · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith : 0 ≤ p-1)) (sq_nonneg _)) H.mu_pos.le
    · exact lt_min (stepLimit_pos H.p_gt_one H.mu_pos H.L_pos)
        (div_pos H.mu_pos (mul_pos (by linarith) (sq_pos_of_pos H.L_pos)))
    · intro γ hγ hδ piLaw hpi
      have hadm := (stepLimit_iff H.p_gt_one H.mu_pos H.L_pos).mpr ⟨hγ,hδ.trans_le (min_le_left _ _)⟩
      obtain ⟨piLaw', hpi', huniq, _, hLp⟩ := exists_stationary H hadm
      have he := huniq piLaw hpi
      subst piLaw
      exact stationary_second_norm_bound H hp hγ (hδ.le.trans (min_le_right _ _)) (mean_at_minimum H) piLaw' hpi' hLp

-- The finite-dimensional statement in the paper, with d > 0.
theorem theorem1_euclidean {d : ℕ} [NeZero d] {ν : ProbabilityMeasure A}
    {loss : EuclideanSpace ℝ (Fin d) × A → ℝ}
    {grad : EuclideanSpace ℝ (Fin d) × A → EuclideanSpace ℝ (Fin d)}
    {star : EuclideanSpace ℝ (Fin d)} {p μ L : ℝ}
    (H : Assumptions ν loss grad star p μ L) :
    let E := EuclideanSpace ℝ (Fin d)
    (∀ γ : ℝ, (0 < γ ∧ γ < stepLimit p μ L) →
      0 ≤ rho p μ L γ ∧ rho p μ L γ < 1 ∧
      (rho p μ L γ)^p = contractionPower p μ L γ ∧
      (∀ x y : E, lp (ν : Measure A) p (fun z => update grad γ (x,z)-update grad γ (y,z))
        ≤ rho p μ L γ * ‖x-y‖) ∧
      ∃ piLaw : ProbabilityMeasure E,
        Stationary ν grad H.grad_measurable γ piLaw ∧
        (∀ σ, Stationary ν grad H.grad_measurable γ σ → σ = piLaw) ∧
        inLp (piLaw : Measure E) p id ∧
        (∀ x : E, Tendsto (fun n => iterateLaw ν (update grad γ)
          (measurable_update H.grad_measurable γ) n (pointLaw x)) atTop (𝓝 piLaw)) ∧
        (∀ (x : E) (n : ℕ),
          let joint := jointIterates ν (update grad γ) (measurable_update H.grad_measurable γ) n (initialCoupling x piLaw)
          joint.map measurable_fst.aemeasurable = iterateLaw ν (update grad γ) (measurable_update H.grad_measurable γ) n (pointLaw x) ∧
          joint.map measurable_snd.aemeasurable = piLaw) ∧
        (∀ (x : E) (n : ℕ), lp (jointIterates ν (update grad γ)
          (measurable_update H.grad_measurable γ) n (initialCoupling x piLaw) : Measure (E×E))
          p difference ≤ (rho p μ L γ)^n * ((∫ y, ‖x-y‖^p ∂(piLaw : Measure E))^(1/p)))) ∧
    (2 ≤ p → ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
      ∀ γ : ℝ, 0 < γ → γ < δ →
        ∀ piLaw : ProbabilityMeasure E,
          Stationary ν grad H.grad_measurable γ piLaw →
          lp (piLaw : Measure E) p (fun x => x-star)^2 ≤ C*γ) := by
  exact theorem1 (E := EuclideanSpace ℝ (Fin d)) H

#print axioms theorem1
#print axioms theorem1_euclidean

end SGD
