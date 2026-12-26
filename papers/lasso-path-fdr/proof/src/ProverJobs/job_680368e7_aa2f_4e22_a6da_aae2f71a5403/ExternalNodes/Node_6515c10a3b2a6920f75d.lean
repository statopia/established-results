import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403

-- External DAG node: ext_model_1 (AXIOM)
example : Prop := (open scoped NNReal in (open Filter Topology MeasureTheory ProbabilityTheory Statlib.Imported in (∀ (delta eps : ℝ) (hDelta : 0 < delta)
    (hEpsPos : 0 < eps) (hEpsLt : eps < 1)
    (n p : ℕ → ℕ) (hnPos : ∀ m : ℕ, 0 < n m) (hpPos : ∀ m : ℕ, 0 < p m)
    (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta))
    (prior : Measure ℝ) (hPrior : LassoPrior eps prior)
    (sigma : ℝ≥0) (hSigma : 0 < sigma)
    (fitPath : ∀ m : ℕ, LassoPath (n m) (p m))
    (lam : ℝ) (hLam : 0 < lam),
    let normal := gaussianReal 0 1
    let joint := prior.prod normal
    let nonzeroPrior := (ENNReal.ofReal eps)⁻¹ • prior.restrict {b : ℝ | b ≠ 0}
    let soft := fun (t x : ℝ) => Real.sign x * max (|x| - t) 0
    let law := fun m : ℕ => lassoWorkingLaw (n m) (p m) prior sigma
    let fitted := fun (m : ℕ) (s : LassoSample (n m) (p m)) =>
      (fitPath m).fit s.1 (lassoResponse s) lam
    let isAlphaZero := fun (x : ℝ) =>
      (1 + x ^ 2) * lassoPhi (-x) - x * lassoPhiDensity x = delta / 2
    ∃ alphaZero : ℝ, isAlphaZero alphaZero ∧
      (∀ x : ℝ, isAlphaZero x → x = alphaZero) ∧
      let state := fun (a t : ℝ) =>
        0 < t ∧ max alphaZero 0 < a ∧
        t ^ 2 = (sigma : ℝ) ^ 2 + delta⁻¹ *
          (∫ bw : ℝ × ℝ, (soft (a * t) (bw.1 + t * bw.2) - bw.1) ^ 2 ∂joint) ∧
        lam = a * t * (1 - delta⁻¹ * joint.real
          {bw : ℝ × ℝ | a * t < |bw.1 + t * bw.2|})
      ∃ alpha tau : ℝ, state alpha tau ∧
        (∀ a t : ℝ, state a t → a = alpha ∧ t = tau) ∧
        let fd := 2 * (1 - eps) * lassoPhi (-alpha)
        let td := eps * (nonzeroPrior.prod normal).real
          {bw : ℝ × ℝ | alpha * tau < |bw.1 + tau * bw.2|}
        (∀ r : ℝ, 0 < r → Tendsto (fun m : ℕ => (law m).real
          {s : LassoSample (n m) (p m) |
            r ≤ |((lassoSupport (fitted m s) \ lassoSupport s.2.1).card : ℝ) /
              (p m : ℝ) - fd|}) atTop (𝓝 (0 : ℝ))) ∧
        (∀ r : ℝ, 0 < r → Tendsto (fun m : ℕ => (law m).real
          {s : LassoSample (n m) (p m) |
            r ≤ |((lassoSupport (fitted m s) ∩ lassoSupport s.2.1).card : ℝ) /
              (p m : ℝ) - td|}) atTop (𝓝 (0 : ℝ))))))
axiom ext_lemma_a_1_fixed_penalty_discovery_limits_theorem_6515c10a : (open scoped NNReal in (open Filter Topology MeasureTheory ProbabilityTheory Statlib.Imported in (∀ (delta eps : ℝ) (hDelta : 0 < delta)
    (hEpsPos : 0 < eps) (hEpsLt : eps < 1)
    (n p : ℕ → ℕ) (hnPos : ∀ m : ℕ, 0 < n m) (hpPos : ∀ m : ℕ, 0 < p m)
    (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta))
    (prior : Measure ℝ) (hPrior : LassoPrior eps prior)
    (sigma : ℝ≥0) (hSigma : 0 < sigma)
    (fitPath : ∀ m : ℕ, LassoPath (n m) (p m))
    (lam : ℝ) (hLam : 0 < lam),
    let normal := gaussianReal 0 1
    let joint := prior.prod normal
    let nonzeroPrior := (ENNReal.ofReal eps)⁻¹ • prior.restrict {b : ℝ | b ≠ 0}
    let soft := fun (t x : ℝ) => Real.sign x * max (|x| - t) 0
    let law := fun m : ℕ => lassoWorkingLaw (n m) (p m) prior sigma
    let fitted := fun (m : ℕ) (s : LassoSample (n m) (p m)) =>
      (fitPath m).fit s.1 (lassoResponse s) lam
    let isAlphaZero := fun (x : ℝ) =>
      (1 + x ^ 2) * lassoPhi (-x) - x * lassoPhiDensity x = delta / 2
    ∃ alphaZero : ℝ, isAlphaZero alphaZero ∧
      (∀ x : ℝ, isAlphaZero x → x = alphaZero) ∧
      let state := fun (a t : ℝ) =>
        0 < t ∧ max alphaZero 0 < a ∧
        t ^ 2 = (sigma : ℝ) ^ 2 + delta⁻¹ *
          (∫ bw : ℝ × ℝ, (soft (a * t) (bw.1 + t * bw.2) - bw.1) ^ 2 ∂joint) ∧
        lam = a * t * (1 - delta⁻¹ * joint.real
          {bw : ℝ × ℝ | a * t < |bw.1 + t * bw.2|})
      ∃ alpha tau : ℝ, state alpha tau ∧
        (∀ a t : ℝ, state a t → a = alpha ∧ t = tau) ∧
        let fd := 2 * (1 - eps) * lassoPhi (-alpha)
        let td := eps * (nonzeroPrior.prod normal).real
          {bw : ℝ × ℝ | alpha * tau < |bw.1 + tau * bw.2|}
        (∀ r : ℝ, 0 < r → Tendsto (fun m : ℕ => (law m).real
          {s : LassoSample (n m) (p m) |
            r ≤ |((lassoSupport (fitted m s) \ lassoSupport s.2.1).card : ℝ) /
              (p m : ℝ) - fd|}) atTop (𝓝 (0 : ℝ))) ∧
        (∀ r : ℝ, 0 < r → Tendsto (fun m : ℕ => (law m).real
          {s : LassoSample (n m) (p m) |
            r ≤ |((lassoSupport (fitted m s) ∩ lassoSupport s.2.1).card : ℝ) /
              (p m : ℝ) - td|}) atTop (𝓝 (0 : ℝ))))))

