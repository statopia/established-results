import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403

-- External DAG node: ext_model_10 (AXIOM)
example : Prop := (open scoped BigOperators NNReal in (open Filter Topology MeasureTheory ProbabilityTheory Statlib.Imported in (∀ (delta eps : ℝ) (hDelta : 0 < delta) (hEpsPos : 0 < eps) (hEpsLt : eps < 1)
    (n p : ℕ → ℕ) (hnPos : ∀ m : ℕ, 0 < n m) (hpPos : ∀ m : ℕ, 0 < p m)
    (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta))
    (prior : Measure ℝ) (hPrior : LassoPrior eps prior)
    (sigma : ℝ≥0) (hSigma : 0 < sigma) (lam : ℝ) (hLam : 0 < lam)
    (fitPath : ∀ m : ℕ, LassoPath (n m) (p m))
    (alpha tauStar : ℝ) (hAlpha : 0 < alpha) (hTauStar : 0 < tauStar)
    (hDomain : (1 / delta) * (∫ w : ℝ, (max (|w| - alpha) 0)^2 ∂(gaussianReal 0 1)) < 1)
    (hFixed : tauStar ^ 2 = (sigma : ℝ)^2 + (1 / delta) *
      (∫ bw : ℝ × ℝ,
        (let v := bw.1 + tauStar * bw.2
         Real.sign v * max (|v| - alpha * tauStar) 0 - bw.1)^2
        ∂(prior.prod (gaussianReal 0 1))))
    (hCalibrate : lam = alpha * tauStar * (1 - (1 / delta) *
      (prior.prod (gaussianReal 0 1)).real
        {bw : ℝ × ℝ | |bw.1 + tauStar * bw.2| > alpha * tauStar}))
    (tau : ℕ → ℝ) (hTau : ∀ t : ℕ, 0 < tau t)
    (hTauInit : (tau 0)^2 = (sigma : ℝ)^2 + (∫ b : ℝ, b^2 ∂prior) / delta)
    (hTauStep : ∀ t : ℕ, (tau (t + 1))^2 = (sigma : ℝ)^2 + (1 / delta) *
      (∫ bw : ℝ × ℝ,
        (let v := bw.1 + tau t * bw.2
         Real.sign v * max (|v| - alpha * tau t) 0 - bw.1)^2
        ∂(prior.prod (gaussianReal 0 1))))
    (x : ∀ m : ℕ, LassoSample (n m) (p m) → ℕ → LassoVec (p m))
    (r : ∀ m : ℕ, LassoSample (n m) (p m) → ℕ → LassoVec (n m))
    (hxInit : ∀ (m : ℕ) (s : LassoSample (n m) (p m)), x m s 0 = 0)
    (hrInit : ∀ (m : ℕ) (s : LassoSample (n m) (p m)), r m s 0 = lassoResponse s)
    (hStep : ∀ (m : ℕ) (s : LassoSample (n m) (p m)) (t : ℕ),
      let v : LassoVec (p m) := fun j : Fin (p m) =>
        x m s t j + ∑ i : Fin (n m), s.1 i j * r m s t i
      (∀ j : Fin (p m), x m s (t + 1) j =
        Real.sign (v j) * max (|v j| - alpha * tau t) 0) ∧
      (∀ i : Fin (n m), r m s (t + 1) i =
        lassoResponse s i - (∑ j : Fin (p m), s.1 i j * x m s (t + 1) j) +
        ((p m : ℝ) / (n m : ℝ)) * r m s t i *
          ((1 / (p m : ℝ)) * ∑ j : Fin (p m),
            (if |v j| > alpha * tau t then (1 : ℝ) else 0)))),
    ∀ h : ℝ, 0 < h →
      Tendsto (fun t : ℕ => Filter.limsup (fun m : ℕ =>
        (lassoWorkingLaw (n m) (p m) prior sigma).real
          {s : LassoSample (n m) (p m) |
            (1 / (p m : ℝ)) * (∑ j : Fin (p m),
              (x m s t j - (fitPath m).fit s.1 (lassoResponse s) lam j)^2) > h})
        atTop) atTop (𝓝 (0 : ℝ)))))
axiom ext_theorem_1_8_of_3_6a906ddb : (open scoped BigOperators NNReal in (open Filter Topology MeasureTheory ProbabilityTheory Statlib.Imported in (∀ (delta eps : ℝ) (hDelta : 0 < delta) (hEpsPos : 0 < eps) (hEpsLt : eps < 1)
    (n p : ℕ → ℕ) (hnPos : ∀ m : ℕ, 0 < n m) (hpPos : ∀ m : ℕ, 0 < p m)
    (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta))
    (prior : Measure ℝ) (hPrior : LassoPrior eps prior)
    (sigma : ℝ≥0) (hSigma : 0 < sigma) (lam : ℝ) (hLam : 0 < lam)
    (fitPath : ∀ m : ℕ, LassoPath (n m) (p m))
    (alpha tauStar : ℝ) (hAlpha : 0 < alpha) (hTauStar : 0 < tauStar)
    (hDomain : (1 / delta) * (∫ w : ℝ, (max (|w| - alpha) 0)^2 ∂(gaussianReal 0 1)) < 1)
    (hFixed : tauStar ^ 2 = (sigma : ℝ)^2 + (1 / delta) *
      (∫ bw : ℝ × ℝ,
        (let v := bw.1 + tauStar * bw.2
         Real.sign v * max (|v| - alpha * tauStar) 0 - bw.1)^2
        ∂(prior.prod (gaussianReal 0 1))))
    (hCalibrate : lam = alpha * tauStar * (1 - (1 / delta) *
      (prior.prod (gaussianReal 0 1)).real
        {bw : ℝ × ℝ | |bw.1 + tauStar * bw.2| > alpha * tauStar}))
    (tau : ℕ → ℝ) (hTau : ∀ t : ℕ, 0 < tau t)
    (hTauInit : (tau 0)^2 = (sigma : ℝ)^2 + (∫ b : ℝ, b^2 ∂prior) / delta)
    (hTauStep : ∀ t : ℕ, (tau (t + 1))^2 = (sigma : ℝ)^2 + (1 / delta) *
      (∫ bw : ℝ × ℝ,
        (let v := bw.1 + tau t * bw.2
         Real.sign v * max (|v| - alpha * tau t) 0 - bw.1)^2
        ∂(prior.prod (gaussianReal 0 1))))
    (x : ∀ m : ℕ, LassoSample (n m) (p m) → ℕ → LassoVec (p m))
    (r : ∀ m : ℕ, LassoSample (n m) (p m) → ℕ → LassoVec (n m))
    (hxInit : ∀ (m : ℕ) (s : LassoSample (n m) (p m)), x m s 0 = 0)
    (hrInit : ∀ (m : ℕ) (s : LassoSample (n m) (p m)), r m s 0 = lassoResponse s)
    (hStep : ∀ (m : ℕ) (s : LassoSample (n m) (p m)) (t : ℕ),
      let v : LassoVec (p m) := fun j : Fin (p m) =>
        x m s t j + ∑ i : Fin (n m), s.1 i j * r m s t i
      (∀ j : Fin (p m), x m s (t + 1) j =
        Real.sign (v j) * max (|v j| - alpha * tau t) 0) ∧
      (∀ i : Fin (n m), r m s (t + 1) i =
        lassoResponse s i - (∑ j : Fin (p m), s.1 i j * x m s (t + 1) j) +
        ((p m : ℝ) / (n m : ℝ)) * r m s t i *
          ((1 / (p m : ℝ)) * ∑ j : Fin (p m),
            (if |v j| > alpha * tau t then (1 : ℝ) else 0)))),
    ∀ h : ℝ, 0 < h →
      Tendsto (fun t : ℕ => Filter.limsup (fun m : ℕ =>
        (lassoWorkingLaw (n m) (p m) prior sigma).real
          {s : LassoSample (n m) (p m) |
            (1 / (p m : ℝ)) * (∑ j : Fin (p m),
              (x m s t j - (fitPath m).fit s.1 (lassoResponse s) lam j)^2) > h})
        atTop) atTop (𝓝 (0 : ℝ)))))

