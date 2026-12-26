import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403

-- External DAG node: ext_model_11 (AXIOM)
example : Prop := (open Filter Topology MeasureTheory ProbabilityTheory Statlib.Imported in (open scoped BigOperators NNReal in (∀ {Omega : Type*} [MeasurableSpace Omega] (mu : Measure Omega) [IsProbabilityMeasure mu]
    (n p : ℕ → ℕ) (hn : ∀ m : ℕ, 0 < n m) (hp : ∀ m : ℕ, 0 < p m)
    (hpInf : Tendsto p atTop atTop) (delta : ℝ) (hd : 0 < delta)
    (hr : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta))
    (A : ∀ m : ℕ, Omega → LassoDesign (n m) (p m))
    (hAm : ∀ m : ℕ, Measurable (A m))
    (hA : ∀ m : ℕ, Measure.map (A m) mu = Measure.pi (fun _ : Fin (n m) =>
      Measure.pi (fun _ : Fin (p m) => gaussianReal 0 ((n m : ℝ≥0)⁻¹))))
    (hCols : ∀ᵐ omega ∂mu,
      (Tendsto (fun m : ℕ => ⨆ j : Fin (p m), Real.sqrt (∑ i : Fin (n m), (A m omega i j)^2)) atTop (𝓝 1)) ∧
      (Tendsto (fun m : ℕ => ⨅ j : Fin (p m), Real.sqrt (∑ i : Fin (n m), (A m omega i j)^2)) atTop (𝓝 1)))
    (x0 : ∀ m : ℕ, LassoVec (p m)) (w : ∀ m : ℕ, LassoVec (n m))
    (px pw : Measure ℝ) [IsProbabilityMeasure px] [IsProbabilityMeasure pw]
    (hx2 : Integrable (fun a : ℝ => a^2) px) (hw2 : Integrable (fun a : ℝ => a^2) pw)
    (hxWeak : ∀ f : BoundedContinuousFunction ℝ ℝ,
       Tendsto (fun m : ℕ => (∑ j : Fin (p m), f (x0 m j)) / (p m : ℝ)) atTop (𝓝 (∫ a, f a ∂px)))
    (hwWeak : ∀ f : BoundedContinuousFunction ℝ ℝ,
       Tendsto (fun m : ℕ => (∑ i : Fin (n m), f (w m i)) / (n m : ℝ)) atTop (𝓝 (∫ a, f a ∂pw)))
    (hxMom : Tendsto (fun m : ℕ => (∑ j : Fin (p m), (x0 m j)^2) / (p m : ℝ)) atTop (𝓝 (∫ a, a^2 ∂px)))
    (hwMom : Tendsto (fun m : ℕ => (∑ i : Fin (n m), (w m i)^2) / (n m : ℝ)) atTop (𝓝 (∫ a, a^2 ∂pw)))
    (hxNonzero : 0 < px {a : ℝ | a ≠ 0})
    (sigmaSq : ℝ) (hSigma : sigmaSq = ∫ a, a^2 ∂pw) (hSigmaPos : 0 < sigmaSq)
    (lam alpha alphaMin : ℝ) (hlam : 0 < lam)
    (hRoot : (1 + alphaMin^2) * lassoPhi (-alphaMin) - alphaMin * lassoPhiDensity alphaMin = delta / 2)
    (hAlpha : max alphaMin 0 < alpha)
    (tau : ℕ → ℝ) (hTauPos : ∀ s : ℕ, 0 < tau s)
    (hTauInit : (tau 0)^2 = sigmaSq + (∫ a, a^2 ∂px) / delta)
    (eta : ℝ → ℝ → ℝ) (hEta : ∀ u th : ℝ, eta u th = (if u < 0 then -1 else if 0 < u then 1 else 0) * max (|u| - th) 0)
    (etaD : ℝ → ℝ → ℝ) (hEtaD : ∀ u th : ℝ, etaD u th = if th < |u| then 1 else 0)
    (hTauStep : ∀ s : ℕ, (tau (s+1))^2 = sigmaSq +
      (∫ b : ℝ × ℝ, (eta (b.1 + tau s * b.2) (alpha * tau s) - b.1)^2 ∂(px.prod (gaussianReal 0 1))) / delta)
    (tauStar : ℝ) (hTauStarPos : 0 < tauStar) (hTauLim : Tendsto tau atTop (𝓝 tauStar))
    (hTauStar : tauStar^2 = sigmaSq +
      (∫ b : ℝ × ℝ, (eta (b.1 + tauStar * b.2) (alpha * tauStar) - b.1)^2 ∂(px.prod (gaussianReal 0 1))) / delta)
    (hCal : lam = alpha * tauStar * (1 -
      (∫ b : ℝ × ℝ, etaD (b.1 + tauStar * b.2) (alpha * tauStar) ∂(px.prod (gaussianReal 0 1))) / delta))
    (x : ∀ m : ℕ, ℕ → Omega → LassoVec (p m)) (z : ∀ m : ℕ, ℕ → Omega → LassoVec (n m))
    (hInitX : ∀ (m : ℕ) (omega : Omega), x m 0 omega = 0)
    (hInitZ : ∀ (m : ℕ) (omega : Omega), z m 0 omega = lassoResponse (A m omega, (x0 m, w m)))
    (hStepX : ∀ (m s : ℕ) (omega : Omega) (j : Fin (p m)), x m (s+1) omega j =
      eta (x m s omega j + ∑ i : Fin (n m), A m omega i j * z m s omega i) (alpha * tau s))
    (hStepZ : ∀ (m s : ℕ) (omega : Omega) (i : Fin (n m)), z m (s+1) omega i =
      lassoResponse (A m omega, (x0 m, w m)) i - (∑ j : Fin (p m), A m omega i j * x m (s+1) omega j) +
      ((p m : ℝ) / (n m : ℝ)) * z m s omega i *
        ((∑ j : Fin (p m), etaD (x m s omega j + ∑ k : Fin (n m), A m omega k j * z m s omega k) (alpha * tau s)) / (p m : ℝ)))
    (t : ℕ) (ht : 1 ≤ t) (gamma : ℝ) (hg : 0 < gamma) (hg1 : gamma < 1),
    let th := alpha * tau (t-1)
    let input := fun (m : ℕ) (omega : Omega) (j : Fin (p m)) =>
      x m (t-1) omega j + ∑ i : Fin (n m), A m omega i j * z m (t-1) omega i
    let h := fun (m : ℕ) (omega : Omega) (j : Fin (p m)) => x0 m j - input m omega j
    let v := fun (m : ℕ) (omega : Omega) (j : Fin (p m)) => (input m omega j - x m t omega j) / th
    let nu := px.prod (gaussianReal 0 1)
    let U := fun b : ℝ × ℝ => b.1 + tau (t-1) * b.2
    let prob := nu.real {b : ℝ × ℝ | 1-gamma ≤ |U b - eta (U b) th| / th}
    let band := fun g : ℝ => nu.real {b : ℝ × ℝ | 1-g ≤ |U b| / th ∧ |U b| / th ≤ 1}
    (∀ᵐ omega ∂mu,
      Tendsto (fun m : ℕ => ((Finset.univ.filter (fun j : Fin (p m) => 1-gamma ≤ |v m omega j|)).card : ℝ) / (p m : ℝ)) atTop (𝓝 prob) ∧
      Tendsto (fun m : ℕ => (∑ j : Fin (p m), if 1-gamma ≤ |input m omega j - x m t omega j| / th then (1 : ℝ) else 0) / (p m : ℝ)) atTop (𝓝 prob) ∧
      Tendsto (fun m : ℕ => (∑ j : Fin (p m), if 1-gamma ≤ |x0 m j - h m omega j - eta (x0 m j - h m omega j) th| / th then (1 : ℝ) else 0) / (p m : ℝ)) atTop (𝓝 prob)) ∧
    prob = (∫ b : ℝ × ℝ, etaD (U b) th ∂nu) + band gamma ∧
    Tendsto band (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0))))
axiom ExternalRevision_9ce5adbe097aaf031b9d3b5726168df60fc6a107fb4ba2353ca6c4f7d90fb81f.citation : (open Filter Topology MeasureTheory ProbabilityTheory Statlib.Imported in (open scoped BigOperators NNReal in (∀ {Omega : Type*} [MeasurableSpace Omega] (mu : Measure Omega) [IsProbabilityMeasure mu]
    (n p : ℕ → ℕ) (hn : ∀ m : ℕ, 0 < n m) (hp : ∀ m : ℕ, 0 < p m)
    (hpInf : Tendsto p atTop atTop) (delta : ℝ) (hd : 0 < delta)
    (hr : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta))
    (A : ∀ m : ℕ, Omega → LassoDesign (n m) (p m))
    (hAm : ∀ m : ℕ, Measurable (A m))
    (hA : ∀ m : ℕ, Measure.map (A m) mu = Measure.pi (fun _ : Fin (n m) =>
      Measure.pi (fun _ : Fin (p m) => gaussianReal 0 ((n m : ℝ≥0)⁻¹))))
    (hCols : ∀ᵐ omega ∂mu,
      (Tendsto (fun m : ℕ => ⨆ j : Fin (p m), Real.sqrt (∑ i : Fin (n m), (A m omega i j)^2)) atTop (𝓝 1)) ∧
      (Tendsto (fun m : ℕ => ⨅ j : Fin (p m), Real.sqrt (∑ i : Fin (n m), (A m omega i j)^2)) atTop (𝓝 1)))
    (x0 : ∀ m : ℕ, LassoVec (p m)) (w : ∀ m : ℕ, LassoVec (n m))
    (px pw : Measure ℝ) [IsProbabilityMeasure px] [IsProbabilityMeasure pw]
    (hx2 : Integrable (fun a : ℝ => a^2) px) (hw2 : Integrable (fun a : ℝ => a^2) pw)
    (hxWeak : ∀ f : BoundedContinuousFunction ℝ ℝ,
       Tendsto (fun m : ℕ => (∑ j : Fin (p m), f (x0 m j)) / (p m : ℝ)) atTop (𝓝 (∫ a, f a ∂px)))
    (hwWeak : ∀ f : BoundedContinuousFunction ℝ ℝ,
       Tendsto (fun m : ℕ => (∑ i : Fin (n m), f (w m i)) / (n m : ℝ)) atTop (𝓝 (∫ a, f a ∂pw)))
    (hxMom : Tendsto (fun m : ℕ => (∑ j : Fin (p m), (x0 m j)^2) / (p m : ℝ)) atTop (𝓝 (∫ a, a^2 ∂px)))
    (hwMom : Tendsto (fun m : ℕ => (∑ i : Fin (n m), (w m i)^2) / (n m : ℝ)) atTop (𝓝 (∫ a, a^2 ∂pw)))
    (hxNonzero : 0 < px {a : ℝ | a ≠ 0})
    (sigmaSq : ℝ) (hSigma : sigmaSq = ∫ a, a^2 ∂pw) (hSigmaPos : 0 < sigmaSq)
    (lam alpha alphaMin : ℝ) (hlam : 0 < lam)
    (hRoot : (1 + alphaMin^2) * lassoPhi (-alphaMin) - alphaMin * lassoPhiDensity alphaMin = delta / 2)
    (hAlpha : max alphaMin 0 < alpha)
    (tau : ℕ → ℝ) (hTauPos : ∀ s : ℕ, 0 < tau s)
    (hTauInit : (tau 0)^2 = sigmaSq + (∫ a, a^2 ∂px) / delta)
    (eta : ℝ → ℝ → ℝ) (hEta : ∀ u th : ℝ, eta u th = (if u < 0 then -1 else if 0 < u then 1 else 0) * max (|u| - th) 0)
    (etaD : ℝ → ℝ → ℝ) (hEtaD : ∀ u th : ℝ, etaD u th = if th < |u| then 1 else 0)
    (hTauStep : ∀ s : ℕ, (tau (s+1))^2 = sigmaSq +
      (∫ b : ℝ × ℝ, (eta (b.1 + tau s * b.2) (alpha * tau s) - b.1)^2 ∂(px.prod (gaussianReal 0 1))) / delta)
    (tauStar : ℝ) (hTauStarPos : 0 < tauStar) (hTauLim : Tendsto tau atTop (𝓝 tauStar))
    (hTauStar : tauStar^2 = sigmaSq +
      (∫ b : ℝ × ℝ, (eta (b.1 + tauStar * b.2) (alpha * tauStar) - b.1)^2 ∂(px.prod (gaussianReal 0 1))) / delta)
    (hCal : lam = alpha * tauStar * (1 -
      (∫ b : ℝ × ℝ, etaD (b.1 + tauStar * b.2) (alpha * tauStar) ∂(px.prod (gaussianReal 0 1))) / delta))
    (x : ∀ m : ℕ, ℕ → Omega → LassoVec (p m)) (z : ∀ m : ℕ, ℕ → Omega → LassoVec (n m))
    (hInitX : ∀ (m : ℕ) (omega : Omega), x m 0 omega = 0)
    (hInitZ : ∀ (m : ℕ) (omega : Omega), z m 0 omega = lassoResponse (A m omega, (x0 m, w m)))
    (hStepX : ∀ (m s : ℕ) (omega : Omega) (j : Fin (p m)), x m (s+1) omega j =
      eta (x m s omega j + ∑ i : Fin (n m), A m omega i j * z m s omega i) (alpha * tau s))
    (hStepZ : ∀ (m s : ℕ) (omega : Omega) (i : Fin (n m)), z m (s+1) omega i =
      lassoResponse (A m omega, (x0 m, w m)) i - (∑ j : Fin (p m), A m omega i j * x m (s+1) omega j) +
      ((p m : ℝ) / (n m : ℝ)) * z m s omega i *
        ((∑ j : Fin (p m), etaD (x m s omega j + ∑ k : Fin (n m), A m omega k j * z m s omega k) (alpha * tau s)) / (p m : ℝ)))
    (t : ℕ) (ht : 1 ≤ t) (gamma : ℝ) (hg : 0 < gamma) (hg1 : gamma < 1),
    let th := alpha * tau (t-1)
    let input := fun (m : ℕ) (omega : Omega) (j : Fin (p m)) =>
      x m (t-1) omega j + ∑ i : Fin (n m), A m omega i j * z m (t-1) omega i
    let h := fun (m : ℕ) (omega : Omega) (j : Fin (p m)) => x0 m j - input m omega j
    let v := fun (m : ℕ) (omega : Omega) (j : Fin (p m)) => (input m omega j - x m t omega j) / th
    let nu := px.prod (gaussianReal 0 1)
    let U := fun b : ℝ × ℝ => b.1 + tau (t-1) * b.2
    let prob := nu.real {b : ℝ × ℝ | 1-gamma ≤ |U b - eta (U b) th| / th}
    let band := fun g : ℝ => nu.real {b : ℝ × ℝ | 1-g ≤ |U b| / th ∧ |U b| / th ≤ 1}
    (∀ᵐ omega ∂mu,
      Tendsto (fun m : ℕ => ((Finset.univ.filter (fun j : Fin (p m) => 1-gamma ≤ |v m omega j|)).card : ℝ) / (p m : ℝ)) atTop (𝓝 prob) ∧
      Tendsto (fun m : ℕ => (∑ j : Fin (p m), if 1-gamma ≤ |input m omega j - x m t omega j| / th then (1 : ℝ) else 0) / (p m : ℝ)) atTop (𝓝 prob) ∧
      Tendsto (fun m : ℕ => (∑ j : Fin (p m), if 1-gamma ≤ |x0 m j - h m omega j - eta (x0 m j - h m omega j) th| / th then (1 : ℝ) else 0) / (p m : ℝ)) atTop (𝓝 prob)) ∧
    prob = (∫ b : ℝ × ℝ, etaD (U b) th ∂nu) + band gamma ∧
    Tendsto band (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0))))

