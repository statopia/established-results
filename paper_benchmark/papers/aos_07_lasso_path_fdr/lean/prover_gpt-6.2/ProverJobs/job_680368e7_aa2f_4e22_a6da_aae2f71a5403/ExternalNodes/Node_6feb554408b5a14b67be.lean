import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403

-- External DAG node: ext_model_9 (AXIOM)
example : Prop := (open scoped BigOperators NNReal in (open Filter Topology MeasureTheory ProbabilityTheory Statlib.Imported in (∀ (delta eps : ℝ) (hDelta : 0 < delta) (hEpsPos : 0 < eps) (hEpsLt : eps < 1)
    (n p : ℕ → ℕ) (hnPos : ∀ m : ℕ, 0 < n m) (hpPos : ∀ m : ℕ, 0 < p m)
    (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta))
    (prior : Measure ℝ) (hPrior : LassoPrior eps prior)
    (sigma : ℝ≥0) (hSigma : 0 < sigma)
    (fitPath : ∀ m : ℕ, LassoPath (n m) (p m)),
    let scalarLaw : Measure (ℝ × ℝ) := prior.prod (gaussianReal 0 1)
    let soft : ℝ → ℝ → ℝ := fun t x => (if x < 0 then -1 else if x = 0 then 0 else 1) * max (|x| - t) 0
    let scalarFit : (ℝ × ℝ) → (ℝ × ℝ) → ℝ :=
      fun a z => soft (a.1 * a.2) (z.1 + a.2 * z.2)
    let calibrated : ℝ → (ℝ × ℝ) → Prop := fun lam a =>
      0 < a.1 ∧ 2 * ((1 + a.1 ^ 2) * lassoPhi (-a.1) - a.1 * lassoPhiDensity a.1) < delta ∧
      0 < a.2 ∧
      a.2 ^ 2 = (sigma : ℝ) ^ 2 + delta⁻¹ * (∫ z, (scalarFit a z - z.1) ^ 2 ∂scalarLaw) ∧
      lam = a.1 * a.2 * (1 - delta⁻¹ * scalarLaw.real
        {z : ℝ × ℝ | a.1 * a.2 < |z.1 + a.2 * z.2|})
    let norm2 : (ℝ × ℝ) → ℝ := fun z => Real.sqrt (z.1 ^ 2 + z.2 ^ 2)
    let test : ((ℝ × ℝ) → ℝ) → Prop := fun psi =>
      ∃ L : ℝ, 0 ≤ L ∧ ∀ u v : ℝ × ℝ,
        |psi u - psi v| ≤ L * (1 + norm2 u + norm2 v) * norm2 (u - v)
    let err : (m : ℕ) → LassoSample (n m) (p m) → ℝ → (ℝ × ℝ) → ((ℝ × ℝ) → ℝ) → ℝ :=
      fun m sample lam a psi =>
        |(p m : ℝ)⁻¹ * (∑ j : Fin (p m),
          psi ((fitPath m).fit sample.1 (lassoResponse sample) lam j, sample.2.1 j)) -
          (∫ z, psi (scalarFit a z, z.1) ∂scalarLaw)|
    (∀ lam : ℝ, 0 < lam → ∃! a : ℝ × ℝ, calibrated lam a) ∧
    (∀ (lam : ℝ) (a : ℝ × ℝ) (psi : (ℝ × ℝ) → ℝ),
      0 < lam → calibrated lam a → test psi → ∀ tol : ℝ, 0 < tol →
      Tendsto (fun m : ℕ => (lassoWorkingLaw (n m) (p m) prior sigma).real
        {sample : LassoSample (n m) (p m) | tol < err m sample lam a psi}) atTop (𝓝 (0 : ℝ))) ∧
    (∀ (k : ℕ) (lam : Fin k → ℝ) (a : Fin k → ℝ × ℝ) (psi : Fin k → (ℝ × ℝ) → ℝ),
      (∀ i : Fin k, 0 < lam i ∧ calibrated (lam i) (a i) ∧ test (psi i)) →
      ∀ tol : ℝ, 0 < tol →
      Tendsto (fun m : ℕ => (lassoWorkingLaw (n m) (p m) prior sigma).real
        {sample : LassoSample (n m) (p m) | ∃ i : Fin k, tol < err m sample (lam i) (a i) (psi i)})
        atTop (𝓝 (0 : ℝ))))))
axiom ext_theorem_1_5_of_3_6feb5544 : (open scoped BigOperators NNReal in (open Filter Topology MeasureTheory ProbabilityTheory Statlib.Imported in (∀ (delta eps : ℝ) (hDelta : 0 < delta) (hEpsPos : 0 < eps) (hEpsLt : eps < 1)
    (n p : ℕ → ℕ) (hnPos : ∀ m : ℕ, 0 < n m) (hpPos : ∀ m : ℕ, 0 < p m)
    (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta))
    (prior : Measure ℝ) (hPrior : LassoPrior eps prior)
    (sigma : ℝ≥0) (hSigma : 0 < sigma)
    (fitPath : ∀ m : ℕ, LassoPath (n m) (p m)),
    let scalarLaw : Measure (ℝ × ℝ) := prior.prod (gaussianReal 0 1)
    let soft : ℝ → ℝ → ℝ := fun t x => (if x < 0 then -1 else if x = 0 then 0 else 1) * max (|x| - t) 0
    let scalarFit : (ℝ × ℝ) → (ℝ × ℝ) → ℝ :=
      fun a z => soft (a.1 * a.2) (z.1 + a.2 * z.2)
    let calibrated : ℝ → (ℝ × ℝ) → Prop := fun lam a =>
      0 < a.1 ∧ 2 * ((1 + a.1 ^ 2) * lassoPhi (-a.1) - a.1 * lassoPhiDensity a.1) < delta ∧
      0 < a.2 ∧
      a.2 ^ 2 = (sigma : ℝ) ^ 2 + delta⁻¹ * (∫ z, (scalarFit a z - z.1) ^ 2 ∂scalarLaw) ∧
      lam = a.1 * a.2 * (1 - delta⁻¹ * scalarLaw.real
        {z : ℝ × ℝ | a.1 * a.2 < |z.1 + a.2 * z.2|})
    let norm2 : (ℝ × ℝ) → ℝ := fun z => Real.sqrt (z.1 ^ 2 + z.2 ^ 2)
    let test : ((ℝ × ℝ) → ℝ) → Prop := fun psi =>
      ∃ L : ℝ, 0 ≤ L ∧ ∀ u v : ℝ × ℝ,
        |psi u - psi v| ≤ L * (1 + norm2 u + norm2 v) * norm2 (u - v)
    let err : (m : ℕ) → LassoSample (n m) (p m) → ℝ → (ℝ × ℝ) → ((ℝ × ℝ) → ℝ) → ℝ :=
      fun m sample lam a psi =>
        |(p m : ℝ)⁻¹ * (∑ j : Fin (p m),
          psi ((fitPath m).fit sample.1 (lassoResponse sample) lam j, sample.2.1 j)) -
          (∫ z, psi (scalarFit a z, z.1) ∂scalarLaw)|
    (∀ lam : ℝ, 0 < lam → ∃! a : ℝ × ℝ, calibrated lam a) ∧
    (∀ (lam : ℝ) (a : ℝ × ℝ) (psi : (ℝ × ℝ) → ℝ),
      0 < lam → calibrated lam a → test psi → ∀ tol : ℝ, 0 < tol →
      Tendsto (fun m : ℕ => (lassoWorkingLaw (n m) (p m) prior sigma).real
        {sample : LassoSample (n m) (p m) | tol < err m sample lam a psi}) atTop (𝓝 (0 : ℝ))) ∧
    (∀ (k : ℕ) (lam : Fin k → ℝ) (a : Fin k → ℝ × ℝ) (psi : Fin k → (ℝ × ℝ) → ℝ),
      (∀ i : Fin k, 0 < lam i ∧ calibrated (lam i) (a i) ∧ test (psi i)) →
      ∀ tol : ℝ, 0 < tol →
      Tendsto (fun m : ℕ => (lassoWorkingLaw (n m) (p m) prior sigma).real
        {sample : LassoSample (n m) (p m) | ∃ i : Fin k, tol < err m sample (lam i) (a i) (psi i)})
        atTop (𝓝 (0 : ℝ))))))

