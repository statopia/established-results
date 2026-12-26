import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403

-- External DAG node: ext_model_13 (AXIOM)
example : Prop := (open Statlib.Imported MeasureTheory Filter Topology in (open scoped BigOperators NNReal in (∀ (delta : ℝ) (hdelta : 0 < delta)
    (n p : ℕ → ℕ) (hn_pos : ∀ m : ℕ, 0 < n m) (hp_pos : ∀ m : ℕ, 0 < p m)
    (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
    (hratio : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta))
    (eps : ℝ) (heps_pos : 0 < eps) (heps_lt : eps < 1)
    (prior : Measure ℝ) (hprior : LassoPrior eps prior)
    (sigma : ℝ≥0) (hsigma : 0 < sigma)
    (fitPath : ∀ m : ℕ, LassoPath (n m) (p m)) (lam : ℝ) (hlam : 0 < lam)
    (m : ℕ),
    ∀ᵐ sample : LassoSample (n m) (p m) ∂(lassoWorkingLaw (n m) (p m) prior sigma),
      let y := lassoResponse sample
      let fitted := (fitPath m).fit sample.1 y lam
      ∀ j : Fin (p m), j ∉ lassoSupport fitted →
        |∑ i : Fin (n m), sample.1 i j *
          (y i - ∑ k : Fin (p m), sample.1 i k * fitted k)| < lam)))
axiom ext_strict_inactive_kkt_inequalities_at_fixed_dd56d683 : (open Statlib.Imported MeasureTheory Filter Topology in (open scoped BigOperators NNReal in (∀ (delta : ℝ) (hdelta : 0 < delta)
    (n p : ℕ → ℕ) (hn_pos : ∀ m : ℕ, 0 < n m) (hp_pos : ∀ m : ℕ, 0 < p m)
    (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
    (hratio : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta))
    (eps : ℝ) (heps_pos : 0 < eps) (heps_lt : eps < 1)
    (prior : Measure ℝ) (hprior : LassoPrior eps prior)
    (sigma : ℝ≥0) (hsigma : 0 < sigma)
    (fitPath : ∀ m : ℕ, LassoPath (n m) (p m)) (lam : ℝ) (hlam : 0 < lam)
    (m : ℕ),
    ∀ᵐ sample : LassoSample (n m) (p m) ∂(lassoWorkingLaw (n m) (p m) prior sigma),
      let y := lassoResponse sample
      let fitted := (fitPath m).fit sample.1 y lam
      ∀ j : Fin (p m), j ∉ lassoSupport fitted →
        |∑ i : Fin (n m), sample.1 i j *
          (y i - ∑ k : Fin (p m), sample.1 i k * fitted k)| < lam)))

