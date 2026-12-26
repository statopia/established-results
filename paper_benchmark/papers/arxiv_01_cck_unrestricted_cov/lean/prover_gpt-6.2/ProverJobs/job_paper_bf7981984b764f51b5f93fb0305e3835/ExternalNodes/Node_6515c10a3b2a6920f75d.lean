import Lean
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Base

namespace PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835

-- External DAG node: ext_model_1 (AXIOM)
example : Prop := (open MeasureTheory in (open Statlib.Imported.LogisticMatrix in (∀ (d q : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (f : Support d × Support q → ℝ)
    (hf_nonneg : ∀ v : Support d × Support q, 0 ≤ f v)
    (hf_meas : Measurable f)
    (hf_log_concave : ∀ (v w : Support d × Support q) (t : ℝ),
      0 < t → t < 1 →
        Real.rpow (f v) (1 - t) * Real.rpow (f w) t ≤
          f ((1 - t) • v + t • w))
    (hf_finite : ∀ y : Support q, Integrable (fun x : Support d => f (x, y)) volume),
    let M := fun y : Support q => ∫ x : Support d, f (x, y) ∂volume
    ∀ (y z : Support q) (t : ℝ), 0 < t → t < 1 →
      Real.rpow (M y) (1 - t) * Real.rpow (M z) t ≤ M ((1 - t) • y + t • z))))
axiom ext_prekopa_s_marginal_log_concavity_theorem_32_6515c10a : (open MeasureTheory in (open Statlib.Imported.LogisticMatrix in (∀ (d q : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (f : Support d × Support q → ℝ)
    (hf_nonneg : ∀ v : Support d × Support q, 0 ≤ f v)
    (hf_meas : Measurable f)
    (hf_log_concave : ∀ (v w : Support d × Support q) (t : ℝ),
      0 < t → t < 1 →
        Real.rpow (f v) (1 - t) * Real.rpow (f w) t ≤
          f ((1 - t) • v + t • w))
    (hf_finite : ∀ y : Support q, Integrable (fun x : Support d => f (x, y)) volume),
    let M := fun y : Support q => ∫ x : Support d, f (x, y) ∂volume
    ∀ (y z : Support q) (t : ℝ), 0 < t → t < 1 →
      Real.rpow (M y) (1 - t) * Real.rpow (M z) t ≤ M ((1 - t) • y + t • z))))

