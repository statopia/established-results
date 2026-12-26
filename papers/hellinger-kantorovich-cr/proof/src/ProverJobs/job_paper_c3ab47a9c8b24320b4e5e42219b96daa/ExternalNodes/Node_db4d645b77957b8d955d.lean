import Lean
import ProverJobs.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Base

namespace PaperProofTasks.job_paper_c3ab47a9c8b24320b4e5e42219b96daa

-- External DAG node: ext_model_3 (AXIOM)
example : Prop := (open MeasureTheory Filter Topology Statlib.Imported in (∀ (m : ℕ) (hm : 1 ≤ m)
    (f : HKSpace m → ℝ)
    (hf : ∀ K : Set (HKSpace m), IsCompact K → IntegrableOn f K volume)
    (eta : HKSpace m → ℝ) (hetaSmooth : ContDiff ℝ (⊤ : ℕ∞) eta)
    (hetaCompact : HasCompactSupport eta)
    (hetaNonneg : ∀ y : HKSpace m, 0 ≤ eta y)
    (hetaSupport : tsupport eta ⊆ Metric.ball (0 : HKSpace m) 1)
    (hetaMass : (∫ y : HKSpace m, eta y ∂volume) = 1)
    (x : HKSpace m)
    (hx : Tendsto (fun r : ℝ =>
      (∫ y in Metric.ball x r, |f y - f x| ∂volume) /
        ((volume : Measure (HKSpace m)) (Metric.ball x r)).toReal) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))),
    Tendsto (fun eps : ℝ =>
      ∫ y : HKSpace m, f (x - y) * ((eps ^ m)⁻¹ * eta (eps⁻¹ • y)) ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 (f x))))
axiom ext_mollifier_convergence_at_lebesgue_points_leo17_db4d645b : (open MeasureTheory Filter Topology Statlib.Imported in (∀ (m : ℕ) (hm : 1 ≤ m)
    (f : HKSpace m → ℝ)
    (hf : ∀ K : Set (HKSpace m), IsCompact K → IntegrableOn f K volume)
    (eta : HKSpace m → ℝ) (hetaSmooth : ContDiff ℝ (⊤ : ℕ∞) eta)
    (hetaCompact : HasCompactSupport eta)
    (hetaNonneg : ∀ y : HKSpace m, 0 ≤ eta y)
    (hetaSupport : tsupport eta ⊆ Metric.ball (0 : HKSpace m) 1)
    (hetaMass : (∫ y : HKSpace m, eta y ∂volume) = 1)
    (x : HKSpace m)
    (hx : Tendsto (fun r : ℝ =>
      (∫ y in Metric.ball x r, |f y - f x| ∂volume) /
        ((volume : Measure (HKSpace m)) (Metric.ball x r)).toReal) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))),
    Tendsto (fun eps : ℝ =>
      ∫ y : HKSpace m, f (x - y) * ((eps ^ m)⁻¹ * eta (eps⁻¹ • y)) ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 (f x))))

