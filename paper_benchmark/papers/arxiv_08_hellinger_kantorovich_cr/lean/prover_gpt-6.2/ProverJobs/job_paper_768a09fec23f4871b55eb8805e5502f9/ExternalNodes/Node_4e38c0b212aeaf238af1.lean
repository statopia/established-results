import Lean
import ProverJobs.job_paper_768a09fec23f4871b55eb8805e5502f9.Base

namespace PaperProofTasks.job_paper_768a09fec23f4871b55eb8805e5502f9

-- External DAG node: ext_model_2 (AXIOM)
example : Prop := (open MeasureTheory Filter Topology Statlib.Imported in (∀ (m : ℕ) (hm : 1 ≤ m)
    (g : HKSpace m → ℝ) (hg_lip : ∃ K : NNReal, LipschitzWith K g)
    (hg_compact : HasCompactSupport g)
    (j : Fin m) (h : HKSpace m → ℝ) (hh_loc : LocallyIntegrable h volume)
    (hh_weak : ∀ φ : HKSpace m → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ y, h y * φ y ∂volume) =
        -(∫ y, g y * fderiv ℝ φ y (EuclideanSpace.single j (1 : ℝ)) ∂volume))
    (eta : HKSpace m → ℝ) (heta_smooth : ContDiff ℝ (⊤ : ℕ∞) eta)
    (heta_compact : HasCompactSupport eta)
    (heta_nonneg : ∀ y : HKSpace m, 0 ≤ eta y)
    (heta_integral : (∫ y, eta y ∂volume) = 1)
    (heta_support : tsupport eta ⊆ Metric.ball (0 : HKSpace m) 1)
    (x : HKSpace m)
    (hx : Tendsto (fun r : ℝ =>
      (∫ y in Metric.ball x r, |h y - h x| ∂volume) /
        volume.real (Metric.ball x r)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))),
    Tendsto (fun eps : ℝ => ∫ y, h y *
      ((eps ^ m)⁻¹ * eta (eps⁻¹ • (x - y))) ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 (h x))))
axiom ext_convergence_of_mollifications_at_lebesgue_points_4e38c0b2 : (open MeasureTheory Filter Topology Statlib.Imported in (∀ (m : ℕ) (hm : 1 ≤ m)
    (g : HKSpace m → ℝ) (hg_lip : ∃ K : NNReal, LipschitzWith K g)
    (hg_compact : HasCompactSupport g)
    (j : Fin m) (h : HKSpace m → ℝ) (hh_loc : LocallyIntegrable h volume)
    (hh_weak : ∀ φ : HKSpace m → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ y, h y * φ y ∂volume) =
        -(∫ y, g y * fderiv ℝ φ y (EuclideanSpace.single j (1 : ℝ)) ∂volume))
    (eta : HKSpace m → ℝ) (heta_smooth : ContDiff ℝ (⊤ : ℕ∞) eta)
    (heta_compact : HasCompactSupport eta)
    (heta_nonneg : ∀ y : HKSpace m, 0 ≤ eta y)
    (heta_integral : (∫ y, eta y ∂volume) = 1)
    (heta_support : tsupport eta ⊆ Metric.ball (0 : HKSpace m) 1)
    (x : HKSpace m)
    (hx : Tendsto (fun r : ℝ =>
      (∫ y in Metric.ball x r, |h y - h x| ∂volume) /
        volume.real (Metric.ball x r)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))),
    Tendsto (fun eps : ℝ => ∫ y, h y *
      ((eps ^ m)⁻¹ * eta (eps⁻¹ • (x - y))) ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 (h x))))

