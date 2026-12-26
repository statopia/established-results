import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base

namespace PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c

-- External DAG node: ext_model_1 (AXIOM)
example : Prop := (open MeasureTheory Filter Topology in (open scoped ContDiff in (open Statlib.Imported in (∀ {m : ℕ} (hm : 1 ≤ m)
    (f : DataSpace m → ℝ)
    (hf_lip : ∃ L : NNReal, LipschitzWith L f)
    (hf_cs : HasCompactSupport f)
    (L : ℝ)
    (hL : 0 ≤ L)
    (hL_lip : ∀ x y : DataSpace m, |f x - f y| ≤ L * ‖x - y‖)
    (η : DataSpace m → ℝ)
    (hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ z, 0 ≤ η z)
    (hη_int : ∫ z, η z = 1)
    (hη_supp : ∀ z, 1 ≤ ‖z‖ → η z = 0)
    (ε : ℕ → ℝ)
    (hε_pos : ∀ n, 1 ≤ n → 0 < ε n)
    (hε_zero : ∀ n, 1 ≤ n → ε n = 1 / (n : ℝ))
    (sc : ℕ → ℝ)
    (hsc : ∀ n, 1 ≤ n → sc n = (ε n) ^ (- (m : ℝ)))
    (fn : ℕ → DataSpace m → ℝ)
    (hfn : ∀ n, 1 ≤ n → fn n = fun x : DataSpace m =>
        ∫ y : DataSpace m, f y * (sc n * η ((ε n)⁻¹ • (x - y)))),
    (∀ j : Fin m, ∀ φ : DataSpace m → ℝ, SmoothCompactSupport φ →
        ∫ x : DataSpace m, f x * pderiv φ x j =
          - ∫ x : DataSpace m, gradVec f x j * φ x) ∧
    (∀ n, 1 ≤ n → SmoothCompactSupport (fn n)) ∧
    (∀ n, 1 ≤ n → ∃ K : Set (DataSpace m), IsCompact K ∧
        Function.support (fn n) ⊆ K ∧ Function.support f ⊆ K) ∧
    (∀ n, 1 ≤ n → ∀ x : DataSpace m, ∀ a : Fin m,
        gradVec (fn n) x a =
          ∫ y : DataSpace m,
            gradVec f y a * (sc n * η ((ε n)⁻¹ • (x - y)))) ∧
    (∃ N : Set (DataSpace m), MeasurableSet N ∧ volume N = 0 ∧
        (∀ x ∉ N, ∀ r : ℕ → ℝ, (∀ k, 0 < r k) → Tendsto r atTop (𝓝 0) →
          Tendsto (fun k : ℕ => fun a : Fin m =>
              ∫ y : DataSpace m, gradVec f y a * (r k ^ (- (m : ℝ)) *
                η ((r k)⁻¹ • (x - y))))
            atTop (𝓝 (gradVec f x)))) ∧
    (∀ᵐ x ∂(volume : Measure (DataSpace m)),
        Tendsto (fun n : ℕ => gradVec (fn n) x) atTop (𝓝 (gradVec f x))) ∧
    (∀ᵐ x ∂(volume : Measure (DataSpace m)),
        ∀ a : Fin m, |gradVec f x a| ≤ L) ∧
    (∃ g : DataSpace m → DataSpace m,
        Measurable g ∧ HasCompactSupport g ∧
        (∀ j : Fin m, ∀ φ : DataSpace m → ℝ, SmoothCompactSupport φ →
            ∫ x : DataSpace m, f x * pderiv φ x j =
              - ∫ x : DataSpace m, g x j * φ x) ∧
        g =ᵐ[volume] gradVec f)))))
axiom ExternalRevision_ee6eaf32be4653d3222a2d212d20614ae14f7c9cf4f8334baa9a8c4ce35907e0.citation : (open MeasureTheory Filter Topology in (open scoped ContDiff in (open Statlib.Imported in (∀ {m : ℕ} (hm : 1 ≤ m)
    (f : DataSpace m → ℝ)
    (hf_lip : ∃ L : NNReal, LipschitzWith L f)
    (hf_cs : HasCompactSupport f)
    (L : ℝ)
    (hL : 0 ≤ L)
    (hL_lip : ∀ x y : DataSpace m, |f x - f y| ≤ L * ‖x - y‖)
    (η : DataSpace m → ℝ)
    (hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ z, 0 ≤ η z)
    (hη_int : ∫ z, η z = 1)
    (hη_supp : ∀ z, 1 ≤ ‖z‖ → η z = 0)
    (ε : ℕ → ℝ)
    (hε_pos : ∀ n, 1 ≤ n → 0 < ε n)
    (hε_zero : ∀ n, 1 ≤ n → ε n = 1 / (n : ℝ))
    (sc : ℕ → ℝ)
    (hsc : ∀ n, 1 ≤ n → sc n = (ε n) ^ (- (m : ℝ)))
    (fn : ℕ → DataSpace m → ℝ)
    (hfn : ∀ n, 1 ≤ n → fn n = fun x : DataSpace m =>
        ∫ y : DataSpace m, f y * (sc n * η ((ε n)⁻¹ • (x - y)))),
    (∀ j : Fin m, ∀ φ : DataSpace m → ℝ, SmoothCompactSupport φ →
        ∫ x : DataSpace m, f x * pderiv φ x j =
          - ∫ x : DataSpace m, gradVec f x j * φ x) ∧
    (∀ n, 1 ≤ n → SmoothCompactSupport (fn n)) ∧
    (∀ n, 1 ≤ n → ∃ K : Set (DataSpace m), IsCompact K ∧
        Function.support (fn n) ⊆ K ∧ Function.support f ⊆ K) ∧
    (∀ n, 1 ≤ n → ∀ x : DataSpace m, ∀ a : Fin m,
        gradVec (fn n) x a =
          ∫ y : DataSpace m,
            gradVec f y a * (sc n * η ((ε n)⁻¹ • (x - y)))) ∧
    (∃ N : Set (DataSpace m), MeasurableSet N ∧ volume N = 0 ∧
        (∀ x ∉ N, ∀ r : ℕ → ℝ, (∀ k, 0 < r k) → Tendsto r atTop (𝓝 0) →
          Tendsto (fun k : ℕ => fun a : Fin m =>
              ∫ y : DataSpace m, gradVec f y a * (r k ^ (- (m : ℝ)) *
                η ((r k)⁻¹ • (x - y))))
            atTop (𝓝 (gradVec f x)))) ∧
    (∀ᵐ x ∂(volume : Measure (DataSpace m)),
        Tendsto (fun n : ℕ => gradVec (fn n) x) atTop (𝓝 (gradVec f x))) ∧
    (∀ᵐ x ∂(volume : Measure (DataSpace m)),
        ∀ a : Fin m, |gradVec f x a| ≤ L) ∧
    (∃ g : DataSpace m → DataSpace m,
        Measurable g ∧ HasCompactSupport g ∧
        (∀ j : Fin m, ∀ φ : DataSpace m → ℝ, SmoothCompactSupport φ →
            ∫ x : DataSpace m, f x * pderiv φ x j =
              - ∫ x : DataSpace m, g x j * φ x) ∧
        g =ᵐ[volume] gradVec f)))))

