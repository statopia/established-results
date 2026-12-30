import Lean
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Base

namespace PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22

-- External DAG node: ext_model_1 (AXIOM)
example : Prop := (open MeasureTheory ProbabilityTheory Filter Topology in (open Statlib.Imported.Efficiency41 in (open scoped NNReal ENNReal BigOperators in (∀ {X : Type*} [MeasurableSpace X] {k m : ℕ}
    (Theta : Set (Vec k)) (theta : Vec k) (hInterior : theta ∈ interior Theta)
    (P : Vec k → ProbabilityMeasure X) (mu : Measure X) (density : Vec k → X → ℝ)
    (hDensity : ∀ a : Vec k, a ∈ Theta → Measurable (density a) ∧
      (∀ᵐ x ∂mu, 0 ≤ density a x) ∧
      (P a : Measure X) = mu.withDensity (fun x : X => ENNReal.ofReal (density a x)))
    (score : X → Vec k) (hScore : MemLp score 2 (P theta : Measure X))
    (hDQM : DQM mu density Theta theta score)
    (hInfo : IsUnit (fisher (P theta : Measure X) score))
    (psi : Vec k → Vec m) (J : Vec k →L[ℝ] Vec m)
    (hDerivative : HasFDerivWithinAt psi J Theta theta)
    (T : (n : ℕ) → (Fin n → X) → Vec m)
    (hT : ∀ n : ℕ, 0 < n → Measurable (T n))
    (ell : Vec m → ℝ≥0) (hEll : Measurable ell)
    (hConvex : ∀ c : ℝ≥0, Convex ℝ {z : Vec m | ell z ≤ c})
    (hSymmetric : ∀ (c : ℝ≥0) (z : Vec m), ell z ≤ c → ell (-z) ≤ c)
    (G : ProbabilityMeasure (Vec m))
    (hGaussian :
      let A := derivativeMatrix J
      let C := A * (fisher (P theta : Measure X) score)⁻¹ * A.transpose
      ∀ u : Vec m,
        Measure.map (fun z : Vec m => ∑ i : Fin m, u i * z i) (G : Measure (Vec m)) =
          gaussianReal 0 (Real.toNNReal (∑ i : Fin m, ∑ j : Fin m, u i * C i j * u j))),
    (∫⁻ z, (ell z : ℝ≥0∞) ∂(G : Measure (Vec m))) ≤
      ⨆ F : {s : Finset (Vec k) // s.Nonempty},
        Filter.liminf (fun n : ℕ =>
          ⨆ h : {v : Vec k // v ∈ F.val},
            let a : Vec k := theta + (Real.sqrt (n : ℝ))⁻¹ • h.val
            ∫⁻ x, (ell (Real.sqrt (n : ℝ) • (T n x - psi a)) : ℝ≥0∞)
              ∂(Measure.pi (fun _ : Fin n => (P a : Measure X)))) atTop))))
axiom ext_classical_local_asymptotic_minimax_theorem_31_6515c10a : (open MeasureTheory ProbabilityTheory Filter Topology in (open Statlib.Imported.Efficiency41 in (open scoped NNReal ENNReal BigOperators in (∀ {X : Type*} [MeasurableSpace X] {k m : ℕ}
    (Theta : Set (Vec k)) (theta : Vec k) (hInterior : theta ∈ interior Theta)
    (P : Vec k → ProbabilityMeasure X) (mu : Measure X) (density : Vec k → X → ℝ)
    (hDensity : ∀ a : Vec k, a ∈ Theta → Measurable (density a) ∧
      (∀ᵐ x ∂mu, 0 ≤ density a x) ∧
      (P a : Measure X) = mu.withDensity (fun x : X => ENNReal.ofReal (density a x)))
    (score : X → Vec k) (hScore : MemLp score 2 (P theta : Measure X))
    (hDQM : DQM mu density Theta theta score)
    (hInfo : IsUnit (fisher (P theta : Measure X) score))
    (psi : Vec k → Vec m) (J : Vec k →L[ℝ] Vec m)
    (hDerivative : HasFDerivWithinAt psi J Theta theta)
    (T : (n : ℕ) → (Fin n → X) → Vec m)
    (hT : ∀ n : ℕ, 0 < n → Measurable (T n))
    (ell : Vec m → ℝ≥0) (hEll : Measurable ell)
    (hConvex : ∀ c : ℝ≥0, Convex ℝ {z : Vec m | ell z ≤ c})
    (hSymmetric : ∀ (c : ℝ≥0) (z : Vec m), ell z ≤ c → ell (-z) ≤ c)
    (G : ProbabilityMeasure (Vec m))
    (hGaussian :
      let A := derivativeMatrix J
      let C := A * (fisher (P theta : Measure X) score)⁻¹ * A.transpose
      ∀ u : Vec m,
        Measure.map (fun z : Vec m => ∑ i : Fin m, u i * z i) (G : Measure (Vec m)) =
          gaussianReal 0 (Real.toNNReal (∑ i : Fin m, ∑ j : Fin m, u i * C i j * u j))),
    (∫⁻ z, (ell z : ℝ≥0∞) ∂(G : Measure (Vec m))) ≤
      ⨆ F : {s : Finset (Vec k) // s.Nonempty},
        Filter.liminf (fun n : ℕ =>
          ⨆ h : {v : Vec k // v ∈ F.val},
            let a : Vec k := theta + (Real.sqrt (n : ℝ))⁻¹ • h.val
            ∫⁻ x, (ell (Real.sqrt (n : ℝ) • (T n x - psi a)) : ℝ≥0∞)
              ∂(Measure.pi (fun _ : Fin n => (P a : Measure X)))) atTop))))

