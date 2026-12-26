import Lean
import ProverJobs.job_paper_77ab50c3588e49a89da73da905e7ef98.Base

namespace PaperProofTasks.job_paper_77ab50c3588e49a89da73da905e7ef98

-- External DAG node: ext_model_2 (AXIOM)
example : Prop := (open Filter Topology MeasureTheory ProbabilityTheory Statlib.Imported in (open scoped NNReal in (∀ (delta : ℝ) (hDelta : 0 < delta)
    (n p : ℕ → ℕ) (hnPos : ∀ m : ℕ, 0 < n m) (hpPos : ∀ m : ℕ, 0 < p m)
    (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta)),
    let law (m : ℕ) : Measure (LassoDesign (n m) (p m)) :=
      Measure.pi (fun _ : Fin (n m) =>
        Measure.pi (fun _ : Fin (p m) => gaussianReal 0 ((n m : ℝ≥0)⁻¹)))
    
    
    let gramSpectrum (m : ℕ) (X : LassoDesign (n m) (p m)) : Set ℝ :=
      spectrum ℝ (X.conjTranspose * X)
    let lower (m : ℕ) (X : LassoDesign (n m) (p m)) : ℝ :=
      sInf {a : ℝ | a ∈ gramSpectrum m X ∧ 0 < a}
    let upper (m : ℕ) (X : LassoDesign (n m) (p m)) : ℝ :=
      sSup (gramSpectrum m X)
    let converges (f : (m : ℕ) → LassoDesign (n m) (p m) → ℝ) (limit : ℝ) : Prop :=
      ∀ tol : ℝ, 0 < tol → Tendsto
        (fun m : ℕ => (law m).real {X : LassoDesign (n m) (p m) | tol ≤ |f m X - limit|})
        atTop (𝓝 (0 : ℝ))
    converges lower (((Real.sqrt delta)⁻¹ - 1) ^ 2) ∧
    converges upper (((Real.sqrt delta)⁻¹ + 1) ^ 2) ∧
    converges (fun m : ℕ => fun X : LassoDesign (n m) (p m) => Real.sqrt (upper m X))
      (1 + (Real.sqrt delta)⁻¹))))
axiom ext_gaussian_wishart_spectral_edge_limits_see_36_4e38c0b2 : (open Filter Topology MeasureTheory ProbabilityTheory Statlib.Imported in (open scoped NNReal in (∀ (delta : ℝ) (hDelta : 0 < delta)
    (n p : ℕ → ℕ) (hnPos : ∀ m : ℕ, 0 < n m) (hpPos : ∀ m : ℕ, 0 < p m)
    (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta)),
    let law (m : ℕ) : Measure (LassoDesign (n m) (p m)) :=
      Measure.pi (fun _ : Fin (n m) =>
        Measure.pi (fun _ : Fin (p m) => gaussianReal 0 ((n m : ℝ≥0)⁻¹)))
    
    
    let gramSpectrum (m : ℕ) (X : LassoDesign (n m) (p m)) : Set ℝ :=
      spectrum ℝ (X.conjTranspose * X)
    let lower (m : ℕ) (X : LassoDesign (n m) (p m)) : ℝ :=
      sInf {a : ℝ | a ∈ gramSpectrum m X ∧ 0 < a}
    let upper (m : ℕ) (X : LassoDesign (n m) (p m)) : ℝ :=
      sSup (gramSpectrum m X)
    let converges (f : (m : ℕ) → LassoDesign (n m) (p m) → ℝ) (limit : ℝ) : Prop :=
      ∀ tol : ℝ, 0 < tol → Tendsto
        (fun m : ℕ => (law m).real {X : LassoDesign (n m) (p m) | tol ≤ |f m X - limit|})
        atTop (𝓝 (0 : ℝ))
    converges lower (((Real.sqrt delta)⁻¹ - 1) ^ 2) ∧
    converges upper (((Real.sqrt delta)⁻¹ + 1) ^ 2) ∧
    converges (fun m : ℕ => fun X : LassoDesign (n m) (p m) => Real.sqrt (upper m X))
      (1 + (Real.sqrt delta)⁻¹))))

