import Lean
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.Base

namespace PaperProofTasks.job_paper_595886d3665f44b1b2a9beba071ca29f

-- External DAG node: ext_model_1 (AXIOM)
example : Prop := (∀ (Q p : ℕ) (N : ℕ → ℕ) (hNtwo : ∀ k : ℕ, 2 ≤ N k)
    (hN : Filter.Tendsto N Filter.atTop Filter.atTop)
    (size : ℕ → Fin Q → ℕ)
    (hsizePos : ∀ (k : ℕ) (q : Fin Q), 0 < size k q)
    (hsizeSum : ∀ k : ℕ, (∑ q : Fin Q, size k q) = N k)
    (Y : (k : ℕ) → Fin (N k) → Fin Q → ℝ)
    (A : Fin Q → Fin p → ℝ)
    (P : (k : ℕ) → MeasureTheory.ProbabilityMeasure (Fin (N k) → Fin Q))
    (hUniform : ∀ (k : ℕ) (l : Fin (N k) → Fin Q),
      let valid := Finset.univ.filter (fun a : Fin (N k) → Fin Q =>
        ∀ q : Fin Q, (Finset.univ.filter (fun i : Fin (N k) => a i = q)).card = size k q)
      (P k).toMeasure.real {l} = if l ∈ valid then (1 : ℝ) / valid.card else 0)
    (e : Fin Q → ℝ)
    (he : ∀ q : Fin Q, 0 < e q ∧ Filter.Tendsto
      (fun k : ℕ => (size k q : ℝ) / (N k : ℝ)) Filter.atTop (nhds (e q)))
    (vLimit : Fin Q → Fin Q → ℝ)
    (hCov : ∀ q r : Fin Q, Filter.Tendsto
      (fun k : ℕ => PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported.atePopCov (fun i : Fin (N k) => Y k i q)
        (fun i : Fin (N k) => Y k i r)) Filter.atTop (nhds (vLimit q r)))
    (hMax : ∀ q : Fin Q, Filter.Tendsto
      (fun k : ℕ => (⨆ i : Fin (N k), |Y k i q -
        PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported.atePopMean (fun j : Fin (N k) => Y k j q)| ^ (2 : ℕ)) /
        (N k : ℝ)) Filter.atTop (nhds (0 : ℝ))),
    let tau := fun (k : ℕ) (j : Fin p) => ∑ q : Fin Q, A q j *
      PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported.atePopMean (fun i : Fin (N k) => Y k i q)
    let estimate := fun (k : ℕ) (l : Fin (N k) → Fin Q) (j : Fin p) =>
      ∑ q : Fin Q, A q j * ((∑ i ∈ Finset.univ.filter (fun i : Fin (N k) => l i = q),
        Y k i q) / (size k q : ℝ))
    let scaled := fun (k : ℕ) (l : Fin (N k) → Fin Q) (j : Fin p) =>
      Real.sqrt (N k : ℝ) * (estimate k l j - tau k j)
    let scaledCov := fun k : ℕ => (Matrix.of (fun j t : Fin p =>
      (N k : ℝ) * ProbabilityTheory.covariance (fun l : Fin (N k) → Fin Q => estimate k l j)
        (fun l : Fin (N k) → Fin Q => estimate k l t) (P k).toMeasure) : Matrix (Fin p) (Fin p) ℝ)
    ∃ (V : Matrix (Fin p) (Fin p) ℝ)
      (G : MeasureTheory.ProbabilityMeasure (Fin p → ℝ)),
      Filter.Tendsto scaledCov Filter.atTop (nhds V) ∧
      Statlib.StatFoundation.RandomVariable.Gaussian.IsCenteredGaussianVector G.toMeasure
        (fun x : Fin p → ℝ => x) V ∧
      (∀ f : BoundedContinuousFunction (Fin p → ℝ) ℝ,
        Filter.Tendsto (fun k : ℕ => ∫ l, f (scaled k l) ∂(P k).toMeasure)
          Filter.atTop (nhds (∫ x, f x ∂G.toMeasure))))
axiom ext_complete_randomization_central_limit_theorem_li_6515c10a : (∀ (Q p : ℕ) (N : ℕ → ℕ) (hNtwo : ∀ k : ℕ, 2 ≤ N k)
    (hN : Filter.Tendsto N Filter.atTop Filter.atTop)
    (size : ℕ → Fin Q → ℕ)
    (hsizePos : ∀ (k : ℕ) (q : Fin Q), 0 < size k q)
    (hsizeSum : ∀ k : ℕ, (∑ q : Fin Q, size k q) = N k)
    (Y : (k : ℕ) → Fin (N k) → Fin Q → ℝ)
    (A : Fin Q → Fin p → ℝ)
    (P : (k : ℕ) → MeasureTheory.ProbabilityMeasure (Fin (N k) → Fin Q))
    (hUniform : ∀ (k : ℕ) (l : Fin (N k) → Fin Q),
      let valid := Finset.univ.filter (fun a : Fin (N k) → Fin Q =>
        ∀ q : Fin Q, (Finset.univ.filter (fun i : Fin (N k) => a i = q)).card = size k q)
      (P k).toMeasure.real {l} = if l ∈ valid then (1 : ℝ) / valid.card else 0)
    (e : Fin Q → ℝ)
    (he : ∀ q : Fin Q, 0 < e q ∧ Filter.Tendsto
      (fun k : ℕ => (size k q : ℝ) / (N k : ℝ)) Filter.atTop (nhds (e q)))
    (vLimit : Fin Q → Fin Q → ℝ)
    (hCov : ∀ q r : Fin Q, Filter.Tendsto
      (fun k : ℕ => PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported.atePopCov (fun i : Fin (N k) => Y k i q)
        (fun i : Fin (N k) => Y k i r)) Filter.atTop (nhds (vLimit q r)))
    (hMax : ∀ q : Fin Q, Filter.Tendsto
      (fun k : ℕ => (⨆ i : Fin (N k), |Y k i q -
        PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported.atePopMean (fun j : Fin (N k) => Y k j q)| ^ (2 : ℕ)) /
        (N k : ℝ)) Filter.atTop (nhds (0 : ℝ))),
    let tau := fun (k : ℕ) (j : Fin p) => ∑ q : Fin Q, A q j *
      PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported.atePopMean (fun i : Fin (N k) => Y k i q)
    let estimate := fun (k : ℕ) (l : Fin (N k) → Fin Q) (j : Fin p) =>
      ∑ q : Fin Q, A q j * ((∑ i ∈ Finset.univ.filter (fun i : Fin (N k) => l i = q),
        Y k i q) / (size k q : ℝ))
    let scaled := fun (k : ℕ) (l : Fin (N k) → Fin Q) (j : Fin p) =>
      Real.sqrt (N k : ℝ) * (estimate k l j - tau k j)
    let scaledCov := fun k : ℕ => (Matrix.of (fun j t : Fin p =>
      (N k : ℝ) * ProbabilityTheory.covariance (fun l : Fin (N k) → Fin Q => estimate k l j)
        (fun l : Fin (N k) → Fin Q => estimate k l t) (P k).toMeasure) : Matrix (Fin p) (Fin p) ℝ)
    ∃ (V : Matrix (Fin p) (Fin p) ℝ)
      (G : MeasureTheory.ProbabilityMeasure (Fin p → ℝ)),
      Filter.Tendsto scaledCov Filter.atTop (nhds V) ∧
      Statlib.StatFoundation.RandomVariable.Gaussian.IsCenteredGaussianVector G.toMeasure
        (fun x : Fin p → ℝ => x) V ∧
      (∀ f : BoundedContinuousFunction (Fin p → ℝ) ℝ,
        Filter.Tendsto (fun k : ℕ => ∫ l, f (scaled k l) ∂(P k).toMeasure)
          Filter.atTop (nhds (∫ x, f x ∂G.toMeasure))))

