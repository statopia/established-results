import Lean
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Base

namespace PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660

-- External DAG node: ext_model_1 (AXIOM)
example : Prop := (open Filter MeasureTheory ProbabilityTheory Statlib.Imported in (open scoped BigOperators Topology in (∀ (Q d : ℕ) (hQ : 2 ≤ Q) (hd : 1 ≤ d)
    (N : ℕ → ℕ) (hNtwo : ∀ k : ℕ, 2 ≤ N k) (hN : Tendsto N atTop atTop)
    (Y : (k : ℕ) → Fin (N k) → Fin Q → ℝ)
    (size : ℕ → Fin Q → ℕ)
    (hpos : ∀ (k : ℕ) (q : Fin Q), 0 < size k q)
    (hsum : ∀ k : ℕ, (∑ q : Fin Q, size k q) = N k)
    {Ω : ℕ → Type*} [mΩ : ∀ k : ℕ, MeasurableSpace (Ω k)]
    (P : (k : ℕ) → ProbabilityMeasure (Ω k))
    (L : (k : ℕ) → Ω k → Fin (N k) → Fin Q)
    (hL : ∀ k : ℕ, @Measurable (Ω k) (Fin (N k) → Fin Q) (mΩ k) ⊤ (L k))
    (huniform : ∀ (k : ℕ) (a : Fin (N k) → Fin Q),
      let valid := fun b : Fin (N k) → Fin Q =>
        ∀ q : Fin Q, (Finset.univ.filter (fun i : Fin (N k) => b i = q)).card = size k q
      (P k).toMeasure.real {ω : Ω k | L k ω = a} =
        if valid a then ((Finset.univ.filter valid).card : ℝ)⁻¹ else 0)
    (e : Fin Q → ℝ)
    (he : ∀ q : Fin Q, 0 < e q ∧ e q < 1 ∧
      Tendsto (fun k : ℕ => (size k q : ℝ) / (N k : ℝ)) atTop (𝓝 (e q)))
    (Slimit : Matrix (Fin Q) (Fin Q) ℝ)
    (hcov : ∀ q r : Fin Q,
      Tendsto (fun k : ℕ => cltPopCov (fun i : Fin (N k) => Y k i q)
        (fun i : Fin (N k) => Y k i r)) atTop (𝓝 (Slimit q r)))
    (hmax : Tendsto (fun k : ℕ =>
      (⨆ (q : Fin Q) (i : Fin (N k)),
        (Y k i q - cltPopMean (fun j : Fin (N k) => Y k j q)) ^ (2 : ℕ)) /
          (N k : ℝ)) atTop (𝓝 0))
    (A : Fin Q → Fin d → ℝ),
    let tauUnit := fun (k : ℕ) (i : Fin (N k)) (j : Fin d) =>
      ∑ q : Fin Q, A q j * Y k i q
    let tau := fun (k : ℕ) (j : Fin d) => cltPopMean (fun i : Fin (N k) => tauUnit k i j)
    let tauHat := fun (k : ℕ) (ω : Ω k) (j : Fin d) =>
      ∑ q : Fin Q, A q j *
        ((∑ i ∈ Finset.univ.filter (fun i : Fin (N k) => L k ω i = q), Y k i q) /
          (size k q : ℝ))
    let X := fun (k : ℕ) (ω : Ω k) (j : Fin d) =>
      Real.sqrt (N k : ℝ) * (tauHat k ω j - tau k j)
    let v := fun (k : ℕ) (q : Fin Q) =>
      cltPopCov (fun i : Fin (N k) => Y k i q) (fun i : Fin (N k) => Y k i q)
    ∃ V : Matrix (Fin d) (Fin d) ℝ,
      (∀ j l : Fin d,
        Tendsto (fun k : ℕ => (N k : ℝ) * covariance
          (fun ω : Ω k => tauHat k ω j) (fun ω : Ω k => tauHat k ω l)
          (P k).toMeasure) atTop (𝓝 (V j l)) ∧
        Tendsto (fun k : ℕ =>
          (∑ q : Fin Q, (N k : ℝ) / (size k q : ℝ) * v k q * A q j * A q l) -
            cltPopCov (fun i : Fin (N k) => tauUnit k i j)
              (fun i : Fin (N k) => tauUnit k i l)) atTop (𝓝 (V j l))) ∧
      (∃ G : ProbabilityMeasure (Fin d → ℝ),
        (∀ t : Fin d → ℝ,
          let s := ∑ j : Fin d, ∑ l : Fin d, t j * V j l * t l
          0 ≤ s ∧ Measure.map (fun x : Fin d → ℝ => ∑ j : Fin d, t j * x j)
            G.toMeasure = gaussianReal 0 (Real.toNNReal s)) ∧
        ∀ f : BoundedContinuousFunction (Fin d → ℝ) ℝ,
          Tendsto (fun k : ℕ => ∫ ω : Ω k, f (X k ω) ∂(P k).toMeasure)
            atTop (𝓝 (∫ x : Fin d → ℝ, f x ∂G.toMeasure))) ∧
      (d = 1 → ∀ j : Fin d, 0 < V j j →
        cltNormalLimit P (fun (k : ℕ) (ω : Ω k) =>
          (tauHat k ω j - tau k j) / Real.sqrt
            (variance (fun z : Ω k => tauHat k z j) (P k).toMeasure)) 1))))
axiom ext_complete_randomization_central_limit_theorem_li_6515c10a : (open Filter MeasureTheory ProbabilityTheory Statlib.Imported in (open scoped BigOperators Topology in (∀ (Q d : ℕ) (hQ : 2 ≤ Q) (hd : 1 ≤ d)
    (N : ℕ → ℕ) (hNtwo : ∀ k : ℕ, 2 ≤ N k) (hN : Tendsto N atTop atTop)
    (Y : (k : ℕ) → Fin (N k) → Fin Q → ℝ)
    (size : ℕ → Fin Q → ℕ)
    (hpos : ∀ (k : ℕ) (q : Fin Q), 0 < size k q)
    (hsum : ∀ k : ℕ, (∑ q : Fin Q, size k q) = N k)
    {Ω : ℕ → Type*} [mΩ : ∀ k : ℕ, MeasurableSpace (Ω k)]
    (P : (k : ℕ) → ProbabilityMeasure (Ω k))
    (L : (k : ℕ) → Ω k → Fin (N k) → Fin Q)
    (hL : ∀ k : ℕ, @Measurable (Ω k) (Fin (N k) → Fin Q) (mΩ k) ⊤ (L k))
    (huniform : ∀ (k : ℕ) (a : Fin (N k) → Fin Q),
      let valid := fun b : Fin (N k) → Fin Q =>
        ∀ q : Fin Q, (Finset.univ.filter (fun i : Fin (N k) => b i = q)).card = size k q
      (P k).toMeasure.real {ω : Ω k | L k ω = a} =
        if valid a then ((Finset.univ.filter valid).card : ℝ)⁻¹ else 0)
    (e : Fin Q → ℝ)
    (he : ∀ q : Fin Q, 0 < e q ∧ e q < 1 ∧
      Tendsto (fun k : ℕ => (size k q : ℝ) / (N k : ℝ)) atTop (𝓝 (e q)))
    (Slimit : Matrix (Fin Q) (Fin Q) ℝ)
    (hcov : ∀ q r : Fin Q,
      Tendsto (fun k : ℕ => cltPopCov (fun i : Fin (N k) => Y k i q)
        (fun i : Fin (N k) => Y k i r)) atTop (𝓝 (Slimit q r)))
    (hmax : Tendsto (fun k : ℕ =>
      (⨆ (q : Fin Q) (i : Fin (N k)),
        (Y k i q - cltPopMean (fun j : Fin (N k) => Y k j q)) ^ (2 : ℕ)) /
          (N k : ℝ)) atTop (𝓝 0))
    (A : Fin Q → Fin d → ℝ),
    let tauUnit := fun (k : ℕ) (i : Fin (N k)) (j : Fin d) =>
      ∑ q : Fin Q, A q j * Y k i q
    let tau := fun (k : ℕ) (j : Fin d) => cltPopMean (fun i : Fin (N k) => tauUnit k i j)
    let tauHat := fun (k : ℕ) (ω : Ω k) (j : Fin d) =>
      ∑ q : Fin Q, A q j *
        ((∑ i ∈ Finset.univ.filter (fun i : Fin (N k) => L k ω i = q), Y k i q) /
          (size k q : ℝ))
    let X := fun (k : ℕ) (ω : Ω k) (j : Fin d) =>
      Real.sqrt (N k : ℝ) * (tauHat k ω j - tau k j)
    let v := fun (k : ℕ) (q : Fin Q) =>
      cltPopCov (fun i : Fin (N k) => Y k i q) (fun i : Fin (N k) => Y k i q)
    ∃ V : Matrix (Fin d) (Fin d) ℝ,
      (∀ j l : Fin d,
        Tendsto (fun k : ℕ => (N k : ℝ) * covariance
          (fun ω : Ω k => tauHat k ω j) (fun ω : Ω k => tauHat k ω l)
          (P k).toMeasure) atTop (𝓝 (V j l)) ∧
        Tendsto (fun k : ℕ =>
          (∑ q : Fin Q, (N k : ℝ) / (size k q : ℝ) * v k q * A q j * A q l) -
            cltPopCov (fun i : Fin (N k) => tauUnit k i j)
              (fun i : Fin (N k) => tauUnit k i l)) atTop (𝓝 (V j l))) ∧
      (∃ G : ProbabilityMeasure (Fin d → ℝ),
        (∀ t : Fin d → ℝ,
          let s := ∑ j : Fin d, ∑ l : Fin d, t j * V j l * t l
          0 ≤ s ∧ Measure.map (fun x : Fin d → ℝ => ∑ j : Fin d, t j * x j)
            G.toMeasure = gaussianReal 0 (Real.toNNReal s)) ∧
        ∀ f : BoundedContinuousFunction (Fin d → ℝ) ℝ,
          Tendsto (fun k : ℕ => ∫ ω : Ω k, f (X k ω) ∂(P k).toMeasure)
            atTop (𝓝 (∫ x : Fin d → ℝ, f x ∂G.toMeasure))) ∧
      (d = 1 → ∀ j : Fin d, 0 < V j j →
        cltNormalLimit P (fun (k : ℕ) (ω : Ω k) =>
          (tauHat k ω j - tau k j) / Real.sqrt
            (variance (fun z : Ω k => tauHat k z j) (P k).toMeasure)) 1))))

