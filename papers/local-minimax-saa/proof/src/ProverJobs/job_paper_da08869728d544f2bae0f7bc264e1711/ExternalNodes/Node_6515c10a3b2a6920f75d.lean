import ProverJobs.job_paper_da08869728d544f2bae0f7bc264e1711.Base

-- External DAG node: ext_model_1 (AXIOM)

namespace PaperProofTasks.job_paper_da08869728d544f2bae0f7bc264e1711

example : Prop := (open MeasureTheory ProbabilityTheory Filter in (open scoped Topology ENNReal in (∀ (m : ℕ) (K A : Type*) [MetricSpace K] [MetricSpace A]
    [Nonempty K] [Nonempty A] [CompactSpace K] [CompactSpace A]
    [MeasurableSpace K] [BorelSpace K] [MeasurableSpace A] [BorelSpace A]
    (P : K → ProbabilityMeasure (Statlib.Imported.LocalGaussianRegret.Vec m))
    (hDensity : ∀ theta : K,
      ∃ f : Statlib.Imported.LocalGaussianRegret.Vec m → ℝ≥0∞,
        Measurable f ∧ (∀ x : Statlib.Imported.LocalGaussianRegret.Vec m, 0 < f x) ∧
        (P theta : Measure (Statlib.Imported.LocalGaussianRegret.Vec m)) = volume.withDensity f)
    (hTV : ∀ (seq : ℕ → K) (theta : K), Tendsto seq atTop (𝓝 theta) →
      Tendsto (fun j : ℕ =>
        ⨆ B : {s : Set (Statlib.Imported.LocalGaussianRegret.Vec m) // MeasurableSet s},
          |(P (seq j) : Measure (Statlib.Imported.LocalGaussianRegret.Vec m)).real B.val -
            (P theta : Measure (Statlib.Imported.LocalGaussianRegret.Vec m)).real B.val|)
        atTop (𝓝 (0 : ℝ)))
    (L : K × A → ℝ) (hNonneg : ∀ p : K × A, 0 ≤ L p)
    (hBounded : ∃ C : ℝ, ∀ p : K × A, L p ≤ C) (hContinuous : Continuous L)
    
    
    
    
    
    
    
    (rules : Set {delta : Kernel (Statlib.Imported.LocalGaussianRegret.Vec m) A //
      IsMarkovKernel delta})
    (hFull : rules = Set.univ) (hNonempty : rules.Nonempty)
    (hMixtures : ∀ (left right : {delta : Kernel (Statlib.Imported.LocalGaussianRegret.Vec m) A //
        IsMarkovKernel delta}), left ∈ rules → right ∈ rules →
      ∀ t : ℝ≥0∞, t ≤ 1 →
        ∃ mix : {delta : Kernel (Statlib.Imported.LocalGaussianRegret.Vec m) A //
            IsMarkovKernel delta}, mix ∈ rules ∧
          ∀ x : Statlib.Imported.LocalGaussianRegret.Vec m,
            mix.val x = t • left.val x + (1 - t) • right.val x)
    (hClosed : @IsClosed _ (TopologicalSpace.induced
      (fun (delta : {k : Kernel (Statlib.Imported.LocalGaussianRegret.Vec m) A // IsMarkovKernel k})
        (test : K × ContinuousMap A ℝ) =>
        ∫ x, (∫ a, test.2 a ∂(delta.val x))
          ∂(P test.1 : Measure (Statlib.Imported.LocalGaussianRegret.Vec m)))
      inferInstance) rules),
    let R := fun (delta : rules) (theta : K) =>
      ∫ x, (∫ a, L (theta, a) ∂(delta.val.val x))
        ∂(P theta : Measure (Statlib.Imported.LocalGaussianRegret.Vec m))
    (⨅ delta : rules, ⨆ theta : K, R delta theta) =
      ⨆ prior : ProbabilityMeasure K, ⨅ delta : rules,
        ∫ theta, R delta theta ∂(prior : Measure K))))
axiom ext_statistical_minimax_theorem_liese_and_miescke_6515c10a : (open MeasureTheory ProbabilityTheory Filter in (open scoped Topology ENNReal in (∀ (m : ℕ) (K A : Type*) [MetricSpace K] [MetricSpace A]
    [Nonempty K] [Nonempty A] [CompactSpace K] [CompactSpace A]
    [MeasurableSpace K] [BorelSpace K] [MeasurableSpace A] [BorelSpace A]
    (P : K → ProbabilityMeasure (Statlib.Imported.LocalGaussianRegret.Vec m))
    (hDensity : ∀ theta : K,
      ∃ f : Statlib.Imported.LocalGaussianRegret.Vec m → ℝ≥0∞,
        Measurable f ∧ (∀ x : Statlib.Imported.LocalGaussianRegret.Vec m, 0 < f x) ∧
        (P theta : Measure (Statlib.Imported.LocalGaussianRegret.Vec m)) = volume.withDensity f)
    (hTV : ∀ (seq : ℕ → K) (theta : K), Tendsto seq atTop (𝓝 theta) →
      Tendsto (fun j : ℕ =>
        ⨆ B : {s : Set (Statlib.Imported.LocalGaussianRegret.Vec m) // MeasurableSet s},
          |(P (seq j) : Measure (Statlib.Imported.LocalGaussianRegret.Vec m)).real B.val -
            (P theta : Measure (Statlib.Imported.LocalGaussianRegret.Vec m)).real B.val|)
        atTop (𝓝 (0 : ℝ)))
    (L : K × A → ℝ) (hNonneg : ∀ p : K × A, 0 ≤ L p)
    (hBounded : ∃ C : ℝ, ∀ p : K × A, L p ≤ C) (hContinuous : Continuous L)
    
    
    
    
    
    
    
    (rules : Set {delta : Kernel (Statlib.Imported.LocalGaussianRegret.Vec m) A //
      IsMarkovKernel delta})
    (hFull : rules = Set.univ) (hNonempty : rules.Nonempty)
    (hMixtures : ∀ (left right : {delta : Kernel (Statlib.Imported.LocalGaussianRegret.Vec m) A //
        IsMarkovKernel delta}), left ∈ rules → right ∈ rules →
      ∀ t : ℝ≥0∞, t ≤ 1 →
        ∃ mix : {delta : Kernel (Statlib.Imported.LocalGaussianRegret.Vec m) A //
            IsMarkovKernel delta}, mix ∈ rules ∧
          ∀ x : Statlib.Imported.LocalGaussianRegret.Vec m,
            mix.val x = t • left.val x + (1 - t) • right.val x)
    (hClosed : @IsClosed _ (TopologicalSpace.induced
      (fun (delta : {k : Kernel (Statlib.Imported.LocalGaussianRegret.Vec m) A // IsMarkovKernel k})
        (test : K × ContinuousMap A ℝ) =>
        ∫ x, (∫ a, test.2 a ∂(delta.val x))
          ∂(P test.1 : Measure (Statlib.Imported.LocalGaussianRegret.Vec m)))
      inferInstance) rules),
    let R := fun (delta : rules) (theta : K) =>
      ∫ x, (∫ a, L (theta, a) ∂(delta.val.val x))
        ∂(P theta : Measure (Statlib.Imported.LocalGaussianRegret.Vec m))
    (⨅ delta : rules, ⨆ theta : K, R delta theta) =
      ⨆ prior : ProbabilityMeasure K, ⨅ delta : rules,
        ∫ theta, R delta theta ∂(prior : Measure K))))

end PaperProofTasks.job_paper_da08869728d544f2bae0f7bc264e1711
